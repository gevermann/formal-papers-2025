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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Guaranteed Fraction of Satisfied Agents

This module formalizes all results of Section 2 (`\label{sec:fraction}`, `techreport.tex:353-645`,
including Table 1) of Gourvès, Lampis, Melissinos, and Pagourtzis (`arXiv:2502.00484`):

* **Lemma 1** (`\label{lem_pair}`, `techreport.tex:412-415`): `covers_half_pair` and
  `demand_covers_half_pair` — for any two vectors (or pair of agents) over `m` projects, one
  `(m / 2)`-covers the other.
* **Theorem 1** (`\label{thm_dict}`, `techreport.tex:407-442`): `exists_dictator_half`,
  `tightDictatorInstance`, `tightDictatorInstance_satisfiedCount`, and
  `dictator_half_bound_and_tight` — when `τ = m / 2`, every instance with `n ≥ 1` agents admits a
  dictator whose demand vector satisfies at least `(n + 1) / 2` agents (`ρ ≥ 1/2 + 1/(2n)`), and
  this bound is tight on the cyclic family (equation `\label{example_tight_dictator}`).
* **Theorem 2** (`\label{upper_bound}`, `techreport.tex:451-480`): `upperBoundHalfInstance`,
  `upperBoundHalfInstance_satisfiedCount_le`, `upperBoundHalfInstance_attained`, and
  `exists_instance_half_upper_bound` — when `τ = m / 2`, for every `k ≥ 1` (`n = 3k`, `m = 3`)
  there is a tight instance for which no budget-feasible solution satisfies more than
  `2n / 3 + 1 = 2k + 1` agents (and `2k + 1` is attained).
* **Proposition 1** (`\label{prop:tau=1}`, `techreport.tex:614-618`):
  `satisfiesAll_one_of_totalBudget_eq_one` — when `τ = 1`, any allocation with `∑ j, x j = 1`
  satisfies all agents (hence `ρ = 1`).
* **Section 2.2 Extreme Thresholds** (`techreport.tex:638-642`, Table 1):
  `allButOneCyclicInstance_satisfiedCount_le_four` (`ρ ≤ 4 / n` for `τ = m - 1`, `m = n ≥ 3`),
  `exists_dictator_satisfies_one` (`ρ ≥ 1 / n` for all `τ ≤ m`), and
  `allProjectsDistinctInstance_satisfiedCount_le_one` (`ρ ≤ 1 / n` for `τ = m`, `n ≥ 2`, `m ≥ 2`).
-/

public section

namespace Papers.arxiv_2502_00484

/-! ### Section 2.1: At-Least-Half Scenario (Lemma 1, Theorem 1, Theorem 2) -/

/-- **Lemma 1** (`\label{lem_pair}`, `techreport.tex:412-415`), general vector form: for any number
of projects `m` and any pair of `m`-vectors `x, y`, either `x` `(m / 2)`-covers `y` or `y`
`(m / 2)`-covers `x`. -/
theorem covers_half_pair {m : ℕ} (x y : Fin m → ℝ) :
    Covers ((m : ℝ) / 2) x y ∨ Covers ((m : ℝ) / 2) y x := by
  classical
  rw [covers_half_iff, covers_half_iff, coverCount_eq_card_filter, coverCount_eq_card_filter]
  have hle : m ≤
      (Finset.univ.filter fun j : Fin m => y j ≤ x j).card +
        (Finset.univ.filter fun j : Fin m => x j ≤ y j).card := by
    calc
      m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = ((Finset.univ.filter fun j : Fin m => y j ≤ x j) ∪
            (Finset.univ.filter fun j : Fin m => x j ≤ y j)).card := by
          congr 1
          ext j
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact le_total (y j) (x j)
      _ ≤ _ := Finset.card_union_le _ _
  omega

/-- **Lemma 1** (`\label{lem_pair}`, `techreport.tex:412-415`): when `τ = m / 2`, for any number
of projects `m` and any pair of agents `i₁, i₂`, the demand vector of one agent `τ`-covers
the demand vector of the other. -/
theorem demand_covers_half_pair {n m : ℕ} (I : BudgetDivisionInstance n m)
    (i₁ i₂ : Fin n) :
    Covers ((m : ℝ) / 2) (I.demand i₁) (I.demand i₂) ∨
      Covers ((m : ℝ) / 2) (I.demand i₂) (I.demand i₁) :=
  covers_half_pair (I.demand i₁) (I.demand i₂)

/-- **Theorem 1 (lower bound)** (`\label{thm_dict}`, `techreport.tex:407-418`): when `τ = m / 2`,
every instance with `n ≥ 1` agents admits a dictator `d : Fin n` (maximizing the number of
satisfied agents among all agents' demand vectors) whose budget-feasible demand vector satisfies
at least `(n + 1) / 2` agents. -/
theorem exists_dictator_half {n m : ℕ} (hn : 0 < n) (I : BudgetDivisionInstance n m) :
    ∃ d : Fin n,
      (∀ i : Fin n,
        I.satisfiedCount ((m : ℝ) / 2) (I.demand i) ≤
          I.satisfiedCount ((m : ℝ) / 2) (I.demand d)) ∧
      IsBudgetFeasible (I.demand d) ∧
      ((n : ℝ) + 1) / 2 ≤ (I.satisfiedCount ((m : ℝ) / 2) (I.demand d) : ℝ) := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨d, _, hd_max⟩ :=
    Finset.exists_max_image Finset.univ
      (fun i : Fin n => I.satisfiedCount ((m : ℝ) / 2) (I.demand i)) hne
  refine ⟨d, fun i => hd_max i (Finset.mem_univ i), I.demand_isBudgetFeasible d, ?_⟩
  -- Double-count ordered pairs `(i, j)` where `I.demand i` `(m / 2)`-covers `I.demand j`.
  let w : Fin n → Fin n → ℕ :=
    fun i j => if Covers ((m : ℝ) / 2) (I.demand i) (I.demand j) then 1 else 0
  have hrow : ∀ i : Fin n, ∑ j : Fin n, w i j = I.satisfiedCount ((m : ℝ) / 2) (I.demand i) := by
    intro i
    rw [I.satisfiedCount_eq_card_filter, Finset.card_filter]
    rfl
  have hpair : ∀ i j : Fin n, (if i = j then 2 else 1) ≤ w i j + w j i := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hself : Covers ((m : ℝ) / 2) (I.demand i) (I.demand i) :=
        covers_self (by linarith : (m : ℝ) / 2 ≤ m) (I.demand i)
      simp [w, hself]
    · simp only [hij, ↓reduceIte, w]
      rcases covers_half_pair (I.demand i) (I.demand j) with h | h <;> simp [h]
  have hsum2 :
      n * (n + 1) ≤ 2 * ∑ i : Fin n, I.satisfiedCount ((m : ℝ) / 2) (I.demand i) := by
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then 2 else 1) ≤
          ∑ i : Fin n, ∑ j : Fin n, (w i j + w j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    have hlhs : (∑ i : Fin n, ∑ j : Fin n, (if i = j then 2 else 1)) = n * (n + 1) := by
      have hinner : ∀ i : Fin n, (∑ j : Fin n, if i = j then 2 else 1) = n + 1 := by
        intro i
        rw [Finset.sum_congr rfl fun j _ =>
          (show (if i = j then 2 else 1) = 1 + (if i = j then 1 else 0) by split_ifs <;> rfl)]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i]
        simp
      simp [hinner]
    have hrhs :
        (∑ i : Fin n, ∑ j : Fin n, (w i j + w j i)) =
          2 * ∑ i : Fin n, I.satisfiedCount ((m : ℝ) / 2) (I.demand i) := by
      simp_rw [Finset.sum_add_distrib]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, w j i) = ∑ i : Fin n, ∑ j : Fin n, w i j :=
        Finset.sum_comm
      rw [hswap, ← two_mul]
      simp_rw [hrow]
    omega
  have hub :
      (∑ i : Fin n, I.satisfiedCount ((m : ℝ) / 2) (I.demand i)) ≤
        n * I.satisfiedCount ((m : ℝ) / 2) (I.demand d) := by
    calc
      (∑ i : Fin n, I.satisfiedCount ((m : ℝ) / 2) (I.demand i)) ≤
          ∑ _i : Fin n, I.satisfiedCount ((m : ℝ) / 2) (I.demand d) :=
        Finset.sum_le_sum fun i hi => hd_max i hi
      _ = n * I.satisfiedCount ((m : ℝ) / 2) (I.demand d) := by simp
  have hmul : n * (n + 1) ≤ n * (2 * I.satisfiedCount ((m : ℝ) / 2) (I.demand d)) := by
    nlinarith
  have hnat : n + 1 ≤ 2 * I.satisfiedCount ((m : ℝ) / 2) (I.demand d) :=
    Nat.le_of_mul_le_mul_left hmul hn
  have hreal : ((n : ℝ) + 1) ≤ 2 * (I.satisfiedCount ((m : ℝ) / 2) (I.demand d) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Finite geometric sum identity `(1 / 2 + 1 / 2 ^ m) + ∑_{k=1}^{m-1} (1 / 2) ^ (k + 1) = 1`. -/
private lemma half_geom_sum_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ((1 : ℝ) / 2 + 1 / 2 ^ m) + ∑ k ∈ Finset.range (m - 1), (1 : ℝ) / 2 ^ (k + 2) = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [add_tsub_cancel_left]
  induction r with
  | zero => norm_num
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hpow1 : (2 : ℝ) ^ (1 + (t + 1)) = 2 * (2 : ℝ) ^ (1 + t) := by ring
    have hpow2 : (2 : ℝ) ^ (t + 2) = 2 * (2 : ℝ) ^ (1 + t) := by ring
    have hstep :
        (1 : ℝ) / 2 ^ (1 + (t + 1)) + 1 / 2 ^ (t + 2) = 1 / 2 ^ (1 + t) := by
      rw [hpow1, hpow2]
      have hne : (2 : ℝ) ^ (1 + t) ≠ 0 := by positivity
      field_simp
      norm_num
    linarith [ih (by omega)]

/-- Cyclic offset `(j - i) mod m` in `{0, ..., m - 1}` for `i, j : Fin m`. -/
private def cycDist {m : ℕ} (i j : Fin m) : ℕ :=
  (j.val + m - i.val) % m

private lemma cycDist_lt {m : ℕ} (hm : 0 < m) (i j : Fin m) : cycDist i j < m :=
  Nat.mod_lt _ hm

private lemma cycDist_eq_zero_iff {m : ℕ} (i j : Fin m) : cycDist i j = 0 ↔ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold cycDist
  constructor
  · intro h
    apply Fin.ext
    by_cases hij : i.val ≤ j.val
    · have heq : (j.val + m - i.val) % m = j.val - i.val := by
        rw [show j.val + m - i.val = (j.val - i.val) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have heq : (j.val + m - i.val) % m = j.val + m - i.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · rintro rfl
    simp

/-- Tight cyclic dictator instance from equation `\label{example_tight_dictator}`
(`techreport.tex:424-430`): for `m ≥ 3` projects and `n = m` agents, agent `i` demands
`1 / 2 + 1 / 2 ^ m` on project `i` and `1 / 2 ^ (k + 1)` on project `(i + k) mod m` for
`1 ≤ k ≤ m - 1`. -/
noncomputable def tightDictatorInstance (m : ℕ) (hm : 1 ≤ m) : BudgetDivisionInstance m m where
  demand i j :=
    if cycDist i j = 0 then (1 : ℝ) / 2 + 1 / 2 ^ m else (1 : ℝ) / 2 ^ (cycDist i j + 1)
  demand_nonneg i j := by
    split_ifs <;> positivity
  sum_demand_le_one i := by
    -- Reindex `j` by `k = cycDist i j ∈ Fin m`.
    have hm0 : 0 < m := hm
    let e : Fin m ≃ Fin m :=
      { toFun := fun k => ⟨(i.val + k.val) % m, Nat.mod_lt _ hm0⟩
        invFun := fun j => ⟨cycDist i j, cycDist_lt hm0 i j⟩
        left_inv := fun k => by
          apply Fin.ext
          dsimp [cycDist]
          have hi := i.isLt
          have hk := k.isLt
          by_cases hlt : i.val + k.val < m
          · rw [Nat.mod_eq_of_lt hlt, show i.val + k.val + m - i.val = k.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · have hsub : (i.val + k.val) % m = i.val + k.val - m := by
              conv_lhs => rw [show i.val + k.val = (i.val + k.val - m) + m by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub, show i.val + k.val - m + m - i.val = k.val by omega, Nat.mod_eq_of_lt hk]
        right_inv := fun j => by
          apply Fin.ext
          dsimp [cycDist]
          have hi := i.isLt
          have hj := j.isLt
          by_cases hij : i.val ≤ j.val
          · have h1 : (j.val + m - i.val) % m = j.val - i.val := by
              rw [show j.val + m - i.val = (j.val - i.val) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
          · have h1 : (j.val + m - i.val) % m = j.val + m - i.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [h1, show i.val + (j.val + m - i.val) = j.val + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hj] }
    have hsum :
        (∑ j : Fin m,
          if cycDist i j = 0 then (1 : ℝ) / 2 + 1 / 2 ^ m else (1 : ℝ) / 2 ^ (cycDist i j + 1)) =
        ∑ k : Fin m,
          if k.val = 0 then (1 : ℝ) / 2 + 1 / 2 ^ m else (1 : ℝ) / 2 ^ (k.val + 1) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : cycDist i (e k) = k.val := congrArg Fin.val (e.left_inv k)
      rw [hk]
    rw [hsum]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 1 + r = r + 1 by omega, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
    rw [Fin.sum_univ_eq_sum_range (fun t => (1 : ℝ) / 2 ^ (t + 1 + 1)) r]
    have hgeom := half_geom_sum_eq_one (m := r + 1) (by omega)
    simp only [add_tsub_cancel_right] at hgeom
    exact hgeom.le

/-- Every agent in `tightDictatorInstance m hm` has tight total demand `1`. -/
theorem tightDictatorInstance_isTight {m : ℕ} (hm : 1 ≤ m) :
    (tightDictatorInstance m hm).IsTight := by
  intro i
  apply le_antisymm ((tightDictatorInstance m hm).sum_demand_le_one i)
  -- Same cyclic reindexing gives exact sum `1`.
  have hm0 : 0 < m := hm
  let e : Fin m ≃ Fin m :=
    { toFun := fun k => ⟨(i.val + k.val) % m, Nat.mod_lt _ hm0⟩
      invFun := fun j => ⟨cycDist i j, cycDist_lt hm0 i j⟩
      left_inv := fun k => by
        apply Fin.ext
        dsimp [cycDist]
        have hi := i.isLt
        have hk := k.isLt
        by_cases hlt : i.val + k.val < m
        · rw [Nat.mod_eq_of_lt hlt, show i.val + k.val + m - i.val = k.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hsub : (i.val + k.val) % m = i.val + k.val - m := by
            conv_lhs => rw [show i.val + k.val = (i.val + k.val - m) + m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, show i.val + k.val - m + m - i.val = k.val by omega, Nat.mod_eq_of_lt hk]
      right_inv := fun j => by
        apply Fin.ext
        dsimp [cycDist]
        have hi := i.isLt
        have hj := j.isLt
        by_cases hij : i.val ≤ j.val
        · have h1 : (j.val + m - i.val) % m = j.val - i.val := by
            rw [show j.val + m - i.val = (j.val - i.val) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
        · have h1 : (j.val + m - i.val) % m = j.val + m - i.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1, show i.val + (j.val + m - i.val) = j.val + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj] }
  dsimp [tightDictatorInstance]
  rw [← Equiv.sum_comp e]
  have hcongr :
      (∑ k : Fin m,
        if cycDist i (e k) = 0 then (1 : ℝ) / 2 + 1 / 2 ^ m
        else (1 : ℝ) / 2 ^ (cycDist i (e k) + 1)) =
      ∑ k : Fin m,
        if k.val = 0 then (1 : ℝ) / 2 + 1 / 2 ^ m else (1 : ℝ) / 2 ^ (k.val + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show cycDist i (e k) = k.val from congrArg Fin.val (e.left_inv k)]
  rw [hcongr]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + r = r + 1 by omega, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  rw [Fin.sum_univ_eq_sum_range (fun t => (1 : ℝ) / 2 ^ (t + 1 + 1)) r]
  have hgeom := half_geom_sum_eq_one (m := r + 1) (by omega)
  simp only [add_tsub_cancel_right] at hgeom
  exact hgeom.ge

/-- In `tightDictatorInstance m` with odd `m ≥ 3`, every agent's demand vector satisfies *exactly*
`(m + 1) / 2` agents at threshold `τ = m / 2` (`techreport.tex:422-440`). -/
theorem tightDictatorInstance_satisfiedCount {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (d : Fin m) :
    (tightDictatorInstance m (by omega)).satisfiedCount ((m : ℝ) / 2)
      ((tightDictatorInstance m (by omega)).demand d) = (m + 1) / 2 := by
  classical
  set I := tightDictatorInstance m (by omega)
  have hm0 : 0 < m := by omega
  -- Key pairwise characterization: for `i ≠ d`, `I.demand d` locally satisfies `I.demand i` on `j`
  -- iff `cycDist d j < cycDist d i`, so `coverCount (I.demand d) (I.demand i) = cycDist d i`.
  have hlocal : ∀ (i j : Fin m), i ≠ d →
      (I.demand i j ≤ I.demand d j ↔ cycDist d j < cycDist d i) := by
    intro i j hid
    have hdi_pos : 0 < cycDist d i := by
      by_contra h0
      push Not at h0
      have : cycDist d i = 0 := by omega
      exact hid ((cycDist_eq_zero_iff d i).mp this).symm
    have hdi_lt : cycDist d i < m := cycDist_lt hm0 d i
    have hdj_lt : cycDist d j < m := cycDist_lt hm0 d j
    have hij_rel : cycDist i j = (cycDist d j + m - cycDist d i) % m := by
      unfold cycDist
      have hd := d.isLt
      have hi := i.isLt
      have hj := j.isLt
      by_cases h1 : d.val ≤ i.val <;> by_cases h2 : d.val ≤ j.val
      · have a1 : (i.val + m - d.val) % m = i.val - d.val := by
          rw [show i.val + m - d.val = (i.val - d.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have a2 : (j.val + m - d.val) % m = j.val - d.val := by
          rw [show j.val + m - d.val = (j.val - d.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [a1, a2]
        congr 1
        omega
      · have a1 : (i.val + m - d.val) % m = i.val - d.val := by
          rw [show i.val + m - d.val = (i.val - d.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have a2 : (j.val + m - d.val) % m = j.val + m - d.val := Nat.mod_eq_of_lt (by omega)
        rw [a1, a2, show j.val + m - d.val + m - (i.val - d.val) = (j.val + m - i.val) + m by omega,
          Nat.add_mod_right]
      · have a1 : (i.val + m - d.val) % m = i.val + m - d.val := Nat.mod_eq_of_lt (by omega)
        have a2 : (j.val + m - d.val) % m = j.val - d.val := by
          rw [show j.val + m - d.val = (j.val - d.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [a1, a2]
        have : j.val + m - i.val = (j.val - d.val + m - (i.val + m - d.val)) + m := by omega
        rw [this, Nat.add_mod_right]
      · have a1 : (i.val + m - d.val) % m = i.val + m - d.val := Nat.mod_eq_of_lt (by omega)
        have a2 : (j.val + m - d.val) % m = j.val + m - d.val := Nat.mod_eq_of_lt (by omega)
        rw [a1, a2]
        congr 1
        omega
    by_cases hlt : cycDist d j < cycDist d i
    · refine iff_of_true ?_ hlt
      have hij_eq : cycDist i j = cycDist d j + m - cycDist d i := by
        rw [hij_rel, Nat.mod_eq_of_lt (by omega)]
      have hij_gt : cycDist d j < cycDist i j := by omega
      dsimp [I, tightDictatorInstance]
      rw [ite_eq_right (by omega : cycDist i j ≠ 0)]
      split_ifs with hdj0
      · have hle : (1 : ℝ) / 2 ^ (cycDist i j + 1) ≤ 1 / 2 ^ 2 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos : (0 : ℝ) < 1 / 2 ^ m := by positivity
        linarith
      · refine one_div_le_one_div_of_le (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    · refine iff_of_false ?_ hlt
      have hij_eq : cycDist i j = cycDist d j - cycDist d i := by
        rw [hij_rel,
          show cycDist d j + m - cycDist d i = (cycDist d j - cycDist d i) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hdj_pos : 0 < cycDist d j := by omega
      dsimp [I, tightDictatorInstance]
      rw [ite_eq_right (by omega : cycDist d j ≠ 0)]
      apply not_le.mpr
      split_ifs with hij0
      · have hle : (1 : ℝ) / 2 ^ (cycDist d j + 1) ≤ 1 / 2 ^ 2 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos : (0 : ℝ) < 1 / 2 ^ m := by positivity
        linarith
      · refine one_div_lt_one_div_of_lt (by positivity) ?_
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hcov : ∀ i : Fin m, i ≠ d → coverCount (I.demand d) (I.demand i) = cycDist d i := by
    intro i hid
    rw [coverCount_eq_card_filter]
    have hbij :
        (Finset.univ.filter fun j : Fin m => I.demand i j ≤ I.demand d j).card =
          (Finset.range (cycDist d i)).card := by
      refine Finset.card_bij (fun j _ => cycDist d j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr ((hlocal i j hid).mp (Finset.mem_filter.mp hj).2)
      · intro j₁ _ j₂ _ heq
        apply Fin.ext
        unfold cycDist at heq
        have hd := d.isLt
        have h1 := j₁.isLt
        have h2 := j₂.isLt
        by_cases c1 : d.val ≤ j₁.val <;> by_cases c2 : d.val ≤ j₂.val
        · rw [show j₁.val + m - d.val = (j₁.val - d.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega),
            show j₂.val + m - d.val = (j₂.val - d.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at heq
          omega
        · rw [show j₁.val + m - d.val = (j₁.val - d.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
          omega
        · rw [Nat.mod_eq_of_lt (by omega),
            show j₂.val + m - d.val = (j₂.val - d.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at heq
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
          omega
      · intro k hk
        have hk_lt : k < cycDist d i := Finset.mem_range.mp hk
        have hdi_lt : cycDist d i < m := cycDist_lt hm0 d i
        let j : Fin m := ⟨(d.val + k) % m, Nat.mod_lt _ hm0⟩
        have hdj : cycDist d j = k := by
          dsimp [j, cycDist]
          have hd := d.isLt
          by_cases hdk : d.val + k < m
          · rw [Nat.mod_eq_of_lt hdk, show d.val + k + m - d.val = k + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hmod : (d.val + k) % m = d.val + k - m := by
              conv_lhs => rw [show d.val + k = (d.val + k - m) + m by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show d.val + k - m + m - d.val = k by omega, Nat.mod_eq_of_lt (by omega)]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hlocal i j hid).mpr (hdj ▸ hk_lt)⟩,
          hdj⟩
    simpa using hbij
  rcases hodd with ⟨r, rfl⟩
  rw [I.satisfiedCount_eq_card_filter]
  -- Satisfied agents `i` are exactly those with `cycDist d i = 0` or `r + 1 ≤ cycDist d i ≤ 2r`.
  let S : Finset ℕ := insert 0 (Finset.Icc (r + 1) (2 * r))
  have hcard_eq :
      (Finset.univ.filter fun i : Fin (2 * r + 1) =>
        I.Satisfies (((2 * r + 1 : ℕ) : ℝ) / 2) (I.demand d) i).card = S.card := by
    refine Finset.card_bij (fun i _ => cycDist d i) ?_ ?_ ?_
    · intro i hi
      have hsat := (Finset.mem_filter.mp hi).2
      rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff] at hsat
      by_cases hid : i = d
      · subst hid
        simp [S, (cycDist_eq_zero_iff i i).mpr rfl]
      · rw [hcov i hid] at hsat
        have hlt := cycDist_lt hm0 d i
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · intro i₁ _ i₂ _ heq
      apply Fin.ext
      unfold cycDist at heq
      have hd := d.isLt
      have h1 := i₁.isLt
      have h2 := i₂.isLt
      by_cases c1 : d.val ≤ i₁.val <;> by_cases c2 : d.val ≤ i₂.val
      · rw [show i₁.val + (2 * r + 1) - d.val = (i₁.val - d.val) + (2 * r + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show i₂.val + (2 * r + 1) - d.val = (i₂.val - d.val) + (2 * r + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq
        omega
      · rw [show i₁.val + (2 * r + 1) - d.val = (i₁.val - d.val) + (2 * r + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show i₂.val + (2 * r + 1) - d.val = (i₂.val - d.val) + (2 * r + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
    · intro k hk
      have hk_lt : k < 2 * r + 1 := by
        rcases Finset.mem_insert.mp hk with rfl | hIcc
        · omega
        · have := (Finset.mem_Icc.mp hIcc).2
          omega
      let i : Fin (2 * r + 1) := ⟨(d.val + k) % (2 * r + 1), Nat.mod_lt _ hm0⟩
      have hdi : cycDist d i = k := by
        dsimp [i, cycDist]
        have hd := d.isLt
        by_cases hdk : d.val + k < 2 * r + 1
        · rw [Nat.mod_eq_of_lt hdk,
            show d.val + k + (2 * r + 1) - d.val = k + (2 * r + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
        · have hmod : (d.val + k) % (2 * r + 1) = d.val + k - (2 * r + 1) := by
            conv_lhs => rw [show d.val + k = (d.val + k - (2 * r + 1)) + (2 * r + 1) by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show d.val + k - (2 * r + 1) + (2 * r + 1) - d.val = k by omega,
            Nat.mod_eq_of_lt hk_lt]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hdi⟩
      rcases Finset.mem_insert.mp hk with hk0 | hIcc
      · have hid : d = i := (cycDist_eq_zero_iff d i).mp (hk0 ▸ hdi)
        exact hid ▸ I.satisfies_self (by linarith) d
      · have hlo := (Finset.mem_Icc.mp hIcc).1
        have hid : i ≠ d := by
          intro heq
          have h0 : cycDist d i = 0 := (cycDist_eq_zero_iff d i).mpr heq.symm
          omega
        rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff, hcov i hid, hdi]
        omega
  rw [hcard_eq]
  have h0_not : (0 : ℕ) ∉ Finset.Icc (r + 1) (2 * r) := by simp
  rw [Finset.card_insert_of_notMem h0_not, Nat.card_Icc]
  omega

/-- **Theorem 1** (`\label{thm_dict}`, `techreport.tex:407-442`): when `τ = m / 2`, (1) every
instance with `n ≥ 1` agents admits a dictator `d` whose demand vector satisfies at least
`(n + 1) / 2` agents, and (2) this lower bound is tight: for every odd `n = m ≥ 3`, there exists a
tight instance in which no agent's demand vector satisfies more than `(n + 1) / 2` agents. -/
theorem dictator_half_bound_and_tight :
    (∀ {n m : ℕ}, 0 < n → ∀ I : BudgetDivisionInstance n m,
      ∃ d : Fin n, IsBudgetFeasible (I.demand d) ∧
        ((n : ℝ) + 1) / 2 ≤ (I.satisfiedCount ((m : ℝ) / 2) (I.demand d) : ℝ)) ∧
    (∀ m : ℕ, 3 ≤ m → Odd m →
      ∃ I : BudgetDivisionInstance m m, I.IsTight ∧
        ∀ d : Fin m, (I.satisfiedCount ((m : ℝ) / 2) (I.demand d) : ℝ) = ((m : ℝ) + 1) / 2) := by
  refine ⟨fun hn I => ?_, fun m hm hodd => ?_⟩
  · obtain ⟨d, _, hfeas, hbound⟩ := exists_dictator_half hn I
    exact ⟨d, hfeas, hbound⟩
  · refine ⟨tightDictatorInstance m (by omega), tightDictatorInstance_isTight (by omega),
    fun d => ?_⟩
    rw [tightDictatorInstance_satisfiedCount hm hodd d]
    rcases hodd with ⟨r, rfl⟩
    have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    rw [hdiv]
    push_cast
    ring

/-! ### Theorem 2: upper bound `2n / 3 + 1` on guaranteed satisfaction for `τ = m / 2` -/

/-- The 3-agent cyclic demand block `I(δ)` from equation `\label{nocover0}`
(`techreport.tex:460-466`) associated with `δ ∈ (0, 1 / 6)`. -/
noncomputable def upperBoundBlock (δ : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => ![1 / 2 + δ / 2, 1 / 2 - δ, δ / 2]
  | 1 => ![δ / 2, 1 / 2 + δ / 2, 1 / 2 - δ]
  | 2 => ![1 / 2 - δ, δ / 2, 1 / 2 + δ / 2]

/-- Core two-block impossibility property from the proof of Theorem 2 (`techreport.tex:475-480`):
for any `0 < δ₁ < δ₂ < 1 / 6`, no budget-feasible `x : Fin 3 → ℝ` simultaneously `(3 / 2)`-covers
all 6 rows of `upperBoundBlock δ₁` and `upperBoundBlock δ₂`. -/
theorem not_covers_two_upperBoundBlocks {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h12 : δ₁ < δ₂)
    (h2 : δ₂ < 1 / 6) {x : Fin 3 → ℝ} (hx : IsBudgetFeasible x) :
    ¬ ((∀ r : Fin 3, Covers ((3 : ℝ) / 2) x (upperBoundBlock δ₁ r)) ∧
       (∀ r : Fin 3, Covers ((3 : ℝ) / 2) x (upperBoundBlock δ₂ r))) := by
  rintro ⟨hs1, hs2⟩
  have hsum : x 0 + x 1 + x 2 ≤ 1 := by simpa [totalBudget_eq_sum, Fin.sum_univ_three] using hx.2
  have hn0 := hx.1 0
  have hn1 := hx.1 1
  have hn2 := hx.1 2
  -- Helper proving contradiction whenever a cyclic shift puts `y 0 ≥ 1 / 2 + δ₂ / 2`.
  have hshift : ∀ y : Fin 3 → ℝ,
      IsAllocation y →
      y 0 + y 1 + y 2 ≤ 1 →
      (∀ r : Fin 3, Covers 2 y (upperBoundBlock δ₁ r)) →
      (∀ r : Fin 3, Covers 2 y (upperBoundBlock δ₂ r)) →
      1 / 2 + δ₂ / 2 ≤ y 0 → False := by
    intro y hynn hysum hy1 hy2 hy0
    have hy0n := hynn 0; have hy1n := hynn 1; have hy2n := hynn 2
    have ha1 := covers_two_fin3_iff.mp (hy1 1)
    have hb1 := covers_two_fin3_iff.mp (hy2 1)
    have hb2 := covers_two_fin3_iff.mp (hy2 2)
    simp only [upperBoundBlock, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at ha1 hb1 hb2
    -- From agent `(δ₁, 1)`, either `y 1 ≥ 1 / 2 - δ₁` or `y 2 ≥ 1 / 2 - δ₁`.
    have hor : 1 / 2 - δ₁ ≤ y 1 ∨ 1 / 2 - δ₁ ≤ y 2 := by
      rcases ha1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inl (by linarith)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    rcases hor with hy1_ge | hy2_ge
    · have hy2_lt : y 2 < δ₁ / 2 := by linarith
      rcases hb1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    · have hy1_lt : y 1 < δ₁ / 2 := by linarith
      rcases hb2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  have hs1' : ∀ r : Fin 3, Covers 2 x (upperBoundBlock δ₁ r) :=
    fun r => covers_three_halves_iff.mp (hs1 r)
  have hs2' : ∀ r : Fin 3, Covers 2 x (upperBoundBlock δ₂ r) :=
    fun r => covers_three_halves_iff.mp (hs2 r)
  -- Helper that cyclically rotating `x` preserves coverage of `upperBoundBlock δ`.
  have hrot : ∀ (y : Fin 3 → ℝ) (δ : ℝ),
      (∀ r : Fin 3, Covers 2 y (upperBoundBlock δ r)) →
      ∀ r : Fin 3, Covers 2 ![y 1, y 2, y 0] (upperBoundBlock δ r) := by
    intro y δ hy r
    rw [covers_two_fin3_iff]
    fin_cases r
    · have h := covers_two_fin3_iff.mp (hy 1)
      simp only [upperBoundBlock, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h ⊢
      tauto
    · have h := covers_two_fin3_iff.mp (hy 2)
      simp only [upperBoundBlock, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h ⊢
      tauto
    · have h := covers_two_fin3_iff.mp (hy 0)
      simp only [upperBoundBlock, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h ⊢
      tauto
  by_cases hc0 : 1 / 2 + δ₂ / 2 ≤ x 0
  · exact hshift x hx.1 hsum hs1' hs2' hc0
  · by_cases hc1 : 1 / 2 + δ₂ / 2 ≤ x 1
    · exact hshift ![x 1, x 2, x 0] (fun j => by fin_cases j <;> simpa using hx.1 _)
        (by dsimp; linarith) (hrot x δ₁ hs1') (hrot x δ₂ hs2') (by simpa using hc1)
    · by_cases hc2 : 1 / 2 + δ₂ / 2 ≤ x 2
      · have hrot1_1 := hrot x δ₁ hs1'
        have hrot1_2 := hrot x δ₂ hs2'
        have hrot2_1 := hrot ![x 1, x 2, x 0] δ₁ hrot1_1
        have hrot2_2 := hrot ![x 1, x 2, x 0] δ₂ hrot1_2
        exact hshift ![x 2, x 0, x 1] (fun j => by fin_cases j <;> simpa using hx.1 _)
          (by dsimp; linarith) (by simpa using hrot2_1)
          (by simpa using hrot2_2) (by simpa using hc2)
      · -- All coordinates of `x` are `< 1 / 2 + δ₂ / 2`, so each must be `≥ 1 / 2 - δ₂`.
        have hb0 := covers_two_fin3_iff.mp (hs2' 0)
        have hb1 := covers_two_fin3_iff.mp (hs2' 1)
        have hb2 := covers_two_fin3_iff.mp (hs2' 2)
        simp only [upperBoundBlock, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hb0 hb1 hb2
        have hx1_ge : 1 / 2 - δ₂ ≤ x 1 := by
          rcases hb0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        have hx2_ge : 1 / 2 - δ₂ ≤ x 2 := by
          rcases hb1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
        have hx0_ge : 1 / 2 - δ₂ ≤ x 0 := by
          rcases hb2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        linarith

/-- Parameter sequence `δ_b = (b + 1) / (6 * (k + 1)) ∈ (0, 1 / 6)` for Theorem 2. -/
private noncomputable def upperBoundDelta (k b : ℕ) : ℝ :=
  ((b : ℝ) + 1) / (6 * ((k : ℝ) + 1))

private lemma upperBoundDelta_pos (k b : ℕ) : 0 < upperBoundDelta k b := by
  unfold upperBoundDelta
  positivity

private lemma upperBoundDelta_strictMono (k : ℕ) {b₁ b₂ : ℕ} (h : b₁ < b₂) :
    upperBoundDelta k b₁ < upperBoundDelta k b₂ := by
  unfold upperBoundDelta
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have : (b₁ : ℝ) < (b₂ : ℝ) := Nat.cast_lt.mpr h
  linarith

private lemma upperBoundDelta_lt (k : ℕ) {b : ℕ} (hb : b < k) :
    upperBoundDelta k b < 1 / 6 := by
  unfold upperBoundDelta
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
  have : (b : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hb
  linarith

/-- The `3k`-agent, `3`-project tight instance `I` from **Theorem 2** (`\label{upper_bound}`,
`techreport.tex:457-466`). -/
noncomputable def upperBoundHalfInstance (k : ℕ) : BudgetDivisionInstance (3 * k) 3 where
  demand i := upperBoundBlock (upperBoundDelta k (i.val / 3)) ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
  demand_nonneg i j := by
    have hb : i.val / 3 < k := Nat.div_lt_of_lt_mul i.isLt
    have hpos := upperBoundDelta_pos k (i.val / 3)
    have hlt := upperBoundDelta_lt k hb
    have hblock : ∀ r : Fin 3, 0 ≤ upperBoundBlock (upperBoundDelta k (i.val / 3)) r j := by
      intro r
      fin_cases r <;> fin_cases j <;> simp [upperBoundBlock] <;> linarith
    exact hblock _
  sum_demand_le_one i := by
    have hblock : ∀ r : Fin 3, ∑ j, upperBoundBlock (upperBoundDelta k (i.val / 3)) r j ≤ 1 := by
      intro r
      fin_cases r <;> simp [upperBoundBlock, Fin.sum_univ_three] <;> linarith
    exact hblock _

/-- Every agent in `upperBoundHalfInstance k` has tight total demand `1`. -/
theorem upperBoundHalfInstance_isTight (k : ℕ) : (upperBoundHalfInstance k).IsTight := by
  intro i
  have hblock : ∀ r : Fin 3, ∑ j, upperBoundBlock (upperBoundDelta k (i.val / 3)) r j = 1 := by
    intro r
    fin_cases r <;> simp [upperBoundBlock, Fin.sum_univ_three] <;> ring
  exact hblock _

/-- In `upperBoundHalfInstance k`, no budget-feasible solution satisfies more than
`2k + 1` agents at threshold `τ = 3 / 2` (`techreport.tex:474-480`). -/
theorem upperBoundHalfInstance_satisfiedCount_le {k : ℕ} {x : Fin 3 → ℝ}
    (hx : IsBudgetFeasible x) :
    (upperBoundHalfInstance k).satisfiedCount ((3 : ℝ) / 2) x ≤ 2 * k + 1 := by
  classical
  set I := upperBoundHalfInstance k
  let blockCount : Fin k → ℕ := fun b =>
    (Finset.univ.filter fun r : Fin 3 =>
      Covers ((3 : ℝ) / 2) x (upperBoundBlock (upperBoundDelta k b.val) r)).card
  have hdecomp : I.satisfiedCount ((3 : ℝ) / 2) x = ∑ b : Fin k, blockCount b := by
    rw [I.satisfiedCount_eq_card_filter, Finset.card_filter]
    let e : Fin k × Fin 3 ≃ Fin (3 * k) :=
      { toFun := fun p => ⟨3 * p.1.val + p.2.val, by omega⟩
        invFun := fun i => (⟨i.val / 3, Nat.div_lt_of_lt_mul i.isLt⟩,
          ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨b, r⟩ => by
          ext
          · dsimp; omega
          · dsimp; omega
        right_inv := fun i => by
          apply Fin.ext
          dsimp
          omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [blockCount]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hdiv : (e (b, r)).val / 3 = b.val := by dsimp [e]; omega
    have hmod : (⟨(e (b, r)).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = r := by
      apply Fin.ext; dsimp [e]; omega
    simp only [I, BudgetDivisionInstance.satisfies_iff_covers, upperBoundHalfInstance, hdiv, hmod]
  -- At most one block `b : Fin k` can achieve `blockCount b = 3`.
  have hle3 : ∀ b : Fin k, blockCount b ≤ 3 :=
    fun b => (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
  have hatmost1 : ∀ b₁ b₂ : Fin k, blockCount b₁ = 3 → blockCount b₂ = 3 → b₁ = b₂ := by
    intro b₁ b₂ h1 h2
    have hall : ∀ b : Fin k, blockCount b = 3 →
        ∀ r : Fin 3, Covers ((3 : ℝ) / 2) x (upperBoundBlock (upperBoundDelta k b.val) r) := by
      intro b hb r
      have heq :
          (Finset.univ.filter fun s : Fin 3 =>
            Covers ((3 : ℝ) / 2) x (upperBoundBlock (upperBoundDelta k b.val) s)) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by simp [Finset.card_univ, hb.symm]; rfl)
      have hr : r ∈ Finset.univ.filter (fun s : Fin 3 =>
          Covers ((3 : ℝ) / 2) x (upperBoundBlock (upperBoundDelta k b.val) s)) := by simp [heq]
      exact (Finset.mem_filter.mp hr).2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact not_covers_two_upperBoundBlocks (upperBoundDelta_pos k b₁.val)
        (upperBoundDelta_strictMono k hlt) (upperBoundDelta_lt k b₂.isLt) hx
        ⟨hall b₁ h1, hall b₂ h2⟩
    · exact not_covers_two_upperBoundBlocks (upperBoundDelta_pos k b₂.val)
        (upperBoundDelta_strictMono k hlt) (upperBoundDelta_lt k b₁.isLt) hx
        ⟨hall b₂ h2, hall b₁ h1⟩
  rw [hdecomp]
  by_cases hex : ∃ b₀ : Fin k, blockCount b₀ = 3
  · rcases hex with ⟨b₀, hb₀⟩
    calc
      (∑ b : Fin k, blockCount b) ≤ ∑ b : Fin k, (2 + if b = b₀ then 1 else 0) := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hbb : b = b₀
        · subst hbb; simp [hb₀]
        · have hne3 : blockCount b ≠ 3 := fun h3 => hbb (hatmost1 b b₀ h3 hb₀)
          have := hle3 b
          simp [hbb]
          omega
      _ = 2 * k + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b₀]
        simp
        omega
  · push Not at hex
    calc
      (∑ b : Fin k, blockCount b) ≤ ∑ _b : Fin k, 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        have := hle3 b
        have := hex b
        omega
      _ = 2 * k := by simp; ring
      _ ≤ 2 * k + 1 := Nat.le_succ _

/-- In `upperBoundHalfInstance k` (`k ≥ 1`), the budget-feasible allocation
`(1 / 2 - δ_{k-1}, 1 / 2 + δ_{k-1} / 2, δ_{k-1} / 2)` attains `2k + 1` satisfied agents
(`techreport.tex:472`). -/
theorem upperBoundHalfInstance_attained {k : ℕ} (hk : 0 < k) :
    ∃ x : Fin 3 → ℝ, IsBudgetFeasible x ∧
      (upperBoundHalfInstance k).satisfiedCount ((3 : ℝ) / 2) x = 2 * k + 1 := by
  classical
  let δ := upperBoundDelta k (k - 1)
  have hδ0 : 0 < δ := upperBoundDelta_pos k (k - 1)
  have hδ6 : δ < 1 / 6 := upperBoundDelta_lt k (by omega)
  let x : Fin 3 → ℝ := ![1 / 2 - δ, 1 / 2 + δ / 2, δ / 2]
  have hfeas : IsBudgetFeasible x := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> simp [x] <;> linarith
    · simp [totalBudget_eq_sum, x, Fin.sum_univ_three]
      linarith
  refine ⟨x, hfeas, le_antisymm (upperBoundHalfInstance_satisfiedCount_le hfeas) ?_⟩
  set I := upperBoundHalfInstance k
  rw [I.satisfiedCount_eq_card_filter, Finset.card_filter]
  let e : Fin k × Fin 3 ≃ Fin (3 * k) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 3, Nat.div_lt_of_lt_mul i.isLt⟩,
        ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨b, r⟩ => by ext <;> dsimp <;> omega
      right_inv := fun i => by apply Fin.ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hblock : ∀ b : Fin k,
      (if b.val = k - 1 then 3 else 2) ≤
        ∑ r : Fin 3, if I.Satisfies ((3 : ℝ) / 2) x (e (b, r)) then 1 else 0 := by
    intro b
    have hsat_r : ∀ r : Fin 3,
        I.Satisfies ((3 : ℝ) / 2) x (e (b, r)) ↔
          Covers 2 x (upperBoundBlock (upperBoundDelta k b.val) r) := by
      intro r
      have hdiv : (e (b, r)).val / 3 = b.val := by dsimp [e]; omega
      have hmod : (⟨(e (b, r)).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = r := by
        apply Fin.ext; dsimp [e]; omega
      simp only [I, BudgetDivisionInstance.satisfies_iff_covers, upperBoundHalfInstance, hdiv, hmod,
        covers_three_halves_iff]
    have hδb0 : 0 < upperBoundDelta k b.val := upperBoundDelta_pos k b.val
    have hδb_le : upperBoundDelta k b.val ≤ δ := by
      rcases eq_or_lt_of_le (show b.val ≤ k - 1 by omega) with heq | hlt
      · simp [δ, heq]
      · exact (upperBoundDelta_strictMono k hlt).le
    have hr0 : I.Satisfies ((3 : ℝ) / 2) x (e (b, 0)) := by
      rw [hsat_r, covers_two_fin3_iff]
      right; right
      simp only [x, upperBoundBlock, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor <;> linarith
    have hr1 : I.Satisfies ((3 : ℝ) / 2) x (e (b, 1)) := by
      rw [hsat_r, covers_two_fin3_iff]
      left
      simp only [x, upperBoundBlock, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> linarith
    split_ifs with hlast
    · have hr2 : I.Satisfies ((3 : ℝ) / 2) x (e (b, 2)) := by
        rw [hsat_r, covers_two_fin3_iff]
        left
        simp only [x, upperBoundBlock, hlast, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨le_rfl, by dsimp [δ] at hδ0 ⊢; linarith⟩
      rw [Fin.sum_univ_three]
      simp [hr0, hr1, hr2]
    · rw [Fin.sum_univ_three]
      simp only [hr0, hr1, ↓reduceIte]
      omega
  calc
    2 * k + 1 = ∑ b : Fin k, (if b.val = k - 1 then 3 else 2) := by
      let blast : Fin k := ⟨k - 1, by omega⟩
      have hrew : ∀ b : Fin k, (if b.val = k - 1 then 3 else 2) = 2 + if b = blast then 1 else 0 :=
        by intro b
           by_cases hb : b = blast
           · subst hb; simp [blast]
           · have hne : b.val ≠ k - 1 := fun h => hb (Fin.ext h)
             simp [hb, hne]
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ blast]
      simp
      ring
    _ ≤ _ := Finset.sum_le_sum fun b _ => hblock b

/-- **Theorem 2** (`\label{upper_bound}`, `techreport.tex:451-480`): when `τ = m / 2`, for every
positive integer `k`, there exists a tight instance with `n = 3k` agents and `m = 3` projects for
which no budget-feasible solution satisfies more than `2n / 3 + 1` agents (and some budget-feasible
solution satisfies exactly `2n / 3 + 1` agents). -/
theorem exists_instance_half_upper_bound (k : ℕ) (hk : 0 < k) :
    ∃ I : BudgetDivisionInstance (3 * k) 3,
      I.IsTight ∧
      (∀ x : Fin 3 → ℝ, IsBudgetFeasible x →
        (I.satisfiedCount ((3 : ℝ) / 2) x : ℝ) ≤ 2 * ((3 * k : ℕ) : ℝ) / 3 + 1) ∧
      (∃ x : Fin 3 → ℝ, IsBudgetFeasible x ∧
        (I.satisfiedCount ((3 : ℝ) / 2) x : ℝ) = 2 * ((3 * k : ℕ) : ℝ) / 3 + 1) := by
  have harith : 2 * ((3 * k : ℕ) : ℝ) / 3 + 1 = ((2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  refine ⟨upperBoundHalfInstance k, upperBoundHalfInstance_isTight k, ?_, ?_⟩
  · intro x hx
    rw [harith]
    exact_mod_cast upperBoundHalfInstance_satisfiedCount_le hx
  · obtain ⟨x, hx, heq⟩ := upperBoundHalfInstance_attained hk
    exact ⟨x, hx, by rw [harith]; exact_mod_cast heq⟩

/-! ### Section 2.2: Extreme Values of the Threshold (Proposition 1 and Table 1) -/

/-- **Proposition 1** (`\label{prop:tau=1}`, `techreport.tex:614-618`): when `τ = 1`, any solution
`x : Fin m → ℝ` such that `∑ j, x j = 1` satisfies all agents of any instance `I`. -/
theorem satisfiesAll_one_of_totalBudget_eq_one {n m : ℕ} (I : BudgetDivisionInstance n m)
    {x : Fin m → ℝ} (hx : totalBudget x = 1) :
    I.SatisfiesAll 1 x := by
  intro i
  rw [BudgetDivisionInstance.satisfies_iff_covers, covers_one_iff]
  by_contra hnone
  push Not at hnone
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : totalBudget x = 0 := by simp [totalBudget_eq_sum, hemp]
    linarith
  have hlt : ∑ j : Fin m, x j < ∑ j : Fin m, I.demand i j :=
    Finset.sum_lt_sum_of_nonempty hne fun j _ => hnone j
  have hle := I.sum_demand_le_one i
  rw [totalBudget_eq_sum] at hx
  linarith

/-- Immediate corollary of Proposition 1 (`techreport.tex:612-613`, Table 1): when `τ = 1` and
`m ≥ 1`, every instance admits a budget-feasible solution satisfying all `n` agents (`ρ = 1`). -/
theorem allAgentsSat_one {n m : ℕ} (hm : 0 < m) (I : BudgetDivisionInstance n m) :
    I.AllAgentsSat 1 := by
  let x : Fin m → ℝ := fun j => if j = ⟨0, hm⟩ then 1 else 0
  have hsum : totalBudget x = 1 := by
    simp [totalBudget_eq_sum, x]
  refine ⟨x, ⟨fun j => by dsimp [x]; split_ifs <;> norm_num, hsum.le⟩,
    satisfiesAll_one_of_totalBudget_eq_one I hsum⟩

/-- The `m`-agent, `m`-project cyclic instance for `τ = m - 1` (`techreport.tex:639`): for `m ≥ 3`,
agent `i` demands `1 / 2` on projects `i` and `(i + 1) mod m`, and `0` elsewhere. -/
noncomputable def allButOneCyclicInstance (m : ℕ) (hm : 3 ≤ m) : BudgetDivisionInstance m m where
  demand i j :=
    if j.val = i.val ∨ j.val = (i.val + 1) % m then (1 : ℝ) / 2 else 0
  demand_nonneg _ _ := by
    split_ifs <;> norm_num
  sum_demand_le_one i := by
    let j₁ : Fin m := i
    let j₂ : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hne : j₁ ≠ j₂ := by
      intro h
      have hv : i.val = (i.val + 1) % m := congrArg Fin.val h
      have hi := i.isLt
      by_cases hlt : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hmod : (i.val + 1) % m = 0 := by
          rw [show i.val + 1 = m by omega, Nat.mod_self]
        omega
    have hrew :
        (∑ j : Fin m, if j.val = i.val ∨ j.val = (i.val + 1) % m then (1 : ℝ) / 2 else 0) =
          (({j₁, j₂} : Finset (Fin m)).sum fun _ => (1 : ℝ) / 2) := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, j₁, j₂]
    rw [hrew, Finset.sum_pair hne]
    norm_num

/-- Every agent in `allButOneCyclicInstance m hm` has tight total demand `1`. -/
theorem allButOneCyclicInstance_isTight {m : ℕ} (hm : 3 ≤ m) :
    (allButOneCyclicInstance m hm).IsTight := by
  intro i
  dsimp [allButOneCyclicInstance]
  let j₁ : Fin m := i
  let j₂ : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hne : j₁ ≠ j₂ := by
    intro h
    have hv : i.val = (i.val + 1) % m := congrArg Fin.val h
    have hi := i.isLt
    by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self] at hv; omega
  have hrew :
      (∑ j : Fin m, if j.val = i.val ∨ j.val = (i.val + 1) % m then (1 : ℝ) / 2 else 0) =
        (({j₁, j₂} : Finset (Fin m)).sum fun _ => (1 : ℝ) / 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, j₁, j₂]
  rw [hrew, Finset.sum_pair hne]
  norm_num

/-- Section 2.2 `τ = m - 1` upper bound (`techreport.tex:638-640`, Table 1): for every `m ≥ 3`,
no budget-feasible solution satisfies more than `4` out of `n = m` agents of
`allButOneCyclicInstance m hm` (giving `ρ ≤ 4 / n`). -/
theorem allButOneCyclicInstance_satisfiedCount_le_four {m : ℕ} (hm : 3 ≤ m) {x : Fin m → ℝ}
    (hx : IsBudgetFeasible x) :
    (allButOneCyclicInstance m hm).satisfiedCount ((m : ℝ) - 1) x ≤ 4 := by
  classical
  set I := allButOneCyclicInstance m hm
  let H : Finset (Fin m) := Finset.univ.filter fun j : Fin m => (1 : ℝ) / 2 ≤ x j
  have hH_card : H.card ≤ 2 := by
    have hsum : (H.card : ℝ) * (1 / 2) ≤ 1 := by
      calc
        (H.card : ℝ) * (1 / 2) = ∑ _j ∈ H, ((1 : ℝ) / 2) := by simp
        _ ≤ ∑ j ∈ H, x j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin m, x j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => hx.1 j
        _ ≤ 1 := by rw [← totalBudget_eq_sum]; exact hx.2
    have hreal : (H.card : ℝ) ≤ 2 := by linarith
    exact_mod_cast hreal
  let prev : Fin m → Fin m := fun j => ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hsub :
      (Finset.univ.filter fun i : Fin m => I.Satisfies ((m : ℝ) - 1) x i) ⊆
        H ∪ H.image prev := by
    intro i hi
    have hsat := (Finset.mem_filter.mp hi).2
    rw [BudgetDivisionInstance.satisfies_iff_covers, covers_allButOne_iff] at hsat
    let j₂ : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hne : i ≠ j₂ := by
      intro h
      have hv : i.val = (i.val + 1) % m := congrArg Fin.val h
      by_cases hlt : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i.val + 1 = m by omega, Nat.mod_self] at hv; omega
    have hor : (1 : ℝ) / 2 ≤ x i ∨ (1 : ℝ) / 2 ≤ x j₂ := by
      by_contra hboth
      push Not at hboth
      have hpair : ({i, j₂} : Finset (Fin m)) ⊆
          Finset.univ.filter (fun j : Fin m => x j < I.demand i j) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp [I, allButOneCyclicInstance]
          rw [ite_eq_left (Or.inl rfl)]
          exact hboth.1
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp [I, allButOneCyclicInstance, j₂]
          rw [ite_eq_left (Or.inr rfl)]
          exact hboth.2
      have hc := (Finset.card_le_card hpair).trans hsat
      rw [Finset.card_pair hne] at hc
      omega
    rcases hor with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j₂,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩, ?_⟩)
      apply Fin.ext
      dsimp [prev, j₂]
      have hi_lt := i.isLt
      by_cases hlt : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + m - 1 = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
      · rw [show i.val + 1 = m by omega, Nat.mod_self, show 0 + m - 1 = i.val by omega,
          Nat.mod_eq_of_lt hi_lt]
  rw [I.satisfiedCount_eq_card_filter]
  calc
    (Finset.univ.filter fun i : Fin m => I.Satisfies ((m : ℝ) - 1) x i).card
        ≤ (H ∪ H.image prev).card := Finset.card_le_card hsub
    _ ≤ H.card + (H.image prev).card := Finset.card_union_le _ _
    _ ≤ H.card + H.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ 4 := by omega

/-- Section 2.2 universal dictator lower bound (`techreport.tex:641`, Table 1): for any `n ≥ 1` and
any threshold `τ ≤ m`, choosing any agent as dictator gives a budget-feasible solution satisfying
at least `1` agent (`ρ ≥ 1 / n`). -/
theorem exists_dictator_satisfies_one {n m : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : τ ≤ m)
    (I : BudgetDivisionInstance n m) :
    ∃ d : Fin n, IsBudgetFeasible (I.demand d) ∧ 1 ≤ I.satisfiedCount τ (I.demand d) := by
  classical
  let d : Fin n := ⟨0, hn⟩
  refine ⟨d, I.demand_isBudgetFeasible d, ?_⟩
  rw [I.satisfiedCount_eq_card_filter]
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, I.satisfies_self hτ d⟩⟩

/-- Pairwise distinct tight instance for `τ = m` (`techreport.tex:641-642`, `815`): for `m ≥ 2`,
agent `i ∈ Fin n` demands `(i + 1) / (n + 1)` on project `0`, `1 - (i + 1) / (n + 1)` on project
`1`, and `0` on all remaining projects. -/
noncomputable def allProjectsDistinctInstance (n m : ℕ) (hm : 2 ≤ m) :
    BudgetDivisionInstance n m where
  demand i j :=
    if j.val = 0 then ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
    else if j.val = 1 then 1 - ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
    else 0
  demand_nonneg i j := by
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast le_trans i.isLt (Nat.le_succ n)
    have hfrac : ((i.val : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr hi
    split_ifs
    · positivity
    · linarith
    · norm_num
  sum_demand_le_one i := by
    let j₀ : Fin m := ⟨0, by omega⟩
    let j₁ : Fin m := ⟨1, by omega⟩
    have hne : j₀ ≠ j₁ := fun h => by have := congrArg Fin.val h; simp [j₀, j₁] at this
    have hsum :
        (∑ j : Fin m,
          if j.val = 0 then ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
          else if j.val = 1 then 1 - ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
          else 0) = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₁⟩)]
      have hrest :
          ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
            (if j.val = 0 then ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
             else if j.val = 1 then 1 - ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
             else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have h1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
        simp [hv0, hv1]
      rw [hrest]
      simp [j₀, j₁]
    exact hsum.le

/-- Every agent in `allProjectsDistinctInstance n m hm` has tight total demand `1`. -/
theorem allProjectsDistinctInstance_isTight {n m : ℕ} (hm : 2 ≤ m) :
    (allProjectsDistinctInstance n m hm).IsTight := by
  intro i
  dsimp [allProjectsDistinctInstance]
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun h => by have := congrArg Fin.val h; simp [j₀, j₁] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₁⟩)]
  have hrest :
      ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
        (if j.val = 0 then ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
         else if j.val = 1 then 1 - ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
         else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hv1 : j.val ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hv0 : j.val ≠ 0 := fun h =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    simp [hv0, hv1]
  rw [hrest]
  simp [j₀, j₁]

/-- Section 2.2 `τ = m` exact tightness (`techreport.tex:641-642`, Table 1): when a budget-feasible
solution `m`-covers a tight demand vector `d`, it must equal `d` coordinatewise; consequently, in
`allProjectsDistinctInstance n m hm` (`m ≥ 2`), every budget-feasible solution satisfies at most
one agent (`ρ = 1 / n`). -/
theorem allProjectsDistinctInstance_satisfiedCount_le_one {n m : ℕ} (hm : 2 ≤ m) {x : Fin m → ℝ}
    (hx : IsBudgetFeasible x) :
    (allProjectsDistinctInstance n m hm).satisfiedCount (m : ℝ) x ≤ 1 := by
  classical
  set I := allProjectsDistinctInstance n m hm
  have htight := allProjectsDistinctInstance_isTight (n := n) hm
  have heq_demand : ∀ i : Fin n, I.Satisfies (m : ℝ) x i → x = I.demand i := by
    intro i hi
    have hle : ∀ j, I.demand i j ≤ x j := covers_all_iff.mp hi
    have hsum_eq : ∑ j, I.demand i j = ∑ j, x j :=
      le_antisymm (Finset.sum_le_sum fun j _ => hle j)
        (by linarith [htight i, hx.2, totalBudget_eq_sum x])
    funext j
    exact ((Finset.sum_eq_sum_iff_of_le fun k _ => hle k).mp hsum_eq j (Finset.mem_univ j)).symm
  rw [I.satisfiedCount_eq_card_filter, Finset.card_le_one]
  intro i₁ hi₁ i₂ hi₂
  have h1 := congrFun (heq_demand i₁ (Finset.mem_filter.mp hi₁).2) ⟨0, by omega⟩
  have h2 := congrFun (heq_demand i₂ (Finset.mem_filter.mp hi₂).2) ⟨0, by omega⟩
  have heq : I.demand i₁ ⟨0, by omega⟩ = I.demand i₂ ⟨0, by omega⟩ := h1.symm.trans h2
  simp only [I, allProjectsDistinctInstance, ↓reduceIte] at heq
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hval : (i₁.val : ℝ) = (i₂.val : ℝ) := by
    have := (div_left_inj₀ hpos.ne').mp heq
    linarith
  exact Fin.ext (Nat.cast_injective hval)

end Papers.arxiv_2502_00484
