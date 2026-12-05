module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Klivans–Servedio PTF Primitives and Multilinear Expansion

This module provides the degree bounds, CNF cleaning/restriction primitives, greedy wide-literal
pigeonhole bound, bounded monomial enumeration, and exact multilinear expansion identity
underlying the Klivans–Servedio decision-tree PTF construction.

## Main definitions

* `Papers.arxiv_2503_17114.cnfPtfWidth`, `cnfPtfLeftDepth`, `cnfPtfDegree`, `cnfPtfDegreeBound`,
  `ptfMonomialCount`: exact decision-tree width, left-depth, degree, and monomial-count bounds.
* `Papers.arxiv_2503_17114.dedupLits`, `cleanClause`, `cleanCNF`, `restrictCNF`,
  `bestWideLiteral`, `ptfTreeStep`, `buildPtfLeaves`: greedy width-reduction decision tree builder.
* `Papers.arxiv_2503_17114.prodLinCoeff`, `ptfMonomialCoeff`, `cappedSubsetsUpTo`,
  `allSubsetsUpTo`, `evalMonomial`, `evalProdLin`: closed-form multilinear coefficients and
  monomial enumeration.

## Main results

* `Papers.arxiv_2503_17114.cnfPtfDegree_le_sqrt`, `cnfPtfDegree_le_bound`:
  `cnfPtfDegree n s ≤ 4 * √(2n (log₂ s + 1)) + 4`.
* `Papers.arxiv_2503_17114.bestWideLiteral_pigeonhole`: greedy wide-clause frequency bound.
* `Papers.arxiv_2503_17114.allSubsetsUpTo_spec`, `cappedSubsetsUpTo_eq_allSubsetsUpTo`:
  exact specification of sorted monomial enumeration.
* `Papers.arxiv_2503_17114.sum_prodLinCoeff_mul_evalMonomial`: exact multilinear expansion.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib.Logic.PL Finset

/-! ### 1. Degree and Monomial-Count Bounds -/

/-- Exact width threshold `t = Θ(√(n log s))` for an `s`-clause CNF on `n` variables. -/
@[expose]
def cnfPtfWidth (n s : ℕ) : ℕ :=
  let lg := Nat.log 2 (max 1 s) + 1
  if n ≤ 2 * lg then n else max 1 (Nat.sqrt (2 * n * lg))

/-- Branch formula for `cnfPtfWidth`. -/
theorem cnfPtfWidth_eq_ite (n s : ℕ) :
    cnfPtfWidth n s =
      if n ≤ 2 * (Nat.log 2 (max 1 s) + 1) then n
      else max 1 (Nat.sqrt (2 * n * (Nat.log 2 (max 1 s) + 1))) := rfl

/-- Left-depth bound `L` for the greedy Klivans–Servedio decision tree at width threshold `t`. -/
@[expose]
def cnfPtfLeftDepth (n s : ℕ) : ℕ :=
  let t := cnfPtfWidth n s
  if n ≤ t then 0
  else ((2 * n + t - 1) / t) * (Nat.log 2 (max 1 s) + 1)

/-- Branch formula for `cnfPtfLeftDepth`. -/
theorem cnfPtfLeftDepth_eq_ite (n s : ℕ) :
    cnfPtfLeftDepth n s =
      if n ≤ cnfPtfWidth n s then 0
      else ((2 * n + cnfPtfWidth n s - 1) / cnfPtfWidth n s) *
        (Nat.log 2 (max 1 s) + 1) := rfl

/-- Total PTF degree `d = min n (cnfPtfLeftDepth n s + cnfPtfWidth n s)`. -/
@[expose]
def cnfPtfDegree (n s : ℕ) : ℕ :=
  min n (cnfPtfLeftDepth n s + cnfPtfWidth n s)

/-- `min` formula for `cnfPtfDegree`. -/
theorem cnfPtfDegree_eq_min (n s : ℕ) :
    cnfPtfDegree n s = min n (cnfPtfLeftDepth n s + cnfPtfWidth n s) := rfl

/-- Monotone upper bound `min n (4 * √(2 * n * (log₂(max 1 s) + 1)) + 4)` on `cnfPtfDegree n s`. -/
@[expose]
def cnfPtfDegreeBound (n s : ℕ) : ℕ :=
  min n (4 * Nat.sqrt (2 * n * (Nat.log 2 (max 1 s) + 1)) + 4)

/-- Number of multilinear monomials on `n` variables of degree `≤ d`: `∑_{j ≤ d} C(n, j)`. -/
@[expose]
def ptfMonomialCount (n d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d + 1), n.choose j

/-- Sum formula for `ptfMonomialCount`. -/
theorem ptfMonomialCount_eq_sum (n d : ℕ) :
    ptfMonomialCount n d = ∑ j ∈ Finset.range (d + 1), n.choose j := rfl

/-- `ptfMonomialCount n d` is monotone in `d`. -/
theorem ptfMonomialCount_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ptfMonomialCount n d₁ ≤ ptfMonomialCount n d₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- `cnfPtfDegreeBound n s` is monotone in `s`. -/
theorem cnfPtfDegreeBound_mono {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    cnfPtfDegreeBound n s₁ ≤ cnfPtfDegreeBound n s₂ := by
  refine min_le_min le_rfl ?_
  have hlog : Nat.log 2 (max 1 s₁) ≤ Nat.log 2 (max 1 s₂) :=
    Nat.log_mono_right (max_le_max le_rfl h)
  have hmul : 2 * n * (Nat.log 2 (max 1 s₁) + 1) ≤ 2 * n * (Nat.log 2 (max 1 s₂) + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1)
  have hsq := Nat.sqrt_le_sqrt hmul
  omega

/-- Asymptotic shape of `cnfPtfDegree n s`: always `≤ 4 * √(2 * n * (log₂(max 1 s) + 1)) + 4`. -/
theorem cnfPtfDegree_le_sqrt (n s : ℕ) :
    cnfPtfDegree n s ≤ 4 * Nat.sqrt (2 * n * (Nat.log 2 (max 1 s) + 1)) + 4 := by
  set lg := Nat.log 2 (max 1 s) + 1
  have hlg : 1 ≤ lg := Nat.succ_pos _
  by_cases hn : n ≤ 2 * lg
  · have hsq : n ≤ Nat.sqrt (2 * n * lg) := by
      rw [Nat.le_sqrt]
      nlinarith
    have hd : cnfPtfDegree n s ≤ n := Nat.min_le_left _ _
    omega
  · have hn' : 2 * lg < n := Nat.lt_of_not_ge hn
    set r := Nat.sqrt (2 * n * lg)
    have hr1 : 1 ≤ r := by
      rw [Nat.le_sqrt]; nlinarith
    have ht : cnfPtfWidth n s = r := by
      unfold cnfPtfWidth; dsimp only
      split_ifs with h
      · exact absurd h hn
      · exact max_eq_right hr1
    have hlt_sq : 2 * n * lg < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (2 * n * lg)
    have hlg_le_r : lg ≤ r := by
      rw [Nat.le_sqrt]; nlinarith
    have hq_mul : ((2 * n + r - 1) / r) * lg ≤ 2 * r + 2 := by
      have hdiv_le : (2 * n + r - 1) / r ≤ (2 * n) / r + 1 := by
        have : 2 * n + r - 1 ≤ 2 * n + r := by omega
        calc (2 * n + r - 1) / r ≤ (2 * n + r) / r := Nat.div_le_div_right this
          _ = (2 * n) / r + 1 := by rw [Nat.add_div_right _ (by omega)]
      have h1 : ((2 * n) / r) * lg ≤ r + 2 := by
        have hmul : ((2 * n) / r) * r ≤ 2 * n := Nat.div_mul_le_self (2 * n) r
        have h2 : (((2 * n) / r) * lg) * r ≤ 2 * n * lg := by nlinarith
        have h3 : (((2 * n) / r) * lg) * r < (r + 1) * (r + 1) := lt_of_le_of_lt h2 hlt_sq
        nlinarith
      nlinarith
    have hd : cnfPtfDegree n s ≤ cnfPtfLeftDepth n s + cnfPtfWidth n s := Nat.min_le_right _ _
    by_cases hnt : n ≤ r
    · have hL : cnfPtfLeftDepth n s = 0 := by
        unfold cnfPtfLeftDepth; dsimp only; rw [ht]; split_ifs; rfl
      omega
    · have hL : cnfPtfLeftDepth n s = ((2 * n + r - 1) / r) * lg := by
        unfold cnfPtfLeftDepth; dsimp only; rw [ht]; split_ifs; rfl
      omega

/-- `cnfPtfDegree n s ≤ cnfPtfDegreeBound n s`. -/
theorem cnfPtfDegree_le_bound (n s : ℕ) : cnfPtfDegree n s ≤ cnfPtfDegreeBound n s :=
  le_min (Nat.min_le_left _ _) (cnfPtfDegree_le_sqrt n s)

/-! ### 2. CNF Cleaning, Restriction, and Greedy Wide-Literal Selection -/

/-- Deduplicate a list of literals by a simple left fold, preserving first occurrences. -/
@[expose]
def dedupLits (c : Clause ℕ) : Clause ℕ :=
  c.foldl (fun acc l => if acc.contains l then acc else acc ++ [l]) []

theorem dedupLits_spec (c : Clause ℕ) :
    (dedupLits c).Nodup ∧ ∀ l, l ∈ dedupLits c ↔ l ∈ c := by
  have hgen : ∀ (l acc : Clause ℕ), acc.Nodup →
      (l.foldl (fun a x => if a.contains x then a else a ++ [x]) acc).Nodup ∧
      ∀ y, y ∈ l.foldl (fun a x => if a.contains x then a else a ++ [x]) acc ↔
        y ∈ acc ∨ y ∈ l := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨hacc, fun _ => by simp⟩
    | cons a as ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      split_ifs with hcont
      · have ⟨hn, hm⟩ := ih acc hacc
        refine ⟨hn, fun y => (hm y).trans ?_⟩
        have ham : a ∈ acc := List.contains_iff_mem.mp hcont
        simp only [List.mem_cons]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · rintro (h1 | (rfl | h2))
          · exact Or.inl h1
          · exact Or.inl ham
          · exact Or.inr h2
      · have hna : a ∉ acc := fun h => hcont (List.contains_iff_mem.mpr h)
        have hacc' : (acc ++ [a]).Nodup :=
          List.nodup_append.mpr ⟨hacc, List.nodup_singleton _,
            fun x hx y hy heq => by
              simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hna hx⟩
        have ⟨hn, hm⟩ := ih (acc ++ [a]) hacc'
        refine ⟨hn, fun y => (hm y).trans ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        tauto
  have ⟨hn, hm⟩ := hgen c [] List.nodup_nil
  refine ⟨hn, fun y => ?_⟩
  rw [dedupLits, hm y]
  simp

/-- Clean a raw clause with respect to `n` variables: out-of-range variables (`v ≥ n`) evaluate
to `false`, so `(v, false)` makes the clause tautological (`none`) and `(v, true)` is dropped;
duplicate literals are deduplicated and complementary literals make the clause tautological. -/
@[expose]
def cleanClause (n : ℕ) (c : Clause ℕ) : Option (Clause ℕ) :=
  if c.any (fun l => !(l.1 < n) && !l.2) then none
  else
    let inRange := dedupLits (c.filter (fun l => l.1 < n))
    if inRange.any (fun l => inRange.contains (l.1, !l.2)) then none
    else some inRange

/-- Branch formula for `cleanClause`. -/
theorem cleanClause_eq_ite (n : ℕ) (c : Clause ℕ) :
    cleanClause n c =
      if c.any (fun l => !(l.1 < n) && !l.2) then none
      else
        let inRange := dedupLits (c.filter (fun l => l.1 < n))
        if inRange.any (fun l => inRange.contains (l.1, !l.2)) then none
        else some inRange := rfl

/-- Clean a CNF formula on `n` variables by cleaning and dropping tautological clauses. -/
@[expose]
def cleanCNF (n : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ.filterMap (cleanClause n)

/-- `filterMap` characterization of `cleanCNF`. -/
theorem cleanCNF_eq_filterMap (n : ℕ) (φ : CNF ℕ) :
    cleanCNF n φ = φ.filterMap (cleanClause n) := rfl

/-- Every variable in `cleanCNF n φ` is `< n`, and every clause has distinct variables. -/
theorem cleanClause_eval (n : ℕ) (x : Fin n → Bool) (c : Clause ℕ) :
    let x' : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false
    match cleanClause n c with
    | none => c.eval x' = true
    | some c' =>
        c'.eval x' = c.eval x' ∧
        c'.Nodup ∧
        (∀ l ∈ c', l.1 < n) ∧
        (∀ l ∈ c', (l.1, !l.2) ∉ c') := by
  intro x'
  unfold cleanClause
  have hdd := dedupLits_spec (c.filter (fun l => l.1 < n))
  by_cases hoob : c.any (fun l => !(l.1 < n) && !l.2) = true
  · simp only [hoob, ↓reduceIte]
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hoob
    obtain ⟨⟨v, b⟩, hvmem, hvge, hbf⟩ := hoob
    rw [Clause.eval_eq_true_iff]
    refine ⟨(v, b), hvmem, ?_⟩
    simp only [x', hvge, ↓reduceDIte]
    exact hbf.symm
  · simp only [hoob]
    set inRange := dedupLits (c.filter (fun l => l.1 < n))
    by_cases htaut : inRange.any (fun l => inRange.contains (l.1, !l.2)) = true
    · simp only [htaut, ↓reduceIte]
      simp only [List.any_eq_true, List.contains_iff_mem] at htaut
      obtain ⟨⟨v, b⟩, hmem1, hmem2⟩ := htaut
      have hm1 := (List.mem_filter.mp ((hdd.2 _).mp hmem1)).1
      have hm2 := (List.mem_filter.mp ((hdd.2 _).mp hmem2)).1
      rw [Clause.eval_eq_true_iff]
      cases hx : x' v
      · cases b
        · exact ⟨(v, false), hm1, hx⟩
        · exact ⟨(v, false), hm2, hx⟩
      · cases b
        · exact ⟨(v, true), hm2, hx⟩
        · exact ⟨(v, true), hm1, hx⟩
    · simp only [htaut]
      refine ⟨?_, hdd.1, fun l hl => ?_, fun l hl hcomp => ?_⟩
      · rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
        constructor
        · rintro ⟨l, hl, hxl⟩
          exact ⟨l, (List.mem_filter.mp ((hdd.2 _).mp hl)).1, hxl⟩
        · rintro ⟨⟨v, b⟩, hmem, hxv⟩
          have hvlt : v < n := by
            by_contra hge
            have hxv' : x' v = false := by simp [x', hge]
            rw [hxv'] at hxv
            dsimp only at hxv
            apply hoob
            rw [List.any_eq_true]
            exact ⟨(v, b), hmem, by simp [hge, ← hxv]⟩
          exact ⟨(v, b), (hdd.2 _).mpr (List.mem_filter.mpr ⟨hmem, decide_eq_true hvlt⟩), hxv⟩
      · exact decide_eq_true_eq.mp (List.mem_filter.mp ((hdd.2 _).mp hl)).2
      · apply htaut
        rw [List.any_eq_true]
        exact ⟨l, hl, List.contains_iff_mem.mpr hcomp⟩

theorem eval_cleanCNF (n : ℕ) (x : Fin n → Bool) (φ : CNF ℕ) :
    let x' : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false
    (cleanCNF n φ).eval x' = φ.eval x' := by
  intro x'
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [cleanCNF, List.filterMap_cons, CNF.eval_cons] at ih ⊢
    have hc := cleanClause_eval n x c
    dsimp only at hc
    cases hcl : cleanClause n c with
    | none =>
      rw [hcl] at hc
      dsimp only at hc
      rw [hc, Bool.true_and, ih]
    | some c' =>
      rw [hcl] at hc
      dsimp only at hc
      rw [CNF.eval_cons, hc.1, ih]

/-- Restrict a cleaned CNF by assigning literal `lit = (v, p)` to `true` (`val = true`) or `false`
(`val = false`). -/
@[expose]
def restrictCNF (lit : Literal ℕ) (val : Bool) (φ : CNF ℕ) : CNF ℕ :=
  let satLit : Literal ℕ := if val then lit else (lit.1, !lit.2)
  let dropLit : Literal ℕ := if val then (lit.1, !lit.2) else lit
  (φ.filter (fun c => !c.contains satLit)).map (fun c => c.filter (· != dropLit))

/-- Filter-map characterization of `restrictCNF`. -/
theorem restrictCNF_eq_map_filter (lit : Literal ℕ) (val : Bool) (φ : CNF ℕ) :
    restrictCNF lit val φ =
      let satLit : Literal ℕ := if val then lit else (lit.1, !lit.2)
      let dropLit : Literal ℕ := if val then (lit.1, !lit.2) else lit
      (φ.filter (fun c => !c.contains satLit)).map (fun c => c.filter (· != dropLit)) := rfl

theorem eval_restrictCNF (x : ℕ → Bool) (lit : Literal ℕ) (val : Bool) (φ : CNF ℕ)
    (hval : Literal.eval x lit = val) :
    (restrictCNF lit val φ).eval x = φ.eval x := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    let satLit : Literal ℕ := if val then lit else (lit.1, !lit.2)
    let dropLit : Literal ℕ := if val then (lit.1, !lit.2) else lit
    have hsat : Literal.eval x satLit = true := by
      cases val <;> simp [satLit, Literal.eval] at hval ⊢ <;>
        cases h1 : x lit.1 <;> cases h2 : lit.2 <;> simp_all
    have hdrop : Literal.eval x dropLit = false := by
      cases val <;> simp [dropLit, Literal.eval] at hval ⊢ <;>
        cases h1 : x lit.1 <;> cases h2 : lit.2 <;> simp_all
    change CNF.eval x ((List.filter (fun c => !c.contains satLit) (c :: cs)).map
        (fun c => c.filter (· != dropLit))) = CNF.eval x (c :: cs)
    rw [List.filter_cons, CNF.eval_cons]
    by_cases hcont : c.contains satLit = true
    · have hc_true : c.eval x = true := by
        rw [Clause.eval_eq_true_iff]
        exact ⟨satLit, List.contains_iff_mem.mp hcont, by simpa [Literal.eval] using hsat⟩
      simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc_true, Bool.true_and]
      exact ih
    · have hcont' : c.contains satLit = false := Bool.eq_false_of_not_eq_true hcont
      simp only [hcont', Bool.not_false, ↓reduceIte, List.map_cons, CNF.eval_cons]
      rw [show CNF.eval x ((List.filter (fun c => !c.contains satLit) cs).map
          (fun c => c.filter (· != dropLit))) = CNF.eval x cs from ih]
      congr 1
      rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
      constructor
      · rintro ⟨l, hl, hxl⟩
        exact ⟨l, (List.mem_filter.mp hl).1, hxl⟩
      · rintro ⟨l, hl, hxl⟩
        refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hxl⟩
        simp only [bne_iff_ne, ne_eq]
        intro heq
        subst heq
        have : Literal.eval x dropLit = true := by simpa [Literal.eval] using hxl
        simp [hdrop] at this

/-- Pick the literal occurring in the maximum number of wide clauses (`c.length > t`) among all
`2 * n` candidate literals `{(v, false), (v, true) | v < n}`. -/
@[expose]
def bestWideLiteral (n t : ℕ) (φ : CNF ℕ) : Literal ℕ :=
  let wide := φ.filter (fun c => t < c.length)
  let cands : List (Literal ℕ) := (List.range n).flatMap fun v => [(v, false), (v, true)]
  let score (l : Literal ℕ) : ℕ := (wide.filter (fun c => c.contains l)).length
  cands.foldl (fun best l => if score best < score l then l else best) (0, false)

/-- Fold characterization of `bestWideLiteral`. -/
theorem bestWideLiteral_eq_foldl (n t : ℕ) (φ : CNF ℕ) :
    bestWideLiteral n t φ =
      let wide := φ.filter (fun c => t < c.length)
      let cands : List (Literal ℕ) := (List.range n).flatMap fun v => [(v, false), (v, true)]
      let score (l : Literal ℕ) : ℕ := (wide.filter (fun c => c.contains l)).length
      cands.foldl (fun best l => if score best < score l then l else best) (0, false) := rfl

/-- Pigeonhole bound: if `φ` is cleaned on `n` variables, then `bestWideLiteral n t φ` satisfies
`wide.length * (t + 1) ≤ 2 * n * count`. -/
theorem bestWideLiteral_pigeonhole {n t : ℕ} {φ : CNF ℕ}
    (hclean : ∀ c ∈ φ, c.Nodup ∧ (∀ l ∈ c, l.1 < n)) :
    let wide := φ.filter (fun c => t < c.length)
    let best := bestWideLiteral n t φ
    wide.length * (t + 1) ≤ 2 * n * (wide.filter (fun c => c.contains best)).length := by
  intro wide best
  let cands : List (Literal ℕ) := (List.range n).flatMap fun v => [(v, false), (v, true)]
  let score (l : Literal ℕ) : ℕ := (wide.filter (fun c => c.contains l)).length
  have hcands_len : cands.length = 2 * n := by
    have : ∀ k, ((List.range k).flatMap fun v => [(v, false), (v, true)]).length = 2 * k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih]
        simp; omega
    exact this n
  have hfold_ge : ∀ (l : List (Literal ℕ)) (init : Literal ℕ) (x : Literal ℕ),
      x ∈ l → score x ≤ score (l.foldl (fun b a => if score b < score a then a else b) init) := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
      intro init x hx
      simp only [List.foldl_cons]
      have hmono : ∀ (ls : List (Literal ℕ)) (z : Literal ℕ),
          score z ≤ score (ls.foldl (fun b u => if score b < score u then u else b) z) := by
        intro ls
        induction ls with
        | nil => intro z; exact le_rfl
        | cons u us ihu =>
          intro z
          simp only [List.foldl_cons]
          split_ifs with hlt
          · exact hlt.le.trans (ihu u)
          · exact ihu z
      rcases List.mem_cons.mp hx with rfl | hmem
      · split_ifs with hlt
        · exact hmono as x
        · exact (not_lt.mp hlt).trans (hmono as init)
      · exact ih _ x hmem
  have hmax : ∀ l ∈ cands, score l ≤ score best := fun l hl => hfold_ge cands (0, false) l hl
  have hsum_le : (cands.map score).sum ≤ cands.length * score best := by
    have : ∀ ls : List (Literal ℕ), (∀ l ∈ ls, score l ≤ score best) →
        (ls.map score).sum ≤ ls.length * score best := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons a as ihas =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hls a (List.mem_cons_self ..)
        have h2 := ihas (fun l hl => hls l (List.mem_cons_of_mem _ hl))
        omega
    exact this cands hmax
  have hdouble : wide.length * (t + 1) ≤ (cands.map score).sum := by
    have hswap : ∀ (ws : List (Clause ℕ)) (ls : List (Literal ℕ)),
        (ls.map fun l => (ws.filter fun c => c.contains l).length).sum =
        (ws.map fun c => (ls.filter fun l => c.contains l).length).sum := by
      intro ws
      induction ws with
      | nil => intro ls; simp
      | cons c cs ihw =>
        intro ls
        simp only [List.map_cons, List.sum_cons, ← ihw ls]
        clear ihw
        induction ls with
        | nil => simp
        | cons l ls ihl =>
          simp only [List.map_cons, List.sum_cons]
          rw [List.filter_cons, List.filter_cons]
          cases hcl : c.contains l
          · simp only [Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [↓reduceIte, List.length_cons]
            omega
    rw [hswap wide cands]
    have hcell : ∀ c ∈ wide, t + 1 ≤ (cands.filter fun l => c.contains l).length := by
      intro c hc
      have hcw := List.mem_filter.mp hc
      have hlt : t + 1 ≤ c.length := decide_eq_true_eq.mp hcw.2
      obtain ⟨hnodup, hlt_n⟩ := hclean c hcw.1
      have hsub : c.toFinset ⊆ (cands.filter fun l => c.contains l).toFinset := by
        intro l hl
        have hlc : l ∈ c := List.mem_toFinset.mp hl
        have hl_cands : l ∈ cands := by
          simp only [cands, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false]
          refine ⟨l.1, hlt_n l hlc, ?_⟩
          cases h2 : l.2
          · left; exact Prod.ext rfl h2
          · right; exact Prod.ext rfl h2
        exact List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨hl_cands, List.contains_iff_mem.mpr hlc⟩)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnodup] at hcard
      exact hlt.trans (hcard.trans (List.toFinset_card_le _))
    have hsum_ge : ∀ ws : List (Clause ℕ),
        (∀ c ∈ ws, t + 1 ≤ (cands.filter fun l => c.contains l).length) →
        ws.length * (t + 1) ≤
          (ws.map fun c => (cands.filter fun l => c.contains l).length).sum := by
      intro ws hws
      induction ws with
      | nil => simp
      | cons c cs ihw =>
        simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
        have h1 := hws c (List.mem_cons_self ..)
        have h2 := ihw (fun d hd => hws d (List.mem_cons_of_mem _ hd))
        omega
    exact hsum_ge wide hcell
  rw [hcands_len] at hsum_le
  exact hdouble.trans hsum_le

/-! ### 3. DFS Decision-Tree Builder and Closed-Form Multilinear Coefficients -/

/-- One DFS step of building the Klivans–Servedio decision tree leaves:
state is `(stack, leaves)` where each stack entry is `(leftLits, remCNF)` and each emitted leaf is
`(leftLits, leafCNF)`. -/
@[expose]
def ptfTreeStep (n t : ℕ)
    (st : List (List (Literal ℕ) × CNF ℕ) × List (List (Literal ℕ) × CNF ℕ)) :
    List (List (Literal ℕ) × CNF ℕ) × List (List (Literal ℕ) × CNF ℕ) :=
  match st.1 with
  | [] => st
  | (leftLits, cur) :: rest =>
    if cur.any List.isEmpty then
      (rest, st.2 ++ [(leftLits, [[]])])
    else if cur.any (fun c => t < c.length) then
      let lit := bestWideLiteral n t cur
      let leftChild := (leftLits ++ [lit], restrictCNF lit true cur)
      let rightChild := (leftLits, restrictCNF lit false cur)
      (leftChild :: rightChild :: rest, st.2)
    else
      (rest, st.2 ++ [(leftLits, cur)])

/-- `ptfTreeStep` is a fixed point on an empty worklist. -/
@[simp] theorem ptfTreeStep_nil (n t : ℕ) (acc : List (List (Literal ℕ) × CNF ℕ)) :
    ptfTreeStep n t ([], acc) = ([], acc) := rfl

/-- Step equation of `ptfTreeStep` on a nonempty worklist. -/
theorem ptfTreeStep_cons (n t : ℕ) (leftLits : List (Literal ℕ)) (cur : CNF ℕ)
    (rest acc : List (List (Literal ℕ) × CNF ℕ)) :
    ptfTreeStep n t ((leftLits, cur) :: rest, acc) =
      if cur.any List.isEmpty then (rest, acc ++ [(leftLits, [[]])])
      else if cur.any (fun c => t < c.length) then
        let lit := bestWideLiteral n t cur
        ((leftLits ++ [lit], restrictCNF lit true cur) ::
          (leftLits, restrictCNF lit false cur) :: rest, acc)
      else (rest, acc ++ [(leftLits, cur)]) := rfl

/-- Build the Klivans–Servedio decision-tree leaves iteratively with `fuel` DFS steps. -/
@[expose]
def buildPtfLeaves (n t fuel : ℕ) (φ : CNF ℕ) : List (List (Literal ℕ) × CNF ℕ) :=
  ((ptfTreeStep n t)^[fuel] ([([], cleanCNF n φ)], [])).2

/-- Iteration formula for `buildPtfLeaves`. -/
theorem buildPtfLeaves_eq_iterate (n t fuel : ℕ) (φ : CNF ℕ) :
    buildPtfLeaves n t fuel φ = ((ptfTreeStep n t)^[fuel] ([([], cleanCNF n φ)], [])).2 := rfl

/-- Closed-form multilinear coefficient of monomial `S` (a list of distinct variable indices) in
`∏_{l ∈ pos} l(x) * ∏_{l ∈ neg} (1 - l(x))`. -/
@[expose]
def prodLinCoeff (S : List ℕ) (pos neg : List (Literal ℕ)) : ℤ :=
  let v1 := (pos.filter (fun l => l.2)).map Prod.fst ++
            (neg.filter (fun l => !l.2)).map Prod.fst
  let v0 := (pos.filter (fun l => !l.2)).map Prod.fst ++
            (neg.filter (fun l => l.2)).map Prod.fst
  if v1.any (fun v => v0.contains v) then 0
  else if v1.all (fun v => S.contains v) && S.all (fun v => v1.contains v || v0.contains v) then
    let k := (S.filter (fun v => v0.contains v)).length
    if k % 2 = 0 then 1 else -1
  else 0

/-- Branch formula for `prodLinCoeff`. -/
theorem prodLinCoeff_eq_ite (S : List ℕ) (pos neg : List (Literal ℕ)) :
    prodLinCoeff S pos neg =
      let v1 := (pos.filter (fun l => l.2)).map Prod.fst ++
                (neg.filter (fun l => !l.2)).map Prod.fst
      let v0 := (pos.filter (fun l => !l.2)).map Prod.fst ++
                (neg.filter (fun l => l.2)).map Prod.fst
      if v1.any (fun v => v0.contains v) then 0
      else if v1.all (fun v => S.contains v) &&
          S.all (fun v => v1.contains v || v0.contains v) then
        let k := (S.filter (fun v => v0.contains v)).length
        if k % 2 = 0 then 1 else -1
      else 0 := rfl

/-- Exact coefficient of monomial `S` in the PTF polynomial `P_φ` built from `leaves` with base
weight `B = 2 * s + 2`. -/
@[expose]
def ptfMonomialCoeff (s : ℕ) (leaves : List (List (Literal ℕ) × CNF ℕ)) (S : List ℕ) : ℤ :=
  let base : ℤ := (2 * s + 2 : ℕ)
  let K := leaves.length
  ((List.range K).map fun j =>
    let lf := leaves.getD j ([], [])
    let q0 := prodLinCoeff S lf.1 []
    let qClauses := (lf.2.map fun c => prodLinCoeff S lf.1 c).sum
    (base ^ (K - 1 - j)) * (q0 - 2 * qClauses)).sum

/-- Sum formula for `ptfMonomialCoeff`. -/
theorem ptfMonomialCoeff_eq_sum (s : ℕ) (leaves : List (List (Literal ℕ) × CNF ℕ)) (S : List ℕ) :
    ptfMonomialCoeff s leaves S =
      ((List.range leaves.length).map fun j =>
        ((2 * s + 2 : ℕ) : ℤ) ^ (leaves.length - 1 - j) *
          (prodLinCoeff S (leaves.getD j ([], [])).1 [] -
            2 * ((leaves.getD j ([], [])).2.map fun c =>
              prodLinCoeff S (leaves.getD j ([], [])).1 c).sum)).sum := rfl

/-- Enumerate sorted sublists of `List.range n` of length `≤ d`, capped to at most `cap` entries
so the enumeration always runs in time polynomial in `(n, cap)`. -/
@[expose]
def cappedSubsetsUpTo (n d cap : ℕ) : List (List ℕ) :=
  (List.range n).foldl
    (fun acc v =>
      let ext := (acc.filter (fun s => s.length < d)).map (fun s => s ++ [v])
      (acc ++ ext).take cap)
    [[]]

/-- Fold formula for `cappedSubsetsUpTo`. -/
theorem cappedSubsetsUpTo_eq_foldl (n d cap : ℕ) :
    cappedSubsetsUpTo n d cap =
      (List.range n).foldl
        (fun acc v =>
          let ext := (acc.filter (fun s => s.length < d)).map (fun s => s ++ [v])
          (acc ++ ext).take cap)
        [[]] := rfl

/-- Uncapped enumeration of all strictly sorted sublists of `List.range n` of length `≤ d`. -/
@[expose]
def allSubsetsUpTo (n d : ℕ) : List (List ℕ) :=
  (List.range n).foldl
    (fun acc v => acc ++ (acc.filter (fun s => s.length < d)).map (fun s => s ++ [v]))
    [[]]

/-- Value of a multilinear monomial `S` on `x : ℕ → Bool` (as `0` or `1` in `ℤ`). -/
@[expose]
def evalMonomial (x : ℕ → Bool) (S : List ℕ) : ℤ :=
  if S.all x then 1 else 0

/-- Exact evaluation of `∏_{l ∈ pos} l(x) * ∏_{l ∈ neg} (1 - l(x))` in `{0, 1} ⊆ ℤ`. -/
@[expose]
def evalProdLin (x : ℕ → Bool) (pos neg : List (Literal ℕ)) : ℤ :=
  if pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l) then 1 else 0

/-- Branch formula for `evalProdLin`. -/
theorem evalProdLin_eq_ite (x : ℕ → Bool) (pos neg : List (Literal ℕ)) :
    evalProdLin x pos neg =
      if pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l) then 1 else 0 := rfl

/-- `evalProdLin` is nonnegative. -/
theorem evalProdLin_nonneg (x : ℕ → Bool) (pos neg : List (Literal ℕ)) :
    0 ≤ evalProdLin x pos neg := by
  unfold evalProdLin; split_ifs <;> omega

/-- `evalProdLin` is at most `1`. -/
theorem evalProdLin_le_one (x : ℕ → Bool) (pos neg : List (Literal ℕ)) :
    evalProdLin x pos neg ≤ 1 := by
  unfold evalProdLin; split_ifs <;> omega

/-! ### 4. Subset Enumeration and Multilinear Expansion Identities -/

/-- Specification of `allSubsetsUpTo n d`: duplicate-free, strictly increasing, length `≤ d`,
complete, and of exact cardinality `ptfMonomialCount n d`. -/
theorem allSubsetsUpTo_spec (n d : ℕ) :
    (allSubsetsUpTo n d).Nodup ∧
    (∀ S ∈ allSubsetsUpTo n d, S.Pairwise (· < ·) ∧ S.length ≤ d ∧ ∀ v ∈ S, v < n) ∧
    (∀ S : List ℕ, S.Pairwise (· < ·) → S.length ≤ d → (∀ v ∈ S, v < n) →
      S ∈ allSubsetsUpTo n d) ∧
    (allSubsetsUpTo n d).length = ptfMonomialCount n d := by
  induction n with
  | zero =>
    refine ⟨by simp [allSubsetsUpTo], fun S hS => ?_, fun S _ _ hlt => ?_, ?_⟩
    · simp only [allSubsetsUpTo, List.range_zero, List.foldl_nil, List.mem_singleton] at hS
      subst hS; simp
    · cases S with
      | nil => simp [allSubsetsUpTo]
      | cons a _ => exact absurd (hlt a (List.mem_cons_self ..)) (Nat.not_lt_zero _)
    · simp only [allSubsetsUpTo, List.range_zero, List.foldl_nil, List.length_singleton,
        ptfMonomialCount, Finset.sum_range_succ', Nat.choose_zero_right]
      have hz : ∑ k ∈ Finset.range d, (0 : ℕ).choose (k + 1) = 0 :=
        Finset.sum_eq_zero fun k _ => Nat.choose_zero_succ k
      rw [hz, zero_add]
  | succ n ih =>
    obtain ⟨hnodup, hmem, hcomp, hlen⟩ := ih
    have hstep : allSubsetsUpTo (n + 1) d =
        allSubsetsUpTo n d ++
          ((allSubsetsUpTo n d).filter (fun s => s.length < d)).map (fun s => s ++ [n]) := by
      simp [allSubsetsUpTo, List.range_succ, List.foldl_append]
    rw [hstep]
    have hdisj : ∀ a ∈ allSubsetsUpTo n d,
        a ∉ ((allSubsetsUpTo n d).filter (fun s => s.length < d)).map (fun s => s ++ [n]) := by
      intro a ha hmem2
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hmem2
      have := (hmem _ ha).2.2 n (by simp)
      omega
    have hnodup2 : (((allSubsetsUpTo n d).filter (fun s => s.length < d)).map
        (fun s => s ++ [n])).Nodup :=
      (hnodup.filter _).map fun _ _ h => List.append_inj_left' h rfl
    refine ⟨List.nodup_append.mpr ⟨hnodup, hnodup2, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩,
      fun S hS => ?_, fun S hpw hlenS hltS => ?_, ?_⟩
    · rcases List.mem_append.mp hS with h1 | h2
      · obtain ⟨hpw, hl, hlt⟩ := hmem S h1
        exact ⟨hpw, hl, fun v hv => Nat.lt_succ_of_lt (hlt v hv)⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
        rcases List.mem_filter.mp hs with ⟨hs1, hslt⟩
        obtain ⟨hpw, -, hlt⟩ := hmem s hs1
        refine ⟨List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _,
            fun a ha b hb => by
              simp only [List.mem_singleton] at hb; subst hb; exact hlt a ha⟩,
          by
            simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
              Order.add_one_le_iff]
            exact decide_eq_true_eq.mp hslt,
          fun v hv => by
            rcases List.mem_append.mp hv with hv1 | hv2
            · exact Nat.lt_succ_of_lt (hlt v hv1)
            · simp at hv2; omega⟩
    · by_cases hnS : n ∈ S
      · have hne : S ≠ [] := fun h => by subst h; cases hnS
        have hconcat : S.dropLast ++ [S.getLast hne] = S := List.dropLast_append_getLast hne
        set s := S.dropLast
        set a := S.getLast hne
        rw [← hconcat] at hnS hpw hlenS hltS ⊢
        have ha : a = n := by
          have hpw' := List.pairwise_append.mp hpw
          rcases List.mem_append.mp hnS with hns | hna
          · have hlt := hpw'.2.2 n hns a (List.mem_cons_self ..)
            have hale := hltS a (by simp)
            omega
          · simp only [List.mem_singleton] at hna; exact hna.symm
        rw [ha] at hpw hlenS hltS ⊢
        have hpw' := List.pairwise_append.mp hpw
        have hlt_s : ∀ v ∈ s, v < n := fun v hv => hpw'.2.2 v hv n (List.mem_cons_self ..)
        have hs_lt_d : s.length < d := by simp at hlenS; omega
        have hs_mem : s ∈ allSubsetsUpTo n d := hcomp s hpw'.1 hs_lt_d.le hlt_s
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨s, List.mem_filter.mpr ⟨hs_mem, decide_eq_true hs_lt_d⟩, rfl⟩)
      · exact List.mem_append_left _ (hcomp S hpw hlenS fun v hv => by
          have := hltS v hv
          have hne : v ≠ n := fun h => hnS (h ▸ hv)
          omega)
    · rw [List.length_append, List.length_map, hlen]
      cases d with
      | zero =>
        have hfilt : (allSubsetsUpTo n 0).filter (fun s => s.length < 0) = [] := by simp
        rw [hfilt]
        simp [ptfMonomialCount]
      | succ d' =>
        have hperm : ((allSubsetsUpTo n (d' + 1)).filter (fun s => s.length < d' + 1)).toFinset =
            (allSubsetsUpTo n d').toFinset := by
          ext S
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨hS, hlt⟩
            obtain ⟨hpw, -, hlt_n⟩ := hmem S hS
            exact (allSubsetsUpTo_spec n d').2.2.1 S hpw (Nat.lt_succ_iff.mp hlt) hlt_n
          · intro hS
            obtain ⟨hpw, hl, hlt_n⟩ := (allSubsetsUpTo_spec n d').2.1 S hS
            exact ⟨hcomp S hpw (hl.trans (Nat.le_succ _)) hlt_n, Nat.lt_succ_of_le hl⟩
        have hfilt_len :
            ((allSubsetsUpTo n (d' + 1)).filter (fun s => s.length < d' + 1)).length =
              ptfMonomialCount n d' := by
          have h1 := congrArg Finset.card hperm
          rw [List.toFinset_card_of_nodup (hnodup.filter _),
            List.toFinset_card_of_nodup (allSubsetsUpTo_spec n d').1,
            (allSubsetsUpTo_spec n d').2.2.2] at h1
          exact h1
        rw [hfilt_len]
        rw [ptfMonomialCount, ptfMonomialCount, ptfMonomialCount,
          Finset.sum_range_succ' (fun k => n.choose k) (d' + 1),
          Finset.sum_range_succ' (fun k => (n + 1).choose k) (d' + 1)]
        rw [Nat.choose_zero_right, Nat.choose_zero_right]
        have hsum : ∑ k ∈ Finset.range (d' + 1), (n + 1).choose (k + 1) =
            ∑ k ∈ Finset.range (d' + 1), (n.choose k + n.choose (k + 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.choose_succ_succ, Nat.add_comm]
        rw [hsum, Finset.sum_add_distrib]
        omega

theorem cappedSubsetsUpTo_eq_allSubsetsUpTo {n d cap : ℕ} (hcap : ptfMonomialCount n d ≤ cap) :
    cappedSubsetsUpTo n d cap = allSubsetsUpTo n d := by
  have hgen : ∀ k ≤ n,
      (List.range k).foldl
        (fun acc v =>
          let ext := (acc.filter (fun s => s.length < d)).map (fun s => s ++ [v])
          (acc ++ ext).take cap) [[]] =
      allSubsetsUpTo k d := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk)]
      dsimp only
      have heq : allSubsetsUpTo (k + 1) d =
          allSubsetsUpTo k d ++
            ((allSubsetsUpTo k d).filter (fun s => s.length < d)).map (fun s => s ++ [k]) := by
        simp [allSubsetsUpTo, List.range_succ, List.foldl_append]
      rw [← heq]
      apply List.take_of_length_le
      rw [(allSubsetsUpTo_spec (k + 1) d).2.2.2]
      calc ptfMonomialCount (k + 1) d
          ≤ ptfMonomialCount n d := Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hk
        _ ≤ cap := hcap
  exact hgen n le_rfl

/-- **Key multilinear expansion identity**: Summing `prodLinCoeff S pos neg * evalMonomial x S` over
all sorted monomials `S ∈ allSubsetsUpTo n d` recovers `evalProdLin x pos neg` whenever all
variables in `pos ++ neg` are `< n` and their distinct variable count is `≤ d`. -/
theorem sum_prodLinCoeff_mul_evalMonomial {n d : ℕ} (x : ℕ → Bool)
    (pos neg : List (Literal ℕ))
    (hvars : ∀ l ∈ pos ++ neg, l.1 < n)
    (hdeg : ((pos ++ neg).map Prod.fst).toFinset.card ≤ d) :
    ((allSubsetsUpTo n d).map fun S => prodLinCoeff S pos neg * evalMonomial x S).sum =
      evalProdLin x pos neg := by
  let v1 := (pos.filter (fun l => l.2)).map Prod.fst ++
            (neg.filter (fun l => !l.2)).map Prod.fst
  let v0 := (pos.filter (fun l => !l.2)).map Prod.fst ++
            (neg.filter (fun l => l.2)).map Prod.fst
  let V1 : Finset ℕ := v1.toFinset
  let V0 : Finset ℕ := v0.toFinset
  have hV_sub : V1 ∪ V0 ⊆ ((pos ++ neg).map Prod.fst).toFinset := by
    intro v hv
    simp only [V1, V0, v1, v0, Finset.mem_union, List.mem_toFinset, List.mem_append,
      List.mem_map, List.mem_filter] at hv ⊢
    rcases hv with (⟨l, ⟨hl, _⟩, rfl⟩ | ⟨l, ⟨hl, _⟩, rfl⟩) |
        (⟨l, ⟨hl, _⟩, rfl⟩ | ⟨l, ⟨hl, _⟩, rfl⟩)
    · exact ⟨l, Or.inl hl, rfl⟩
    · exact ⟨l, Or.inr hl, rfl⟩
    · exact ⟨l, Or.inl hl, rfl⟩
    · exact ⟨l, Or.inr hl, rfl⟩
  by_cases hclash : v1.any (fun v => v0.contains v) = true
  · have hcoeff0 : ∀ S, prodLinCoeff S pos neg = 0 := fun S => by
      unfold prodLinCoeff; dsimp only
      split_ifs with h
      · rfl
      · exact absurd hclash h
    have hlhs : ((allSubsetsUpTo n d).map fun S => prodLinCoeff S pos neg * evalMonomial x S).sum =
        0 := by
      simp [hcoeff0]
    rw [hlhs]
    simp only [List.any_eq_true, List.contains_iff_mem] at hclash
    obtain ⟨v, hv1, hv0⟩ := hclash
    have hev0 : evalProdLin x pos neg = 0 := by
      unfold evalProdLin
      suffices h : ¬ (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = true by
        simp [h]
      intro hboth
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hboth
      have hx1 : x v = true := by
        simp only [v1, List.mem_append, List.mem_map, List.mem_filter] at hv1
        rcases hv1 with ⟨l, ⟨hl, hl2⟩, rfl⟩ | ⟨l, ⟨hl, hl2⟩, rfl⟩
        · simpa [Literal.eval, hl2] using hboth.1 l hl
        · have hl2f : l.2 = false := by simpa using hl2
          simpa [Literal.eval, hl2f] using hboth.2 l hl
      have hx0 : x v = false := by
        simp only [v0, List.mem_append, List.mem_map, List.mem_filter] at hv0
        rcases hv0 with ⟨l, ⟨hl, hl2⟩, rfl⟩ | ⟨l, ⟨hl, hl2⟩, rfl⟩
        · have hl2f : l.2 = false := by simpa using hl2
          simpa [Literal.eval, hl2f] using hboth.1 l hl
        · simpa [Literal.eval, hl2] using hboth.2 l hl
      simp [hx1] at hx0
    exact hev0.symm
  · have hdisj : Disjoint V1 V0 := by
      refine Finset.disjoint_left.mpr fun v hv1 hv0 => hclash ?_
      rw [List.any_eq_true]
      exact ⟨v, List.mem_toFinset.mp hv1, List.contains_iff_mem.mpr (List.mem_toFinset.mp hv0)⟩
    have hspec := allSubsetsUpTo_spec n d
    have hsum_fin : ((allSubsetsUpTo n d).map fun S =>
          prodLinCoeff S pos neg * evalMonomial x S).sum =
        ∑ S ∈ (allSubsetsUpTo n d).toFinset, prodLinCoeff S pos neg * evalMonomial x S := by
      have hgen : ∀ (l : List (List ℕ)) (f : List ℕ → ℤ),
          l.Nodup → (l.map f).sum = ∑ S ∈ l.toFinset, f S := by
        intro l f
        induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hnd
          rcases List.nodup_cons.mp hnd with ⟨hna, hnd'⟩
          have hna' : a ∉ as.toFinset := by simpa using hna
          simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert hna', ih hnd']
      exact hgen _ _ hspec.1
    rw [hsum_fin]
    let good : Finset (List ℕ) :=
      (allSubsetsUpTo n d).toFinset.filter fun S =>
        V1 ⊆ S.toFinset ∧ S.toFinset ⊆ V1 ∪ V0
    have hzero_out : ∀ S ∈ (allSubsetsUpTo n d).toFinset, S ∉ good →
        prodLinCoeff S pos neg * evalMonomial x S = 0 := by
      intro S hS hnot
      have hcond : ¬ (v1.all (fun v => S.contains v) &&
          S.all (fun v => v1.contains v || v0.contains v)) = true := by
        intro hc
        apply hnot
        refine Finset.mem_filter.mpr ⟨hS, ?_, ?_⟩
        · intro v hv
          simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
          exact List.mem_toFinset.mpr (hc.1 v (List.mem_toFinset.mp hv))
        · intro v hv
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
            List.contains_iff_mem] at hc
          rcases hc.2 v (List.mem_toFinset.mp hv) with h1 | h0
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h1)
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h0)
      have hp0 : prodLinCoeff S pos neg = 0 := by
        change (if (v1.any fun v => v0.contains v) = true then 0 else
          if (v1.all (fun v => S.contains v) &&
              S.all (fun v => v1.contains v || v0.contains v)) = true then
            if (S.filter (fun v => v0.contains v)).length % 2 = 0 then 1 else -1
          else 0) = 0
        rw [Bool.eq_false_of_not_eq_true hclash, Bool.eq_false_of_not_eq_true hcond]
        rfl
      simp [hp0]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_out]
    let toList (T : Finset ℕ) : List ℕ := (V1 ∪ T).sort (· ≤ ·)
    have htoList_mem : ∀ T ∈ V0.powerset, toList T ∈ good := by
      intro T hT
      have hTV0 : T ⊆ V0 := Finset.mem_powerset.mp hT
      have hset : (toList T).toFinset = V1 ∪ T := by
        ext v; simp [toList]
      have hsub : V1 ∪ T ⊆ V1 ∪ V0 := Finset.union_subset_union_right hTV0
      have hcard : (toList T).length ≤ d := by
        rw [Finset.length_sort]
        exact (Finset.card_le_card (hsub.trans hV_sub)).trans hdeg
      have hpw : (toList T).Pairwise (· < ·) := by
        have h1 := Finset.pairwise_sort (V1 ∪ T) (· ≤ ·)
        have h2 := Finset.sort_nodup (V1 ∪ T) (· ≤ ·)
        exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
          have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
          have hne := (List.nodup_iff_injective_getElem.mp h2).ne
            (Fin.ne_of_lt (show (⟨i, hi⟩ : Fin _) < ⟨j, hj⟩ from hij))
          exact lt_of_le_of_ne hle hne
      have hlt : ∀ v ∈ toList T, v < n := by
        intro v hv
        have hv' : v ∈ V1 ∪ T := (Finset.mem_sort (· ≤ ·)).mp hv
        have hv'' := hV_sub (hsub hv')
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv'')
        exact hvars l hl
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hspec.2.2.1 _ hpw hcard hlt), ?_, ?_⟩
      · rw [hset]; exact Finset.subset_union_left
      · rw [hset]; exact hsub
    have hbij : ∑ S ∈ good, prodLinCoeff S pos neg * evalMonomial x S =
        ∑ T ∈ V0.powerset, prodLinCoeff (toList T) pos neg * evalMonomial x (toList T) := by
      refine (Finset.sum_bij (fun T _ => toList T) htoList_mem ?_ ?_ fun _ _ => rfl).symm
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : V1 ∪ T₁ = V1 ∪ T₂ := by
          have := congrArg List.toFinset heq
          simpa [toList] using this
        have hd1 : Disjoint V1 T₁ := hdisj.mono_right (Finset.mem_powerset.mp hT₁)
        have hd2 : Disjoint V1 T₂ := hdisj.mono_right (Finset.mem_powerset.mp hT₂)
        ext v
        constructor
        · intro hv
          have : v ∈ V1 ∪ T₂ := h1 ▸ Finset.mem_union_right _ hv
          rcases Finset.mem_union.mp this with hv1 | hv2
          · exact absurd hv (Finset.disjoint_left.mp hd1 hv1)
          · exact hv2
        · intro hv
          have : v ∈ V1 ∪ T₁ := h1.symm ▸ Finset.mem_union_right _ hv
          rcases Finset.mem_union.mp this with hv1 | hv2
          · exact absurd hv (Finset.disjoint_left.mp hd2 hv1)
          · exact hv2
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSall, hV1S, hSV⟩
        let T := S.toFinset ∩ V0
        refine ⟨T, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
        have hUT : V1 ∪ T = S.toFinset := by
          ext v
          simp only [T, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (hv1 | ⟨hvS, -⟩)
            · exact hV1S hv1
            · exact hvS
          · intro hvS
            rcases Finset.mem_union.mp (hSV hvS) with hv1 | hv0
            · exact Or.inl hv1
            · exact Or.inr ⟨hvS, hv0⟩
        have hpwS := (hspec.2.1 S (List.mem_toFinset.mp hSall)).1
        have hsorted : S.Pairwise (· ≤ ·) := hpwS.imp fun h => le_of_lt h
        have hnodupS : S.Nodup := hpwS.imp fun h => ne_of_lt h
        have hperm : (toList T).Perm S := by
          rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ (· ≤ ·)) hnodupS]
          intro v
          simp only [Finset.mem_sort, hUT, List.mem_toFinset]
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          (Finset.pairwise_sort _ (· ≤ ·)) hsorted
    rw [hbij]
    have hterm : ∀ T ∈ V0.powerset,
        prodLinCoeff (toList T) pos neg * evalMonomial x (toList T) =
        (if ∀ v ∈ V1, x v = true then (1 : ℤ) else 0) *
          ∏ v ∈ T, (-(if x v then (1 : ℤ) else 0)) := by
      intro T hT
      have hTV0 : T ⊆ V0 := Finset.mem_powerset.mp hT
      have hcond : (v1.all (fun v => (toList T).contains v) &&
          (toList T).all (fun v => v1.contains v || v0.contains v)) = true := by
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
          toList, Finset.mem_sort, Finset.mem_union]
        refine ⟨fun v hv => Or.inl (List.mem_toFinset.mpr hv), fun v hv => ?_⟩
        rcases hv with hv1 | hvT
        · exact Or.inl (List.mem_toFinset.mp hv1)
        · exact Or.inr (List.mem_toFinset.mp (hTV0 hvT))
      have hfilt_card : ((toList T).filter (fun v => v0.contains v)).length = T.card := by
        have hnodupT : ((toList T).filter (fun v => v0.contains v)).Nodup :=
          (Finset.sort_nodup _ (· ≤ ·)).filter _
        rw [← List.toFinset_card_of_nodup hnodupT]
        congr 1
        ext v
        simp only [List.mem_toFinset, List.mem_filter, toList, Finset.mem_sort, Finset.mem_union,
          List.contains_iff_mem]
        constructor
        · rintro ⟨hv1 | hvT, hv0⟩
          · exact absurd (List.mem_toFinset.mpr hv0) (Finset.disjoint_left.mp hdisj hv1)
          · exact hvT
        · intro hvT
          exact ⟨Or.inr hvT, List.mem_toFinset.mp (hTV0 hvT)⟩
      have hpc : prodLinCoeff (toList T) pos neg = (-1 : ℤ) ^ T.card := by
        have hpc_eq : prodLinCoeff (toList T) pos neg = if T.card % 2 = 0 then 1 else -1 := by
          change (if (v1.any fun v => v0.contains v) = true then 0 else
            if (v1.all (fun v => (toList T).contains v) &&
                (toList T).all (fun v => v1.contains v || v0.contains v)) = true then
              if ((toList T).filter (fun v => v0.contains v)).length % 2 = 0 then 1 else -1
            else 0) = _
          rw [Bool.eq_false_of_not_eq_true hclash, hcond, hfilt_card]
          rfl
        rw [hpc_eq]
        rcases Nat.even_or_odd T.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, show (k + k) % 2 = 0 by omega]
          simp [← two_mul, pow_mul]
        · rw [hk, show (2 * k + 1) % 2 = 1 by omega]
          simp [pow_succ, pow_mul]
      have hprod_neg : ∏ v ∈ T, (-(if x v then (1 : ℤ) else 0)) =
          (-1 : ℤ) ^ T.card * (if ∀ v ∈ T, x v = true then 1 else 0) := by
        rw [Finset.prod_neg]
        congr 1
        split_ifs with hTall
        · exact Finset.prod_eq_one fun v hv => by simp [hTall v hv]
        · push Not at hTall
          obtain ⟨v, hvT, hxv⟩ := hTall
          exact Finset.prod_eq_zero hvT (by simp [Bool.eq_false_of_not_eq_true hxv])
      have hmon : evalMonomial x (toList T) =
          (if ∀ v ∈ V1, x v = true then (1 : ℤ) else 0) *
          (if ∀ v ∈ T, x v = true then 1 else 0) := by
        have hmem_all : ((toList T).all x = true) ↔
            (∀ v ∈ V1, x v = true) ∧ (∀ v ∈ T, x v = true) := by
          simp only [List.all_eq_true, toList, Finset.mem_sort, Finset.mem_union]
          exact ⟨fun h => ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩,
            fun ⟨h1, h2⟩ v hv => hv.elim (h1 v) (h2 v)⟩
        unfold evalMonomial
        by_cases h1 : ∀ v ∈ V1, x v = true <;> by_cases h2 : ∀ v ∈ T, x v = true
        · have ha : (toList T).all x = true := hmem_all.mpr ⟨h1, h2⟩
          rw [ha]; simp only [↓reduceIte]; split_ifs; rfl
        · have ha : ¬ (toList T).all x = true := fun h => h2 (hmem_all.mp h).2
          have haf : (toList T).all x = false := Bool.eq_false_of_not_eq_true ha
          rw [haf]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs; ring
        · have ha : ¬ (toList T).all x = true := fun h => h1 (hmem_all.mp h).1
          have haf : (toList T).all x = false := Bool.eq_false_of_not_eq_true ha
          rw [haf]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs; ring
        · have ha : ¬ (toList T).all x = true := fun h => h1 (hmem_all.mp h).1
          have haf : (toList T).all x = false := Bool.eq_false_of_not_eq_true ha
          rw [haf]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs; ring
      rw [hpc, hmon, hprod_neg]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ T ∈ V0.powerset, ∏ v ∈ T, (-(if x v then (1 : ℤ) else 0)) =
        ∏ v ∈ V0, (1 - if x v then (1 : ℤ) else 0) := by
      have := Finset.prod_one_add (s := V0) (f := fun v => -(if x v then (1 : ℤ) else 0))
      simpa [sub_eq_add_neg] using this.symm
    rw [hbin]
    have hV0_eval : ∏ v ∈ V0, (1 - if x v then (1 : ℤ) else 0) =
        if ∀ v ∈ V0, x v = false then 1 else 0 := by
      split_ifs with h0
      · exact Finset.prod_eq_one fun v hv => by simp [h0 v hv]
      · push Not at h0
        obtain ⟨v, hv0, hxv⟩ := h0
        exact Finset.prod_eq_zero hv0 (by simp [Bool.eq_true_of_not_eq_false hxv])
    rw [hV0_eval]
    unfold evalProdLin
    have hiff : (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = true ↔
        (∀ v ∈ V1, x v = true) ∧ (∀ v ∈ V0, x v = false) := by
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', V1, V0, v1, v0,
        List.mem_toFinset, List.mem_append, List.mem_map, List.mem_filter]
      constructor
      · intro ⟨hp, hn⟩
        refine ⟨?_, ?_⟩
        · rintro v (⟨l, ⟨hl, hl2⟩, rfl⟩ | ⟨l, ⟨hl, hl2⟩, rfl⟩)
          · simpa [Literal.eval, hl2] using hp l hl
          · have hl2f : l.2 = false := by simpa using hl2
            simpa [Literal.eval, hl2f] using hn l hl
        · rintro v (⟨l, ⟨hl, hl2⟩, rfl⟩ | ⟨l, ⟨hl, hl2⟩, rfl⟩)
          · have hl2f : l.2 = false := by simpa using hl2
            simpa [Literal.eval, hl2f] using hp l hl
          · simpa [Literal.eval, hl2] using hn l hl
      · intro ⟨h1, h0⟩
        refine ⟨fun l hl => ?_, fun l hl => ?_⟩
        · cases hl2 : l.2
          · have := h0 l.1 (Or.inl ⟨l, ⟨hl, by simp [hl2]⟩, rfl⟩)
            simp [Literal.eval, hl2, this]
          · have := h1 l.1 (Or.inl ⟨l, ⟨hl, by simp [hl2]⟩, rfl⟩)
            simp [Literal.eval, hl2, this]
        · cases hl2 : l.2
          · have := h1 l.1 (Or.inr ⟨l, ⟨hl, by simp [hl2]⟩, rfl⟩)
            simp [Literal.eval, hl2, this]
          · have := h0 l.1 (Or.inr ⟨l, ⟨hl, by simp [hl2]⟩, rfl⟩)
            simp [Literal.eval, hl2, this]
    by_cases h1 : ∀ v ∈ V1, x v = true <;> by_cases h0 : ∀ v ∈ V0, x v = false
    · have ht : (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = true :=
        hiff.mpr ⟨h1, h0⟩
      rw [ht]; simp only [↓reduceIte]; split_ifs; ring
    · have hf : ¬ (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = true :=
        fun h => h0 (hiff.mp h).2
      have hff : (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = false :=
        Bool.eq_false_of_not_eq_true hf
      rw [hff]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs; ring
    · have hf : ¬ (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = true :=
        fun h => h1 (hiff.mp h).1
      have hff : (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = false :=
        Bool.eq_false_of_not_eq_true hf
      rw [hff]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs; ring
    · have hf : ¬ (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = true :=
        fun h => h1 (hiff.mp h).1
      have hff : (pos.all (Literal.eval x) && neg.all (fun l => !Literal.eval x l)) = false :=
        Bool.eq_false_of_not_eq_true hf
      rw [hff]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs; ring

end Papers.arxiv_2503_17114
