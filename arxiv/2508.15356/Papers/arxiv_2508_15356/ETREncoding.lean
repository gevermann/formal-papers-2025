module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.Defs
public import Papers.arxiv_2508_15356.MarkovChainTheory
public import Papers.arxiv_2508_15356.MDPOptimality
public import Papers.arxiv_2508_15356.PolySystemBall
public import CslibFrontier.Logics.RealArithmetic.Basic
import Mathlib.Tactic

/-!
# ETR Sentence Encoding for Constrained Stationary Nash Equilibria

This module formalizes the ETR encoding Proposition of Section 3 of Asadi, Brice, Chatterjee,
and Thejaswini (`arXiv:2508.15356`, `main.tex:630-632`):

* `etrSentence_constrainedNE`: for every finite stochastic game `G` and rational threshold
  vectors `x, y`, there exists an explicit `Cslib.Logic.RealArithmetic.Formula N` with
  `N ≤ 2 * m + 2 * m * |Pl|` variables and all atomic polynomials of total degree at most `2`
  that is satisfiable over `ℝ` if and only if `G` admits a constrained stationary Nash
  equilibrium with payoffs in `[x, y]`.

Note: we use the sound Bellman MDP value variables `m^i_v` (as in Ummels–Wojtczak [UW11], which
are present in commented-out form at `main.tex:658-670`), so the encoding is both sound and
complete even on games with unreachable off-path threats.
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Logic.RealArithmetic MvPolynomial

private def termSub {n : ℕ} (a b : Term n) : Term n :=
  .add a (.mul (.const (-1)) b)

private theorem termSub_eval {n : ℕ} (x : Fin n → ℝ) (a b : Term n) :
    (termSub a b).eval x = a.eval x - b.eval x := by
  simp [termSub, Term.eval]; ring

private theorem termSub_toPolynomial {n : ℕ} (a b : Term n) :
    (termSub a b).toPolynomial = a.toPolynomial - b.toPolynomial := by
  simp [termSub, Term.toPolynomial, sub_eq_add_neg]

private def termSumList {n : ℕ} : List (Term n) → Term n
  | [] => .const 0
  | t :: ts => .add t (termSumList ts)

private theorem termSumList_eval {n : ℕ} (x : Fin n → ℝ) (ts : List (Term n)) :
    (termSumList ts).eval x = (ts.map (Term.eval x)).sum := by
  induction ts with
  | nil => simp [termSumList, Term.eval]
  | cons t ts ih => simp [termSumList, Term.eval, ih]

private theorem totalDegree_termSumList_le {n : ℕ} (ts : List (Term n)) (d : ℕ)
    (h : ∀ t ∈ ts, t.toPolynomial.totalDegree ≤ d) :
    (termSumList ts).toPolynomial.totalDegree ≤ d := by
  induction ts with
  | nil => simp [termSumList, Term.toPolynomial]
  | cons t ts ih =>
    simp only [termSumList, Term.toPolynomial]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h t List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem t hu)))

private def formulaTrue {n : ℕ} : Formula n := .not .false

private def formulaAndList {n : ℕ} : List (Formula n) → Formula n
  | [] => formulaTrue
  | φ :: φs => .and φ (formulaAndList φs)

private def formulaOrList {n : ℕ} : List (Formula n) → Formula n
  | [] => .false
  | φ :: φs => .or φ (formulaOrList φs)

private theorem mem_formulaAndList {n : ℕ} (x : Fin n → ℝ) (φs : List (Formula n)) :
    x ∈ (formulaAndList φs).solutionSet ↔ ∀ φ ∈ φs, x ∈ φ.solutionSet := by
  induction φs with
  | nil => simp [formulaAndList, formulaTrue, Formula.solutionSet]
  | cons φ φs ih => simp [formulaAndList, Formula.solutionSet, ih]

private theorem mem_formulaOrList {n : ℕ} (x : Fin n → ℝ) (φs : List (Formula n)) :
    x ∈ (formulaOrList φs).solutionSet ↔ ∃ φ ∈ φs, x ∈ φ.solutionSet := by
  induction φs with
  | nil => simp [formulaOrList, Formula.solutionSet]
  | cons φ φs ih => simp [formulaOrList, Formula.solutionSet, ih]

private theorem formulaMaxPolyDegree_andList {n : ℕ} (φs : List (Formula n)) (d : ℕ)
    (h : ∀ φ ∈ φs, formulaMaxPolyDegree φ ≤ d) :
    formulaMaxPolyDegree (formulaAndList φs) ≤ d := by
  induction φs with
  | nil =>
    simp [formulaAndList, formulaTrue, formulaMaxPolyDegree_not, formulaMaxPolyDegree_false]
  | cons φ φs ih =>
    rw [formulaAndList, formulaMaxPolyDegree_and]
    exact max_le (h φ List.mem_cons_self) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

private theorem formulaMaxPolyDegree_orList {n : ℕ} (φs : List (Formula n)) (d : ℕ)
    (h : ∀ φ ∈ φs, formulaMaxPolyDegree φ ≤ d) :
    formulaMaxPolyDegree (formulaOrList φs) ≤ d := by
  induction φs with
  | nil => simp [formulaOrList, formulaMaxPolyDegree_false]
  | cons φ φs ih =>
    rw [formulaOrList, formulaMaxPolyDegree_or]
    exact max_le (h φ List.mem_cons_self) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

private def formulaLe {n : ℕ} (a b : Term n) : Formula n :=
  .not (.ltZero (termSub b a))

private def formulaPos {n : ℕ} (a : Term n) : Formula n :=
  .ltZero (termSub (.const 0) a)

private theorem mem_formulaLe {n : ℕ} (x : Fin n → ℝ) (a b : Term n) :
    x ∈ (formulaLe a b).solutionSet ↔ a.eval x ≤ b.eval x := by
  simp [formulaLe, Formula.solutionSet, termSub_eval, not_lt]

private theorem mem_formulaPos {n : ℕ} (x : Fin n → ℝ) (a : Term n) :
    x ∈ (formulaPos a).solutionSet ↔ 0 < a.eval x := by
  simp [formulaPos, Formula.solutionSet, termSub_eval, Term.eval]

private theorem list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Graph reachability to `T` in `k` steps using only edges in `adj : V → Finset V`. -/
private def canReachGraph {V : Type*} [DecidableEq V] (adj : V → Finset V) (T : Finset V) :
    ℕ → V → Prop
  | 0, v => v ∈ T
  | k + 1, v => v ∈ T ∨ ∃ w ∈ adj v, canReachGraph adj T k w

private theorem canReachGraph_iff_canReach {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hP : IsStochastic P) {T : Finset V}
    (adj : V → Finset V) (hadj : ∀ v w, w ∈ adj v ↔ 0 < P v w) (v : V) :
    canReachGraph adj T (Fintype.card V) v ↔ CanReach P v T := by
  have hstep : ∀ k u, canReachGraph adj T k u ↔ ∃ j ≤ k, 0 < ∑ t ∈ T, stepProb P j u t := by
    intro k
    induction k with
    | zero =>
      intro u
      simp only [canReachGraph, Nat.le_zero, exists_eq_left]
      constructor
      · intro hu
        have hpos : (0 : ℝ) < stepProb P 0 u u := by simp [stepProb_zero]
        have hle := Finset.single_le_sum (f := fun t => stepProb P 0 u t)
          (fun t _ => stepProb_nonneg hP 0 u t) hu
        linarith
      · intro hpos
        obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
        have : u = t := by by_contra h; exact hne (by simp [stepProb_zero, h])
        exact this ▸ ht
    | succ k ih =>
      intro u
      simp only [canReachGraph]
      constructor
      · rintro (hu | ⟨w, hw, hwk⟩)
        · refine ⟨0, Nat.zero_le _, ?_⟩
          have hpos : (0 : ℝ) < stepProb P 0 u u := by simp [stepProb_zero]
          have hle := Finset.single_le_sum (f := fun t => stepProb P 0 u t)
            (fun t _ => stepProb_nonneg hP 0 u t) hu
          linarith
        · obtain ⟨j, hj, hjp⟩ := (ih w).mp hwk
          refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
          have hPuw : 0 < P u w := (hadj u w).mp hw
          have hsum : ∑ t ∈ T, stepProb P (j + 1) u t =
              ∑ y : V, P u y * ∑ t ∈ T, stepProb P j y t := by
            simp_rw [stepProb_succ]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
          rw [hsum]
          have hle := Finset.single_le_sum
            (f := fun y => P u y * ∑ t ∈ T, stepProb P j y t)
            (fun y _ => mul_nonneg (hP.nonneg u y)
              (Finset.sum_nonneg fun t _ => stepProb_nonneg hP j y t))
            (Finset.mem_univ w)
          linarith [mul_pos hPuw hjp]
      · rintro ⟨j, hj, hjp⟩
        cases j with
        | zero =>
          left
          obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hjp)
          have : u = t := by by_contra h; exact hne (by simp [stepProb_zero, h])
          exact this ▸ ht
        | succ j' =>
          right
          obtain ⟨w, hPuw, hwp⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hjp
          exact ⟨w, (hadj u w).mpr hPuw, (ih w).mpr ⟨j', by omega, hwp⟩⟩
  rw [hstep]
  constructor
  · rintro ⟨j, _, hj⟩
    exact (canReach_iff_exists P v T).mpr ⟨j, hj⟩
  · intro hcan
    obtain ⟨k, hk, hpos⟩ := stepProb_pos_of_canReach_min hP hcan
    exact ⟨k, hk.le, hpos⟩

private lemma exists_int_of_dvd_den (D : ℕ) (q : ℚ) (h : q.den ∣ D) :
    ∃ c : ℤ, (D : ℝ) * (q : ℝ) = (c : ℝ) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨q.num * k, ?_⟩
  rw [hk]
  have hrat : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
  push_cast
  calc (q.den : ℝ) * (k : ℝ) * (q : ℝ) = ((q : ℝ) * (q.den : ℝ)) * (k : ℝ) := by ring
    _ = (q.num : ℝ) * (k : ℝ) := by rw [hrat]

/-- **ETR Sentence Proposition (`main.tex:630-632`)**: For any finite stochastic game `G` and
threshold vectors `x, y` of rational bit-size `τ`, there exists an explicit real-arithmetic
formula `φ : Formula N` (an ETR sentence when all `N` variables are existentially quantified)
using at most `2 * m + 2 * m * |Pl|` variables and atomic polynomials of total degree at most `2`
such that `φ` is satisfiable over `ℝ` if and only if `G` admits a constrained stationary Nash
equilibrium with payoffs in `[x, y]`. -/
theorem etrSentence_constrainedNE {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl] [Nonempty V]
    (G : StochasticGame V Pl) (x y : Pl → ℝ) (τ : ℕ) (hτ : HasRationalBitSize G x y τ) :
    ∃ (N : ℕ) (φ : Formula N),
      N ≤ 2 * G.numEdges + 2 * G.numEdges * Fintype.card Pl ∧
      formulaMaxPolyDegree φ ≤ 2 ∧
      (φ.solutionSet.Nonempty ↔
        ∃ σ : G.StrategyProfile, G.IsConstrainedNashEquilibrium x y σ) := by
  classical
  let E_pl : Finset (V × V) :=
    Finset.univ.filter fun e => G.owner e.1 ≠ none ∧ e.2 ∈ G.edges e.1
  let V_nt : Finset V := Finset.univ.filter fun v => (G.edges v).Nonempty
  let eE : E_pl ≃ Fin E_pl.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let eV : V_nt ≃ Fin V_nt.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let eP : Pl ≃ Fin (Fintype.card Pl) := Fintype.equivFin Pl
  let nE := E_pl.card
  let nV := V_nt.card
  let nP := Fintype.card Pl
  let N := 2 * nE + 2 * nV * nP
  have hN_le : N ≤ 2 * G.numEdges + 2 * G.numEdges * nP := by
    have h1 := card_playerEdges_le_numEdges G
    have h2 := card_nonterm_le_numEdges G
    dsimp only [N, nE, nV]; nlinarith
  have hprod_lt : ∀ (i : Pl) (v : V) (hv : v ∈ V_nt),
      (eP i).1 * nV + (eV ⟨v, hv⟩).1 < nV * nP := fun i v hv => by
    have hi := (eP i).2; have hvi := (eV ⟨v, hv⟩).2
    rw [Nat.mul_comm nV nP]
    calc (eP i).1 * nV + (eV ⟨v, hv⟩).1
        < (eP i).1 * nV + nV := Nat.add_lt_add_left hvi _
      _ = ((eP i).1 + 1) * nV := by ring
      _ ≤ nP * nV := Nat.mul_le_mul_right nV hi
  let idxP : ∀ e ∈ E_pl, Fin N := fun e he =>
    ⟨(eE ⟨e, he⟩).1, by have := (eE ⟨e, he⟩).2; dsimp only [N, nE]; omega⟩
  let idxG : ∀ e ∈ E_pl, Fin N := fun e he =>
    ⟨nE + (eE ⟨e, he⟩).1, by have := (eE ⟨e, he⟩).2; dsimp only [N, nE]; omega⟩
  have h2NP : 2 * nV * nP = nV * nP + nV * nP := by ring
  let idxR : Pl → ∀ v ∈ V_nt, Fin N := fun i v hv =>
    ⟨2 * nE + (eP i).1 * nV + (eV ⟨v, hv⟩).1, by
      have := hprod_lt i v hv; dsimp only [N]; omega⟩
  let idxM : Pl → ∀ v ∈ V_nt, Fin N := fun i v hv =>
    ⟨2 * nE + nV * nP + (eP i).1 * nV + (eV ⟨v, hv⟩).1, by
      have := hprod_lt i v hv; dsimp only [N]; omega⟩
  let qProb : V → V → ℚ := fun v w =>
    if h : G.owner v = none ∧ (G.edges v).Nonempty ∧ w ∈ G.edges v then
      (hτ.2.1 v h.1 h.2.1 w h.2.2).choose
    else 0
  have hqProb : ∀ v, G.owner v = none → (G.edges v).Nonempty → ∀ w ∈ G.edges v,
      (qProb v w : ℝ) = G.prob v w := fun v ho hne w hw => by
    simp only [qProb, ho, hne, hw, and_self, ↓reduceDIte]
    exact (hτ.2.1 v ho hne w hw).choose_spec.1
  let qPay : V → Pl → ℚ := fun t i =>
    if h : t ∈ G.terminals then (hτ.2.2.1 t h i).choose else 0
  have hqPay : ∀ t ∈ G.terminals, ∀ i : Pl, (qPay t i : ℝ) = G.payoff t i := fun t ht i => by
    simp only [qPay, ht, ↓reduceDIte]
    exact (hτ.2.2.1 t ht i).choose_spec.1
  let qX : Pl → ℚ := fun i => (hτ.2.2.2 i).1.choose
  let qY : Pl → ℚ := fun i => (hτ.2.2.2 i).2.choose
  have hqX : ∀ i, (qX i : ℝ) = x i := fun i => (hτ.2.2.2 i).1.choose_spec.1
  have hqY : ∀ i, (qY i : ℝ) = y i := fun i => (hτ.2.2.2 i).2.choose_spec.1
  let Dp : ℕ := ∏ v : V, ∏ w : V, (qProb v w).den
  let Dμ : ℕ := ∏ t : V, ∏ i : Pl, (qPay t i).den
  let Dxy : ℕ := ∏ i : Pl, ((qX i).den * (qY i).den)
  let D : ℕ := Dp * Dμ * Dxy
  have hDp_pos : 0 < Dp := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => (qProb _ _).pos
  have hDμ_pos : 0 < Dμ := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => (qPay _ _).pos
  have hDxy_pos : 0 < Dxy := Finset.prod_pos fun i _ => Nat.mul_pos (qX i).pos (qY i).pos
  have hD_real_pos : (0 : ℝ) < (D : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hDp_pos hDμ_pos) hDxy_pos)
  have hD_prob_int : ∀ v w, ∃ c : ℤ, (D : ℝ) * (qProb v w : ℝ) = (c : ℝ) := fun v w =>
    exists_int_of_dvd_den D (qProb v w) <|
      dvd_trans (dvd_trans (dvd_trans
        (Finset.dvd_prod_of_mem (fun w' => (qProb v w').den) (Finset.mem_univ w))
        (Finset.dvd_prod_of_mem (fun v' => ∏ w' : V, (qProb v' w').den) (Finset.mem_univ v)))
        (dvd_mul_right Dp Dμ)) (dvd_mul_right _ Dxy)
  have hD_pay_int : ∀ t i, ∃ c : ℤ, (D : ℝ) * (qPay t i : ℝ) = (c : ℝ) := fun t i =>
    exists_int_of_dvd_den D (qPay t i) <|
      dvd_trans (dvd_trans (dvd_trans
        (Finset.dvd_prod_of_mem (fun i' => (qPay t i').den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun t' => ∏ i' : Pl, (qPay t' i').den) (Finset.mem_univ t)))
        (dvd_mul_left Dμ Dp)) (dvd_mul_right _ Dxy)
  have hD_x_int : ∀ i, ∃ c : ℤ, (D : ℝ) * (qX i : ℝ) = (c : ℝ) := fun i =>
    exists_int_of_dvd_den D (qX i) <|
      dvd_trans (dvd_trans (dvd_mul_right (qX i).den (qY i).den)
        (Finset.dvd_prod_of_mem (fun j => (qX j).den * (qY j).den) (Finset.mem_univ i)))
        (dvd_mul_left Dxy (Dp * Dμ))
  have hD_y_int : ∀ i, ∃ c : ℤ, (D : ℝ) * (qY i : ℝ) = (c : ℝ) := fun i =>
    exists_int_of_dvd_den D (qY i) <|
      dvd_trans (dvd_trans (dvd_mul_left (qY i).den (qX i).den)
        (Finset.dvd_prod_of_mem (fun j => (qX j).den * (qY j).den) (Finset.mem_univ i)))
        (dvd_mul_left Dxy (Dp * Dμ))
  let cProb : V → V → ℤ := fun v w => (hD_prob_int v w).choose
  let cPay : V → Pl → ℤ := fun t i => (hD_pay_int t i).choose
  let cX : Pl → ℤ := fun i => (hD_x_int i).choose
  let cY : Pl → ℤ := fun i => (hD_y_int i).choose
  have hcProb : ∀ v, G.owner v = none → (G.edges v).Nonempty → ∀ w ∈ G.edges v,
      (cProb v w : ℝ) = (D : ℝ) * G.prob v w := fun v ho hne w hw => by
    rw [← hqProb v ho hne w hw]; exact (hD_prob_int v w).choose_spec.symm
  have hcPay : ∀ t ∈ G.terminals, ∀ i, (cPay t i : ℝ) = (D : ℝ) * G.payoff t i := fun t ht i => by
    rw [← hqPay t ht i]; exact (hD_pay_int t i).choose_spec.symm
  have hcX : ∀ i, (cX i : ℝ) = (D : ℝ) * x i := fun i => by
    rw [← hqX i]; exact (hD_x_int i).choose_spec.symm
  have hcY : ∀ i, (cY i : ℝ) = (D : ℝ) * y i := fun i => by
    rw [← hqY i]; exact (hD_y_int i).choose_spec.symm
  let adjOf : Finset (V × V) → V → Finset V := fun S u =>
    if G.edges u = ∅ then {u}
    else if G.owner u = none then (G.edges u).filter fun w => 0 < G.prob u w
    else (G.edges u).filter fun w => (u, w) ∈ S
  let termDr : Finset (V × V) → Pl → V → Term N := fun S i v =>
    if hv : v ∈ V_nt then
      if canReachGraph (adjOf S) G.terminals (Fintype.card V) v then
        .mul (.const (D : ℤ)) (.var (idxR i v hv))
      else .const 0
    else .const (cPay v i)
  let termDm : Pl → V → Term N := fun i v =>
    if hv : v ∈ V_nt then .mul (.const (D : ℤ)) (.var (idxM i v hv))
    else .const (cPay v i)
  have hdeg_termDr : ∀ S i v, (termDr S i v).toPolynomial.totalDegree ≤ 1 := fun S i v => by
    dsimp only [termDr]
    split_ifs
    · simp only [Term.toPolynomial]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact MvPolynomial.totalDegree_X_le _)
    · change (MvPolynomial.C (0 : ℤ) : MvPolynomial (Fin N) ℤ).totalDegree ≤ 1
      rw [MvPolynomial.totalDegree_C]; omega
    · change (MvPolynomial.C (cPay v i) : MvPolynomial (Fin N) ℤ).totalDegree ≤ 1
      rw [MvPolynomial.totalDegree_C]; omega
  have hdeg_termDm : ∀ i v, (termDm i v).toPolynomial.totalDegree ≤ 1 := fun i v => by
    dsimp only [termDm]
    split_ifs
    · simp only [Term.toPolynomial]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact MvPolynomial.totalDegree_X_le _)
    · change (MvPolynomial.C (cPay v i) : MvPolynomial (Fin N) ℤ).totalDegree ≤ 1
      rw [MvPolynomial.totalDegree_C]; omega
  let formulaForSupport : Finset (V × V) → Formula N := fun S =>
    let fEdges : List (Formula N) := E_pl.toList.map fun e =>
      if he : e ∈ E_pl then
        if e ∈ S then
          .and (formulaPos (.var (idxP e he)))
            (.eqZero (termSub (.mul (.var (idxG e he)) (.var (idxP e he))) (.const 1)))
        else .eqZero (.var (idxP e he))
      else formulaTrue
    let fRowSums : List (Formula N) := V_nt.toList.map fun v =>
      if G.owner v ≠ none then
        let terms := (G.edges v).toList.map fun w =>
          if he : (v, w) ∈ E_pl then .var (idxP (v, w) he) else .const 0
        .eqZero (termSub (termSumList terms) (.const 1))
      else formulaTrue
    let fPayoffs : List (Formula N) := (Finset.univ (α := Pl)).toList.flatMap fun i =>
      V_nt.toList.map fun v =>
        if canReachGraph (adjOf S) G.terminals (Fintype.card V) v then
          if G.owner v = none then
            let rhs := termSumList ((G.edges v).toList.map fun w =>
              .mul (.const (cProb v w)) (termDr S i w))
            .eqZero (termSub (.mul (.const (D : ℤ)) (termDr S i v)) rhs)
          else
            let rhs := termSumList ((G.edges v).toList.map fun w =>
              if he : (v, w) ∈ E_pl then .mul (.var (idxP (v, w) he)) (termDr S i w)
              else .const 0)
            .eqZero (termSub (termDr S i v) rhs)
        else formulaTrue
    let fMdpNonneg : List (Formula N) := (Finset.univ (α := Pl)).toList.flatMap fun i =>
      V_nt.toList.map fun v => formulaLe (.const 0) (termDm i v)
    let fMdpPlayer : List (Formula N) := (Finset.univ (α := Pl)).toList.flatMap fun i =>
      V_nt.toList.flatMap fun v =>
        if G.owner v = some i then
          (G.edges v).toList.map fun w => formulaLe (termDm i w) (termDm i v)
        else []
    let fMdpOther : List (Formula N) := (Finset.univ (α := Pl)).toList.flatMap fun i =>
      V_nt.toList.map fun v =>
        if G.owner v = some i then formulaTrue
        else if G.owner v = none then
          let rhs := termSumList ((G.edges v).toList.map fun w =>
            .mul (.const (cProb v w)) (termDm i w))
          .eqZero (termSub (.mul (.const (D : ℤ)) (termDm i v)) rhs)
        else
          let rhs := termSumList ((G.edges v).toList.map fun w =>
            if he : (v, w) ∈ E_pl then .mul (.var (idxP (v, w) he)) (termDm i w)
            else .const 0)
          .eqZero (termSub (termDm i v) rhs)
    let fInit : List (Formula N) := (Finset.univ (α := Pl)).toList.map fun i =>
      .and (formulaLe (termDm i G.init) (termDr S i G.init))
        (.and (formulaLe (.const (cX i)) (termDr S i G.init))
          (formulaLe (termDr S i G.init) (.const (cY i))))
    formulaAndList
      (fEdges ++ fRowSums ++ fPayoffs ++ fMdpNonneg ++ fMdpPlayer ++ fMdpOther ++ fInit)
  let φ : Formula N := formulaOrList (E_pl.powerset.toList.map formulaForSupport)
  have hdeg_le : formulaMaxPolyDegree φ ≤ 2 := by
    refine formulaMaxPolyDegree_orList _ 2 ?_
    intro ψ hψ
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hψ
    refine formulaMaxPolyDegree_andList _ 2 ?_
    intro χ hχ
    have hdeg_sub : ∀ a b : Term N, a.toPolynomial.totalDegree ≤ 2 →
        b.toPolynomial.totalDegree ≤ 2 → (termSub a b).toPolynomial.totalDegree ≤ 2 :=
      fun a b ha hb => by
        rw [termSub_toPolynomial]
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ha hb)
    have hdeg_le_f : ∀ a b : Term N, a.toPolynomial.totalDegree ≤ 2 →
        b.toPolynomial.totalDegree ≤ 2 → formulaMaxPolyDegree (formulaLe a b) ≤ 2 :=
      fun a b ha hb => by
        rw [formulaLe, formulaMaxPolyDegree_not, formulaMaxPolyDegree_ltZero]
        exact hdeg_sub b a hb ha
    have hdeg_var : ∀ j : Fin N, (Term.var j).toPolynomial.totalDegree ≤ 1 := fun j =>
      MvPolynomial.totalDegree_X_le j
    have hdeg_const : ∀ c : ℤ, (Term.const (n := N) c).toPolynomial.totalDegree ≤ 1 := fun c => by
      change (MvPolynomial.C c : MvPolynomial (Fin N) ℤ).totalDegree ≤ 1
      rw [MvPolynomial.totalDegree_C]; omega
    have hdeg_const2 : ∀ c : ℤ, (Term.const (n := N) c).toPolynomial.totalDegree ≤ 2 := fun c => by
      change (MvPolynomial.C c : MvPolynomial (Fin N) ℤ).totalDegree ≤ 2
      rw [MvPolynomial.totalDegree_C]; omega
    have hdeg_mul : ∀ a b : Term N, a.toPolynomial.totalDegree ≤ 1 →
        b.toPolynomial.totalDegree ≤ 1 → (Term.mul a b).toPolynomial.totalDegree ≤ 2 :=
      fun a b ha hb => (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hdeg_true : formulaMaxPolyDegree (formulaTrue (n := N)) ≤ 2 := by
      simp [formulaTrue, formulaMaxPolyDegree_not, formulaMaxPolyDegree_false]
    simp only [List.mem_append] at hχ
    rcases hχ with ((((((h | h) | h) | h) | h) | h) | h)
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
      split_ifs
      · rw [formulaMaxPolyDegree_and]
        refine max_le ?_ ?_
        · rw [formulaPos, formulaMaxPolyDegree_ltZero]
          exact hdeg_sub (.const 0) (.var _) (hdeg_const2 0) ((hdeg_var _).trans (by omega))
        · rw [formulaMaxPolyDegree_eqZero]
          exact hdeg_sub _ _ (hdeg_mul _ _ (hdeg_var _) (hdeg_var _)) (hdeg_const2 1)
      · rw [formulaMaxPolyDegree_eqZero]; exact (hdeg_var _).trans (by omega)
      · exact hdeg_true
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
      split_ifs
      · rw [formulaMaxPolyDegree_eqZero]
        refine hdeg_sub _ (.const 1) ?_ (hdeg_const2 1)
        refine totalDegree_termSumList_le _ 2 fun t ht => ?_
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ht
        split_ifs
        · exact (hdeg_var _).trans (by omega)
        · exact hdeg_const2 0
      · exact hdeg_true
    · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
      split_ifs
      · rw [formulaMaxPolyDegree_eqZero]
        refine hdeg_sub _ _ (hdeg_mul _ _ (hdeg_const _) (hdeg_termDr S i v)) ?_
        refine totalDegree_termSumList_le _ 2 fun t ht => ?_
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ht
        exact hdeg_mul _ _ (hdeg_const _) (hdeg_termDr S i w)
      · rw [formulaMaxPolyDegree_eqZero]
        refine hdeg_sub _ _ ((hdeg_termDr S i v).trans (by omega)) ?_
        refine totalDegree_termSumList_le _ 2 fun t ht => ?_
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ht
        split_ifs
        · exact hdeg_mul _ _ (hdeg_var _) (hdeg_termDr S i w)
        · exact hdeg_const2 0
      · exact hdeg_true
    · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
      exact hdeg_le_f _ _ (hdeg_const2 0) ((hdeg_termDm i v).trans (by omega))
    · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨v, -, h3⟩ := List.mem_flatMap.mp h2
      split_ifs at h3
      · obtain ⟨w, -, rfl⟩ := List.mem_map.mp h3
        exact hdeg_le_f _ _ ((hdeg_termDm i w).trans (by omega))
          ((hdeg_termDm i v).trans (by omega))
      · simp at h3
    · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
      split_ifs
      · exact hdeg_true
      · rw [formulaMaxPolyDegree_eqZero]
        refine hdeg_sub _ _ (hdeg_mul _ _ (hdeg_const _) (hdeg_termDm i v)) ?_
        refine totalDegree_termSumList_le _ 2 fun t ht => ?_
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ht
        exact hdeg_mul _ _ (hdeg_const _) (hdeg_termDm i w)
      · rw [formulaMaxPolyDegree_eqZero]
        refine hdeg_sub _ _ ((hdeg_termDm i v).trans (by omega)) ?_
        refine totalDegree_termSumList_le _ 2 fun t ht => ?_
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ht
        split_ifs
        · exact hdeg_mul _ _ (hdeg_var _) (hdeg_termDm i w)
        · exact hdeg_const2 0
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      rw [formulaMaxPolyDegree_and, formulaMaxPolyDegree_and]
      exact max_le (hdeg_le_f _ _ ((hdeg_termDm i G.init).trans (by omega))
          ((hdeg_termDr S i G.init).trans (by omega)))
        (max_le (hdeg_le_f _ _ (hdeg_const2 (cX i)) ((hdeg_termDr S i G.init).trans (by omega)))
          (hdeg_le_f _ _ ((hdeg_termDr S i G.init).trans (by omega)) (hdeg_const2 (cY i))))
  refine ⟨N, φ, hN_le, hdeg_le, ?_⟩
  constructor
  · -- Soundness
    rintro ⟨z, hz⟩
    obtain ⟨ψ, hψ, hzψ⟩ := (mem_formulaOrList z _).mp hz
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hψ
    have hclauses := (mem_formulaAndList z _).mp hzψ
    have hp_pos : ∀ e (he : e ∈ E_pl), e ∈ S → 0 < z (idxP e he) := fun e he heS => by
      have hsat := hclauses _ (by
        simp only [List.mem_append]; left; left; left; left; left; left
        exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩)
      simp only [he, heS, ↓reduceDIte, ↓reduceIte, Formula.solutionSet, Set.mem_inter_iff] at hsat
      exact (mem_formulaPos z (.var (idxP e he))).mp hsat.1
    have hp_zero : ∀ e (he : e ∈ E_pl), e ∉ S → z (idxP e he) = 0 := fun e he heS => by
      have hsat := hclauses _ (by
        simp only [List.mem_append]; left; left; left; left; left; left
        exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩)
      simp only [he, heS, ↓reduceDIte, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq,
        Term.eval] at hsat
      exact hsat
    have hp_nonneg : ∀ e (he : e ∈ E_pl), 0 ≤ z (idxP e he) := fun e he => by
      by_cases hS : e ∈ S
      · exact (hp_pos e he hS).le
      · rw [hp_zero e he hS]
    have hrow_sum : ∀ v, G.owner v ≠ none → (G.edges v).Nonempty →
        ∑ w ∈ G.edges v, (if he : (v, w) ∈ E_pl then z (idxP (v, w) he) else 0) = 1 := by
      intro v ho hne
      have hv : v ∈ V_nt := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
      have hsat := hclauses _ (by
        simp only [List.mem_append]; left; left; left; left; left; right
        exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩)
      simp only [ho, ne_eq, not_false_eq_true, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq,
        termSub_eval, termSumList_eval, List.map_map, Term.eval, Int.cast_one] at hsat
      have hmap : ((G.edges v).toList.map (Term.eval z ∘ fun w =>
          if he : (v, w) ∈ E_pl then Term.var (idxP (v, w) he) else .const 0)).sum =
          ∑ w ∈ G.edges v, (if he : (v, w) ∈ E_pl then z (idxP (v, w) he) else 0) := by
        rw [list_sum_map_toList]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [Function.comp_apply]
        split_ifs <;> simp [Term.eval]
      linarith
    let σ : G.StrategyProfile := fun i =>
      { dist := fun v w =>
          if he : (v, w) ∈ E_pl then
            if G.owner v = some i then z (idxP (v, w) he) else 0
          else 0
        nonneg := fun v w => by
          split_ifs with he _
          · exact hp_nonneg (v, w) he
          · exact le_rfl
          · exact le_rfl
        support_subset := fun v w hw => by
          have hnot : (v, w) ∉ E_pl := fun he => hw (Finset.mem_filter.mp he).2.2
          simp [hnot]
        sum_eq_one := fun v ho hne => by
          have ho' : G.owner v ≠ none := by rw [ho]; simp
          rw [← hrow_sum v ho' hne]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs with he
          · simp
          · rfl }
    have hP_eq_adj : ∀ v w, w ∈ adjOf S v ↔ 0 < G.transitionMatrix σ v w := by
      intro v w
      by_cases ht : G.edges v = ∅
      · simp only [adjOf, ht, ↓reduceIte, Finset.mem_singleton,
          G.transitionMatrix_terminal σ ht w]
        constructor
        · rintro rfl; simp
        · intro h; by_contra hne; simp [hne] at h
      · have hne : (G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
        cases hov : G.owner v with
        | none =>
          simp only [adjOf, ht, hov, ↓reduceIte, Finset.mem_filter]
          rw [G.transitionMatrix_stochastic σ hne hov w]
          exact ⟨fun h => h.2, fun h =>
            ⟨by by_contra hw; linarith [G.prob_eq_zero_of_not_mem v w hw], h⟩⟩
        | some i =>
          have ho' : G.owner v ≠ none := by rw [hov]; simp
          simp only [adjOf, ht, hov, ↓reduceIte, Finset.mem_filter, reduceCtorEq]
          rw [G.transitionMatrix_player σ hne hov w]
          constructor
          · rintro ⟨hw, heS⟩
            have he : (v, w) ∈ E_pl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho', hw⟩
            simpa [σ, he, hov] using hp_pos (v, w) he heS
          · intro hpos
            by_cases hw : w ∈ G.edges v
            · have he : (v, w) ∈ E_pl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho', hw⟩
              refine ⟨hw, ?_⟩
              by_contra hnotS
              have h0 := hp_zero (v, w) he hnotS
              simp [σ, he, hov, h0] at hpos
            · have hnot : (v, w) ∉ E_pl := fun he => hw (Finset.mem_filter.mp he).2.2
              simp [σ, hnot] at hpos
    have hP_stoch := G.transitionMatrix_isStochastic σ
    have hP_T : ∀ t ∈ G.terminals, G.transitionMatrix σ t t = 1 := fun t ht =>
      G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht)
    have hreach_iff : ∀ v, canReachGraph (adjOf S) G.terminals (Fintype.card V) v ↔
        CanReach (G.transitionMatrix σ) v G.terminals := fun v =>
      canReachGraph_iff_canReach hP_stoch (adjOf S) hP_eq_adj v
    let R : Pl → V → ℝ := fun i v => (termDr S i v).eval z / (D : ℝ)
    have hR_eq : ∀ i v, R i v = G.expectedPayoffFrom σ i v := by
      intro i v
      rw [G.expectedPayoffFrom_eq_expectedReward]
      refine eq_expectedReward_of_harmonic hP_stoch hP_T (fun t => G.payoff t i) (R i) ?_ ?_ ?_ v
      · intro t ht
        have hnot : t ∉ V_nt := by
          simp only [V_nt, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.not_nonempty_iff_eq_empty]
          exact (G.mem_terminals t).mp ht
        simp only [R, termDr, hnot, ↓reduceDIte, Term.eval, hcPay t ht i]
        field_simp [hD_real_pos.ne']
      · intro v hnot
        have hnotG : ¬ canReachGraph (adjOf S) G.terminals (Fintype.card V) v :=
          fun h => hnot ((hreach_iff v).mp h)
        have hnotT : v ∉ G.terminals := fun ht => hnot (canReach_of_mem hP_stoch ht)
        have hv : v ∈ V_nt := Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, Finset.nonempty_iff_ne_empty.mpr (by
            rwa [G.mem_terminals, StochasticGame.isTerminal_iff] at hnotT)⟩
        simp only [R, termDr, hv, hnotG, ↓reduceDIte, ↓reduceIte, Term.eval, Int.cast_zero,
          zero_div]
      · intro v hvT hcan
        have hv : v ∈ V_nt := Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, Finset.nonempty_iff_ne_empty.mpr (by
            rwa [G.mem_terminals, StochasticGame.isTerminal_iff] at hvT)⟩
        have hne : (G.edges v).Nonempty := (Finset.mem_filter.mp hv).2
        have hcanG : canReachGraph (adjOf S) G.terminals (Fintype.card V) v :=
          (hreach_iff v).mpr hcan
        have hsat := hclauses _ (by
          simp only [List.mem_append]; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
            List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩⟩)
        have hsub : ∑ w : V, G.transitionMatrix σ v w * R i w =
            ∑ w ∈ G.edges v, G.transitionMatrix σ v w * R i w := by
          rw [← Finset.sum_subset (Finset.subset_univ (G.edges v))]
          intro w _ hw; rw [G.transitionMatrix_eq_zero_of_not_mem σ hne hw, zero_mul]
        rw [hsub]
        by_cases hov : G.owner v = none
        · simp only [hcanG, hov, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval,
            termSumList_eval, List.map_map, Term.eval] at hsat
          have hsum_eq : ((G.edges v).toList.map (Term.eval z ∘ fun w =>
              Term.mul (.const (cProb v w)) (termDr S i w))).sum =
              ∑ w ∈ G.edges v, (cProb v w : ℝ) * (termDr S i w).eval z := by
            rw [list_sum_map_toList]; rfl
          rw [hsum_eq] at hsat
          have hD2 : (D : ℝ) * (D : ℝ) ≠ 0 := mul_ne_zero hD_real_pos.ne' hD_real_pos.ne'
          have heq : (D : ℝ) * (termDr S i v).eval z =
              ∑ w ∈ G.edges v, (D : ℝ) * G.prob v w * (termDr S i w).eval z := by
            have h1 : (D : ℝ) * (termDr S i v).eval z =
                ∑ w ∈ G.edges v, (cProb v w : ℝ) * (termDr S i w).eval z := by
              push_cast at hsat; linarith
            rw [h1]
            exact Finset.sum_congr rfl fun w hw => by rw [hcProb v hov hne w hw]
          have hgoal : (D : ℝ) * (D : ℝ) * R i v =
              (D : ℝ) * (D : ℝ) * ∑ w ∈ G.edges v, G.transitionMatrix σ v w * R i w := by
            rw [Finset.mul_sum]
            have hL : (D : ℝ) * (D : ℝ) * R i v = (D : ℝ) * (termDr S i v).eval z := by
              dsimp only [R]; field_simp [hD_real_pos.ne']
            rw [hL, heq]
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [G.transitionMatrix_stochastic σ hne hov w]
            dsimp only [R]; field_simp [hD_real_pos.ne']
          exact mul_left_cancel₀ hD2 hgoal
        · simp only [hcanG, hov, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval,
            termSumList_eval, List.map_map] at hsat
          have hsum_eq : ((G.edges v).toList.map (Term.eval z ∘ fun w =>
              if he : (v, w) ∈ E_pl then Term.mul (.var (idxP (v, w) he)) (termDr S i w)
              else .const 0)).sum =
              ∑ w ∈ G.edges v, G.transitionMatrix σ v w * (termDr S i w).eval z := by
            rw [list_sum_map_toList]
            refine Finset.sum_congr rfl fun w hw => ?_
            have he : (v, w) ∈ E_pl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov, hw⟩
            cases hown : G.owner v with
            | none => exact absurd hown hov
            | some j =>
              simp only [Function.comp_apply, he, ↓reduceDIte, Term.eval]
              rw [G.transitionMatrix_player σ hne hown w]
              simp [σ, he, hown]
          rw [hsum_eq] at hsat
          have heq : (termDr S i v).eval z =
              ∑ w ∈ G.edges v, G.transitionMatrix σ v w * (termDr S i w).eval z := by linarith
          dsimp only [R]
          rw [heq, Finset.sum_div]
          exact Finset.sum_congr rfl fun w _ => by ring
    let M : Pl → V → ℝ := fun i v => (termDm i v).eval z / (D : ℝ)
    have hM_bound : ∀ i (σ' : G.Strategy i) v,
        G.expectedPayoffFrom (σ.update i σ') i v ≤ M i v := by
      intro i σ' v
      refine G.expectedPayoffFrom_le_of_bellman σ i (M i) ?_ ?_ ?_ ?_ σ' v
      · intro u
        by_cases hu : u ∈ V_nt
        · have hsat := (mem_formulaLe z _ _).mp (hclauses _ (by
            simp only [List.mem_append]; left; left; left; right
            exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
              List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩⟩))
          simp only [Term.eval, Int.cast_zero] at hsat
          exact div_nonneg hsat hD_real_pos.le
        · have ht : u ∈ G.terminals := by
            rw [G.mem_terminals, StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
            intro hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
          simp only [M, termDm, hu, ↓reduceDIte, Term.eval, hcPay u ht i]
          rw [mul_div_cancel_left₀ _ hD_real_pos.ne']
          exact G.payoff_nonneg u i
      · intro t ht
        have hnot : t ∉ V_nt := by
          simp only [V_nt, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.not_nonempty_iff_eq_empty]
          exact (G.mem_terminals t).mp ht
        simp only [M, termDm, hnot, ↓reduceDIte, Term.eval, hcPay t ht i]
        rw [mul_div_cancel_left₀ _ hD_real_pos.ne']
      · intro u ho w hw
        have hu : u ∈ V_nt := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨w, hw⟩⟩
        have hsat := (mem_formulaLe z _ _).mp (hclauses _ (by
          simp only [List.mem_append]; left; left; right
          refine List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩
          refine List.mem_flatMap.mpr ⟨u, Finset.mem_toList.mpr hu, ?_⟩
          simp only [ho, ↓reduceIte]
          exact List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩))
        exact div_le_div_of_nonneg_right hsat hD_real_pos.le
      · intro u ho hne
        have hu : u ∈ V_nt := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
        have hsat := hclauses _ (by
          simp only [List.mem_append]; left; right
          exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
            List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩⟩)
        have hno : ¬ G.owner u = some i := ho
        by_cases hou : G.owner u = none
        · simp only [hou, show ¬ (none : Option Pl) = some i from by simp, ↓reduceIte,
            Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval, termSumList_eval, List.map_map,
            Term.eval] at hsat
          have hsum_eq : ((G.edges u).toList.map (Term.eval z ∘ fun w =>
              Term.mul (.const (cProb u w)) (termDm i w))).sum =
              ∑ w ∈ G.edges u, (D : ℝ) * G.prob u w * (termDm i w).eval z := by
            rw [list_sum_map_toList]
            exact Finset.sum_congr rfl fun w hw => by
              simp only [Function.comp_apply, Term.eval, hcProb u hou hne w hw]
          rw [hsum_eq] at hsat
          have hD2 : (D : ℝ) * (D : ℝ) ≠ 0 := mul_ne_zero hD_real_pos.ne' hD_real_pos.ne'
          have hgoal : (D : ℝ) * (D : ℝ) * M i u =
              (D : ℝ) * (D : ℝ) * ∑ w ∈ G.edges u, G.transitionMatrix σ u w * M i w := by
            rw [Finset.mul_sum]
            have hL : (D : ℝ) * (D : ℝ) * M i u = (D : ℝ) * (termDm i u).eval z := by
              dsimp only [M]; field_simp [hD_real_pos.ne']
            have hsub0 : (D : ℝ) * (termDm i u).eval z =
                ∑ w ∈ G.edges u, (D : ℝ) * G.prob u w * (termDm i w).eval z := by
              push_cast at hsat; linarith
            rw [hL, hsub0]
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [G.transitionMatrix_stochastic σ hne hou w]
            dsimp only [M]; field_simp [hD_real_pos.ne']
          exact le_of_eq (mul_left_cancel₀ hD2 hgoal).symm
        · simp only [hno, hou, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval,
            termSumList_eval, List.map_map] at hsat
          have hsum_eq : ((G.edges u).toList.map (Term.eval z ∘ fun w =>
              if he : (u, w) ∈ E_pl then Term.mul (.var (idxP (u, w) he)) (termDm i w)
              else .const 0)).sum =
              ∑ w ∈ G.edges u, G.transitionMatrix σ u w * (termDm i w).eval z := by
            rw [list_sum_map_toList]
            refine Finset.sum_congr rfl fun w hw => ?_
            have he : (u, w) ∈ E_pl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hou, hw⟩
            cases hown : G.owner u with
            | none => exact absurd hown hou
            | some j =>
              simp only [Function.comp_apply, he, ↓reduceDIte, Term.eval]
              rw [G.transitionMatrix_player σ hne hown w]
              simp [σ, he, hown]
          rw [hsum_eq] at hsat
          have heq : (termDm i u).eval z =
              ∑ w ∈ G.edges u, G.transitionMatrix σ u w * (termDm i w).eval z := sub_eq_zero.mp hsat
          refine le_of_eq ?_
          dsimp only [M]
          rw [heq, Finset.sum_div]
          exact Finset.sum_congr rfl fun w _ => by ring
    refine ⟨σ, ⟨fun i σ' => ?_, fun i => ?_⟩⟩
    · have hsat := hclauses _ (by
        simp only [List.mem_append]; right
        exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
      simp only [Formula.solutionSet, Set.mem_inter_iff] at hsat
      have hle := div_le_div_of_nonneg_right ((mem_formulaLe z _ _).mp hsat.1) hD_real_pos.le
      rw [G.expectedPayoff_eq_init, G.expectedPayoff_eq_init, ← hR_eq i G.init]
      exact (hM_bound i σ' G.init).trans hle
    · have hsat := hclauses _ (by
        simp only [List.mem_append]; right
        exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
      simp only [Formula.solutionSet, Set.mem_inter_iff] at hsat
      have hlo := (mem_formulaLe z _ _).mp hsat.2.1
      have hhi := (mem_formulaLe z _ _).mp hsat.2.2
      simp only [Term.eval, hcX i, hcY i] at hlo hhi
      rw [G.expectedPayoff_eq_init, ← hR_eq i G.init]
      dsimp only [R]
      constructor
      · rw [le_div_iff₀ hD_real_pos]; linarith
      · rw [div_le_iff₀ hD_real_pos]; linarith
  · -- Completeness
    rintro ⟨σ, hNE, hcon⟩
    let S : Finset (V × V) := E_pl.filter fun e => 0 < G.transitionMatrix σ e.1 e.2
    have hS_sub : S ⊆ E_pl := Finset.filter_subset _ _
    have hP_eq_adj : ∀ v w, w ∈ adjOf S v ↔ 0 < G.transitionMatrix σ v w := by
      intro v w
      by_cases ht : G.edges v = ∅
      · simp only [adjOf, ht, ↓reduceIte, Finset.mem_singleton,
          G.transitionMatrix_terminal σ ht w]
        constructor
        · rintro rfl; simp
        · intro h; by_contra hne; simp [hne] at h
      · have hne : (G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
        cases hov : G.owner v with
        | none =>
          simp only [adjOf, ht, hov, ↓reduceIte, Finset.mem_filter]
          rw [G.transitionMatrix_stochastic σ hne hov w]
          exact ⟨fun h => h.2, fun h =>
            ⟨by by_contra hw; linarith [G.prob_eq_zero_of_not_mem v w hw], h⟩⟩
        | some i =>
          simp only [adjOf, ht, hov, ↓reduceIte, Finset.mem_filter, reduceCtorEq, S, E_pl]
          exact ⟨fun h => h.2.2, fun h =>
            ⟨by by_contra hw; linarith [G.transitionMatrix_eq_zero_of_not_mem σ hne hw],
             ⟨⟨Finset.mem_univ _, by simp, by
                by_contra hw; linarith [G.transitionMatrix_eq_zero_of_not_mem σ hne hw]⟩, h⟩⟩⟩
    have hP_stoch := G.transitionMatrix_isStochastic σ
    have hreach_iff : ∀ v, canReachGraph (adjOf S) G.terminals (Fintype.card V) v ↔
        CanReach (G.transitionMatrix σ) v G.terminals := fun v =>
      canReachGraph_iff_canReach hP_stoch (adjOf S) hP_eq_adj v
    let z : Fin N → ℝ := fun idx =>
      if h1 : idx.1 < nE then
        let e := (eE.symm ⟨idx.1, h1⟩).1
        G.transitionMatrix σ e.1 e.2
      else if h2 : idx.1 < 2 * nE then
        let e := (eE.symm ⟨idx.1 - nE, by omega⟩).1
        (G.transitionMatrix σ e.1 e.2)⁻¹
      else if h3 : idx.1 < 2 * nE + nV * nP then
        let off := idx.1 - 2 * nE
        if hV0 : 0 < nV then
          let i := eP.symm ⟨off / nV, by
            have : off < nP * nV := by rw [Nat.mul_comm]; omega
            exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let v := (eV.symm ⟨off % nV, Nat.mod_lt off hV0⟩).1
          G.expectedPayoffFrom σ i v
        else 0
      else
        let off := idx.1 - (2 * nE + nV * nP)
        if hV0 : 0 < nV then
          let i := eP.symm ⟨off / nV, by
            have hidx : idx.1 < 2 * nE + (nV * nP + nV * nP) := by
              have := idx.2; dsimp only [N] at this; omega
            have : off < nP * nV := by rw [Nat.mul_comm]; omega
            exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let v := (eV.symm ⟨off % nV, Nat.mod_lt off hV0⟩).1
          G.mdpValueFrom σ i v
        else 0
    have hzP : ∀ e (he : e ∈ E_pl), z (idxP e he) = G.transitionMatrix σ e.1 e.2 := fun e he => by
      have h1 : (eE ⟨e, he⟩).1 < nE := (eE ⟨e, he⟩).2
      simp only [z, idxP, h1, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    have hzG : ∀ e (he : e ∈ E_pl), z (idxG e he) = (G.transitionMatrix σ e.1 e.2)⁻¹ :=
      fun e he => by
        have h1 : ¬ nE + (eE ⟨e, he⟩).1 < nE := by omega
        have h2 : nE + (eE ⟨e, he⟩).1 < 2 * nE := by have := (eE ⟨e, he⟩).2; omega
        simp only [z, idxG, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta,
          Equiv.symm_apply_apply]
    have hzR : ∀ i v (hv : v ∈ V_nt), z (idxR i v hv) = G.expectedPayoffFrom σ i v :=
      fun i v hv => by
        have hV0 : 0 < nV := Finset.card_pos.mpr ⟨v, hv⟩
        have hvi := (eV ⟨v, hv⟩).2
        have hlt := hprod_lt i v hv
        have h1 : ¬ 2 * nE + (eP i).1 * nV + (eV ⟨v, hv⟩).1 < nE := by omega
        have h2 : ¬ 2 * nE + (eP i).1 * nV + (eV ⟨v, hv⟩).1 < 2 * nE := by omega
        have h3 : 2 * nE + (eP i).1 * nV + (eV ⟨v, hv⟩).1 < 2 * nE + nV * nP := by omega
        have hoff : 2 * nE + (eP i).1 * nV + (eV ⟨v, hv⟩).1 - 2 * nE =
            (eP i).1 * nV + (eV ⟨v, hv⟩).1 := by omega
        have hdiv : ((eP i).1 * nV + (eV ⟨v, hv⟩).1) / nV = (eP i).1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hV0, Nat.div_eq_of_lt hvi, add_zero]
        have hmod : ((eP i).1 * nV + (eV ⟨v, hv⟩).1) % nV = (eV ⟨v, hv⟩).1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvi]
        simp only [z, idxR, h1, h2, h3, hV0, ↓reduceDIte, hoff, hdiv, hmod, Fin.eta,
          Equiv.symm_apply_apply]
    have hzM : ∀ i v (hv : v ∈ V_nt), z (idxM i v hv) = G.mdpValueFrom σ i v :=
      fun i v hv => by
        have hV0 : 0 < nV := Finset.card_pos.mpr ⟨v, hv⟩
        have hvi := (eV ⟨v, hv⟩).2
        have h1 : ¬ 2 * nE + nV * nP + (eP i).1 * nV + (eV ⟨v, hv⟩).1 < nE := by omega
        have h2 : ¬ 2 * nE + nV * nP + (eP i).1 * nV + (eV ⟨v, hv⟩).1 < 2 * nE := by omega
        have h3 : ¬ 2 * nE + nV * nP + (eP i).1 * nV + (eV ⟨v, hv⟩).1 < 2 * nE + nV * nP := by
          omega
        have hoff : 2 * nE + nV * nP + (eP i).1 * nV + (eV ⟨v, hv⟩).1 - (2 * nE + nV * nP) =
            (eP i).1 * nV + (eV ⟨v, hv⟩).1 := by omega
        have hdiv : ((eP i).1 * nV + (eV ⟨v, hv⟩).1) / nV = (eP i).1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hV0, Nat.div_eq_of_lt hvi, add_zero]
        have hmod : ((eP i).1 * nV + (eV ⟨v, hv⟩).1) % nV = (eV ⟨v, hv⟩).1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvi]
        simp only [z, idxM, h1, h2, h3, hV0, ↓reduceDIte, hoff, hdiv, hmod, Fin.eta,
          Equiv.symm_apply_apply]
    have hevalDr : ∀ i v, (termDr S i v).eval z = (D : ℝ) * G.expectedPayoffFrom σ i v := by
      intro i v
      dsimp only [termDr]
      by_cases hv : v ∈ V_nt
      · simp only [hv, ↓reduceDIte]
        by_cases hcan : canReachGraph (adjOf S) G.terminals (Fintype.card V) v
        · simp only [hcan, ↓reduceIte, Term.eval, hzR i v hv]; norm_cast
        · simp only [hcan, ↓reduceIte, Term.eval, Int.cast_zero]
          have hnot : ¬ CanReach (G.transitionMatrix σ) v G.terminals := fun h =>
            hcan ((hreach_iff v).mpr h)
          rw [G.expectedPayoffFrom_eq_expectedReward,
            expectedReward_eq_zero_of_not_canReach hP_stoch hnot, mul_zero]
      · simp only [hv, ↓reduceDIte, Term.eval]
        have ht : v ∈ G.terminals := by
          rw [G.mem_terminals, StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
          intro hne; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
        rw [hcPay v ht i, G.expectedPayoffFrom_terminal σ i ((G.mem_terminals v).mp ht)]
    have hevalDm : ∀ i v, (termDm i v).eval z = (D : ℝ) * G.mdpValueFrom σ i v := by
      intro i v
      dsimp only [termDm]
      by_cases hv : v ∈ V_nt
      · simp only [hv, ↓reduceDIte, Term.eval, hzM i v hv]; norm_cast
      · simp only [hv, ↓reduceDIte, Term.eval]
        have ht : v ∈ G.terminals := by
          rw [G.mem_terminals, StochasticGame.isTerminal_iff, ← Finset.not_nonempty_iff_eq_empty]
          intro hne; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
        rw [hcPay v ht i, (G.mdpValueFrom_bellman σ i).2.2.1 v ht]
    refine ⟨z, (mem_formulaOrList z _).mpr ⟨formulaForSupport S,
      List.mem_map.mpr ⟨S, Finset.mem_toList.mpr (Finset.mem_powerset.mpr hS_sub), rfl⟩,
      (mem_formulaAndList z _).mpr ?_⟩⟩
    intro χ hχ
    simp only [List.mem_append] at hχ
    rcases hχ with ((((((h | h) | h) | h) | h) | h) | h)
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
      by_cases he : e ∈ E_pl
      · by_cases heS : e ∈ S
        · have hpos : 0 < G.transitionMatrix σ e.1 e.2 := (Finset.mem_filter.mp heS).2
          simp only [he, heS, ↓reduceDIte, ↓reduceIte, Formula.solutionSet, Set.mem_inter_iff]
          constructor
          · rw [mem_formulaPos]; simp [Term.eval, hzP e he, hpos]
          · simp only [Set.mem_ofPred_eq, termSub_eval, Term.eval, hzG e he, hzP e he,
              Int.cast_one, inv_mul_cancel₀ hpos.ne', sub_self]
        · have h0 : G.transitionMatrix σ e.1 e.2 = 0 := by
            have hnn := hP_stoch.nonneg e.1 e.2
            have hle : ¬ 0 < G.transitionMatrix σ e.1 e.2 := fun hp =>
              heS (Finset.mem_filter.mpr ⟨he, hp⟩)
            linarith
          simp only [he, heS, ↓reduceDIte, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq,
            Term.eval, hzP e he, h0]
      · simp [he, formulaTrue, Formula.solutionSet]
    · obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp h
      have hv : v ∈ V_nt := Finset.mem_toList.mp hvL
      have hne : (G.edges v).Nonempty := (Finset.mem_filter.mp hv).2
      by_cases ho : G.owner v ≠ none
      · simp only [ho, ne_eq, not_false_eq_true, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq,
          termSub_eval, termSumList_eval, List.map_map, Term.eval, Int.cast_one]
        have hsum_eq : ((G.edges v).toList.map (Term.eval z ∘ fun w =>
            if he : (v, w) ∈ E_pl then Term.var (idxP (v, w) he) else .const 0)).sum =
            ∑ w ∈ G.edges v, G.transitionMatrix σ v w := by
          rw [list_sum_map_toList]
          refine Finset.sum_congr rfl fun w hw => ?_
          have he : (v, w) ∈ E_pl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hw⟩
          simp only [Function.comp_apply, he, ↓reduceDIte, Term.eval, hzP (v, w) he]
        rw [hsum_eq]
        have h1 : ∑ w ∈ G.edges v, G.transitionMatrix σ v w = 1 := by
          rw [← hP_stoch.row_sum v, ← Finset.sum_subset (Finset.subset_univ (G.edges v))]
          intro w _ hw; exact G.transitionMatrix_eq_zero_of_not_mem σ hne hw
        linarith
      · simp [ho, formulaTrue, Formula.solutionSet]
    · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp h2
      have hv : v ∈ V_nt := Finset.mem_toList.mp hvL
      have hne : (G.edges v).Nonempty := (Finset.mem_filter.mp hv).2
      by_cases hcan : canReachGraph (adjOf S) G.terminals (Fintype.card V) v
      · have hbell := G.expectedPayoffFrom_nonterminal_eq_sum σ i hne
        by_cases hov : G.owner v = none
        · simp only [hcan, hov, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval,
            termSumList_eval, List.map_map, Term.eval, hevalDr]
          have hsum_eq : ((G.edges v).toList.map (Term.eval z ∘ fun w =>
              Term.mul (.const (cProb v w)) (termDr S i w))).sum =
              (D : ℝ) * (D : ℝ) * ∑ w ∈ G.edges v, G.transitionMatrix σ v w *
                G.expectedPayoffFrom σ i w := by
            rw [list_sum_map_toList, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw => ?_
            simp only [Function.comp_apply, Term.eval, hcProb v hov hne w hw, hevalDr,
              G.transitionMatrix_stochastic σ hne hov w]
            ring
          rw [hsum_eq, ← hbell]; push_cast; ring
        · simp only [hcan, hov, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval,
            termSumList_eval, List.map_map, hevalDr]
          have hsum_eq : ((G.edges v).toList.map (Term.eval z ∘ fun w =>
              if he : (v, w) ∈ E_pl then Term.mul (.var (idxP (v, w) he)) (termDr S i w)
              else .const 0)).sum =
              (D : ℝ) * ∑ w ∈ G.edges v, G.transitionMatrix σ v w *
                G.expectedPayoffFrom σ i w := by
            rw [list_sum_map_toList, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw => ?_
            have he : (v, w) ∈ E_pl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov, hw⟩
            simp only [Function.comp_apply, he, ↓reduceDIte, Term.eval, hzP (v, w) he, hevalDr]
            ring
          rw [hsum_eq, ← hbell]; ring
      · simp [hcan, formulaTrue, Formula.solutionSet]
    · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp h2
      rw [mem_formulaLe]; simp only [Term.eval, Int.cast_zero, hevalDm]
      exact mul_nonneg hD_real_pos.le ((G.mdpValueFrom_bellman σ i).2.1 v)
    · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨v, -, h3⟩ := List.mem_flatMap.mp h2
      by_cases hov : G.owner v = some i
      · simp only [hov, ↓reduceIte] at h3
        obtain ⟨w, hwL, rfl⟩ := List.mem_map.mp h3
        rw [mem_formulaLe, hevalDm, hevalDm]
        exact mul_le_mul_of_nonneg_left
          ((G.mdpValueFrom_bellman σ i).2.2.2.1 v hov w (Finset.mem_toList.mp hwL)) hD_real_pos.le
      · simp [hov] at h3
    · obtain ⟨i, -, h2⟩ := List.mem_flatMap.mp h
      obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp h2
      have hv : v ∈ V_nt := Finset.mem_toList.mp hvL
      have hne : (G.edges v).Nonempty := (Finset.mem_filter.mp hv).2
      by_cases hoi : G.owner v = some i
      · simp [hoi, formulaTrue, Formula.solutionSet]
      · have hbell := (G.mdpValueFrom_bellman σ i).2.2.2.2 v hoi hne
        by_cases hov : G.owner v = none
        · simp only [hov, show ¬ (none : Option Pl) = some i from by simp, ↓reduceIte,
            Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval, termSumList_eval, List.map_map,
            Term.eval, hevalDm]
          have hsum_eq : ((G.edges v).toList.map (Term.eval z ∘ fun w =>
              Term.mul (.const (cProb v w)) (termDm i w))).sum =
              (D : ℝ) * (D : ℝ) * ∑ w ∈ G.edges v, G.transitionMatrix σ v w *
                G.mdpValueFrom σ i w := by
            rw [list_sum_map_toList, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw => ?_
            simp only [Function.comp_apply, Term.eval, hcProb v hov hne w hw, hevalDm,
              G.transitionMatrix_stochastic σ hne hov w]
            ring
          rw [hsum_eq, ← hbell]; push_cast; ring
        · simp only [hoi, hov, ↓reduceIte, Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval,
            termSumList_eval, List.map_map, hevalDm]
          have hsum_eq : ((G.edges v).toList.map (Term.eval z ∘ fun w =>
              if he : (v, w) ∈ E_pl then Term.mul (.var (idxP (v, w) he)) (termDm i w)
              else .const 0)).sum =
              (D : ℝ) * ∑ w ∈ G.edges v, G.transitionMatrix σ v w * G.mdpValueFrom σ i w := by
            rw [list_sum_map_toList, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw => ?_
            have he : (v, w) ∈ E_pl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov, hw⟩
            simp only [Function.comp_apply, he, ↓reduceDIte, Term.eval, hzP (v, w) he, hevalDm]
            ring
          rw [hsum_eq, ← hbell]; ring
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
      simp only [Formula.solutionSet, Set.mem_inter_iff]
      have : Nonempty (G.Strategy i) := ⟨σ i⟩
      have hopt_le : G.mdpValueFrom σ i G.init ≤ G.expectedPayoffFrom σ i G.init := by
        rw [G.mdpValueFrom_eq_iSup]
        refine ciSup_le fun σ' => ?_
        simpa [G.expectedPayoff_eq_init] using hNE i σ'
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_formulaLe, hevalDm, hevalDr]
        exact mul_le_mul_of_nonneg_left hopt_le hD_real_pos.le
      · rw [mem_formulaLe]; simp only [Term.eval, hcX i, hevalDr]
        exact mul_le_mul_of_nonneg_left (by simpa [G.expectedPayoff_eq_init] using (hcon i).1)
          hD_real_pos.le
      · rw [mem_formulaLe]; simp only [Term.eval, hcY i, hevalDr]
        exact mul_le_mul_of_nonneg_left (by simpa [G.expectedPayoff_eq_init] using (hcon i).2)
          hD_real_pos.le

end Papers.arxiv_2508_15356
