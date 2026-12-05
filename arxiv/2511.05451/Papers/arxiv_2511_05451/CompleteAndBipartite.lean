module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liz Blum, Lily Brustkern, Rosetta Hawkins,
   Neil R. Nicholson, Ranjan Rohatgi, "Sign games on graphs", arXiv:2511.05451,
   https://arxiv.org/abs/2511.05451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05451.Game
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.VecNotation

import Papers.arxiv_2511_05451.Strategy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sign Game on Complete, Complete Bipartite, and Complete Tripartite Graphs

Formalizes Section 2.1 (`lem1`, `thm1`) and Section 2.3 (`bipartitelemma`, `bipartitetheorem`,
and the complete tripartite conjecture) of `arXiv:2511.05451`.

## Main declarations

- `Papers.arxiv_2511_05451.completeGraph_score`:
  score formula on `K_n` in terms of `+1` and `-1` vertex counts.
- `Papers.arxiv_2511_05451.completeGraph_outcome_n2_N`,
  `Papers.arxiv_2511_05451.completeGraph_outcome_n4_N`,
  `Papers.arxiv_2511_05451.completeGraph_outcome_otherwise`,
  `Papers.arxiv_2511_05451.completeGraph_outcome`:
  complete outcome classification for `K_n` (`n ≥ 2`).
- `Papers.arxiv_2511_05451.completeBipartiteGraph_score`:
  score formula `(2a - m)(2b - n)` on `K_{m,n}`.
- `Papers.arxiv_2511_05451.completeBipartiteGraph_outcome_odd`,
  `Papers.arxiv_2511_05451.completeBipartiteGraph_outcome_even`,
  `Papers.arxiv_2511_05451.completeBipartiteGraph_outcome`:
  complete outcome classification for `K_{m,n}`.
- `Papers.arxiv_2511_05451.TripartiteConjecture`,
  `Papers.arxiv_2511_05451.tripartiteConjecture_def`:
  open conjecture classifying the Sign Game on `K_{l,m,n}` (`l, m, n ≥ 1`).

## Source correspondence

- `Sign_games_on_graphs_Nicholson_et_al.tex` lines 179-223 (`arXiv:2511.05451`):
  Section 2.1, Lemma and Theorem.
- `Sign_games_on_graphs_Nicholson_et_al.tex` lines 256-296 (`arXiv:2511.05451`):
  Section 2.3, Lemma, Theorem, and
  Conjecture (lines 287-293).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_05451

/-! ### 1. Partial-Assignment Score Helpers -/

section Helpers

private def optSignInt : Option Sign → ℤ
  | some s => s.toInt
  | none => 0

private lemma optSignInt_none : optSignInt none = 0 := rfl
private lemma optSignInt_some (s : Sign) : optSignInt (some s) = s.toInt := rfl

private lemma sum_optSignInt_updatePos {V : Type*} [Fintype V]
    (pos : V → Option Sign) {v : V} (hv : pos v = none) (s : Sign) :
    (∑ w : V, optSignInt (updatePos pos v s w)) = (∑ w : V, optSignInt (pos w)) + s.toInt := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun w ↦ optSignInt (updatePos pos v s w))
      (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ (fun w ↦ optSignInt (pos w)) (Finset.mem_univ v),
    updatePos_self, hv, optSignInt_some, optSignInt_none,
    Finset.sum_congr rfl fun w hw ↦ by rw [updatePos_of_ne pos (Finset.ne_of_mem_erase hw)]]
  ring

private lemma sum_optSignInt_emptyPos {V : Type*} [Fintype V] :
    (∑ w : V, optSignInt (emptyPos V w)) = 0 :=
  Finset.sum_eq_zero fun w _ ↦ by rw [emptyPos_apply, optSignInt_none]

private lemma sum_completeVal_eq_optSignInt {V : Type*} [Fintype V]
    {pos : V → Option Sign} (hFull : ∀ v, ∃ s, pos v = some s) :
    (∑ v : V, (completeVal pos v).toInt) = ∑ v : V, optSignInt (pos v) :=
  Finset.sum_congr rfl fun v _ ↦ by
    obtain ⟨s, hs⟩ := hFull v; rw [hs, completeVal_some pos hs, optSignInt_some]

private lemma exists_unassigned_of_card_pos {V : Type*} [Fintype V]
    {pos : V → Option Sign} (h : 0 < (unassignedFinset pos).card) : ∃ v, pos v = none := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h; exact ⟨v, (mem_unassignedFinset pos v).mp hv⟩

private lemma exists_unassigned_succ {V : Type*} [Fintype V] {pos : V → Option Sign} {k : ℕ}
    (h : (unassignedFinset pos).card = k + 1) : ∃ v, pos v = none :=
  exists_unassigned_of_card_pos (by rw [h]; omega)

private lemma full_of_card_unassigned_eq_zero {V : Type*} [Fintype V]
    {pos : V → Option Sign} (h : (unassignedFinset pos).card = 0) :
    ∀ v, ∃ s, pos v = some s := fun v ↦ by
  cases hp : pos v with
  | none => have := Finset.card_pos.mpr ⟨v, (mem_unassignedFinset pos v).mpr hp⟩; omega
  | some s => exact ⟨s, rfl⟩

private lemma card_sub_one {V : Type*} [Fintype V] {pos : V → Option Sign} {k : ℕ}
    (hk : (unassignedFinset pos).card = k + 1) {v : V} (hv : pos v = none) (s : Sign) :
    (unassignedFinset (updatePos pos v s)).card = k := by
  have := card_unassignedFinset_updatePos hv s; omega

private lemma sum_fin_toInt_eq {k : ℕ} (f : Fin k → Sign) :
    let a := (Finset.univ.filter fun v ↦ f v = .pos).card
    (∑ v : Fin k, (f v).toInt) = 2 * (a : ℤ) - (k : ℤ) := by
  have h1 : (∑ v : Fin k, (f v).toInt) =
      ∑ v : Fin k, ((if f v = .pos then (2 : ℤ) else 0) - 1) :=
    Finset.sum_congr rfl fun v _ ↦ by cases h : f v <;> simp
  rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring

end Helpers

/-! ### 2. Section 2.1: Complete Graphs -/

section CompleteGraphs

private lemma two_mul_choose_two_int (k : ℕ) :
    2 * (Nat.choose k 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih => push_cast [Nat.choose_succ_succ, Nat.choose_one_right]; linarith [ih]

private lemma two_mul_totalScore_completeGraph (n : ℕ) (val : Fin n → Sign) :
    2 * totalScore (SimpleGraph.completeGraph (Fin n)) val =
      (∑ v : Fin n, (val v).toInt) ^ 2 - (n : ℤ) := by
  classical
  have hterm : ∀ u v : Fin n, (if (SimpleGraph.completeGraph (Fin n)).Adj u v then
      (val u).toInt * (val v).toInt else 0) =
      (val u).toInt * (val v).toInt - if u = v then (1 : ℤ) else 0 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · simp [SimpleGraph.completeGraph_eq_top, huv]
  simp_rw [two_mul_totalScore, hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp [← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Score of a complete graph `K_n` in terms of the counts of `+1` and `-1` vertices. -/
theorem completeGraph_score (n : ℕ) (val : Fin n → Sign) :
    let a := (Finset.univ.filter fun v ↦ val v = .pos).card
    let b := (Finset.univ.filter fun v ↦ val v = .neg).card
    totalScore (SimpleGraph.completeGraph (Fin n)) val =
      (Nat.choose a 2 : ℤ) + (Nat.choose b 2 : ℤ) - (a : ℤ) * (b : ℤ) := by
  intro a b
  have hfilter : (Finset.univ.filter fun v : Fin n ↦ val v ≠ .pos) =
      Finset.univ.filter fun v : Fin n ↦ val v = .neg := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases val v <;> simp
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun v ↦ val v = .pos)
  rw [hfilter, Finset.card_univ, Fintype.card_fin] at hcard
  have haddZ : (a : ℤ) + (b : ℤ) = (n : ℤ) := by exact_mod_cast hcard
  have hsum : (∑ v : Fin n, (val v).toInt) = (a : ℤ) - (b : ℤ) := by
    rw [sum_fin_toInt_eq val]; linarith
  have h2 := two_mul_totalScore_completeGraph n val
  have ha := two_mul_choose_two_int a; have hb := two_mul_choose_two_int b
  rw [hsum] at h2; nlinarith

private lemma canForce_N_mirror_completeGraph {n : ℕ} :
    ∀ k : ℕ, ∀ pos : Fin n → Option Sign, (unassignedFinset pos).card = k →
      let S₀ : ℤ := ∑ v : Fin n, optSignInt (pos v)
      (Even k → CanForce (SimpleGraph.completeGraph (Fin n))
        (fun z ↦ 2 * z = S₀ ^ 2 - (n : ℤ)) .N .P pos) ∧
      (Odd k → CanForce (SimpleGraph.completeGraph (Fin n))
        (fun z ↦ ∃ d : Sign, 2 * z = (S₀ + d.toInt) ^ 2 - (n : ℤ)) .N .P pos) := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro pos hk S₀
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨fun _ ↦ CanForce.done (full_of_card_unassigned_eq_zero hk) ?_,
        fun ⟨m, hm⟩ ↦ by omega⟩
      rw [two_mul_totalScore_completeGraph,
        sum_completeVal_eq_optSignInt (full_of_card_unassigned_eq_zero hk)]
    · rcases eq_or_ne k 1 with rfl | hk1
      · refine ⟨fun ⟨m, hm⟩ ↦ by omega, fun _ ↦
          CanForce.oppTurn (exists_unassigned_of_card_pos (by omega)) fun v hv s ↦ ?_⟩
        have hFull := full_of_card_unassigned_eq_zero (card_sub_one hk hv s)
        refine CanForce.done hFull ⟨s, ?_⟩
        rw [two_mul_totalScore_completeGraph, sum_completeVal_eq_optSignInt hFull]
        exact congrArg (· ^ 2 - (n : ℤ)) (sum_optSignInt_updatePos pos hv s)
      · have hk2 : 2 ≤ k := by omega
        have hPair : ∀ {R : ℤ → Prop},
            (∀ pos₂ : Fin n → Option Sign, (unassignedFinset pos₂).card = k - 2 →
              (∑ x : Fin n, optSignInt (pos₂ x)) = S₀ →
              CanForce (SimpleGraph.completeGraph (Fin n)) R .N .P pos₂) →
            CanForce (SimpleGraph.completeGraph (Fin n)) R .N .P pos := fun hRec ↦ by
          refine CanForce.oppTurn (exists_unassigned_of_card_pos (by omega)) fun v hv s ↦ ?_
          have hu1 := card_sub_one (k := k - 2 + 1) (by omega) hv s
          obtain ⟨w, hw⟩ := exists_unassigned_succ hu1
          refine CanForce.myTurn w hw s.flip
            (hRec _ (card_sub_one (k := k - 2) (by omega) hw s.flip) ?_)
          rw [sum_optSignInt_updatePos _ hw s.flip, sum_optSignInt_updatePos pos hv s,
            Sign.toInt_flip]; ring
        exact ⟨fun ⟨m, _⟩ ↦ hPair fun _ hk' hS₂ ↦
            hS₂ ▸ (ih (k - 2) (by omega) _ hk').1 ⟨m - 1, by omega⟩,
          fun ⟨m, _⟩ ↦ hPair fun _ hk' hS₂ ↦
            hS₂ ▸ (ih (k - 2) (by omega) _ hk').2 ⟨m - 1, by omega⟩⟩

/-- On `K_2` with Player N moving first, Player P wins. -/
theorem completeGraph_outcome_n2_N :
    PlayerPWins (SimpleGraph.completeGraph (Fin 2)) .N := by
  classical
  rw [playerPWins_def]
  have h0 : (unassignedFinset (emptyPos (Fin 2))).card = 2 := by simp
  refine CanForce.oppTurn ⟨0, emptyPos_apply 0⟩ fun v₁ hv₁ s₁ ↦ ?_
  have hu1 := card_sub_one h0 hv₁ s₁
  obtain ⟨v₂, hv₂⟩ := exists_unassigned_succ hu1
  have hFull := full_of_card_unassigned_eq_zero (card_sub_one hu1 hv₂ s₁)
  refine CanForce.myTurn v₂ hv₂ s₁ (CanForce.done hFull ?_)
  have h2 := two_mul_totalScore_completeGraph 2
    (completeVal (updatePos (updatePos (emptyPos (Fin 2)) v₁ s₁) v₂ s₁))
  rw [sum_completeVal_eq_optSignInt hFull, sum_optSignInt_updatePos _ hv₂ s₁,
    sum_optSignInt_updatePos _ hv₁ s₁, sum_optSignInt_emptyPos] at h2
  cases s₁ <;> simp at h2 <;> linarith

/-- On `K_4` with Player N moving first, the Sign Game ends in a draw. -/
theorem completeGraph_outcome_n4_N :
    IsDraw (SimpleGraph.completeGraph (Fin 4)) .N := by
  classical
  rw [isDraw_def]
  have h0 : (unassignedFinset (emptyPos (Fin 4))).card = 4 := by simp
  constructor
  · refine CanForce.oppTurn ⟨0, emptyPos_apply 0⟩ fun v₁ hv₁ s₁ ↦ ?_
    have hu1 := card_sub_one h0 hv₁ s₁
    obtain ⟨v₂, hv₂⟩ := exists_unassigned_succ hu1
    have hu2 := card_sub_one hu1 hv₂ s₁
    refine CanForce.myTurn v₂ hv₂ s₁
      (CanForce.oppTurn (exists_unassigned_succ hu2) fun v₃ hv₃ s₃ ↦ ?_)
    have hu3 := card_sub_one hu2 hv₃ s₃
    obtain ⟨v₄, hv₄⟩ := exists_unassigned_succ hu3
    have hFull := full_of_card_unassigned_eq_zero (card_sub_one hu3 hv₄ s₁)
    refine CanForce.myTurn v₄ hv₄ s₁ (CanForce.done hFull ?_)
    have h2 := two_mul_totalScore_completeGraph 4 (completeVal (updatePos (updatePos
      (updatePos (updatePos (emptyPos (Fin 4)) v₁ s₁) v₂ s₁) v₃ s₃) v₄ s₁))
    rw [sum_completeVal_eq_optSignInt hFull, sum_optSignInt_updatePos _ hv₄ s₁,
      sum_optSignInt_updatePos _ hv₃ s₃, sum_optSignInt_updatePos _ hv₂ s₁,
      sum_optSignInt_updatePos _ hv₁ s₁, sum_optSignInt_emptyPos] at h2
    cases s₁ <;> cases s₃ <;> simp at h2 <;> linarith
  · have hv0 : emptyPos (Fin 4) 0 = none := emptyPos_apply 0
    refine CanForce.myTurn 0 hv0 .pos
      (((canForce_N_mirror_completeGraph 3 _ (card_sub_one h0 hv0 .pos)).2 ⟨1, rfl⟩).mono
        fun z ⟨d, hd⟩ ↦ ?_)
    rw [sum_optSignInt_updatePos _ hv0 .pos, sum_optSignInt_emptyPos] at hd
    cases d <;> simp at hd <;> omega

/-- On `K_n` (`n ≥ 2`), Player N wins in all cases except `(fp = .N, n = 2)` and
`(fp = .N, n = 4)`. -/
theorem completeGraph_outcome_otherwise (n : ℕ) (hn : 2 ≤ n) (fp : SignPlayer)
    (h : ¬ (fp = .N ∧ (n = 2 ∨ n = 4))) :
    PlayerNWins (SimpleGraph.completeGraph (Fin n)) fp := by
  classical
  rw [playerNWins_def]
  have hemp : (unassignedFinset (emptyPos (Fin n))).card = n := by simp
  cases fp with
  | P =>
    rcases Nat.even_or_odd n with hEven | hOdd
    · refine ((canForce_N_mirror_completeGraph n _ hemp).1 hEven).mono fun z hz ↦ ?_
      rw [sum_optSignInt_emptyPos] at hz; omega
    · refine ((canForce_N_mirror_completeGraph n _ hemp).2 hOdd).mono fun z ⟨d, hd⟩ ↦ ?_
      rw [sum_optSignInt_emptyPos] at hd
      have hn3 : 3 ≤ n := by obtain ⟨m, hm⟩ := hOdd; omega
      cases d <;> simp at hd <;> omega
  | N =>
    have hn24 : n ≠ 2 ∧ n ≠ 4 := ⟨fun heq ↦ h ⟨rfl, Or.inl heq⟩, fun heq ↦ h ⟨rfl, Or.inr heq⟩⟩
    let v₀ : Fin n := ⟨0, by omega⟩
    have hv0 : emptyPos (Fin n) v₀ = none := emptyPos_apply _
    have hu1 := card_sub_one (k := n - 1) (by omega) hv0 .pos
    have hsum1 : (∑ w : Fin n, optSignInt (updatePos (emptyPos (Fin n)) v₀ .pos w)) = 1 := by
      rw [sum_optSignInt_updatePos _ hv0 .pos, sum_optSignInt_emptyPos]; simp
    rcases Nat.even_or_odd n with hEven | hOdd
    · have hn6 : 6 ≤ n := by obtain ⟨m, hm⟩ := hEven; omega
      refine CanForce.myTurn v₀ hv0 .pos (((canForce_N_mirror_completeGraph (n - 1) _ hu1).2
          (by obtain ⟨m, hm⟩ := hEven; exact ⟨m - 1, by omega⟩)).mono fun z ⟨d, hd⟩ ↦ ?_)
      rw [hsum1] at hd; cases d <;> simp at hd <;> omega
    · have hn3 : 3 ≤ n := by obtain ⟨m, hm⟩ := hOdd; omega
      refine CanForce.myTurn v₀ hv0 .pos (((canForce_N_mirror_completeGraph (n - 1) _ hu1).1
          (by obtain ⟨m, hm⟩ := hOdd; exact ⟨m, by omega⟩)).mono fun z hz ↦ ?_)
      rw [hsum1] at hz; omega

/-- Outcome classification for the Sign Game on `K_n` (`n ≥ 2`). -/
theorem completeGraph_outcome (n : ℕ) (hn : 2 ≤ n) (fp : SignPlayer) :
    ((fp = .N ∧ n = 2) → PlayerPWins (SimpleGraph.completeGraph (Fin n)) fp) ∧
      ((fp = .N ∧ n = 4) → IsDraw (SimpleGraph.completeGraph (Fin n)) fp) ∧
      (¬ (fp = .N ∧ (n = 2 ∨ n = 4)) → PlayerNWins (SimpleGraph.completeGraph (Fin n)) fp) :=
  ⟨fun ⟨hfp, hn2⟩ ↦ hfp ▸ hn2 ▸ completeGraph_outcome_n2_N,
   fun ⟨hfp, hn4⟩ ↦ hfp ▸ hn4 ▸ completeGraph_outcome_n4_N,
   completeGraph_outcome_otherwise n hn fp⟩

end CompleteGraphs

/-! ### 3. Section 2.3: Complete Bipartite and Tripartite Graphs -/

section BipartiteAndTripartite

private lemma totalScore_completeBipartiteGraph_eq_mul {m n : ℕ} (val : Fin m ⊕ Fin n → Sign) :
    totalScore (completeBipartiteGraph (Fin m) (Fin n)) val =
      (∑ u : Fin m, (val (.inl u)).toInt) * (∑ w : Fin n, (val (.inr w)).toInt) := by
  classical
  have h2 : 2 * totalScore (completeBipartiteGraph (Fin m) (Fin n)) val =
      2 * ((∑ u : Fin m, (val (.inl u)).toInt) * (∑ w : Fin n, (val (.inr w)).toInt)) := by
    rw [two_mul_totalScore]
    simp only [Fintype.sum_sum_type, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
      Bool.false_eq_true, and_false, and_true, or_self, ↓reduceIte, Finset.sum_const_zero,
      Sum.isRight_inr, Sum.isLeft_inr, or_false, zero_add, or_true, add_zero]
    rw [Finset.sum_comm (f := fun x y ↦ (val (.inr x)).toInt * (val (.inl y)).toInt)]
    simp_rw [mul_comm (val (.inr _)).toInt (val (.inl _)).toInt, ← Finset.mul_sum,
      ← Finset.sum_mul]; ring
  linarith

/-- Score of a complete bipartite graph `K_{m,n}` in terms of the `+1` counts on each part. -/
theorem completeBipartiteGraph_score (m n : ℕ) (val : Fin m ⊕ Fin n → Sign) :
    let a := (Finset.univ.filter fun v : Fin m ↦ val (.inl v) = .pos).card
    let b := (Finset.univ.filter fun w : Fin n ↦ val (.inr w) = .pos).card
    totalScore (completeBipartiteGraph (Fin m) (Fin n)) val =
      (2 * (a : ℤ) - (m : ℤ)) * (2 * (b : ℤ) - (n : ℤ)) := by
  rw [totalScore_completeBipartiteGraph_eq_mul, sum_fin_toInt_eq, sum_fin_toInt_eq]

private def completeBipartiteGraphSwap (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by intro a b; cases a <;> cases b <;> simp [completeBipartiteGraph_adj]

private def leftPos {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign) : Fin m → Option Sign :=
  fun u ↦ pos (.inl u)

private def rightPos {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign) : Fin n → Option Sign :=
  fun w ↦ pos (.inr w)

private def swapPos {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign) : Fin n ⊕ Fin m → Option Sign :=
  Sum.elim (rightPos pos) (leftPos pos)

private lemma canForce_completeBipartite_swap {m n : ℕ} {R : ℤ → Prop}
    {p turn : SignPlayer} {pos : Fin m ⊕ Fin n → Option Sign}
    (h : CanForce (completeBipartiteGraph (Fin n) (Fin m)) R p turn (swapPos pos)) :
    CanForce (completeBipartiteGraph (Fin m) (Fin n)) R p turn pos := by
  let e : {x : Fin m ⊕ Fin n // pos x = none} ≃ {y : Fin n ⊕ Fin m // swapPos pos y = none} :=
    { toFun := fun ⟨x, _⟩ ↦ ⟨Equiv.sumComm _ _ x, by cases x <;> simpa [swapPos, leftPos, rightPos]⟩
      invFun := fun ⟨y, _⟩ ↦
        ⟨(Equiv.sumComm _ _).symm y, by cases y <;> simpa [swapPos, leftPos, rightPos]⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun ⟨y, _⟩ ↦ by cases y <;> rfl }
  refine CanForce.of_completionShift' 0 (fun z' hz' ↦ by simpa using hz') p turn e ?_ h
  intro val₁ val₂ h1 h2 hAgree
  rw [add_zero, totalScore_iso (completeBipartiteGraphSwap (Fin m) (Fin n)) val₂]
  refine totalScore_congr (completeBipartiteGraph (Fin m) (Fin n)) fun x ↦ ?_
  cases hx : pos x with
  | some s => rw [h1 x s hx]; cases x with
    | inl u => exact (h2 (.inr u) s (by simpa [swapPos, leftPos])).symm
    | inr w => exact (h2 (.inl w) s (by simpa [swapPos, rightPos])).symm
  | none => exact hAgree ⟨x, hx⟩

private lemma leftPos_empty (m n : ℕ) :
    leftPos (emptyPos (Fin m ⊕ Fin n)) = emptyPos (Fin m) := by ext u; simp [leftPos]
private lemma rightPos_empty (m n : ℕ) :
    rightPos (emptyPos (Fin m ⊕ Fin n)) = emptyPos (Fin n) := by ext w; simp [rightPos]
private lemma card_leftPos_empty (m n : ℕ) :
    (unassignedFinset (leftPos (emptyPos (Fin m ⊕ Fin n)))).card = m := by
  rw [leftPos_empty, unassignedFinset_emptyPos, Finset.card_univ, Fintype.card_fin]
private lemma card_rightPos_empty (m n : ℕ) :
    (unassignedFinset (rightPos (emptyPos (Fin m ⊕ Fin n)))).card = n := by
  rw [rightPos_empty, unassignedFinset_emptyPos, Finset.card_univ, Fintype.card_fin]
private lemma leftPos_update_inl {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign)
    (u : Fin m) (s : Sign) : leftPos (updatePos pos (.inl u) s) = updatePos (leftPos pos) u s := by
  ext x; by_cases h : x = u <;> simp [leftPos, h]
private lemma rightPos_update_inl {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign)
    (u : Fin m) (s : Sign) : rightPos (updatePos pos (.inl u) s) = rightPos pos := by
  ext y; simp [rightPos, updatePos_of_ne]
private lemma leftPos_update_inr {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign)
    (w : Fin n) (s : Sign) : leftPos (updatePos pos (.inr w) s) = leftPos pos := by
  ext x; simp [leftPos, updatePos_of_ne]
private lemma rightPos_update_inr {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign)
    (w : Fin n) (s : Sign) :
    rightPos (updatePos pos (.inr w) s) = updatePos (rightPos pos) w s := by
  ext y; by_cases h : y = w <;> simp [rightPos, h]
private lemma swapPos_update_inr {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign)
    (w : Fin n) (s : Sign) :
    swapPos (updatePos pos (.inr w) s) = updatePos (swapPos pos) (.inl w) s := by
  ext (y | x); · by_cases h : y = w <;> simp [swapPos, rightPos, h]
  · simp [swapPos, leftPos, updatePos_of_ne]
private lemma card_left_sub_one {m n : ℕ} {pos : Fin m ⊕ Fin n → Option Sign} {k : ℕ}
    (hk : (unassignedFinset (leftPos pos)).card = k + 1)
    {u : Fin m} (hu : pos (.inl u) = none) (s : Sign) :
    (unassignedFinset (leftPos (updatePos pos (.inl u) s))).card = k := by
  rw [leftPos_update_inl]; exact card_sub_one hk hu s
private lemma card_right_sub_one {m n : ℕ} {pos : Fin m ⊕ Fin n → Option Sign} {k : ℕ}
    (hk : (unassignedFinset (rightPos pos)).card = k + 1)
    {w : Fin n} (hw : pos (.inr w) = none) (s : Sign) :
    (unassignedFinset (rightPos (updatePos pos (.inr w) s))).card = k := by
  rw [rightPos_update_inr]; exact card_sub_one hk hw s
private lemma sum_leftPos_update_inl {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign)
    {u : Fin m} (hu : pos (.inl u) = none) (s : Sign) :
    (∑ x : Fin m, optSignInt (leftPos (updatePos pos (.inl u) s) x)) =
      (∑ x : Fin m, optSignInt (leftPos pos x)) + s.toInt := by
  rw [leftPos_update_inl]; exact sum_optSignInt_updatePos (leftPos pos) hu s
private lemma sum_rightPos_update_inr {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign)
    {w : Fin n} (hw : pos (.inr w) = none) (s : Sign) :
    (∑ y : Fin n, optSignInt (rightPos (updatePos pos (.inr w) s) y)) =
      (∑ y : Fin n, optSignInt (rightPos pos y)) + s.toInt := by
  rw [rightPos_update_inr]; exact sum_optSignInt_updatePos (rightPos pos) hw s

private lemma full_bipartite {m n : ℕ} {pos : Fin m ⊕ Fin n → Option Sign}
    (hL : (unassignedFinset (leftPos pos)).card = 0)
    (hR : (unassignedFinset (rightPos pos)).card = 0) : ∀ x, ∃ s, pos x = some s
  | .inl u => full_of_card_unassigned_eq_zero hL u
  | .inr w => full_of_card_unassigned_eq_zero hR w

private lemma totalScore_completeBipartite_of_full {m n : ℕ} {pos : Fin m ⊕ Fin n → Option Sign}
    (hL : (unassignedFinset (leftPos pos)).card = 0)
    (hR : (unassignedFinset (rightPos pos)).card = 0) :
    totalScore (completeBipartiteGraph (Fin m) (Fin n)) (completeVal pos) =
      (∑ u : Fin m, optSignInt (leftPos pos u)) * (∑ w : Fin n, optSignInt (rightPos pos w)) := by
  rw [totalScore_completeBipartiteGraph_eq_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · obtain ⟨s, hs⟩ := full_of_card_unassigned_eq_zero hL i
    rw [completeVal_some pos hs, hs, optSignInt_some]
  · obtain ⟨s, hs⟩ := full_of_card_unassigned_eq_zero hR i
    rw [completeVal_some pos hs, hs, optSignInt_some]

private lemma canForce_P_fullLeft_Kmn {m n : ℕ} :
    ∀ k : ℕ, ∀ pos : Fin m ⊕ Fin n → Option Sign,
      (unassignedFinset (leftPos pos)).card = 0 → (unassignedFinset (rightPos pos)).card = k →
      let sumL := ∑ u : Fin m, optSignInt (leftPos pos u)
      let sumR := ∑ w : Fin n, optSignInt (rightPos pos w)
      (Even k → CanForce (completeBipartiteGraph (Fin m) (Fin n))
        (fun z ↦ z = sumL * sumR) .P .N pos) ∧
      (Odd k → CanForce (completeBipartiteGraph (Fin m) (Fin n))
        (fun z ↦ ∃ d : Sign, z = sumL * (sumR + d.toInt)) .P .N pos) := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro pos hLfull hR sumL sumR
    have hLf := full_of_card_unassigned_eq_zero hLfull
    have hnoL : ∀ u : Fin m, pos (.inl u) ≠ none := fun u hu ↦ by
      obtain ⟨su, hsu⟩ := hLf u; exact absurd hu (by simp [leftPos] at hsu; simp [hsu])
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨fun _ ↦ CanForce.done (full_bipartite hLfull hR)
        (totalScore_completeBipartite_of_full hLfull hR), fun ⟨r, _⟩ ↦ by omega⟩
    · obtain ⟨w₀, hw₀⟩ := exists_unassigned_of_card_pos
        (by omega : 0 < (unassignedFinset (rightPos pos)).card)
      rcases eq_or_ne k 1 with rfl | hk1
      · refine ⟨fun ⟨r, _⟩ ↦ by omega, fun _ ↦ CanForce.oppTurn ⟨.inr w₀, hw₀⟩ ?_⟩
        rintro (u | w) hx s
        · exact absurd hx (hnoL u)
        · have hL1 : (unassignedFinset (leftPos (updatePos pos (.inr w) s))).card = 0 := by
            rw [leftPos_update_inr]; exact hLfull
          have hR1 := card_right_sub_one hR hx s
          refine CanForce.done (full_bipartite hL1 hR1) ⟨s, ?_⟩
          rw [totalScore_completeBipartite_of_full hL1 hR1, leftPos_update_inr,
            sum_rightPos_update_inr pos hx s]
      · have hPair : ∀ {R : ℤ → Prop}, (∀ pos₂ : Fin m ⊕ Fin n → Option Sign,
            (unassignedFinset (leftPos pos₂)).card = 0 →
            (unassignedFinset (rightPos pos₂)).card = k - 2 →
            (∑ u : Fin m, optSignInt (leftPos pos₂ u)) = sumL →
            (∑ y : Fin n, optSignInt (rightPos pos₂ y)) = sumR →
            CanForce (completeBipartiteGraph (Fin m) (Fin n)) R .P .N pos₂) →
            CanForce (completeBipartiteGraph (Fin m) (Fin n)) R .P .N pos := fun hRec ↦ by
          refine CanForce.oppTurn ⟨.inr w₀, hw₀⟩ ?_
          rintro (u | w) hx s
          · exact absurd hx (hnoL u)
          · have hr1 := card_right_sub_one (k := k - 2 + 1) (by omega) hx s
            obtain ⟨w', hw'⟩ := exists_unassigned_succ hr1
            have hL2 := (leftPos_update_inr (updatePos pos (.inr w) s) w' s.flip).trans
              (leftPos_update_inr pos w s)
            refine CanForce.myTurn (.inr w') hw' s.flip (hRec _ (by rw [hL2]; exact hLfull)
              (card_right_sub_one (k := k - 2) (by omega) hw' s.flip) (by rw [hL2]) ?_)
            rw [sum_rightPos_update_inr _ hw' s.flip, sum_rightPos_update_inr pos hx s,
              Sign.toInt_flip]; ring
        exact ⟨fun ⟨r, _⟩ ↦ hPair fun _ hL2 hR2 hSL hSR ↦ hSL ▸ hSR ▸
            (ih (k - 2) (by omega) _ hL2 hR2).1 ⟨r - 1, by omega⟩,
          fun ⟨r, _⟩ ↦ hPair fun _ hL2 hR2 hSL hSR ↦ hSL ▸ hSR ▸
            (ih (k - 2) (by omega) _ hL2 hR2).2 ⟨r - 1, by omega⟩⟩

private lemma canForce_P_fullRight_Kmn {m n : ℕ} (pos : Fin m ⊕ Fin n → Option Sign)
    (hRfull : (unassignedFinset (rightPos pos)).card = 0) :
    let sumL := ∑ u : Fin m, optSignInt (leftPos pos u)
    let sumR := ∑ w : Fin n, optSignInt (rightPos pos w)
    (Even (unassignedFinset (leftPos pos)).card →
      CanForce (completeBipartiteGraph (Fin m) (Fin n)) (fun z ↦ z = sumL * sumR) .P .N pos) ∧
    (Odd (unassignedFinset (leftPos pos)).card →
      CanForce (completeBipartiteGraph (Fin m) (Fin n))
        (fun z ↦ ∃ d : Sign, z = (sumL + d.toInt) * sumR) .P .N pos) := by
  intro sumL sumR
  have h := canForce_P_fullLeft_Kmn (unassignedFinset (leftPos pos)).card (swapPos pos) hRfull rfl
  refine ⟨fun hEven ↦ canForce_completeBipartite_swap ((h.1 hEven).mono fun z hz ↦ by
      change z = sumR * sumL at hz; rw [hz, mul_comm]),
    fun hOdd ↦ canForce_completeBipartite_swap ((h.2 hOdd).mono fun z ⟨d, hd⟩ ↦ ⟨d, by
      change z = sumR * (sumL + d.toInt) at hd; rw [hd, mul_comm]⟩)⟩

private lemma canForce_P_odd_odd_step_inl {k m n : ℕ}
    (ih : ∀ m' n' : ℕ, ∀ pos' : Fin m' ⊕ Fin n' → Option Sign,
      (unassignedFinset (leftPos pos')).card + (unassignedFinset (rightPos pos')).card = k - 2 →
      Odd (unassignedFinset (leftPos pos')).card → Odd (unassignedFinset (rightPos pos')).card →
      (∑ u : Fin m', optSignInt (leftPos pos' u)) = 0 →
      (∑ w : Fin n', optSignInt (rightPos pos' w)) = 0 →
      CanForce (completeBipartiteGraph (Fin m') (Fin n')) (· > 0) .P .N pos')
    (pos : Fin m ⊕ Fin n → Option Sign)
    (hk : (unassignedFinset (leftPos pos)).card + (unassignedFinset (rightPos pos)).card = k)
    (hLOdd : Odd (unassignedFinset (leftPos pos)).card)
    (hROdd : Odd (unassignedFinset (rightPos pos)).card)
    (hLsum : (∑ u : Fin m, optSignInt (leftPos pos u)) = 0)
    (hRsum : (∑ w : Fin n, optSignInt (rightPos pos w)) = 0)
    (u : Fin m) (hu : pos (.inl u) = none) (s : Sign) :
    CanForce (completeBipartiteGraph (Fin m) (Fin n)) (· > 0) .P .P
      (updatePos pos (.inl u) s) := by
  have hR1 := rightPos_update_inl pos u s
  rcases eq_or_ne (unassignedFinset (leftPos pos)).card 1 with hL1 | hLne1
  · have hLfull := card_left_sub_one hL1 hu s
    obtain ⟨w, hw⟩ := exists_unassigned_of_card_pos (by
      rw [hR1]; obtain ⟨r, _⟩ := hROdd; omega :
        0 < (unassignedFinset (rightPos (updatePos pos (.inl u) s))).card)
    have hL2 : (unassignedFinset (leftPos (updatePos (updatePos pos (.inl u) s)
        (.inr w) s))).card = 0 := by rw [leftPos_update_inr]; exact hLfull
    have hREven2 : Even (unassignedFinset (rightPos (updatePos (updatePos pos (.inl u) s)
        (.inr w) s))).card := by
      obtain ⟨r, _⟩ := hROdd
      exact ⟨r, by have := card_right_sub_one (k := 2 * r) (by rw [hR1]; omega) hw s; omega⟩
    refine CanForce.myTurn (.inr w) hw s
      (((canForce_P_fullLeft_Kmn _ _ hL2 rfl).1 hREven2).mono fun z hz ↦ ?_)
    rw [hz, leftPos_update_inr, sum_leftPos_update_inl pos hu s, hLsum, zero_add,
      sum_rightPos_update_inr _ hw s, hR1, hRsum, zero_add, Sign.toInt_mul_self]; omega
  · obtain ⟨r, _⟩ := hLOdd
    have hl1 := card_left_sub_one (k := 2 * r - 1 + 1) (by omega) hu s
    obtain ⟨u', hu'⟩ := exists_unassigned_succ hl1
    have hL2 := card_left_sub_one (k := 2 * r - 1) (by omega) hu' s.flip
    have hR2 := (rightPos_update_inl (updatePos pos (.inl u) s) u' s.flip).trans hR1
    refine CanForce.myTurn (.inl u') hu' s.flip (ih m n _ (by rw [hL2, hR2]; omega)
      (by rw [hL2]; exact ⟨r - 1, by omega⟩) (by rw [hR2]; exact hROdd)
      (by rw [sum_leftPos_update_inl _ hu' s.flip, sum_leftPos_update_inl pos hu s,
        hLsum, Sign.toInt_flip]; ring) (by rw [hR2]; exact hRsum))

private lemma canForce_P_odd_odd :
    ∀ k : ℕ, ∀ m n : ℕ, ∀ pos : Fin m ⊕ Fin n → Option Sign,
      (unassignedFinset (leftPos pos)).card + (unassignedFinset (rightPos pos)).card = k →
      Odd (unassignedFinset (leftPos pos)).card → Odd (unassignedFinset (rightPos pos)).card →
      (∑ u : Fin m, optSignInt (leftPos pos u)) = 0 →
      (∑ w : Fin n, optSignInt (rightPos pos w)) = 0 →
      CanForce (completeBipartiteGraph (Fin m) (Fin n)) (· > 0) .P .N pos := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m n pos hk hLOdd hROdd hLsum hRsum
    have ⟨r, hr⟩ := hLOdd
    obtain ⟨u₀, hu₀⟩ := exists_unassigned_succ hr
    refine CanForce.oppTurn ⟨.inl u₀, hu₀⟩ fun x hx s ↦ ?_
    have hk2 : 2 ≤ k := by obtain ⟨t, _⟩ := hROdd; omega
    cases x with
    | inl u =>
      exact canForce_P_odd_odd_step_inl (ih (k - 2) (by omega)) pos hk
        hLOdd hROdd hLsum hRsum u hx s
    | inr w =>
      refine canForce_completeBipartite_swap ?_
      rw [swapPos_update_inr]
      exact canForce_P_odd_odd_step_inl (ih (k - 2) (by omega)) (swapPos pos)
        (by change (unassignedFinset (rightPos pos)).card +
          (unassignedFinset (leftPos pos)).card = k; omega) hROdd hLOdd hRsum hLsum w hx s

private lemma canForce_bipartite_twist {m n : ℕ} {R : ℤ → Prop} {p turn : SignPlayer}
    (h : CanForce (completeBipartiteGraph (Fin m) (Fin n)) R p turn (emptyPos (Fin m ⊕ Fin n))) :
    CanForce (completeBipartiteGraph (Fin m) (Fin n)) (fun z ↦ R (-z))
      p.other turn.other (emptyPos (Fin m ⊕ Fin n)) :=
  CanForce.of_twist_empty (Sum.elim (fun _ ↦ .pos) (fun _ ↦ .neg)) (fun u v huv ↦ by
    cases u <;> cases v <;> simp [completeBipartiteGraph_adj] at huv ⊢) h

/-- On `K_{m,n}` with both `m` and `n` odd, Player 2 wins. -/
theorem completeBipartiteGraph_outcome_odd (m n : ℕ) (hm : Odd m) (hn : Odd n)
    (fp : SignPlayer) :
    Player2Wins (completeBipartiteGraph (Fin m) (Fin n)) fp := by
  have hP_N : CanForce (completeBipartiteGraph (Fin m) (Fin n)) (· > 0) .P .N
      (emptyPos (Fin m ⊕ Fin n)) :=
    canForce_P_odd_odd (m + n) m n (emptyPos (Fin m ⊕ Fin n))
      (by rw [card_leftPos_empty, card_rightPos_empty])
      (by rw [card_leftPos_empty]; exact hm) (by rw [card_rightPos_empty]; exact hn)
      (by rw [leftPos_empty]; exact sum_optSignInt_emptyPos)
      (by rw [rightPos_empty]; exact sum_optSignInt_emptyPos)
  cases fp with
  | N => simpa [player2Wins_N, playerPWins_def] using hP_N
  | P =>
    simp only [player2Wins_P, playerNWins_def]
    simpa [SignPlayer.other_P, SignPlayer.other_N] using
      (canForce_bipartite_twist hP_N).mono fun z hz ↦ by omega

private lemma canForce_P_ge_evenLeft {m n : ℕ} :
    ∀ k : ℕ, ∀ pos : Fin m ⊕ Fin n → Option Sign,
      (unassignedFinset (leftPos pos)).card + (unassignedFinset (rightPos pos)).card = k →
      Even (unassignedFinset (leftPos pos)).card →
      (∑ u : Fin m, optSignInt (leftPos pos u)) = 0 →
      CanForce (completeBipartiteGraph (Fin m) (Fin n)) (· ≥ 0) .P .N pos := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro pos hk hLEven hLsum
    rcases eq_or_ne k 0 with rfl | hk0
    · have hL0 : (unassignedFinset (leftPos pos)).card = 0 := by omega
      have hR0 : (unassignedFinset (rightPos pos)).card = 0 := by omega
      refine CanForce.done (full_bipartite hL0 hR0)
        (by rw [totalScore_completeBipartite_of_full hL0 hR0, hLsum, zero_mul])
    · have hne : ∃ x : Fin m ⊕ Fin n, pos x = none := by
        by_cases hLpos : 0 < (unassignedFinset (leftPos pos)).card
        · obtain ⟨u, hu⟩ := exists_unassigned_of_card_pos hLpos; exact ⟨.inl u, hu⟩
        · obtain ⟨w, hw⟩ := exists_unassigned_of_card_pos
            (by omega : 0 < (unassignedFinset (rightPos pos)).card); exact ⟨.inr w, hw⟩
      refine CanForce.oppTurn hne ?_
      rintro (u | w) hx s
      · have hLpos : 0 < (unassignedFinset (leftPos pos)).card :=
          Finset.card_pos.mpr ⟨u, (mem_unassignedFinset _ _).mpr hx⟩
        obtain ⟨r, _⟩ := hLEven
        have hl1 := card_left_sub_one (k := 2 * r - 2 + 1) (by omega) hx s
        obtain ⟨u', hu'⟩ := exists_unassigned_succ hl1
        have hL2 := card_left_sub_one (k := 2 * r - 2) (by omega) hu' s.flip
        have hR2 := (rightPos_update_inl (updatePos pos (.inl u) s) u' s.flip).trans
          (rightPos_update_inl pos u s)
        refine CanForce.myTurn (.inl u') hu' s.flip (ih (k - 2) (by omega) _
          (by rw [hL2, hR2]; omega) (by rw [hL2]; exact ⟨r - 1, by omega⟩) ?_)
        rw [sum_leftPos_update_inl _ hu' s.flip, sum_leftPos_update_inl pos hx s,
          hLsum, Sign.toInt_flip]; ring
      · have hRpos : 0 < (unassignedFinset (rightPos pos)).card :=
          Finset.card_pos.mpr ⟨w, (mem_unassignedFinset _ _).mpr hx⟩
        have hr1 := card_right_sub_one (k := (unassignedFinset (rightPos pos)).card - 1)
          (by omega) hx s
        have hL1 := leftPos_update_inr pos w s
        by_cases hRpos1 : 0 < (unassignedFinset (rightPos (updatePos pos (.inr w) s))).card
        · obtain ⟨w', hw'⟩ := exists_unassigned_of_card_pos hRpos1
          have hR2 := card_right_sub_one (k := (unassignedFinset (rightPos pos)).card - 2)
            (by omega) hw' .pos
          have hL2 := (leftPos_update_inr (updatePos pos (.inr w) s) w' .pos).trans hL1
          exact CanForce.myTurn (.inr w') hw' .pos (ih (k - 2) (by omega) _
            (by rw [hL2, hR2]; omega) (by rw [hL2]; exact hLEven) (by rw [hL2]; exact hLsum))
        · have hR0 : (unassignedFinset (rightPos (updatePos pos (.inr w) s))).card = 0 := by omega
          by_cases hLpos1 : 0 < (unassignedFinset (leftPos (updatePos pos (.inr w) s))).card
          · obtain ⟨u, hu⟩ := exists_unassigned_of_card_pos hLpos1
            let c : ℤ := ∑ y : Fin n, optSignInt (rightPos (updatePos pos (.inr w) s) y)
            let s_u : Sign := if 0 ≤ c then .pos else .neg
            have hR2 : (unassignedFinset (rightPos (updatePos (updatePos pos (.inr w) s)
                (.inl u) s_u))).card = 0 := by rw [rightPos_update_inl]; exact hR0
            have hLOdd2 : Odd (unassignedFinset (leftPos (updatePos (updatePos pos (.inr w) s)
                (.inl u) s_u))).card := by
              obtain ⟨r, _⟩ := hLEven
              have hLp : 0 < (unassignedFinset (leftPos pos)).card := hL1 ▸ hLpos1
              have := card_left_sub_one (k := 2 * r - 1) (by rw [hL1]; omega) hu s_u
              exact ⟨r - 1, by omega⟩
            refine CanForce.myTurn (.inl u) hu s_u
              (((canForce_P_fullRight_Kmn _ hR2).2 hLOdd2).mono fun z ⟨d, hd⟩ ↦ ?_)
            rw [sum_leftPos_update_inl _ hu s_u, hL1, hLsum, zero_add, rightPos_update_inl] at hd
            rw [hd]
            cases d <;> by_cases hc0 : 0 ≤ c <;> simp [s_u, hc0] <;> omega
          · have hL0 : (unassignedFinset (leftPos (updatePos pos (.inr w) s))).card = 0 := by omega
            refine CanForce.done (full_bipartite hL0 hR0)
              (by rw [totalScore_completeBipartite_of_full hL0 hR0, hL1, hLsum, zero_mul])

private lemma isDraw_completeBipartiteGraph_of_even_left (m n : ℕ) (hm : Even m)
    (fp : SignPlayer) :
    IsDraw (completeBipartiteGraph (Fin m) (Fin n)) fp := by
  have hLempty := card_leftPos_empty m n
  have hSLempty : (∑ u : Fin m, optSignInt (leftPos (emptyPos (Fin m ⊕ Fin n)) u)) = 0 := by
    rw [leftPos_empty]; exact sum_optSignInt_emptyPos
  have hP_N : CanForce (completeBipartiteGraph (Fin m) (Fin n)) (· ≥ 0) .P .N
      (emptyPos (Fin m ⊕ Fin n)) :=
    canForce_P_ge_evenLeft (m + n) _ (by rw [hLempty, card_rightPos_empty])
      (hLempty.symm ▸ hm) hSLempty
  have hP_P : CanForce (completeBipartiteGraph (Fin m) (Fin n)) (· ≥ 0) .P .P
      (emptyPos (Fin m ⊕ Fin n)) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rcases eq_or_ne m 0 with rfl | hm0
      · exact CanForce.done (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega)
          (by rw [totalScore_completeBipartiteGraph_eq_mul]; simp)
      · obtain ⟨k, _⟩ := hm
        let u₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
        have hu₀ : emptyPos (Fin m ⊕ Fin 0) (.inl u₀) = none := emptyPos_apply _
        have hR1 : (unassignedFinset (rightPos (updatePos (emptyPos (Fin m ⊕ Fin 0))
            (.inl u₀) .pos))).card = 0 := by rw [rightPos_update_inl, rightPos_empty]; simp
        have := card_left_sub_one (k := m - 1) (by rw [hLempty]; omega) hu₀ .pos
        refine CanForce.myTurn (.inl u₀) hu₀ .pos
          (((canForce_P_fullRight_Kmn _ hR1).2 ⟨k - 1, by omega⟩).mono fun z ⟨d, hd⟩ ↦ ?_)
        rw [hd, rightPos_update_inl, rightPos_empty, sum_optSignInt_emptyPos, mul_zero]
    · let w₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      have hw₀ : emptyPos (Fin m ⊕ Fin n) (.inr w₀) = none := emptyPos_apply _
      have hL1 := leftPos_update_inr (emptyPos (Fin m ⊕ Fin n)) w₀ .pos
      refine CanForce.myTurn (.inr w₀) hw₀ .pos (canForce_P_ge_evenLeft
        ((unassignedFinset (leftPos _)).card + (unassignedFinset (rightPos _)).card) _ rfl
        (by rw [hL1, hLempty]; exact hm) (by rw [hL1]; exact hSLempty))
  rw [isDraw_def]
  cases fp with
  | P => exact ⟨hP_P, by simpa [SignPlayer.other_P, SignPlayer.other_N] using
      (canForce_bipartite_twist hP_N).mono fun z hz ↦ by omega⟩
  | N => exact ⟨hP_N, by simpa [SignPlayer.other_P] using
      (canForce_bipartite_twist hP_P).mono fun z hz ↦ by omega⟩

/-- On `K_{m,n}` with at least one of `m` or `n` even, the Sign Game ends in a draw. -/
theorem completeBipartiteGraph_outcome_even (m n : ℕ) (h : Even m ∨ Even n) (fp : SignPlayer) :
    IsDraw (completeBipartiteGraph (Fin m) (Fin n)) fp := by
  rcases h with hm | hn
  · exact isDraw_completeBipartiteGraph_of_even_left m n hm fp
  · exact isDraw_of_iso (completeBipartiteGraphSwap (Fin m) (Fin n)) fp
      (isDraw_completeBipartiteGraph_of_even_left n m hn fp)

/-- Outcome classification for the Sign Game on `K_{m,n}`: Player 2 wins when both `m` and `n`
are odd, and the game ends in a draw when at least one of `m` or `n` is even. -/
theorem completeBipartiteGraph_outcome (m n : ℕ) (fp : SignPlayer) :
    ((Odd m ∧ Odd n) → Player2Wins (completeBipartiteGraph (Fin m) (Fin n)) fp) ∧
      ((Even m ∨ Even n) → IsDraw (completeBipartiteGraph (Fin m) (Fin n)) fp) :=
  ⟨fun ⟨hm, hn⟩ ↦ completeBipartiteGraph_outcome_odd m n hm hn fp,
   fun h ↦ completeBipartiteGraph_outcome_even m n h fp⟩

/-- Conjectured outcome classification for the Sign Game played on the complete tripartite graph
`K_{l,m,n}` (`l, m, n ≥ 1`): Player N wins when all parts are odd, Player 2 wins when exactly one
part is even, and the game is a draw when two or three parts are even. -/
def TripartiteConjecture : Prop :=
  ∀ (l m n : ℕ), 1 ≤ l → 1 ≤ m → 1 ≤ n → ∀ fp : SignPlayer,
    let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![l, m, n] i))
    ((Odd l ∧ Odd m ∧ Odd n) → PlayerNWins G fp) ∧
      (((Even l ∧ Odd m ∧ Odd n) ∨ (Odd l ∧ Even m ∧ Odd n) ∨
          (Odd l ∧ Odd m ∧ Even n)) → Player2Wins G fp) ∧
      (((Even l ∧ Even m) ∨ (Even l ∧ Even n) ∨ (Even m ∧ Even n)) → IsDraw G fp)

/-- Definitional unfolding lemma for `TripartiteConjecture`. -/
theorem tripartiteConjecture_def :
    TripartiteConjecture ↔
      ∀ (l m n : ℕ), 1 ≤ l → 1 ≤ m → 1 ≤ n → ∀ fp : SignPlayer,
        let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![l, m, n] i))
        ((Odd l ∧ Odd m ∧ Odd n) → PlayerNWins G fp) ∧
          (((Even l ∧ Odd m ∧ Odd n) ∨ (Odd l ∧ Even m ∧ Odd n) ∨
              (Odd l ∧ Odd m ∧ Even n)) → Player2Wins G fp) ∧
          (((Even l ∧ Even m) ∨ (Even l ∧ Even n) ∨ (Even m ∧ Even n)) → IsDraw G fp) :=
  Iff.rfl

end BipartiteAndTripartite

end Papers.arxiv_2511_05451
