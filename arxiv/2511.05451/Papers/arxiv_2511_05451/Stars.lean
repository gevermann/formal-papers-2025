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

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2511_05451.Game

import Papers.arxiv_2511_05451.Strategy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star Graphs and Disjoint Unions of Star Graphs (Section 2.2)

Formalizes Section 2.2 of `arXiv:2511.05451`: outcomes of the Sign Game on star graphs `S_n`
(`SimpleGraph.starGraph (0 : Fin (n + 1))`) and on finite disjoint unions of star graphs.

## Main declarations

- `Papers.arxiv_2511_05451.totalScore_starGraph`:
  closed-form score formula on `SimpleGraph.starGraph (0 : Fin (n + 1))`.
- `Papers.arxiv_2511_05451.starGraph_center_fixed_even`:
  when `n` is even and the center `0` is assigned, the second mover forces score `0`.
- `Papers.arxiv_2511_05451.starGraph_outcome`:
  Theorem 2.3: `S_n` is a draw for even `n` and a Player 2 win for odd `n`.
- `Papers.arxiv_2511_05451.starDisjointUnion_outcome`:
  Theorem 2.4: full three-case outcome classification for a disjoint union
  of star graphs.

## Source correspondence

- `Sign_games_on_graphs_Nicholson_et_al.tex` lines 225-255 (`arXiv:2511.05451`):
  Section 2.2, Theorem `\label{thm2}` (lines 231-238) and Theorem `\label{thmstars}`
  (lines 245-254).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_05451

/-! ### 1. Involution Pairing, Star Graph Score, and Bipartite Symmetry -/

section Helpers

private lemma sigma_ne_of_zero {ι : Type*} {f : ι → ℕ} {i j : ι} {u : Fin (f i + 1)}
    (hu0 : u ≠ 0) : (⟨j, 0⟩ : Σ k : ι, Fin (f k + 1)) ≠ ⟨i, u⟩ := by
  intro h; have h1 : j = i := congrArg Sigma.fst h; subst h1
  exact hu0 (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm

private lemma sigma_ne_of_ne {ι : Type*} {f : ι → ℕ} {i : ι} {u v : Fin (f i + 1)}
    (h : u ≠ v) : (⟨i, u⟩ : Σ k : ι, Fin (f k + 1)) ≠ ⟨i, v⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)

private lemma exists_finset_involution {α : Type*} (S : Finset α) (hEven : Even S.card) :
    ∃ τ : α → α, (∀ x, τ (τ x) = x) ∧
      (∀ x ∈ S, τ x ∈ S ∧ τ x ≠ x) ∧ (∀ x ∉ S, τ x = x) := by
  classical
  let e := S.equivFin
  let pair : Fin S.card → Fin S.card := fun i ↦
    ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1,
      by have := i.2; obtain ⟨k, hk⟩ := hEven; split_ifs <;> omega⟩
  have hpp : ∀ i, pair (pair i) = i := fun i ↦ Fin.ext (by dsimp [pair]; split_ifs <;> omega)
  have hpne : ∀ i, pair i ≠ i := fun i h ↦ by
    have hv := congrArg Fin.val h; dsimp [pair] at hv; split_ifs at hv <;> omega
  let τ : α → α := fun x ↦ if hx : x ∈ S then (e.symm (pair (e ⟨x, hx⟩))).1 else x
  refine ⟨τ, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ by simp [τ, hx]⟩
  · by_cases hx : x ∈ S
    · have hτx : τ x ∈ S := by simp only [τ, hx, ↓reduceDIte]; exact (e.symm _).2
      have hEq : (⟨τ x, hτx⟩ : S) = e.symm (pair (e ⟨x, hx⟩)) := Subtype.ext (by simp [τ, hx])
      simp only [τ, hτx, ↓reduceDIte, hEq, e.apply_symm_apply, hpp, e.symm_apply_apply]
    · simp [τ, hx]
  · refine ⟨by simp only [τ, hx, ↓reduceDIte]; exact (e.symm _).2, fun h ↦ hpne (e ⟨x, hx⟩) ?_⟩
    simp only [τ, hx, ↓reduceDIte] at h
    simpa using congrArg e (Subtype.ext h : e.symm (pair (e ⟨x, hx⟩)) = ⟨x, hx⟩)

private lemma sum_eq_zero_of_involution {α : Type*} (S : Finset α) (τ : α → α) (f : α → ℤ)
    (hττ : ∀ x, τ (τ x) = x) (hMem : ∀ x ∈ S, τ x ∈ S) (hNeg : ∀ x ∈ S, f (τ x) = -f x) :
    ∑ x ∈ S, f x = 0 := by
  classical
  have h1 : ∑ x ∈ S, f (τ x) = ∑ x ∈ S, f x := Finset.sum_bij (fun x _ ↦ τ x) hMem
    (fun _ _ _ _ hab ↦ by have := congrArg τ hab; simpa [hττ] using this)
    (fun b hb ↦ ⟨τ b, hMem b hb, hττ b⟩) (fun _ _ ↦ rfl)
  have h2 : ∑ x ∈ S, f (τ x) = - ∑ x ∈ S, f x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hNeg
  linarith

private lemma even_sum_of_even {α : Type*} (S : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ S, Even (f x)) : Even (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma even_card_union_stars {ι : Type*} [Fintype ι] (leaves : ι → ℕ)
    (hEvenCount : Even (Finset.univ.filter fun i : ι ↦ Even (leaves i)).card) :
    Even (∑ i : ι, (leaves i + 1)) := by
  classical
  let sE := Finset.univ.filter fun i : ι ↦ Even (leaves i)
  let sO := Finset.univ.filter fun i : ι ↦ ¬ Even (leaves i)
  rw [show ∑ i : ι, (leaves i + 1) = (∑ i ∈ sE, (leaves i + 1)) + ∑ i ∈ sO, (leaves i + 1) by
    simpa [sE, sO] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : ι ↦ Even (leaves i)) (fun i ↦ leaves i + 1)).symm]
  refine Even.add ?_ (even_sum_of_even sO _ fun i hi ↦ ?_)
  · rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    exact (even_sum_of_even sE leaves fun i hi ↦ (Finset.mem_filter.mp hi).2).add hEvenCount
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2; exact ⟨k + 1, by omega⟩

/-- Closed-form Sign Game score on the star graph `S_n`
(`SimpleGraph.starGraph (0 : Fin (n + 1))`): center's sign times sum of the `n` leaf signs. -/
theorem totalScore_starGraph {n : ℕ} (val : Fin (n + 1) → Sign) :
    totalScore (SimpleGraph.starGraph (0 : Fin (n + 1))) val =
      (val 0).toInt * ∑ v ∈ Finset.univ.erase 0, (val v).toInt := by
  classical
  suffices h2 : 2 * totalScore (SimpleGraph.starGraph (0 : Fin (n + 1))) val =
      2 * ((val 0).toInt * ∑ v ∈ Finset.univ.erase 0, (val v).toInt) by linarith
  rw [two_mul_totalScore,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  have hZero : (∑ v : Fin (n + 1), if (SimpleGraph.starGraph (0 : Fin (n + 1))).Adj 0 v
      then (val 0).toInt * (val v).toInt else 0) =
      (val 0).toInt * ∑ v ∈ Finset.univ.erase 0, (val v).toInt := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1))),
      Finset.mul_sum]
    simp only [SimpleGraph.starGraph_adj, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      zero_add]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1.symm]
  have hLeaf : (∑ u ∈ Finset.univ.erase (0 : Fin (n + 1)), ∑ v : Fin (n + 1),
      if (SimpleGraph.starGraph (0 : Fin (n + 1))).Adj u v
      then (val u).toInt * (val v).toInt else 0) =
      (val 0).toInt * ∑ v ∈ Finset.univ.erase 0, (val v).toInt := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_eq_single 0]
    · simp [SimpleGraph.starGraph_adj, (Finset.mem_erase.mp hu).1, mul_comm]
    · intro v _ hv0; simp [SimpleGraph.starGraph_adj, (Finset.mem_erase.mp hu).1, hv0]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  rw [hZero, hLeaf]; ring

private lemma isDraw_of_bipartite_P {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ε : V → Sign) (hε : ∀ u v, G.Adj u v → ε u ≠ ε v)
    (hP : ∀ turn : SignPlayer, CanForce G (· ≥ 0) .P turn (emptyPos V)) (fp : SignPlayer) :
    IsDraw G fp := by
  rw [isDraw_def]; have hTw := CanForce.of_twist_empty ε hε (hP fp.other)
  simp only [SignPlayer.other_P, SignPlayer.other_other] at hTw
  exact ⟨hP fp, hTw.mono fun z hz ↦ by omega⟩

private lemma player2Wins_of_bipartite_N {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ε : V → Sign) (hε : ∀ u v, G.Adj u v → ε u ≠ ε v) (hN : Player2Wins G .N) :
    ∀ fp : SignPlayer, Player2Wins G fp
  | .N => hN
  | .P => by
    rw [player2Wins_N, playerPWins_def] at hN; rw [player2Wins_P, playerNWins_def]
    have hTw := CanForce.of_twist_empty ε hε hN
    simp only [SignPlayer.other_P, SignPlayer.other_N] at hTw; exact hTw.mono fun z hz ↦ by omega

private lemma player1Wins_of_bipartite_P {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ε : V → Sign) (hε : ∀ u v, G.Adj u v → ε u ≠ ε v) (hP : Player1Wins G .P) :
    ∀ fp : SignPlayer, Player1Wins G fp
  | .P => hP
  | .N => by
    rw [player1Wins_P, playerPWins_def] at hP; rw [player1Wins_N, playerNWins_def]
    have hTw := CanForce.of_twist_empty ε hε hP
    simp only [SignPlayer.other_P] at hTw; exact hTw.mono fun z hz ↦ by omega

end Helpers

/-! ### 2. Star Graph Center-Fixed and Odd-Leaf Strategies -/

section StarHelpers

private lemma starGraph_pair_leaves {n : ℕ} {R : ℤ → Prop} (p : SignPlayer)
    {pos : Fin (n + 1) → Option Sign} (hEven : Even (unassignedFinset pos).card)
    (hWin : ∀ val : Fin (n + 1) → Sign, (∀ v t, pos v = some t → val v = t) →
      (∑ v ∈ unassignedFinset pos, (val v).toInt = 0) →
      R (totalScore (SimpleGraph.starGraph (0 : Fin (n + 1))) val)) :
    CanForce (SimpleGraph.starGraph (0 : Fin (n + 1))) R p p.other pos := by
  classical
  obtain ⟨τ, hττ, hMem, _⟩ := exists_finset_involution (unassignedFinset pos) hEven
  refine CanForce.of_involution τ (fun _ s ↦ s.flip) hττ (fun _ s ↦ Sign.flip_flip s) ?_ ?_
  · intro v hv; have hv' := (mem_unassignedFinset pos v).mpr hv
    exact ⟨(mem_unassignedFinset pos (τ v)).mp (hMem v hv').1, (hMem v hv').2⟩
  · intro val hExt hPair; refine hWin val hExt (sum_eq_zero_of_involution _ τ
      (fun v ↦ (val v).toInt) hττ (fun v hv ↦ (hMem v hv).1) fun v hv ↦ ?_)
    rw [hPair v ((mem_unassignedFinset pos v).mp hv), Sign.toInt_flip]

/-- When `n` is even and the center `0` of `S_n` is assigned sign `s`, either player can force
total score `0` when the opponent moves next. -/
theorem starGraph_center_fixed_even {n : ℕ} (hn : Even n) (s : Sign) (p : SignPlayer) :
    CanForce (SimpleGraph.starGraph (0 : Fin (n + 1))) (· = 0) p p.other
      (updatePos (emptyPos (Fin (n + 1))) 0 s) := by
  let pos := updatePos (emptyPos (Fin (n + 1))) 0 s
  have hUn : unassignedFinset pos = Finset.univ.erase 0 := by
    ext v; by_cases hv : v = 0 <;> simp [pos, mem_unassignedFinset, emptyPos_apply, hv]
  have hEven : Even (unassignedFinset pos).card := by
    rw [hUn, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simpa using hn
  exact starGraph_pair_leaves p hEven fun val _ hZero ↦ by
    rw [totalScore_starGraph, ← hUn, hZero, mul_zero]

private lemma starGraph_player2Wins_of_odd (n : ℕ) (hn : Odd n) (fp : SignPlayer) :
    Player2Wins (SimpleGraph.starGraph (0 : Fin (n + 1))) fp := by
  let ε : Fin (n + 1) → Sign := fun v ↦ if v = 0 then .pos else .neg
  have hε : ∀ u v, (SimpleGraph.starGraph (0 : Fin (n + 1))).Adj u v → ε u ≠ ε v := by
    intro u v hadj; rw [SimpleGraph.starGraph_adj] at hadj
    rcases hadj with ⟨huv, rfl | rfl⟩ <;> simp [ε, huv, huv.symm]
  refine player2Wins_of_bipartite_N ε hε ?_ fp; rw [player2Wins_N, playerPWins_def]
  refine CanForce.oppTurn ⟨0, emptyPos_apply 0⟩ fun v _ s ↦ ?_
  have hCard1 : (unassignedFinset (updatePos (emptyPos (Fin (n + 1))) v s)).card = n := by
    have h1 := card_unassignedFinset_updatePos (emptyPos_apply v) s
    rw [unassignedFinset_emptyPos, Finset.card_univ, Fintype.card_fin] at h1; omega
  have hFinish : ∀ {u : Fin (n + 1)} (hu0 : u ≠ 0) {pos₂ : Fin (n + 1) → Option Sign},
      pos₂ 0 = some s → pos₂ u = some s → (unassignedFinset pos₂).card + 1 = n →
      (∀ w, w ≠ 0 → w ≠ u → pos₂ w = none) →
      CanForce (SimpleGraph.starGraph (0 : Fin (n + 1))) (· > 0) .P .N pos₂ := by
    intro u hu0 pos₂ hc2 hu2 hCard2 hRest
    refine starGraph_pair_leaves .P (by obtain ⟨k, hk⟩ := hn; exact ⟨k, by omega⟩)
      fun val hExt hZero ↦ ?_
    have hUn : unassignedFinset pos₂ = (Finset.univ.erase 0).erase u := by
      ext w; by_cases hw0 : w = 0
      · subst hw0; simp [mem_unassignedFinset, hc2]
      · by_cases hwu : w = u <;> simp [mem_unassignedFinset, hw0, hwu, hu2, hRest]
    rw [totalScore_starGraph, ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩), ← hUn, hZero, add_zero,
      hExt 0 s hc2, hExt u s hu2, Sign.toInt_mul_self]; omega
  by_cases hv0 : v = 0
  · subst hv0
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 <
      (unassignedFinset (updatePos (emptyPos (Fin (n + 1))) 0 s)).card by
        obtain ⟨k, hk⟩ := hn; omega)
    have huNone := (mem_unassignedFinset _ u).mp hu
    have hu0 : u ≠ 0 := fun h ↦ by subst h; simp at huNone
    refine CanForce.myTurn u huNone s
      (hFinish hu0 (by rw [updatePos_of_ne _ hu0.symm, updatePos_self])
        (updatePos_self _ u s) (by simpa [hCard1] using card_unassignedFinset_updatePos huNone s)
        fun w hw0 hwu ↦ by rw [updatePos_of_ne _ hwu, updatePos_of_ne _ hw0, emptyPos_apply])
  · have h0none : updatePos (emptyPos (Fin (n + 1))) v s 0 = none := by
      rw [updatePos_of_ne _ (Ne.symm hv0), emptyPos_apply]
    refine CanForce.myTurn 0 h0none s
      (hFinish hv0 (updatePos_self _ 0 s) (by rw [updatePos_of_ne _ hv0, updatePos_self])
        (by simpa [hCard1] using card_unassignedFinset_updatePos h0none s)
        fun w hw0 hwv ↦ by rw [updatePos_of_ne _ hw0, updatePos_of_ne _ hwv, emptyPos_apply])

end StarHelpers

/-! ### 3. Disjoint Unions of Star Graphs and Main Section 2.2 Theorems -/

section MainTheorems

private def starUnionColoring {ι : Type*} (leaves : ι → ℕ)
    (x : Σ i : ι, Fin (leaves i + 1)) : Sign :=
  if x.2 = 0 then .pos else .neg

private lemma starUnionColoring_proper {ι : Type*} (leaves : ι → ℕ)
    (x y : Σ i : ι, Fin (leaves i + 1))
    (hadj : (SimpleGraph.disjointUnion fun i : ι ↦
      SimpleGraph.starGraph (0 : Fin (leaves i + 1))).Adj x y) :
    starUnionColoring leaves x ≠ starUnionColoring leaves y := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩; rcases hadj with ⟨hEq, hadj'⟩
  dsimp only at hEq hadj'; subst hEq; rw [SimpleGraph.starGraph_adj] at hadj'
  rcases hadj' with ⟨huv, rfl | rfl⟩ <;> simp [starUnionColoring, huv, huv.symm]

private def compLeafSum {ι : Type*} (leaves : ι → ℕ)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) (i : ι) : ℤ :=
  ∑ u ∈ Finset.univ.erase 0, match pos ⟨i, u⟩ with | some s => s.toInt | none => 0

private def compUnassignedLeaves {ι : Type*} (leaves : ι → ℕ)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) (i : ι) :
    Finset (Fin (leaves i + 1)) :=
  (Finset.univ.erase 0).filter fun u ↦ pos ⟨i, u⟩ = none

private def remCenters {ι : Type*} [Fintype ι] (leaves : ι → ℕ)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) : Finset ι :=
  Finset.univ.filter fun i ↦ pos ⟨i, 0⟩ = none

private lemma totalScore_starDisjointUnion {ι : Type*} [Fintype ι] (leaves : ι → ℕ)
    (val : (Σ i : ι, Fin (leaves i + 1)) → Sign) :
    totalScore (SimpleGraph.disjointUnion fun i : ι ↦
        SimpleGraph.starGraph (0 : Fin (leaves i + 1))) val =
      ∑ i : ι, (val ⟨i, 0⟩).toInt * ∑ u ∈ Finset.univ.erase 0, (val ⟨i, u⟩).toInt := by
  rw [totalScore_disjointUnion]
  exact Finset.sum_congr rfl fun i _ ↦ totalScore_starGraph (fun u ↦ val ⟨i, u⟩)

private lemma compLeafSum_update_ne {ι : Type*} (leaves : ι → ℕ)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) {i j : ι} {u : Fin (leaves i + 1)}
    (h : j ≠ i ∨ u = 0) (s : Sign) :
    compLeafSum leaves (updatePos pos ⟨i, u⟩ s) j = compLeafSum leaves pos j :=
  Finset.sum_congr rfl fun _ hw ↦ by
    rw [updatePos_of_ne pos]; rcases h with hji | rfl
    · exact fun heq ↦ hji (congrArg Sigma.fst heq)
    · exact (sigma_ne_of_zero (Finset.mem_erase.mp hw).1).symm

private lemma compLeafSum_update_leaf_self {ι : Type*} (leaves : ι → ℕ)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) {i : ι} {u : Fin (leaves i + 1)}
    (hu0 : u ≠ 0) (huNone : pos ⟨i, u⟩ = none) (s : Sign) :
    compLeafSum leaves (updatePos pos ⟨i, u⟩ s) i = compLeafSum leaves pos i + s.toInt := by
  classical
  unfold compLeafSum
  have huMem := Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩
  rw [← Finset.add_sum_erase _ _ huMem, ← Finset.add_sum_erase (Finset.univ.erase 0) _ huMem]
  have hRest : (∑ w ∈ (Finset.univ.erase 0).erase u,
      match updatePos pos ⟨i, u⟩ s ⟨i, w⟩ with | some t => t.toInt | none => 0) =
      ∑ w ∈ (Finset.univ.erase 0).erase u,
        match pos ⟨i, w⟩ with | some t => t.toInt | none => 0 :=
    Finset.sum_congr rfl fun _ hw ↦ by
      rw [updatePos_of_ne pos (sigma_ne_of_ne (Finset.mem_erase.mp hw).1)]
  rw [hRest, updatePos_self, huNone]; simp only; ring

private lemma compLeafSum_split {ι : Type*} (leaves : ι → ℕ)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) (i : ι)
    (val : (Σ i : ι, Fin (leaves i + 1)) → Sign) (hExt : ∀ x s, pos x = some s → val x = s) :
    ∑ u ∈ Finset.univ.erase 0, (val ⟨i, u⟩).toInt =
      (∑ u ∈ compUnassignedLeaves leaves pos i, (val ⟨i, u⟩).toInt) +
        compLeafSum leaves pos i := by
  classical
  have hSub : compUnassignedLeaves leaves pos i ⊆ Finset.univ.erase 0 := Finset.filter_subset _ _
  have hPoint : ∀ u ∈ Finset.univ.erase 0, (val ⟨i, u⟩).toInt =
      (if u ∈ compUnassignedLeaves leaves pos i then (val ⟨i, u⟩).toInt else 0) +
        match pos ⟨i, u⟩ with | some s => s.toInt | none => 0 := by
    intro u hu; by_cases hmem : u ∈ compUnassignedLeaves leaves pos i
    · simp [hmem, (Finset.mem_filter.mp hmem).2]
    · have hpn : pos ⟨i, u⟩ ≠ none := fun h ↦ hmem (Finset.mem_filter.mpr ⟨hu, h⟩)
      cases hpu : pos ⟨i, u⟩ with
      | none => exact absurd hpu hpn | some s => simp [hmem, hExt ⟨i, u⟩ s hpu]
  rw [Finset.sum_congr rfl hPoint, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSub]; rfl

private lemma unionLeafScore_update {ι : Type*} [Fintype ι] (leaves : ι → ℕ) (c : ι → Sign)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) {i : ι} {u : Fin (leaves i + 1)}
    (hu0 : u ≠ 0) (huNone : pos ⟨i, u⟩ = none) (s : Sign) :
    (∑ k : ι, (c k).toInt * compLeafSum leaves (updatePos pos ⟨i, u⟩ s) k) =
      (∑ k : ι, (c k).toInt * compLeafSum leaves pos k) + (c i).toInt * s.toInt := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hRest : (∑ k ∈ Finset.univ.erase i,
      (c k).toInt * compLeafSum leaves (updatePos pos ⟨i, u⟩ s) k) =
      ∑ k ∈ Finset.univ.erase i, (c k).toInt * compLeafSum leaves pos k :=
    Finset.sum_congr rfl fun _ hk ↦ by
      rw [compLeafSum_update_ne leaves pos (Or.inl (Finset.mem_erase.mp hk).1) s]
  rw [hRest, compLeafSum_update_leaf_self leaves pos hu0 huNone s]; ring

private lemma evenLeaves_allCentersAssigned {ι : Type*} [Fintype ι] (leaves : ι → ℕ)
    (c : ι → Sign) :
    ∀ m : ℕ, ∀ pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign,
      (unassignedFinset pos).card = m → (∀ i, pos ⟨i, 0⟩ = some (c i)) → Even m →
      CanForce (SimpleGraph.disjointUnion fun i : ι ↦
        SimpleGraph.starGraph (0 : Fin (leaves i + 1)))
        (· ≥ ∑ i : ι, (c i).toInt * compLeafSum leaves pos i) .P .P pos := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro pos hm hc hEven; by_cases hm0 : m = 0
    · subst hm0; have hEmpty : unassignedFinset pos = ∅ := Finset.card_eq_zero.mp hm
      refine CanForce.done (fun x ↦ match hpx : pos x with
        | none => absurd ((mem_unassignedFinset pos x).mpr hpx) (by simp [hEmpty])
        | some s => ⟨s, rfl⟩) ?_
      have hExt : ∀ x s, pos x = some s → completeVal pos x = s :=
        fun _ _ h ↦ completeVal_some _ h
      rw [totalScore_starDisjointUnion, Finset.sum_congr rfl fun i _ ↦ ?_]
      have hCompEmpty : compUnassignedLeaves leaves pos i = ∅ := by
        ext u; simp only [compUnassignedLeaves, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, hu⟩; exact absurd ((mem_unassignedFinset pos ⟨i, u⟩).mpr hu) (by simp [hEmpty])
      rw [hExt ⟨i, 0⟩ (c i) (hc i), compLeafSum_split leaves pos i (completeVal pos) hExt,
        hCompEmpty, Finset.sum_empty, zero_add]
    · have hm2 : 2 ≤ m := by obtain ⟨k, hk⟩ := hEven; omega
      obtain ⟨⟨i, u⟩, hxMem⟩ := Finset.card_pos.mp (show 0 < (unassignedFinset pos).card by omega)
      have hu : pos ⟨i, u⟩ = none := (mem_unassignedFinset pos ⟨i, u⟩).mp hxMem
      have hu0 : u ≠ 0 := fun h ↦ by subst h; simp [hc i] at hu
      refine CanForce.myTurn ⟨i, u⟩ hu (c i) ?_
      let pos₁ := updatePos pos ⟨i, u⟩ (c i)
      have h1 := card_unassignedFinset_updatePos hu (c i)
      change (unassignedFinset pos₁).card + 1 = (unassignedFinset pos).card at h1
      have hc1 : ∀ k, pos₁ ⟨k, 0⟩ = some (c k) := fun k ↦ by
        dsimp [pos₁]; rw [updatePos_of_ne pos (sigma_ne_of_zero hu0), hc k]
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (unassignedFinset pos₁).card by omega)
      refine CanForce.oppTurn ⟨y, (mem_unassignedFinset pos₁ y).mp hy⟩ fun ⟨j, v⟩ hy1 sy ↦ ?_
      have hv0 : v ≠ 0 := fun h ↦ by
        subst h; change pos₁ ⟨j, 0⟩ = none at hy1; simp [hc1 j] at hy1
      let pos₂ := updatePos pos₁ ⟨j, v⟩ sy
      have h2 := card_unassignedFinset_updatePos hy1 sy
      change (unassignedFinset pos₂).card + 1 = (unassignedFinset pos₁).card at h2
      have hc2 : ∀ k, pos₂ ⟨k, 0⟩ = some (c k) := fun k ↦ by
        dsimp [pos₂]; rw [updatePos_of_ne pos₁ (sigma_ne_of_zero hv0), hc1 k]
      have hBound : (∑ k : ι, (c k).toInt * compLeafSum leaves pos k) ≤
          ∑ k : ι, (c k).toInt * compLeafSum leaves pos₂ k := by
        rw [unionLeafScore_update leaves c pos₁ hv0 hy1 sy,
          unionLeafScore_update leaves c pos hu0 hu (c i), Sign.toInt_mul_self]
        have hle := (Sign.abs_toInt_le (c j) sy).1; linarith
      refine (ih (unassignedFinset pos₂).card (by omega) pos₂ rfl hc2 ?_).mono
        fun z hz ↦ le_trans hBound hz
      obtain ⟨k, hk⟩ := hEven; exact ⟨k - 1, by omega⟩

private lemma compUnassignedLeaves_update_ne {ι : Type*} (leaves : ι → ℕ)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) {i j : ι} {u : Fin (leaves i + 1)}
    (h : j ≠ i ∨ u = 0) (s : Sign) :
    compUnassignedLeaves leaves (updatePos pos ⟨i, u⟩ s) j =
      compUnassignedLeaves leaves pos j := by
  ext w; simp only [compUnassignedLeaves, Finset.mem_filter, Finset.mem_erase, ne_eq]
  exact and_congr_right fun ⟨hw0, _⟩ ↦ by
    rw [updatePos_of_ne pos]; rcases h with hji | rfl
    · exact fun heq ↦ hji (congrArg Sigma.fst heq)
    · exact (sigma_ne_of_zero hw0).symm

private lemma compUnassignedLeaves_update_leaf_self {ι : Type*} (leaves : ι → ℕ)
    (pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign) {i : ι} (u : Fin (leaves i + 1))
    (s : Sign) :
    compUnassignedLeaves leaves (updatePos pos ⟨i, u⟩ s) i =
      (compUnassignedLeaves leaves pos i).erase u := by
  ext w; simp only [compUnassignedLeaves, Finset.mem_erase, Finset.mem_filter, ne_eq]
  by_cases hwu : w = u
  · subst hwu; simp
  · rw [updatePos_of_ne pos (sigma_ne_of_ne hwu)]; simp [hwu]

private lemma evenLeaves_draw_aux {ι : Type*} [Fintype ι] (leaves : ι → ℕ) :
    ∀ m : ℕ, ∀ turn : SignPlayer, ∀ pos : (Σ i : ι, Fin (leaves i + 1)) → Option Sign,
      (unassignedFinset pos).card = m → (∀ i, Even (compUnassignedLeaves leaves pos i).card) →
      (∀ i, compLeafSum leaves pos i = 0) →
      CanForce (SimpleGraph.disjointUnion fun i : ι ↦
        SimpleGraph.starGraph (0 : Fin (leaves i + 1))) (· ≥ 0) .P turn pos := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro turn pos hm hEvenLeaves hZeroSum; cases turn with
    | P =>
      by_cases hRem : (remCenters leaves pos).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hRem
        have hi₀None : pos ⟨i₀, 0⟩ = none := (Finset.mem_filter.mp hi₀).2
        refine CanForce.myTurn ⟨i₀, 0⟩ hi₀None .pos ?_
        have h1 := card_unassignedFinset_updatePos hi₀None .pos
        exact ih _ (by omega) .N (updatePos pos ⟨i₀, 0⟩ .pos) rfl
          (fun j ↦ by rw [compUnassignedLeaves_update_ne _ _ (Or.inr rfl)]; exact hEvenLeaves j)
          (fun j ↦ by rw [compLeafSum_update_ne _ _ (Or.inr rfl)]; exact hZeroSum j)
      · choose c hc using fun i ↦ show ∃ c, pos ⟨i, 0⟩ = some c by
          cases hp0 : pos ⟨i, 0⟩ with
          | none => exact False.elim (hRem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp0⟩⟩)
          | some c => exact ⟨c, rfl⟩
        have hUnEq :
            unassignedFinset pos = Finset.univ.sigma (compUnassignedLeaves leaves pos) := by
          ext ⟨i, u⟩
          simp only [mem_unassignedFinset, Finset.mem_sigma, Finset.mem_univ, true_and,
            compUnassignedLeaves, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun hu ↦ ⟨⟨fun h ↦ by rw [h] at hu; simp [hc i] at hu, trivial⟩, hu⟩, (·.2)⟩
        have hEvenTot : Even m := by
          rw [← hm, hUnEq, Finset.card_sigma]
          exact even_sum_of_even Finset.univ _ fun i _ ↦ hEvenLeaves i
        have hScoreZero : (∑ i : ι, (c i).toInt * compLeafSum leaves pos i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hZeroSum i, mul_zero]
        have hCF := evenLeaves_allCentersAssigned leaves c m pos hm hc hEvenTot
        rwa [hScoreZero] at hCF
    | N =>
      by_cases hEvenC : Even (remCenters leaves pos).card
      · obtain ⟨σ, hσσ, hσMem, _⟩ := exists_finset_involution (remCenters leaves pos) hEvenC
        choose τL hτLτ hτLMem hτLOut using fun i : ι ↦
          exists_finset_involution (compUnassignedLeaves leaves pos i) (hEvenLeaves i)
        let τ : (Σ i : ι, Fin (leaves i + 1)) → (Σ i : ι, Fin (leaves i + 1)) :=
          fun x ↦ if x.2 = 0 then ⟨σ x.1, 0⟩ else ⟨x.1, τL x.1 x.2⟩
        let ρ : (Σ i : ι, Fin (leaves i + 1)) → Sign → Sign :=
          fun x s ↦ if x.2 = 0 then s else s.flip
        have hτL_ne0 : ∀ (i : ι) (u : Fin (leaves i + 1)), u ≠ 0 → τL i u ≠ 0 := fun i u hu0 ↦ by
          by_cases hm : u ∈ compUnassignedLeaves leaves pos i
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hτLMem i u hm).1).1).1
          · rw [hτLOut i u hm]; exact hu0
        have hττ : ∀ x, τ (τ x) = x := fun ⟨i, u⟩ ↦ by
          by_cases hu0 : u = 0
          · rw [hu0]; simp only [τ, ↓reduceIte]; rw [hσσ i]
          · simp [τ, hu0, hτL_ne0 i u hu0, hτLτ]
        have hρρ : ∀ x s, ρ (τ x) (ρ x s) = s := fun ⟨i, u⟩ s ↦ by
          by_cases hu0 : u = 0
          · subst hu0; simp [τ, ρ]
          · simp [τ, ρ, hu0, hτL_ne0 i u hu0]
        refine CanForce.of_involution τ ρ hττ hρρ ?_ ?_
        · rintro ⟨i, u⟩ hu; by_cases hu0 : u = 0
          · subst hu0; have hσ := hσMem i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩)
            refine ⟨by simp only [τ, ↓reduceIte]; exact (Finset.mem_filter.mp hσ.1).2, fun h ↦ ?_⟩
            simp only [τ, ↓reduceIte] at h; exact hσ.2 (congrArg Sigma.fst h)
          · have hτ := hτLMem i u
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩, hu⟩)
            refine ⟨by simp only [τ, hu0, ↓reduceIte]; exact (Finset.mem_filter.mp hτ.1).2,
              fun h ↦ ?_⟩
            simp only [τ, hu0, ↓reduceIte] at h; exact hτ.2 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        · intro val hExt hPair; rw [totalScore_starDisjointUnion]
          suffices hZ : (∑ i : ι, (val ⟨i, 0⟩).toInt *
              ∑ u ∈ Finset.univ.erase 0, (val ⟨i, u⟩).toInt) = 0 by omega
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [compLeafSum_split leaves pos i val hExt, hZeroSum i, add_zero,
            sum_eq_zero_of_involution _ (τL i) (fun u ↦ (val ⟨i, u⟩).toInt) (hτLτ i)
              (fun u hu ↦ (hτLMem i u hu).1) (fun u hu ↦ ?_), mul_zero]
          have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
          have hp := hPair ⟨i, u⟩ (Finset.mem_filter.mp hu).2
          simp only [τ, ρ, hu0, ↓reduceIte] at hp; rw [hp, Sign.toInt_flip]
      · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < (remCenters leaves pos).card from
          Nat.pos_of_ne_zero fun h0 ↦ hEvenC (h0 ▸ ⟨0, rfl⟩))
        refine CanForce.oppTurn ⟨⟨i₀, 0⟩, (Finset.mem_filter.mp hi₀).2⟩ fun ⟨i, u⟩ hx s ↦ ?_
        by_cases hu0 : u = 0
        · subst hu0; have h1 := card_unassignedFinset_updatePos hx s
          exact ih _ (by omega) .P (updatePos pos ⟨i, 0⟩ s) rfl
            (fun j ↦ by rw [compUnassignedLeaves_update_ne _ _ (Or.inr rfl)]; exact hEvenLeaves j)
            (fun j ↦ by rw [compLeafSum_update_ne _ _ (Or.inr rfl)]; exact hZeroSum j)
        · have huMem : u ∈ compUnassignedLeaves leaves pos i :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩, hx⟩
          obtain ⟨v, hv'⟩ := Finset.card_pos.mp
            (show 0 < ((compUnassignedLeaves leaves pos i).erase u).card by
              have := Finset.card_pos.mpr ⟨u, huMem⟩; obtain ⟨k, hk⟩ := hEvenLeaves i
              rw [Finset.card_erase_of_mem huMem]; omega)
          have ⟨hvu, hvMem⟩ := Finset.mem_erase.mp hv'
          have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hvMem).1).1
          let pos₁ := updatePos pos ⟨i, u⟩ s
          have hv1 : pos₁ ⟨i, v⟩ = none := by
            dsimp [pos₁]; rw [updatePos_of_ne pos (sigma_ne_of_ne hvu)]
            exact (Finset.mem_filter.mp hvMem).2
          refine CanForce.myTurn ⟨i, v⟩ hv1 s.flip ?_
          have h1 := card_unassignedFinset_updatePos hx s
          change (unassignedFinset pos₁).card + 1 = (unassignedFinset pos).card at h1
          have h2 := card_unassignedFinset_updatePos hv1 s.flip
          refine ih (unassignedFinset (updatePos pos₁ ⟨i, v⟩ s.flip)).card
            (by omega) .N (updatePos pos₁ ⟨i, v⟩ s.flip) rfl ?_ ?_
          · intro j; by_cases hji : j = i
            · subst hji; rw [compUnassignedLeaves_update_leaf_self,
                compUnassignedLeaves_update_leaf_self, Finset.card_erase_of_mem hv',
                Finset.card_erase_of_mem huMem]
              obtain ⟨k, hk⟩ := hEvenLeaves j; exact ⟨k - 1, by omega⟩
            · rw [compUnassignedLeaves_update_ne _ _ (Or.inl hji),
                compUnassignedLeaves_update_ne _ _ (Or.inl hji)]; exact hEvenLeaves j
          · intro j; by_cases hji : j = i
            · subst hji; rw [compLeafSum_update_leaf_self leaves pos₁ hv0 hv1 s.flip,
                compLeafSum_update_leaf_self leaves pos hu0 hx s, hZeroSum j, zero_add,
                Sign.toInt_flip]; ring
            · rw [compLeafSum_update_ne leaves pos₁ (Or.inl hji) s.flip,
                compLeafSum_update_ne leaves pos (Or.inl hji) s]; exact hZeroSum j

private lemma starDisjointUnion_draw {ι : Type*} [Fintype ι] (leaves : ι → ℕ)
    (hEven : ∀ i, Even (leaves i)) (fp : SignPlayer) :
    IsDraw (SimpleGraph.disjointUnion fun i : ι ↦
      SimpleGraph.starGraph (0 : Fin (leaves i + 1))) fp := by
  refine isDraw_of_bipartite_P (starUnionColoring leaves) (starUnionColoring_proper leaves) ?_ fp
  intro turn; refine evenLeaves_draw_aux leaves _ turn (emptyPos _) rfl (fun i ↦ ?_) fun i ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [emptyPos_apply]
  rw [show compUnassignedLeaves leaves (emptyPos _) i = Finset.univ.erase 0 from
    by ext u; simp [compUnassignedLeaves, emptyPos_apply],
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simpa using hEven i

private def starUnitIso (n : ℕ) :
    SimpleGraph.starGraph (0 : Fin (n + 1)) ≃g
      SimpleGraph.disjointUnion (fun _ : Unit ↦ SimpleGraph.starGraph (0 : Fin (n + 1))) where
  toFun u := ⟨(), u⟩
  invFun x := x.2
  left_inv _ := rfl
  right_inv := fun ⟨(), _⟩ ↦ rfl
  map_rel_iff' := fun {u v} ↦ by
    dsimp; exact SimpleGraph.disjointUnion_adj_mk_mk
      (fun _ : Unit ↦ SimpleGraph.starGraph (0 : Fin (n + 1))) () u v

/-- **Theorem 2.3**: on a star graph `S_n` (`n` leaves), the Sign Game is a draw
when `n` is even and a Player 2 win when `n` is odd. -/
theorem starGraph_outcome (n : ℕ) (fp : SignPlayer) :
    (Even n → IsDraw (SimpleGraph.starGraph (0 : Fin (n + 1))) fp) ∧
      (Odd n → Player2Wins (SimpleGraph.starGraph (0 : Fin (n + 1))) fp) :=
  ⟨fun hn ↦ isDraw_of_iso (starUnitIso n) fp
      (starDisjointUnion_draw (fun _ : Unit ↦ n) (fun _ ↦ hn) fp),
   fun hn ↦ starGraph_player2Wins_of_odd n hn fp⟩

private def starDisjointUnionSplitIso {ι : Type*} (leaves : ι → ℕ) :
    (SimpleGraph.disjointUnion fun i : ι ↦ SimpleGraph.starGraph (0 : Fin (leaves i + 1))) ≃g
      ((SimpleGraph.disjointUnion fun i : {i : ι // Even (leaves i)} ↦
          SimpleGraph.starGraph (0 : Fin (leaves i.1 + 1))) ⊕g
        (SimpleGraph.disjointUnion fun i : {i : ι // Odd (leaves i)} ↦
          SimpleGraph.starGraph (0 : Fin (leaves i.1 + 1)))) where
  toFun := fun ⟨i, u⟩ ↦
    if h : Even (leaves i) then .inl ⟨⟨i, h⟩, u⟩ else .inr ⟨⟨i, Nat.not_even_iff_odd.mp h⟩, u⟩
  invFun := Sum.elim (fun ⟨i, u⟩ ↦ ⟨i.1, u⟩) (fun ⟨i, u⟩ ↦ ⟨i.1, u⟩)
  left_inv := fun ⟨i, u⟩ ↦ by by_cases h : Even (leaves i) <;> simp [h]
  right_inv := by rintro (⟨⟨i, hi⟩, u⟩ | ⟨⟨i, hi⟩, u⟩) <;> simp [hi, Nat.not_even_iff_odd.mpr]
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩; dsimp
    by_cases hi : Even (leaves i) <;> by_cases hj : Even (leaves j)
    · simp only [hi, hj, ↓reduceDIte, SimpleGraph.sum_adj_inl, SimpleGraph.disjointUnion_adj]
      exact ⟨fun ⟨h, a⟩ ↦ by have h' := congrArg Subtype.val h; subst h'; exact ⟨rfl, a⟩,
        fun ⟨h, a⟩ ↦ by subst h; exact ⟨rfl, a⟩⟩
    · exact ⟨fun h ↦ by simp [hi, hj] at h,
        fun ⟨h, _⟩ ↦ by dsimp at h; subst h; exact False.elim (hj hi)⟩
    · exact ⟨fun h ↦ by simp [hi, hj] at h,
        fun ⟨h, _⟩ ↦ by dsimp at h; subst h; exact False.elim (hi hj)⟩
    · simp only [hi, hj, ↓reduceDIte, SimpleGraph.sum_adj_inr, SimpleGraph.disjointUnion_adj]
      exact ⟨fun ⟨h, a⟩ ↦ by have h' := congrArg Subtype.val h; subst h'; exact ⟨rfl, a⟩,
        fun ⟨h, a⟩ ↦ by subst h; exact ⟨rfl, a⟩⟩

private lemma starDisjointUnion_player2Wins {ι : Type*} [Fintype ι] (leaves : ι → ℕ)
    (hOdd : ∃ i, Odd (leaves i))
    (hEvenCount : Even (Finset.univ.filter fun i : ι ↦ Even (leaves i)).card)
    (fp : SignPlayer) :
    Player2Wins (SimpleGraph.disjointUnion fun i : ι ↦
      SimpleGraph.starGraph (0 : Fin (leaves i + 1))) fp := by
  classical
  refine player2Wins_of_bipartite_N (starUnionColoring leaves)
    (starUnionColoring_proper leaves) ?_ fp
  let ιEven := {i : ι // Even (leaves i)}; let ιOdd := {i : ι // Odd (leaves i)}
  let GEven := SimpleGraph.disjointUnion fun i : ιEven ↦
    SimpleGraph.starGraph (0 : Fin (leaves i.1 + 1))
  let GOdd := SimpleGraph.disjointUnion fun i : ιOdd ↦
    SimpleGraph.starGraph (0 : Fin (leaves i.1 + 1))
  have hDrawEven : CanForce GEven (· ≥ 0) .P .N (emptyPos _) :=
    ((isDraw_def _ _).mp (starDisjointUnion_draw (fun i : ιEven ↦ leaves i.1) (fun i ↦ i.2) .N)).1
  have hWinOdd : CanForce GOdd (· > 0) .P .N (emptyPos _) := by
    have : Nonempty ιOdd := ⟨⟨hOdd.choose, hOdd.choose_spec⟩⟩
    have hCF := CanForce.disjointUnion_even
      (fun i : ιOdd ↦ SimpleGraph.starGraph (0 : Fin (leaves i.1 + 1)))
      (fun _ z ↦ z > 0) (· > 0) .P
      (fun _ hf ↦ Finset.sum_pos (fun i _ ↦ hf i) Finset.univ_nonempty) (fun _ ↦ emptyPos _)
      (fun i ↦ by
        rw [unassignedFinset_emptyPos, Finset.card_univ, Fintype.card_fin]
        obtain ⟨k, hk⟩ := i.2; exact ⟨k + 1, by omega⟩)
      (fun i ↦ (playerPWins_def _ _).mp ((player2Wins_N _).mp
        (starGraph_player2Wins_of_odd (leaves i.1) i.2 .N)))
    have hEqEmpty : (fun x : Σ i : ιOdd, Fin (leaves i.1 + 1) ↦
        emptyPos (Fin (leaves x.1.1 + 1)) x.2) = emptyPos _ := by ext x; simp [emptyPos_apply]
    rwa [hEqEmpty] at hCF
  have hE1 : Even (unassignedFinset (emptyPos (Σ i : ιEven, Fin (leaves i.1 + 1)))).card := by
    rw [unassignedFinset_emptyPos, Finset.card_univ, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact even_card_union_stars (fun i : ιEven ↦ leaves i.1) (by
      simpa [ιEven, Finset.filter_true_of_mem (fun (i : ιEven) _ ↦ i.2), Fintype.card_subtype]
        using hEvenCount)
  have hE2 : Even (unassignedFinset (emptyPos (Σ i : ιOdd, Fin (leaves i.1 + 1)))).card := by
    rw [unassignedFinset_emptyPos, Finset.card_univ, Fintype.card_sigma]
    exact even_sum_of_even Finset.univ _ fun i _ ↦ by
      rw [Fintype.card_fin]; obtain ⟨k, hk⟩ := i.2; exact ⟨k + 1, by omega⟩
  have hSumCF := CanForce.disjointSum_even (G₁ := GEven) (G₂ := GOdd)
    (· ≥ 0) (· > 0) (· > 0) .P (fun z₁ z₂ h1 h2 ↦ by omega) hE1 hE2 hDrawEven hWinOdd
  rw [show Sum.elim (emptyPos (Σ i : ιEven, Fin (leaves i.1 + 1)))
      (emptyPos (Σ i : ιOdd, Fin (leaves i.1 + 1))) = emptyPos _ from
    by ext (x | x) <;> simp [emptyPos_apply]] at hSumCF
  exact player2Wins_of_iso (starDisjointUnionSplitIso leaves) .N
    ((player2Wins_N _).mpr ((playerPWins_def _ _).mpr hSumCF))

private def starDisjointUnionExtractIso {ι : Type*} [DecidableEq ι] (leaves : ι → ℕ) (i₀ : ι) :
    (SimpleGraph.disjointUnion fun i : ι ↦ SimpleGraph.starGraph (0 : Fin (leaves i + 1))) ≃g
      (SimpleGraph.starGraph (0 : Fin (leaves i₀ + 1)) ⊕g
        (SimpleGraph.disjointUnion fun i : {i : ι // i ≠ i₀} ↦
          SimpleGraph.starGraph (0 : Fin (leaves i.1 + 1)))) where
  toFun := fun ⟨i, u⟩ ↦ if h : i = i₀ then .inl (h ▸ u) else .inr ⟨⟨i, h⟩, u⟩
  invFun := Sum.elim (fun u ↦ ⟨i₀, u⟩) (fun ⟨i, u⟩ ↦ ⟨i.1, u⟩)
  left_inv := fun ⟨i, u⟩ ↦ by by_cases h : i = i₀ <;> first | (subst h; simp) | simp [h]
  right_inv := by rintro (u | ⟨⟨i, hi⟩, u⟩) <;> simp [*]
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩; dsimp
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi; subst hj; simp
    · exact ⟨fun h ↦ by simp [hi, hj] at h,
        fun ⟨h, _⟩ ↦ by dsimp at h; subst h; exact False.elim (hj hi)⟩
    · exact ⟨fun h ↦ by simp [hi, hj] at h,
        fun ⟨h, _⟩ ↦ by dsimp at h; subst h; exact False.elim (hi hj)⟩
    · simp only [hi, hj, ↓reduceDIte, SimpleGraph.sum_adj_inr, SimpleGraph.disjointUnion_adj]
      exact ⟨fun ⟨h, a⟩ ↦ by have h' := congrArg Subtype.val h; subst h'; exact ⟨rfl, a⟩,
        fun ⟨h, a⟩ ↦ by subst h; exact ⟨rfl, a⟩⟩

private lemma starDisjointUnion_player1Wins {ι : Type*} [Fintype ι] (leaves : ι → ℕ)
    (hOdd : ∃ i, Odd (leaves i))
    (hOddCount : Odd (Finset.univ.filter fun i : ι ↦ Even (leaves i)).card)
    (fp : SignPlayer) :
    Player1Wins (SimpleGraph.disjointUnion fun i : ι ↦
      SimpleGraph.starGraph (0 : Fin (leaves i + 1))) fp := by
  classical
  refine player1Wins_of_bipartite_P (starUnionColoring leaves)
    (starUnionColoring_proper leaves) ?_ fp
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 <
    (Finset.univ.filter fun i : ι ↦ Even (leaves i)).card by obtain ⟨k, hk⟩ := hOddCount; omega)
  have hi₀Even : Even (leaves i₀) := (Finset.mem_filter.mp hi₀).2
  let ιRest := {i : ι // i ≠ i₀}; let G₀ := SimpleGraph.starGraph (0 : Fin (leaves i₀ + 1))
  let GRest := SimpleGraph.disjointUnion fun i : ιRest ↦
    SimpleGraph.starGraph (0 : Fin (leaves i.1 + 1))
  have hOddRest : ∃ i : ιRest, Odd (leaves i.1) :=
    ⟨⟨hOdd.choose, fun h ↦ Nat.not_even_iff_odd.mpr hOdd.choose_spec (h ▸ hi₀Even)⟩,
      hOdd.choose_spec⟩
  have hEvenCountRest : Even (Finset.univ.filter fun i : ιRest ↦ Even (leaves i.1)).card := by
    have hBij : (Finset.univ.filter fun i : ιRest ↦ Even (leaves i.1)).card + 1 =
        (Finset.univ.filter fun i : ι ↦ Even (leaves i)).card := by
      rw [← Finset.card_erase_add_one hi₀]; congr 1
      exact Finset.card_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i.1, (Finset.mem_filter.mp hi).2⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ let ⟨hj0, hjE⟩ := Finset.mem_erase.mp hj
          ⟨⟨j, hj0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjE).2⟩,
            rfl⟩)
    obtain ⟨k, hk⟩ := hOddCount; exact ⟨k, by omega⟩
  have hWinRest : CanForce GRest (· > 0) .P .N (emptyPos _) :=
    (playerPWins_def _ _).mp ((player2Wins_N _).mp
      (starDisjointUnion_player2Wins (fun i : ιRest ↦ leaves i.1) hOddRest hEvenCountRest .N))
  have hStarZero : CanForce G₀ (· = 0) .P .N (updatePos (emptyPos _) 0 .pos) :=
    starGraph_center_fixed_even hi₀Even .pos .P
  have hE1 :
      Even (unassignedFinset (updatePos (emptyPos (Fin (leaves i₀ + 1))) 0 .pos)).card := by
    rw [unassignedFinset_updatePos, unassignedFinset_emptyPos,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simpa using hi₀Even
  have hE2 : Even (unassignedFinset (emptyPos (Σ i : ιRest, Fin (leaves i.1 + 1)))).card := by
    rw [unassignedFinset_emptyPos, Finset.card_univ, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact even_card_union_stars (fun i : ιRest ↦ leaves i.1) hEvenCountRest
  have hSumCF := CanForce.disjointSum_even (G₁ := G₀) (G₂ := GRest)
    (· = 0) (· > 0) (· > 0) .P (fun z₁ z₂ h1 h2 ↦ by omega) hE1 hE2 hStarZero hWinRest
  rw [show Sum.elim (updatePos (emptyPos (Fin (leaves i₀ + 1))) 0 .pos)
      (emptyPos (Σ i : ιRest, Fin (leaves i.1 + 1))) =
      updatePos (emptyPos _) (Sum.inl (0 : Fin (leaves i₀ + 1))) .pos from
    by ext (x | x) <;> simp [updatePos_apply]] at hSumCF
  exact player1Wins_of_iso (starDisjointUnionExtractIso leaves i₀) .P ((player1Wins_P _).mpr
    ((playerPWins_def _ _).mpr (CanForce.myTurn (Sum.inl (0 : Fin (leaves i₀ + 1)))
      (emptyPos_apply (Sum.inl 0)) .pos hSumCF)))

/-- **Theorem 2.4**: on a finite disjoint union of star graphs, the Sign Game
is a draw if every component has evenly many leaves; otherwise, Player 2 wins if the number of
even-leaf components is even, and Player 1 wins if it is odd. -/
theorem starDisjointUnion_outcome {ι : Type*} [Fintype ι]
    (leaves : ι → ℕ) (fp : SignPlayer) :
    ((∀ i, Even (leaves i)) →
      IsDraw (SimpleGraph.disjointUnion fun i : ι ↦
        SimpleGraph.starGraph (0 : Fin (leaves i + 1))) fp) ∧
    ((∃ i, Odd (leaves i)) →
      Even (Finset.univ.filter fun i : ι ↦ Even (leaves i)).card →
      Player2Wins (SimpleGraph.disjointUnion fun i : ι ↦
        SimpleGraph.starGraph (0 : Fin (leaves i + 1))) fp) ∧
    ((∃ i, Odd (leaves i)) →
      Odd (Finset.univ.filter fun i : ι ↦ Even (leaves i)).card →
      Player1Wins (SimpleGraph.disjointUnion fun i : ι ↦
        SimpleGraph.starGraph (0 : Fin (leaves i + 1))) fp) :=
  ⟨fun h ↦ starDisjointUnion_draw leaves h fp,
   fun h1 h2 ↦ starDisjointUnion_player2Wins leaves h1 h2 fp,
   fun h1 h2 ↦ starDisjointUnion_player1Wins leaves h1 h2 fp⟩

end MainTheorems

end Papers.arxiv_2511_05451
