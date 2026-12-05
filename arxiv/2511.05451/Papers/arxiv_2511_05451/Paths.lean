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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2511_05451.Game
public import Papers.arxiv_2511_05451.Strategy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Sign Game on Path Graphs (Section 2.4)

Formalizes Section 2.4 of `arXiv:2511.05451`: path-graph score formulas, SG-equivalence under
splitting at an interior degree-2 vertex, parity outcome classification for
`P_n` including the exact 1-point Player 2 margin when `n` is even, and the
`P_5` first-two-moves and symmetry-duality classification.

## Main declarations

- `Papers.arxiv_2511_05451.totalScore_pathGraph`:
  explicit edge-sum formula for `totalScore (SimpleGraph.pathGraph n) val`.
- `Papers.arxiv_2511_05451.pathGraph_split_sgEquiv`:
  Figure `\label{figpathSG}` SG-equivalence splitting `P_n` at an assigned interior vertex.
- `Papers.arxiv_2511_05451.pathGraph_odd_isDraw`,
  `Papers.arxiv_2511_05451.pathGraph_even_player2Wins`,
  `Papers.arxiv_2511_05451.pathGraph_even_player1_bound`,
  `Papers.arxiv_2511_05451.pathGraph_thm3`:
  Theorem `\label{thm3}` parity classification and 1-point margin on `P_n`.
- `Papers.arxiv_2511_05451.p5_first_two_moves`,
  `Papers.arxiv_2511_05451.p5Rev`, `Papers.arxiv_2511_05451.p5Flip`,
  `Papers.arxiv_2511_05451.P5Equiv`,
  `Papers.arxiv_2511_05451.p5_classification`:
  Lemma `\label{p5lemma}` Parts 1 and 2 on `P_5`.

## Source correspondence

- `Sign_games_on_graphs_Nicholson_et_al.tex` lines 297-410 (`arXiv:2511.05451`):
  Section 2.4 path graphs, Figure `\label{figpathSG}`, Theorem `\label{thm3}`, and Lemma
  `\label{p5lemma}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_05451

/-! ### 1. Path Graph Score Identities and Splitting -/

section PathScores

private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℤ) :
    ∑ i : Fin (2 * n), f i =
      ∑ j : Fin n, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Fin.sum_univ_castSucc (n := 2 * n + 1) f
    have h2 := Fin.sum_univ_castSucc (n := 2 * n) (fun i ↦ f i.castSucc)
    have hih := ih (fun i ↦ f i.castSucc.castSucc)
    have hcong : (∑ j : Fin n, (f (Fin.castSucc (Fin.castSucc (⟨2 * j.1,
          Nat.mul_lt_mul_of_pos_left j.2 (by decide)⟩ : Fin (2 * n)))) +
        f (Fin.castSucc (Fin.castSucc (⟨2 * j.1 + 1,
          by have := j.isLt; omega⟩ : Fin (2 * n)))))) =
        ∑ j : Fin n, (f ⟨2 * j.1, by have := j.isLt; omega⟩ +
          f ⟨2 * j.1 + 1, by have := j.isLt; omega⟩) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hl1 : (Fin.last (2 * n)).castSucc = ⟨2 * n, by omega⟩ := rfl
    have hl2 : Fin.last (2 * n + 1) = ⟨2 * n + 1, by omega⟩ := rfl
    change ∑ i : Fin (2 * n + 1 + 1), f i = _
    rw [h1, h2, hih, hcong, hl1, hl2, Fin.sum_univ_castSucc]
    have hl3 : (Fin.last n : Fin (n + 1)).1 = n := Fin.val_last n
    have hcast : ∀ j : Fin n, ((Fin.castSucc j : Fin (n + 1)).1) = j.1 := Fin.val_castSucc
    simp only [hl3, hcast]
    ring

/-- Explicit consecutive-edge sum formula for the total Sign Game score on `pathGraph n`. -/
theorem totalScore_pathGraph (n : ℕ) (val : Fin n → Sign) :
    totalScore (SimpleGraph.pathGraph n) val =
      ∑ k : Fin (n - 1), (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt := by
  have htwo : 2 * totalScore (SimpleGraph.pathGraph n) val =
      2 * ∑ k : Fin (n - 1),
        (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt := by
    rw [two_mul_totalScore]
    have hsplit : (∑ u : Fin n, ∑ v : Fin n,
        if (SimpleGraph.pathGraph n).Adj u v then (val u).toInt * (val v).toInt else 0) =
        2 * ∑ u : Fin n, ∑ v : Fin n,
          if u.1 + 1 = v.1 then (val u).toInt * (val v).toInt else 0 := by
      have h1 : ∀ u v : Fin n,
          (if (SimpleGraph.pathGraph n).Adj u v then (val u).toInt * (val v).toInt else 0) =
            (if u.1 + 1 = v.1 then (val u).toInt * (val v).toInt else 0) +
            (if v.1 + 1 = u.1 then (val u).toInt * (val v).toInt else 0) := by
        intro u v
        by_cases hadj : (SimpleGraph.pathGraph n).Adj u v
        · rcases SimpleGraph.pathGraph_adj.mp hadj with h | h
          · simp [hadj, h, show ¬ (v.1 + 1 = u.1) by omega]
          · simp [hadj, h, show ¬ (u.1 + 1 = v.1) by omega]
        · have hn := mt SimpleGraph.pathGraph_adj.mpr hadj; push Not at hn
          simp [hadj, hn.1, hn.2]
      simp_rw [h1, Finset.sum_add_distrib]
      have hcomm : (∑ u : Fin n, ∑ v : Fin n,
          if v.1 + 1 = u.1 then (val u).toInt * (val v).toInt else 0) =
          ∑ u : Fin n, ∑ v : Fin n,
            if u.1 + 1 = v.1 then (val u).toInt * (val v).toInt else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        rw [mul_comm]
      rw [hcomm, two_mul]
    rw [hsplit]
    congr 1
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ v : Fin (m + 1), if (Fin.last m).1 + 1 = v.1 then
          (val (Fin.last m)).toInt * (val v).toInt else 0) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          simp only [Fin.val_last] at h; omega
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k.succ]
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by simp [Fin.val_succ]))]; rfl
      · intro v _ hv; refine ite_eq_right_iff.mpr fun h ↦ False.elim (hv (Fin.ext ?_))
        simp only [Fin.val_castSucc] at h; simp [Fin.val_succ, ← h]
      · intro hk; exact absurd (Finset.mem_univ k.succ) hk
  linarith

private def pathGraphRevIso (n : ℕ) :
    SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toFun i := ⟨n - 1 - i.1, by omega⟩
  invFun i := ⟨n - 1 - i.1, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)
  map_rel_iff' := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]; dsimp; omega

private lemma totalScore_pathGraph_rev (n : ℕ) (val : Fin n → Sign) :
    totalScore (SimpleGraph.pathGraph n) (fun i ↦ val ⟨n - 1 - i.1, by omega⟩) =
      totalScore (SimpleGraph.pathGraph n) val :=
  (totalScore_iso (pathGraphRevIso n) val).symm

private lemma totalScore_pathGraph_succ' (m : ℕ) (val : Fin (m + 1) → Sign) :
    totalScore (SimpleGraph.pathGraph (m + 1)) val =
      ∑ k : Fin m, (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt := by
  rw [totalScore_pathGraph]
  rw [← Fin.sum_congr' (fun k : Fin m ↦
    (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt) (by omega : m + 1 - 1 = m)]
  refine Finset.sum_congr rfl fun k _ ↦ rfl

private lemma totalScore_pathGraph_succ (n : ℕ) (val : Fin (n + 2) → Sign) :
    totalScore (SimpleGraph.pathGraph (n + 2)) val =
      (val ⟨0, by omega⟩).toInt * (val ⟨1, by omega⟩).toInt +
        totalScore (SimpleGraph.pathGraph (n + 1)) (val ∘ Fin.succ) := by
  rw [totalScore_pathGraph_succ', totalScore_pathGraph_succ']
  have hs := Fin.sum_univ_succ (n := n)
    (fun k : Fin (n + 1) ↦ (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt)
  simp only [Function.comp_apply, Fin.val_zero, Fin.val_succ] at hs ⊢
  exact hs

private lemma totalScore_pathGraph_succ_succ (n : ℕ) (val : Fin (n + 3) → Sign) :
    totalScore (SimpleGraph.pathGraph (n + 3)) val =
      (val ⟨0, by omega⟩).toInt * (val ⟨1, by omega⟩).toInt +
      (val ⟨1, by omega⟩).toInt * (val ⟨2, by omega⟩).toInt +
        totalScore (SimpleGraph.pathGraph (n + 1)) (val ∘ Fin.succ ∘ Fin.succ) := by
  rw [totalScore_pathGraph_succ (n + 1) val, totalScore_pathGraph_succ n (val ∘ Fin.succ),
    ← add_assoc]
  exact congrArg₂ (· + ·) rfl rfl

/-- Figure `\label{figpathSG}`: `P_n` with an interior degree-2 vertex `i` (`0 < i < n - 1`)
assigned sign `s` is SG-equivalent to `P_{i+1} ⊕g P_{n-i}` with endpoint `i` of `P_{i+1}` and
endpoint `0` of `P_{n-i}` both assigned `s`. -/
theorem pathGraph_split_sgEquiv {n : ℕ} (i : Fin n) (hi0 : 0 < i.val) (hin : i.val + 1 < n)
    (s : Sign) :
    let pos₁ := updatePos (emptyPos (Fin (i.val + 1))) ⟨i.val, Nat.lt_succ_self _⟩ s
    let pos₂ := updatePos (emptyPos (Fin (n - i.val))) ⟨0, by omega⟩ s
    SGEquivalent (SimpleGraph.pathGraph n) (updatePos (emptyPos (Fin n)) i s)
      (SimpleGraph.pathGraph (i.val + 1) ⊕g SimpleGraph.pathGraph (n - i.val))
      (Sum.elim pos₁ pos₂) := by
  intro pos₁ pos₂
  let pos := updatePos (emptyPos (Fin n)) i s
  let toF : {v : Fin n // pos v = none} →
      {w : Fin (i.val + 1) ⊕ Fin (n - i.val) // Sum.elim pos₁ pos₂ w = none} :=
    fun ⟨v, hv⟩ ↦
      if hlt : v.val < i.val then
        let hne1 : (⟨v.val, by omega⟩ : Fin (i.val + 1)) ≠ ⟨i.val, Nat.lt_succ_self _⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        ⟨.inl ⟨v.val, by omega⟩, by simp [pos₁, updatePos_of_ne _ hne1]⟩
      else
        let hne : v ≠ i := fun h ↦ by subst h; simp [pos] at hv
        let hgt : i.val < v.val := by have : v.val ≠ i.val := fun h ↦ hne (Fin.ext h); omega
        let hne2 : (⟨v.val - i.val, by omega⟩ : Fin (n - i.val)) ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        ⟨.inr ⟨v.val - i.val, by omega⟩, by simp [pos₂, updatePos_of_ne _ hne2]⟩
  let invF : {w : Fin (i.val + 1) ⊕ Fin (n - i.val) // Sum.elim pos₁ pos₂ w = none} →
      {v : Fin n // pos v = none} :=
    fun ⟨w, hw⟩ ↦ match w with
      | .inl k => by
        have hne1 : k ≠ ⟨i.val, Nat.lt_succ_self _⟩ := fun h ↦ by subst h; simp [pos₁] at hw
        have := k.isLt; have : k.val ≠ i.val := fun h ↦ hne1 (Fin.ext h)
        have hne : (⟨k.val, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
        exact ⟨⟨k.val, by omega⟩, by simp [pos, updatePos_of_ne _ hne]⟩
      | .inr k => by
        have hne2 : k ≠ ⟨0, by omega⟩ := fun h ↦ by subst h; simp [pos₂] at hw
        have : k.val ≠ 0 := fun h ↦ hne2 (Fin.ext h)
        have hne : (⟨i.val + k.val, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
        exact ⟨⟨i.val + k.val, by omega⟩, by simp [pos, updatePos_of_ne _ hne]⟩
  let e : {v : Fin n // pos v = none} ≃
      {w : Fin (i.val + 1) ⊕ Fin (n - i.val) // Sum.elim pos₁ pos₂ w = none} :=
    { toFun := toF, invFun := invF
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by
        dsimp only [toF]
        split_ifs with hlt
        · rfl
        · have hne : v ≠ i := fun h ↦ by subst h; simp [pos] at hv
          have hvi : v.val ≠ i.val := fun h ↦ hne (Fin.ext h)
          exact Fin.ext (by dsimp [invF]; omega))
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
        cases w with
        | inl k =>
          have hne1 : k ≠ ⟨i.val, Nat.lt_succ_self _⟩ := fun h ↦ by subst h; simp [pos₁] at hw
          have := k.isLt; have : k.val ≠ i.val := fun h ↦ hne1 (Fin.ext h)
          dsimp [toF, invF]; split_ifs with hlt
          · rfl
          · omega
        | inr k =>
          have hne2 : k ≠ ⟨0, by omega⟩ := fun h ↦ by subst h; simp [pos₂] at hw
          have : k.val ≠ 0 := fun h ↦ hne2 (Fin.ext h)
          dsimp [toF, invF]; split_ifs with hlt
          · omega
          · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))) }
  refine sgEquivalent_of_completionEquiv e fun val₁ val₂ h1 h2 hAgree ↦ ?_
  have hv_i : val₁ i = s := h1 i s (updatePos_self _ i s)
  have hw_1 : val₂ (.inl ⟨i.val, Nat.lt_succ_self _⟩) = s := h2 _ s (updatePos_self _ _ s)
  have hw_2 : val₂ (.inr ⟨0, by omega⟩) = s := h2 _ s (updatePos_self _ _ s)
  have hL : ∀ k : Fin (i.val + 1),
      val₂ (.inl k) = if k.val < i.val then val₁ ⟨k.val, by omega⟩ else s := by
    intro k; by_cases hk : k.val < i.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      have hne1 : k ≠ ⟨i.val, Nat.lt_succ_self _⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hnone : pos₁ k = none := by simp [pos₁, updatePos_of_ne _ hne1]
      have ha := hAgree (e.symm ⟨.inl k, hnone⟩)
      rw [congrArg Subtype.val (e.apply_symm_apply ⟨.inl k, hnone⟩)] at ha; exact ha.symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      have := k.isLt
      rw [show k = ⟨i.val, Nat.lt_succ_self _⟩ from Fin.ext (by dsimp; omega), hw_1]
  have hR : ∀ k : Fin (n - i.val),
      val₂ (.inr k) = if k.val = 0 then s else val₁ ⟨i.val + k.val, by omega⟩ := by
    intro k; by_cases hk : k.val = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), show k = ⟨0, by omega⟩ from Fin.ext hk, hw_2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      have hne2 : k ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne hk
      have hnone : pos₂ k = none := by simp [pos₂, updatePos_of_ne _ hne2]
      have ha := hAgree (e.symm ⟨.inr k, hnone⟩)
      rw [congrArg Subtype.val (e.apply_symm_apply ⟨.inr k, hnone⟩)] at ha; exact ha.symm
  rw [totalScore_sum, totalScore_pathGraph, totalScore_pathGraph, totalScore_pathGraph]
  have hLen : i.val + (n - i.val - 1) = n - 1 := by omega
  rw [← Fin.sum_congr' (fun k : Fin (n - 1) ↦
      (val₁ ⟨k.1, by omega⟩).toInt * (val₁ ⟨k.1 + 1, by omega⟩).toInt) hLen, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk0 : (⟨(Fin.cast hLen (Fin.castAdd (n - i.val - 1) k)).1, by omega⟩ : Fin n) =
        ⟨k.1, by omega⟩ := Fin.ext rfl
    have hfk1 : (⟨(Fin.cast hLen (Fin.castAdd (n - i.val - 1) k)).1 + 1, by omega⟩ : Fin n) =
        ⟨k.1 + 1, by omega⟩ := Fin.ext rfl
    dsimp only [Function.comp_apply]; rw [hfk0, hfk1]
    have hL0 := hL ⟨k.1, by omega⟩; have hL1 := hL ⟨k.1 + 1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd k.2 h)] at hL0; rw [hL0, hL1]
    split_ifs with hlt
    · rfl
    · have hklt := k.isLt; dsimp at hlt
      rw [show (⟨k.1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega), hv_i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkt := k.isLt
    have hfk0 : (⟨(Fin.cast hLen (Fin.natAdd i.val k)).1, by omega⟩ : Fin n) =
        ⟨i.val + k.1, by omega⟩ := Fin.ext rfl
    have hfk1 : (⟨(Fin.cast hLen (Fin.natAdd i.val k)).1 + 1, by omega⟩ : Fin n) =
        ⟨i.val + (k.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp only [Function.comp_apply]; rw [hfk0, hfk1]
    have hR0 := hR ⟨k.1, by omega⟩; have hR1 := hR ⟨k.1 + 1, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)] at hR1; rw [hR0, hR1]
    split_ifs with hz
    · have hk0 : k.1 = 0 := hz
      rw [show (⟨i.val + k.1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega), hv_i]
    · rfl

end PathScores

/-! ### 2. Helper Reductions and Involution/Block-Pair Strategies -/

section Helpers

private lemma sgEquivalent_canForce_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {pos₁ : V₁ → Option Sign}
    {G₂ : SimpleGraph V₂} {pos₂ : V₂ → Option Sign}
    (h : SGEquivalent G₁ pos₁ G₂ pos₂) (p turn : SignPlayer) (R : ℤ → Prop) :
    CanForce G₁ R p turn pos₁ ↔ CanForce G₂ R p turn pos₂ := by
  cases p with
  | P => exact (sgEquivalent_def _ _ _ _).mp h turn R
  | N => exact h.canForce_N_iff turn R

private lemma canForce_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (e : V₁ ≃ V₂)
    (hScore : ∀ val₂ : V₂ → Sign, totalScore G₁ (val₂ ∘ e) = totalScore G₂ val₂)
    {R : ℤ → Prop} {p turn : SignPlayer} {pos₁ : V₁ → Option Sign} (pos₂ : V₂ → Option Sign)
    (hPos : ∀ v, pos₁ v = pos₂ (e v)) :
    CanForce G₂ R p turn pos₂ → CanForce G₁ R p turn pos₁ := by
  let eqv : {v : V₁ // pos₁ v = none} ≃ {w : V₂ // pos₂ w = none} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, (hPos v) ▸ hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by rw [hPos, e.apply_symm_apply]; exact hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
  refine CanForce.of_completionShift' 0 (fun z' hz' ↦ by simpa using hz') p turn eqv ?_
  intro val₁ val₂ h1 h2 hAgree
  rw [add_zero, ← hScore val₂]
  refine totalScore_congr G₁ fun v ↦ ?_
  cases hpv : pos₁ v with
  | some t => exact (h1 v t hpv).trans (h2 (e v) t ((hPos v).symm.trans hpv)).symm
  | none => exact hAgree ⟨v, hpv⟩

private lemma updatePos_sum_inl {V₁ V₂ : Type*} (p₁ : V₁ → Option Sign) (p₂ : V₂ → Option Sign)
    (v : V₁) (s : Sign) :
    updatePos (Sum.elim p₁ p₂) (.inl v) s = Sum.elim (updatePos p₁ v s) p₂ := by
  ext (u | u)
  · by_cases hu : u = v
    · subst hu; rw [Sum.elim_inl, updatePos_self, updatePos_self]
    · have hs : (Sum.inl u : V₁ ⊕ V₂) ≠ .inl v := fun h ↦ hu (Sum.inl.inj h)
      rw [Sum.elim_inl, updatePos_of_ne _ hs, updatePos_of_ne _ hu]; rfl
  · rw [Sum.elim_inr, updatePos_of_ne _ (by simp)]; rfl

private lemma updatePos_sum_inr {V₁ V₂ : Type*} (p₁ : V₁ → Option Sign) (p₂ : V₂ → Option Sign)
    (v : V₂) (s : Sign) :
    updatePos (Sum.elim p₁ p₂) (.inr v) s = Sum.elim p₁ (updatePos p₂ v s) := by
  ext (u | u)
  · rw [Sum.elim_inl, updatePos_of_ne _ (by simp)]; rfl
  · by_cases hu : u = v
    · subst hu; rw [Sum.elim_inr, updatePos_self, updatePos_self]
    · have hs : (Sum.inr u : V₁ ⊕ V₂) ≠ .inr v := fun h ↦ hu (Sum.inr.inj h)
      rw [Sum.elim_inr, updatePos_of_ne _ hs, updatePos_of_ne _ hu]; rfl

private lemma updatePos_rev_finCongr {m k : ℕ} (hm : 0 < m) (hmk : m + 1 = k) (s t : Sign)
    (j : Fin (m + 1)) :
    updatePos (updatePos (emptyPos (Fin (m + 1))) ⟨m, Nat.lt_succ_self m⟩ s)
        ⟨m - 1, by omega⟩ t j =
      updatePos (updatePos (emptyPos (Fin k)) ⟨0, by omega⟩ s) ⟨1, by omega⟩ t
        (finCongr hmk ((pathGraphRevIso (m + 1)).toEquiv j)) := by
  have h10k : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
  have hmn : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨m - 1, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  by_cases hj1 : j.1 = m
  · rw [show j = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext hj1]
    have hz : finCongr hmk ((pathGraphRevIso (m + 1)).toEquiv ⟨m, Nat.lt_succ_self m⟩) =
        ⟨0, by omega⟩ := Fin.ext (by dsimp [pathGraphRevIso]; omega)
    rw [hz, updatePos_of_ne _ hmn, updatePos_self, updatePos_of_ne _ h10k.symm, updatePos_self]
  · by_cases hj2 : j.1 = m - 1
    · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext hj2]
      have h1 : finCongr hmk ((pathGraphRevIso (m + 1)).toEquiv ⟨m - 1, by omega⟩) =
          ⟨1, by omega⟩ := Fin.ext (by dsimp [pathGraphRevIso]; omega)
      rw [h1, updatePos_self, updatePos_self]
    · have := j.isLt
      have ha : j ≠ ⟨m - 1, by omega⟩ := Fin.ne_of_val_ne hj2
      have hb : j ≠ ⟨m, Nat.lt_succ_self m⟩ := Fin.ne_of_val_ne hj1
      have hc : finCongr hmk ((pathGraphRevIso (m + 1)).toEquiv j) ≠ ⟨1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp [pathGraphRevIso]; omega)
      have hd : finCongr hmk ((pathGraphRevIso (m + 1)).toEquiv j) ≠ ⟨0, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp [pathGraphRevIso]; omega)
      rw [updatePos_of_ne _ ha, updatePos_of_ne _ hb,
        updatePos_of_ne _ hc, updatePos_of_ne _ hd, emptyPos_apply, emptyPos_apply]

private lemma updatePos_zero_finCongr {m k : ℕ} (hm : 0 < m) (hmk : m = k) (s : Sign)
    (w : Fin m) :
    updatePos (emptyPos (Fin m)) ⟨0, hm⟩ s w =
      updatePos (emptyPos (Fin k)) ⟨0, by omega⟩ s (finCongr hmk w) := by
  by_cases hw0 : w.1 = 0
  · rw [show w = ⟨0, hm⟩ from Fin.ext hw0]
    have hz : finCongr hmk ⟨0, hm⟩ = ⟨0, by omega⟩ := Fin.ext rfl
    rw [hz, updatePos_self, updatePos_self]
  · have hne : w ≠ ⟨0, hm⟩ := Fin.ne_of_val_ne hw0
    have hne' : finCongr hmk w ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    rw [updatePos_of_ne _ hne, updatePos_of_ne _ hne', emptyPos_apply, emptyPos_apply]

private lemma canForce_of_completionRel_aux {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    ∀ n : ℕ, ∀ (Rel : ℤ → ℤ → Prop) (R : ℤ → Prop) (p turn : SignPlayer)
      (pos₁ : V₁ → Option Sign) (pos₂ : V₂ → Option Sign),
      (unassignedFinset pos₁).card = n →
      ∀ e : {v : V₁ // pos₁ v = none} ≃ {w : V₂ // pos₂ w = none},
      (∀ (val₁ : V₁ → Sign) (val₂ : V₂ → Sign),
        (∀ v s, pos₁ v = some s → val₁ v = s) →
        (∀ w s, pos₂ w = some s → val₂ w = s) →
        (∀ u : {v : V₁ // pos₁ v = none}, val₁ u.1 = val₂ (e u).1) →
        Rel (totalScore G₁ val₁) (totalScore G₂ val₂)) →
      CanForce G₂ R p turn pos₂ →
      CanForce G₁ (fun z ↦ ∃ z', R z' ∧ Rel z z') p turn pos₁ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Rel R p turn pos₁ pos₂ hn e hScore h2
    by_cases hne₁ : ∃ v, pos₁ v = none
    · obtain ⟨v₀, hv₀⟩ := hne₁
      have hne₂ : ∃ w, pos₂ w = none := ⟨(e ⟨v₀, hv₀⟩).1, (e ⟨v₀, hv₀⟩).2⟩
      have hlt : ∀ {v : V₁} (hv : pos₁ v = none) (s : Sign),
          (unassignedFinset (updatePos pos₁ v s)).card < n := fun hv s ↦ by
        have := card_unassignedFinset_updatePos hv s; omega
      have hLift : ∀ (v : V₁) (hv : pos₁ v = none) (s : Sign),
          ∃ e' : {x : V₁ // updatePos pos₁ v s x = none} ≃
              {y : V₂ // updatePos pos₂ (e ⟨v, hv⟩).1 s y = none},
            ∀ (val₁ : V₁ → Sign) (val₂ : V₂ → Sign),
              (∀ x t, updatePos pos₁ v s x = some t → val₁ x = t) →
              (∀ y t, updatePos pos₂ (e ⟨v, hv⟩).1 s y = some t → val₂ y = t) →
              (∀ u : {x : V₁ // updatePos pos₁ v s x = none}, val₁ u.1 = val₂ (e' u).1) →
              Rel (totalScore G₁ val₁) (totalScore G₂ val₂) := by
        intro v hv s
        have hw : pos₂ (e ⟨v, hv⟩).1 = none := (e ⟨v, hv⟩).2
        refine ⟨⟨fun ⟨x, hx⟩ ↦ by
          have hxv : x ≠ v := fun h ↦ by subst h; simp at hx
          have hx1 : pos₁ x = none := by simpa [updatePos_of_ne pos₁ hxv] using hx
          have hyw : (e ⟨x, hx1⟩).1 ≠ (e ⟨v, hv⟩).1 := fun h ↦
            hxv (Subtype.ext_iff.mp (e.injective (Subtype.ext h)))
          exact ⟨(e ⟨x, hx1⟩).1, by rw [updatePos_of_ne pos₂ hyw]; exact (e ⟨x, hx1⟩).2⟩,
          fun ⟨y, hy⟩ ↦ by
          have hyw : y ≠ (e ⟨v, hv⟩).1 := fun h ↦ by rw [h, updatePos_self] at hy; cases hy
          have hy2 : pos₂ y = none := by rwa [updatePos_of_ne pos₂ hyw] at hy
          have hxv : (e.symm ⟨y, hy2⟩).1 ≠ v := fun h ↦ by
            have heq := congrArg e (Subtype.ext h : e.symm ⟨y, hy2⟩ = ⟨v, hv⟩)
            simp only [Equiv.apply_symm_apply] at heq; exact hyw (congrArg Subtype.val heq)
          exact ⟨(e.symm ⟨y, hy2⟩).1,
            by rw [updatePos_of_ne pos₁ hxv]; exact (e.symm ⟨y, hy2⟩).2⟩,
          fun ⟨x, _⟩ ↦ Subtype.ext (by
            change (e.symm ⟨(e ⟨x, _⟩).1, _⟩).1 = x
            rw [show (⟨(e ⟨x, _⟩).1, _⟩ : {w // pos₂ w = none}) = e ⟨x, _⟩ from rfl,
              e.symm_apply_apply]),
          fun ⟨y, _⟩ ↦ Subtype.ext (by
            change (e ⟨(e.symm ⟨y, _⟩).1, _⟩).1 = y
            rw [show (⟨(e.symm ⟨y, _⟩).1, _⟩ : {v // pos₁ v = none}) = e.symm ⟨y, _⟩ from rfl,
              e.apply_symm_apply])⟩,
          fun val₁ val₂ hExt₁ hExt₂ hAgree ↦ hScore val₁ val₂
            (fun x t hxt ↦ hExt₁ x t (by
              rw [updatePos_of_ne pos₁ (fun h ↦ by rw [h, hv] at hxt; cases hxt)]; exact hxt))
            (fun y t hyt ↦ hExt₂ y t (by
              rw [updatePos_of_ne pos₂ (fun h ↦ by rw [h, hw] at hyt; cases hyt)]; exact hyt))
            fun ⟨x, hx⟩ ↦ by
              by_cases hxv : x = v
              · subst hxv; exact (hExt₁ x s (updatePos_self pos₁ x s)).trans
                  (hExt₂ (e ⟨x, hv⟩).1 s (updatePos_self pos₂ (e ⟨x, hv⟩).1 s)).symm
              · exact hAgree ⟨x, by rw [updatePos_of_ne pos₁ hxv]; exact hx⟩⟩
      by_cases hturn : p = turn
      · rcases hturn with rfl
        obtain ⟨w, hw, s, hNext2⟩ := (canForce_myTurn_iff hne₂).mp h2
        let v := (e.symm ⟨w, hw⟩).1; have hv : pos₁ v = none := (e.symm ⟨w, hw⟩).2
        obtain ⟨e', hScore'⟩ := hLift v hv s
        have hvw : (e ⟨v, hv⟩).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
        rw [← hvw] at hNext2
        exact CanForce.myTurn v hv s (ih _ (hlt hv s) Rel R p p.other _ _ rfl e' hScore' hNext2)
      · have hturn' : p.other = turn := by
          cases p <;> cases turn <;> first | rfl | exact False.elim (hturn rfl)
        rcases hturn' with rfl
        have hNext2 := (canForce_oppTurn_iff hne₂).mp h2
        refine CanForce.oppTurn ⟨v₀, hv₀⟩ fun v hv s ↦ ?_
        obtain ⟨e', hScore'⟩ := hLift v hv s
        exact ih _ (hlt hv s) Rel R p p _ _ rfl e' hScore'
          (hNext2 (e ⟨v, hv⟩).1 (e ⟨v, hv⟩).2 s)
    · have hFull₁ : ∀ v, ∃ s, pos₁ v = some s := fun v ↦ by
        cases hpv : pos₁ v with
        | none => exact False.elim (hne₁ ⟨v, hpv⟩)
        | some s => exact ⟨s, rfl⟩
      have hFull₂ : ∀ w, ∃ s, pos₂ w = some s := fun w ↦ by
        cases hpw : pos₂ w with
        | none => exact False.elim (hne₁ ⟨(e.symm ⟨w, hpw⟩).1, (e.symm ⟨w, hpw⟩).2⟩)
        | some s => exact ⟨s, rfl⟩
      exact CanForce.done hFull₁ ⟨totalScore G₂ (completeVal pos₂),
        (canForce_done_iff hFull₂).mp h2, hScore _ _ (fun _ _ h ↦ completeVal_some _ h)
          (fun _ _ h ↦ completeVal_some _ h) fun ⟨v, hv⟩ ↦ by
            obtain ⟨s, hs⟩ := hFull₁ v; simp [hs] at hv⟩

private lemma canForce_of_completionRel {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {pos₁ : V₁ → Option Sign}
    {G₂ : SimpleGraph V₂} {pos₂ : V₂ → Option Sign}
    (Rel : ℤ → ℤ → Prop) {R₁ R₂ : ℤ → Prop}
    (hImp : ∀ z₁ z₂, R₂ z₂ → Rel z₁ z₂ → R₁ z₁) (p turn : SignPlayer)
    (e : {v : V₁ // pos₁ v = none} ≃ {w : V₂ // pos₂ w = none})
    (hScore : ∀ (val₁ : V₁ → Sign) (val₂ : V₂ → Sign),
      (∀ v s, pos₁ v = some s → val₁ v = s) →
      (∀ w s, pos₂ w = some s → val₂ w = s) →
      (∀ u : {v : V₁ // pos₁ v = none}, val₁ u.1 = val₂ (e u).1) →
      Rel (totalScore G₁ val₁) (totalScore G₂ val₂))
    (h2 : CanForce G₂ R₂ p turn pos₂) : CanForce G₁ R₁ p turn pos₁ :=
  (canForce_of_completionRel_aux (unassignedFinset pos₁).card
    Rel R₂ p turn pos₁ pos₂ rfl e hScore h2).mono
    fun _ ⟨z', hz', hRel⟩ ↦ hImp _ z' hz' hRel

private def matchSign (p : SignPlayer) (s : Sign) : Sign := if p = .P then s else s.flip

private lemma matchSign_idem (p : SignPlayer) (s : Sign) : matchSign p (matchSign p s) = s := by
  cases p <;> simp [matchSign]

private lemma toInt_mul_matchSign (p : SignPlayer) (s : Sign) :
    s.toInt * (matchSign p s).toInt = if p = .P then 1 else -1 := by
  cases p <;> cases s <;> decide

private lemma pair_score_bound (p : SignPlayer) (a b c : Sign)
    (h : b = matchSign p c ∨ b = matchSign p a) :
    if p = .P then 0 ≤ a.toInt * b.toInt + b.toInt * c.toInt
    else a.toInt * b.toInt + b.toInt * c.toInt ≤ 0 := by
  cases p <;> cases a <;> cases b <;> cases c <;> simp_all [matchSign]

/-- Theorem `\label{thm3}` (even case, Player 2 win): when `n ≥ 2` is even, Player 2 wins the
Sign Game on `P_n`. -/
theorem pathGraph_even_player2Wins {n : ℕ} (hn : 0 < n) (hEven : Even n) (fp : SignPlayer) :
    Player2Wins (SimpleGraph.pathGraph n) fp := by
  obtain ⟨k, hk⟩ := hEven
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * (m + 1) := ⟨k - 1, by omega⟩
  let τ : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) := fun v ↦
    have hv := v.isLt; ⟨if v.1 % 2 = 0 then v.1 + 1 else v.1 - 1, by split_ifs <;> omega⟩
  let ρ : Fin (2 * (m + 1)) → Sign → Sign := fun _ s ↦ matchSign fp.other s
  have hInv : ∀ v : Fin (2 * (m + 1)),
      emptyPos _ v = none → emptyPos _ (τ v) = none ∧ τ v ≠ v := fun v _ ↦ ⟨emptyPos_apply _,
    fun h ↦ by have hv := congrArg Fin.val h; dsimp [τ] at hv; split_ifs at hv <;> omega⟩
  rw [player2Wins_iff]
  suffices h : CanForce (SimpleGraph.pathGraph (2 * (m + 1)))
      (fun z ↦ if fp = .P then z < 0 else 0 < z) fp.other fp.other.other
      (emptyPos (Fin (2 * (m + 1)))) by
    simpa [SignPlayer.other_other] using h
  refine CanForce.of_involution τ ρ
    (fun v ↦ Fin.ext (by have := v.isLt; dsimp [τ]; split_ifs <;> omega))
    (fun _ s ↦ matchSign_idem fp.other s) hInv fun val _ hPair ↦ ?_
  rw [totalScore_pathGraph]
  have hsum_eq : (∑ k : Fin (2 * (m + 1) - 1),
      (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt) =
      ∑ k : Fin (2 * m + 1),
        (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt := by
    rw [← Fin.sum_congr' (fun k : Fin (2 * m + 1) ↦
      (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt)
      (by omega : 2 * (m + 1) - 1 = 2 * m + 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum_eq, Fin.sum_univ_castSucc, sum_fin_two_mul]
  have hLast : (val ⟨(Fin.last (2 * m)).1, by omega⟩).toInt *
      (val ⟨(Fin.last (2 * m)).1 + 1, by omega⟩).toInt =
      if fp.other = .P then 1 else -1 := by
    have hP := hPair ⟨2 * m, by omega⟩ (emptyPos_apply _)
    rw [show τ ⟨2 * m, by omega⟩ = ⟨2 * m + 1, by omega⟩ from
      Fin.ext (by dsimp [τ]; rw [ite_eq_left_iff.mpr (by omega)])] at hP
    simp only [Fin.val_last, hP]; exact toInt_mul_matchSign fp.other _
  have hBlocks : ∀ j : Fin m,
      if fp.other = .P then
        0 ≤ (val ⟨2 * j.1, by omega⟩).toInt * (val ⟨2 * j.1 + 1, by omega⟩).toInt +
          (val ⟨2 * j.1 + 1, by omega⟩).toInt * (val ⟨2 * j.1 + 1 + 1, by omega⟩).toInt
      else
        (val ⟨2 * j.1, by omega⟩).toInt * (val ⟨2 * j.1 + 1, by omega⟩).toInt +
          (val ⟨2 * j.1 + 1, by omega⟩).toInt * (val ⟨2 * j.1 + 1 + 1, by omega⟩).toInt ≤ 0 := by
    intro j
    have hP := hPair ⟨2 * j.1, by omega⟩ (emptyPos_apply _)
    rw [show τ ⟨2 * j.1, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ from
      Fin.ext (by dsimp [τ]; rw [ite_eq_left_iff.mpr (by omega)])] at hP
    have hBound := pair_score_bound fp.other
      (val ⟨2 * j.1 + 1 + 1, by omega⟩) (val ⟨2 * j.1 + 1, by omega⟩) (val ⟨2 * j.1, by omega⟩)
      (Or.inl hP)
    have hEqSum : (val ⟨2 * j.1, by omega⟩).toInt * (val ⟨2 * j.1 + 1, by omega⟩).toInt +
        (val ⟨2 * j.1 + 1, by omega⟩).toInt * (val ⟨2 * j.1 + 1 + 1, by omega⟩).toInt =
        (val ⟨2 * j.1 + 1 + 1, by omega⟩).toInt * (val ⟨2 * j.1 + 1, by omega⟩).toInt +
        (val ⟨2 * j.1 + 1, by omega⟩).toInt * (val ⟨2 * j.1, by omega⟩).toInt := by ring
    rw [hEqSum]; exact hBound
  have hNP : (SignPlayer.N = .P) = False := eq_false (by decide)
  cases fp with
  | P =>
    simp only [SignPlayer.other_P, Fin.val_castSucc, hNP, ↓reduceIte] at hLast hBlocks ⊢
    have hsum : ∑ j : Fin m, _ ≤ (0 : ℤ) := Finset.sum_nonpos fun j _ ↦ hBlocks j; linarith
  | N =>
    simp only [SignPlayer.other_N, Fin.val_castSucc, hNP, ↓reduceIte] at hLast hBlocks ⊢
    have hsum : (0 : ℤ) ≤ ∑ j : Fin m, _ := Finset.sum_nonneg fun j _ ↦ hBlocks j; linarith

/-! #### Unified Block-Pair Invariant for `P_{2a+off+1}` (`off ∈ {0, 1}`) -/

private def pairL (a off : ℕ) (j : Fin a) : Fin (2 * a + off + 1) := ⟨2 * j.1 + off, by omega⟩
private def pairU (a off : ℕ) (j : Fin a) : Fin (2 * a + off + 1) := ⟨2 * j.1 + off + 1, by omega⟩
private def pairV (a off : ℕ) (j : Fin a) : Fin (2 * a + off + 1) := ⟨2 * j.1 + off + 2, by omega⟩

private def BlockFull {a off : ℕ} (p : SignPlayer) (pos : Fin (2 * a + off + 1) → Option Sign)
    (j : Fin a) : Prop :=
  (pos (pairU a off j) = none ∧ pos (pairV a off j) = none) ∨
  (∃ x, pos (pairU a off j) = some x ∧ pos (pairV a off j) = some (matchSign p x)) ∨
  (∃ y x, pos (pairL a off j) = some y ∧ pos (pairU a off j) = some (matchSign p y) ∧
    pos (pairV a off j) = some x)

private def BlockHalf {a off : ℕ} (p : SignPlayer) (pos : Fin (2 * a + off + 1) → Option Sign)
    (j : Fin a) : Prop :=
  ∃ y, pos (pairL a off j) = some y ∧ pos (pairU a off j) = some (matchSign p y) ∧
    pos (pairV a off j) = none

private def PairSafe {a off : ℕ} (p turn : SignPlayer) (o : Option (Fin a))
    (pos : Fin (2 * a + off + 1) → Option Sign) : Prop :=
  (∀ w : Fin (2 * a + off + 1), w.1 ≤ off → ∃ s, pos w = some s) ∧
  (∀ (hoff : off = 1), ∃ s₀, pos ⟨0, by omega⟩ = some s₀ ∧
    pos ⟨1, by omega⟩ = some (matchSign p s₀)) ∧
  (o ≠ none → turn = p.other) ∧
  (∀ j : Fin a, (o = some j → BlockHalf p pos j) ∧ (o ≠ some j → BlockFull p pos j))

private lemma pairSafe_score {a off : ℕ} (hoff : off ≤ 1) {p turn : SignPlayer}
    {o : Option (Fin a)} {pos : Fin (2 * a + off + 1) → Option Sign}
    (hSafe : PairSafe p turn o pos) (hFull : ∀ v, ∃ s, pos v = some s)
    (val : Fin (2 * a + off + 1) → Sign) (hExt : ∀ v s, pos v = some s → val v = s) :
    let target : ℤ := if off = 0 then 0 else 1
    if p = .P then target ≤ totalScore (SimpleGraph.pathGraph (2 * a + off + 1)) val
    else totalScore (SimpleGraph.pathGraph (2 * a + off + 1)) val ≤ -target := by
  intro target; obtain ⟨_, hHeadS, _, hB⟩ := hSafe
  have hTail : ∀ j : Fin a,
      if p = .P then
        0 ≤ (val ⟨2 * j.1 + off, by omega⟩).toInt * (val ⟨2 * j.1 + off + 1, by omega⟩).toInt +
          (val ⟨2 * j.1 + off + 1, by omega⟩).toInt * (val ⟨2 * j.1 + off + 2, by omega⟩).toInt
      else
        (val ⟨2 * j.1 + off, by omega⟩).toInt * (val ⟨2 * j.1 + off + 1, by omega⟩).toInt +
          (val ⟨2 * j.1 + off + 1, by omega⟩).toInt *
            (val ⟨2 * j.1 + off + 2, by omega⟩).toInt ≤ 0 := by
    intro j; by_cases ho : o = some j
    · obtain ⟨_, _, _, hv⟩ := (hB j).1 ho
      obtain ⟨s, hs⟩ := hFull (pairV a off j); rw [hs] at hv; cases hv
    · rcases (hB j).2 ho with hF | ⟨x, hx, hv⟩ | ⟨y, _, hy, hu, _⟩
      · obtain ⟨s, hs⟩ := hFull (pairU a off j); rw [hs] at hF; cases hF.1
      · exact pair_score_bound p (val (pairL a off j)) (val (pairU a off j))
          (val (pairV a off j)) (Or.inl (by rw [hExt _ _ hx, hExt _ _ hv, matchSign_idem]))
      · exact pair_score_bound p (val (pairL a off j)) (val (pairU a off j))
          (val (pairV a off j)) (Or.inr (by rw [hExt _ _ hy, hExt _ _ hu]))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
  · dsimp [target]; rw [totalScore_pathGraph_succ' (2 * a) val, sum_fin_two_mul]
    cases p with
    | P => exact Finset.sum_nonneg fun j _ ↦ hTail j
    | N => exact Finset.sum_nonpos fun j _ ↦ hTail j
  · dsimp [target]; obtain ⟨s₀, h0, h1⟩ := hHeadS rfl
    have hs := Fin.sum_univ_succ (n := 2 * a) (fun k : Fin (2 * a + 1) ↦
      (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt)
    simp only [Fin.val_zero, Fin.val_succ] at hs
    rw [totalScore_pathGraph_succ' (2 * a + 1) val, hs, sum_fin_two_mul]
    have hHead : (val ⟨0, by omega⟩).toInt * (val ⟨1, by omega⟩).toInt =
        if p = .P then 1 else -1 := by
      rw [hExt _ _ h0, hExt _ _ h1]; exact toInt_mul_matchSign p s₀
    cases p with
    | P => dsimp at hHead hTail ⊢
           have hsum : (0 : ℤ) ≤ ∑ j : Fin a, _ := Finset.sum_nonneg fun j _ ↦ hTail j
           linarith
    | N => dsimp at hHead hTail ⊢
           have hsum : ∑ j : Fin a, _ ≤ (0 : ℤ) := Finset.sum_nonpos fun j _ ↦ hTail j
           linarith

private lemma pairSafe_preserve {a off : ℕ} {p : SignPlayer}
    {pos pos' : Fin (2 * a + off + 1) → Option Sign} {k : Fin a}
    (hExt : ∀ v s, pos v = some s → pos' v = some s)
    (hU : pos' (pairU a off k) = pos (pairU a off k))
    (hV : pos' (pairV a off k) = pos (pairV a off k)) :
    (BlockFull p pos k → BlockFull p pos' k) ∧ (BlockHalf p pos k → BlockHalf p pos' k) :=
  ⟨fun h ↦ by
    rcases h with hF | ⟨x, hx, hv⟩ | ⟨y, x, hy, hu, hv⟩
    · exact Or.inl ⟨by rw [hU]; exact hF.1, by rw [hV]; exact hF.2⟩
    · exact Or.inr (Or.inl ⟨x, by rw [hU]; exact hx, by rw [hV]; exact hv⟩)
    · exact Or.inr (Or.inr ⟨y, x, hExt _ _ hy, by rw [hU]; exact hu, by rw [hV]; exact hv⟩),
   fun ⟨y, hy, hu, hv⟩ ↦ ⟨y, hExt _ _ hy, by rw [hU]; exact hu, by rw [hV]; exact hv⟩⟩

private lemma pairSafe_oppStep {a off : ℕ} {p : SignPlayer} {o : Option (Fin a)}
    {pos : Fin (2 * a + off + 1) → Option Sign} (hSafe : PairSafe p p.other o pos)
    {w : Fin (2 * a + off + 1)} (hw : pos w = none) (s : Sign) :
    (o = some ⟨(w.1 - (off + 1)) / 2, by
        have hgt : off + 1 ≤ w.1 := by
          by_contra hlt; obtain ⟨t, ht⟩ := hSafe.1 w (by omega); rw [ht] at hw; cases hw
        omega⟩ ∧ PairSafe p p none (updatePos pos w s)) ∨
    (∃ w' : Fin (2 * a + off + 1), updatePos pos w s w' = none ∧
      PairSafe p p.other o (updatePos (updatePos pos w s) w' (matchSign p s))) := by
  obtain ⟨hPre, hHeadS, hTurn, hB⟩ := hSafe
  have hw_gt : off + 1 ≤ w.1 := by
    by_contra hlt; obtain ⟨t, ht⟩ := hPre w (by omega); rw [ht] at hw; cases hw
  let j : Fin a := ⟨(w.1 - (off + 1)) / 2, by omega⟩
  have hj_or : w = pairU a off j ∨ w = pairV a off j := by
    by_cases hmod : (w.1 - (off + 1)) % 2 = 0
    · left; exact Fin.ext (by dsimp [pairU, j]; omega)
    · right; exact Fin.ext (by dsimp [pairV, j]; omega)
  by_cases ho : o = some j
  · left
    obtain ⟨y, hy, hu, hv⟩ := (hB j).1 ho
    have hw_eq : w = pairV a off j := by
      rcases hj_or with h | h
      · rw [h, hu] at hw; cases hw
      · exact h
    let pos' := updatePos pos w s
    have hExt : ∀ v t, pos v = some t → pos' v = some t := fun v t hvt ↦ by
      have hne : v ≠ w := fun h ↦ by rw [h, hw] at hvt; cases hvt
      dsimp only [pos']; rw [updatePos_of_ne _ hne, hvt]
    refine ⟨ho, fun u hu' ↦ let ⟨t, ht⟩ := hPre u hu'; ⟨t, hExt u t ht⟩,
      fun hoff1 ↦ let ⟨s₀, h0, h1⟩ := hHeadS hoff1; ⟨s₀, hExt _ _ h0, hExt _ _ h1⟩,
      fun h ↦ absurd rfl h, fun k ↦ ⟨(fun h ↦ by cases h), (fun _ ↦ by
        by_cases hkj : k = j
        · subst hkj
          exact Or.inr (Or.inr ⟨y, s, hExt _ _ hy, hExt _ _ hu,
            by rw [← hw_eq]; exact updatePos_self _ _ _⟩)
        · have hkU : pairU a off k ≠ w := by
            rw [hw_eq]; exact Fin.ne_of_val_ne (by dsimp [pairU, pairV]; omega)
          have hkV : pairV a off k ≠ w := by
            rw [hw_eq]; exact Fin.ne_of_val_ne (by
              dsimp [pairV]; intro h; apply hkj; exact Fin.ext (by omega))
          exact (pairSafe_preserve hExt (updatePos_of_ne pos hkU s)
            (updatePos_of_ne pos hkV s)).1
            ((hB k).2 (by rw [ho]; exact fun h ↦ hkj (Option.some.inj h).symm)))⟩⟩
  · right
    rcases (hB j).2 ho with hF | ⟨x, hx, hv⟩ | ⟨_, _, _, hu, hv⟩
    · let w' : Fin (2 * a + off + 1) := if w = pairU a off j then pairV a off j else pairU a off j
      have hw'ne : w' ≠ w := by
        dsimp [w']; split_ifs with h
        · intro heq; rw [h] at heq; have := congrArg Fin.val heq
          dsimp [pairU, pairV] at this; omega
        · exact Ne.symm h
      have hw'_none : updatePos pos w s w' = none := by
        rw [updatePos_of_ne _ hw'ne]; dsimp [w']; split_ifs <;> [exact hF.2; exact hF.1]
      let pos' := updatePos (updatePos pos w s) w' (matchSign p s)
      have hpw' : pos w' = none := by dsimp [w']; split_ifs <;> [exact hF.2; exact hF.1]
      have hExt : ∀ v t, pos v = some t → pos' v = some t := fun v t hvt ↦ by
        have h1 : v ≠ w' := fun h ↦ by rw [h, hpw'] at hvt; cases hvt
        have h2 : v ≠ w := fun h ↦ by rw [h, hw] at hvt; cases hvt
        simp [pos', updatePos_of_ne _ h1, updatePos_of_ne _ h2, hvt]
      have hPres : ∀ v, v ≠ pairU a off j → v ≠ pairV a off j → pos' v = pos v :=
        fun v hvu hvv ↦ by
        have h1 : v ≠ w := fun h ↦ by
          rcases hj_or with hw_eq | hw_eq
          · exact hvu (h ▸ hw_eq)
          · exact hvv (h ▸ hw_eq)
        have h2 : v ≠ w' := fun h ↦ by
          rw [h] at hvu hvv; dsimp [w'] at hvu hvv; split_ifs at hvu hvv <;> contradiction
        simp [pos', updatePos_of_ne _ h2, updatePos_of_ne _ h1]
      have hj_paired : BlockFull p pos' j := Or.inr (Or.inl (by
        rcases hj_or with hw_eq | hw_eq
        · have he : w' = pairV a off j := ite_eq_left_iff.mpr fun h ↦ absurd hw_eq h
          refine ⟨s, ?_, ?_⟩
          · rw [← hw_eq]; dsimp only [pos']; rw [updatePos_of_ne _ hw'ne.symm, updatePos_self]
          · rw [← he]; exact updatePos_self _ _ _
        · have he : w' = pairU a off j := ite_eq_right_iff.mpr fun h ↦
            absurd (hw_eq.symm.trans h) (Fin.ne_of_val_ne (by dsimp [pairU, pairV]; omega))
          refine ⟨matchSign p s, ?_, ?_⟩
          · rw [← he]; exact updatePos_self _ _ _
          · rw [← hw_eq]; dsimp only [pos']
            rw [updatePos_of_ne _ hw'ne.symm, updatePos_self, matchSign_idem]))
      refine ⟨w', hw'_none, fun u hu ↦ let ⟨t, ht⟩ := hPre u hu; ⟨t, hExt u t ht⟩,
        fun hoff1 ↦ let ⟨s₀, h0, h1⟩ := hHeadS hoff1; ⟨s₀, hExt _ _ h0, hExt _ _ h1⟩,
        hTurn, fun k ↦ ?_⟩
      by_cases hkj : k = j
      · subst hkj; exact ⟨fun h ↦ absurd h ho, fun _ ↦ hj_paired⟩
      · have hkU : pairU a off k ≠ pairU a off j := Fin.ne_of_val_ne (by
          dsimp [pairU]; intro h; apply hkj; exact Fin.ext (by omega))
        have hkV : pairV a off k ≠ pairV a off j := Fin.ne_of_val_ne (by
          dsimp [pairV]; intro h; apply hkj; exact Fin.ext (by omega))
        have hkUV : pairU a off k ≠ pairV a off j :=
          Fin.ne_of_val_ne (by dsimp [pairU, pairV]; omega)
        have hkVU : pairV a off k ≠ pairU a off j :=
          Fin.ne_of_val_ne (by dsimp [pairU, pairV]; omega)
        have hp := pairSafe_preserve (p := p) hExt (hPres _ hkU hkUV) (hPres _ hkVU hkV)
        exact ⟨fun h ↦ hp.2 ((hB k).1 h), fun h ↦ hp.1 ((hB k).2 h)⟩
    · rcases hj_or with hw_eq | hw_eq <;>
        [rw [hw_eq, hx] at hw; rw [hw_eq, hv] at hw] <;> cases hw
    · rcases hj_or with hw_eq | hw_eq <;>
        [rw [hw_eq, hu] at hw; rw [hw_eq, hv] at hw] <;> cases hw

private lemma canForce_pairSafe_aux {a off : ℕ} (hoff : off ≤ 1) (p : SignPlayer) :
    ∀ n : ℕ, ∀ (turn : SignPlayer) (o : Option (Fin a))
      (pos : Fin (2 * a + off + 1) → Option Sign),
      (unassignedFinset pos).card = n → PairSafe p turn o pos →
      CanForce (SimpleGraph.pathGraph (2 * a + off + 1))
        (fun z ↦ let target : ℤ := if off = 0 then 0 else 1
          if p = .P then target ≤ z else z ≤ -target) p turn pos := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro turn o pos hn hSafe
    by_cases hne : ∃ v, pos v = none
    · by_cases hturn : turn = p
      · subst turn
        have ho_none : o = none := by
          by_contra hne0; exact SignPlayer.self_ne_other p (hSafe.2.2.1 hne0)
        rcases ho_none with rfl
        have hex : ∃ j : Fin a, pos (pairU a off j) = none ∧ pos (pairV a off j) = none := by
          by_contra hno; push Not at hno; obtain ⟨v, hv⟩ := hne
          have hv_gt : off + 1 ≤ v.1 := by
            by_contra hlt; obtain ⟨t, ht⟩ := hSafe.1 v (by omega); rw [ht] at hv; cases hv
          let j : Fin a := ⟨(v.1 - (off + 1)) / 2, by omega⟩
          have hv_or : v = pairU a off j ∨ v = pairV a off j := by
            by_cases hmod : (v.1 - (off + 1)) % 2 = 0
            · left; exact Fin.ext (by dsimp [pairU, j]; omega)
            · right; exact Fin.ext (by dsimp [pairV, j]; omega)
          rcases (hSafe.2.2.2 j).2 (by simp) with hF | ⟨_, hx, hvv⟩ | ⟨_, _, _, hu, hvv⟩
          · exact hno j hF.1 hF.2
          · rcases hv_or with h | h <;> [rw [h, hx] at hv; rw [h, hvv] at hv] <;> cases hv
          · rcases hv_or with h | h <;> [rw [h, hu] at hv; rw [h, hvv] at hv] <;> cases hv
        let P_ex : ℕ → Prop := fun k ↦ ∃ hk : k < a,
          pos (pairU a off ⟨k, hk⟩) = none ∧ pos (pairV a off ⟨k, hk⟩) = none
        have hexN : ∃ k, P_ex k := let ⟨j, hU, hV⟩ := hex; ⟨j.1, j.2, hU, hV⟩
        obtain ⟨hk0, hU0, hV0⟩ := Nat.find_spec hexN
        let j0 : Fin a := ⟨Nat.find hexN, hk0⟩
        have hLeft : ∃ y, pos (pairL a off j0) = some y := by
          by_cases hk0z : Nat.find hexN = 0
          · exact hSafe.1 (pairL a off j0) (by dsimp [pairL, j0]; omega)
          · let jp : Fin a := ⟨Nat.find hexN - 1, by omega⟩
            have hnp : ¬ (pos (pairU a off jp) = none ∧ pos (pairV a off jp) = none) := fun h ↦ by
              have hle := Nat.find_min' hexN ⟨jp.2, h.1, h.2⟩; dsimp [jp] at hle; omega
            rw [show pairL a off j0 = pairV a off jp from
              Fin.ext (by dsimp [pairL, pairV, j0, jp]; omega)]
            rcases (hSafe.2.2.2 jp).2 (by simp) with hF | ⟨x, _, hv⟩ | ⟨_, x, _, _, hv⟩
            · exact False.elim (hnp hF)
            · exact ⟨matchSign p x, hv⟩
            · exact ⟨x, hv⟩
        obtain ⟨y, hy⟩ := hLeft
        let pos' := updatePos pos (pairU a off j0) (matchSign p y)
        have hlt : (unassignedFinset pos').card < n := by
          have hc := card_unassignedFinset_updatePos hU0 (matchSign p y)
          change (unassignedFinset pos').card + 1 = (unassignedFinset pos).card at hc
          omega
        refine CanForce.myTurn (pairU a off j0) hU0 (matchSign p y)
          (ih _ hlt p.other (some j0) pos' rfl ?_)
        have hExt : ∀ v t, pos v = some t → pos' v = some t := fun v t hvt ↦ by
          dsimp only [pos']
          rw [updatePos_of_ne _ (fun h ↦ by rw [h, hU0] at hvt; cases hvt), hvt]
        refine ⟨fun u hu ↦ let ⟨t, ht⟩ := hSafe.1 u hu; ⟨t, hExt u t ht⟩,
          fun hoff1 ↦ let ⟨s₀, h0, h1⟩ := hSafe.2.1 hoff1; ⟨s₀, hExt _ _ h0, hExt _ _ h1⟩,
          fun _ ↦ rfl, fun j ↦ ?_⟩
        by_cases hjj : j = j0
        · subst hjj
          have hVU : pairV a off j0 ≠ pairU a off j0 :=
            Fin.ne_of_val_ne (by dsimp [pairV, pairU]; omega)
          exact ⟨(fun _ ↦ ⟨y, hExt _ _ hy, updatePos_self _ _ _, by
              dsimp only [pos']; rw [updatePos_of_ne _ hVU]; exact hV0⟩), (fun h ↦ absurd rfl h)⟩
        · have hUj : pairU a off j ≠ pairU a off j0 := Fin.ne_of_val_ne (by
            dsimp [pairU]; intro h; apply hjj; exact Fin.ext (by omega))
          have hVj : pairV a off j ≠ pairU a off j0 :=
            Fin.ne_of_val_ne (by dsimp [pairV, pairU]; omega)
          exact ⟨fun h ↦ absurd (Option.some.inj h).symm hjj, fun _ ↦
            (pairSafe_preserve hExt (updatePos_of_ne pos hUj _) (updatePos_of_ne pos hVj _)).1
              ((hSafe.2.2.2 j).2 (by simp))⟩
      · have hturn' : turn = p.other := by
          cases p <;> cases turn <;> first | rfl | exact False.elim (hturn rfl)
        subst turn
        refine CanForce.oppTurn hne fun w hw s ↦ ?_
        rcases pairSafe_oppStep hSafe hw s with ⟨_, hSafe'⟩ | ⟨w', hw', hSafe'⟩
        · have hlt : (unassignedFinset (updatePos pos w s)).card < n := by
            have := card_unassignedFinset_updatePos hw s; omega
          exact ih _ hlt p none (updatePos pos w s) rfl hSafe'
        · refine CanForce.myTurn w' hw' (matchSign p s) ?_
          have hc1 := card_unassignedFinset_updatePos hw s
          have hc2 := card_unassignedFinset_updatePos hw' (matchSign p s)
          have hlt : (unassignedFinset
              (updatePos (updatePos pos w s) w' (matchSign p s))).card < n := by omega
          exact ih _ hlt p.other o _ rfl hSafe'
    · have hFull : ∀ v, ∃ s, pos v = some s := fun v ↦ by
        cases hpv : pos v with
        | none => exact False.elim (hne ⟨v, hpv⟩)
        | some s => exact ⟨s, rfl⟩
      exact CanForce.done hFull
        (pairSafe_score hoff hSafe hFull _ (fun v s hvs ↦ completeVal_some _ hvs))

/-- On an odd path `P_n` with one endpoint `0` fixed to sign `s`, either player `p` can force
a non-losing score (`≥ 0` for `P`, `≤ 0` for `N`) when the opponent moves next. -/
theorem pathGraph_odd_oneFixed_oppTurn {n : ℕ} (hOdd : Odd n) (p : SignPlayer) (s : Sign) :
    CanForce (SimpleGraph.pathGraph n) (fun z ↦ if p = .P then 0 ≤ z else z ≤ 0)
      p p.other (updatePos (emptyPos (Fin n)) ⟨0, hOdd.pos⟩ s) := by
  obtain ⟨k, rfl⟩ := hOdd
  let pos := updatePos (emptyPos (Fin (2 * k + 0 + 1))) ⟨0, by omega⟩ s
  refine canForce_pairSafe_aux (Nat.zero_le 1) p (unassignedFinset pos).card p.other none pos rfl
    ⟨fun w hw ↦ ⟨s, by
        rw [show w = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact updatePos_self _ _ _⟩,
     fun h01 ↦ absurd h01 (by decide), fun h ↦ absurd rfl h,
     fun j ↦ ⟨(fun h ↦ by cases h), (fun _ ↦ Or.inl ⟨by
        have hU : (pairU k 0 j).1 ≠ 0 := by dsimp [pairU]; omega
        dsimp only [pos]; rw [updatePos_of_ne _ (Fin.ne_of_val_ne hU)]; exact emptyPos_apply _, by
        have hV : (pairV k 0 j).1 ≠ 0 := by dsimp [pairV]; omega
        dsimp only [pos]; rw [updatePos_of_ne _ (Fin.ne_of_val_ne hV)]; exact emptyPos_apply _⟩)⟩⟩

private lemma disjointSum_pairSafe_odd_aux {a off : ℕ} (hoff : off ≤ 1)
    {V₂ : Type*} [Fintype V₂] {G₂ : SimpleGraph V₂} (R₂ Rtot : ℤ → Prop) (p : SignPlayer)
    (hSum : ∀ z₁ z₂, (let target : ℤ := if off = 0 then 0 else 1
        if p = .P then target ≤ z₁ else z₁ ≤ -target) → R₂ z₂ → Rtot (z₁ + z₂)) :
    ∀ n : ℕ, ∀ (pos₁ : Fin (2 * a + off + 1) → Option Sign) (pos₂ : V₂ → Option Sign),
      (unassignedFinset pos₁).card + (unassignedFinset pos₂).card = n →
      PairSafe p p.other none pos₁ →
      Odd (unassignedFinset pos₂).card →
      CanForce G₂ R₂ p p.other pos₂ →
      CanForce (SimpleGraph.pathGraph (2 * a + off + 1) ⊕g G₂) Rtot p p.other
        (Sum.elim pos₁ pos₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos₁ pos₂ hn hSafe hOdd₂ h₂
    have hne₂ : ∃ w, pos₂ w = none := by
      obtain ⟨k, _⟩ := hOdd₂
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (unassignedFinset pos₂).card)
      exact ⟨w, (mem_unassignedFinset _ _).mp hw⟩
    obtain ⟨w₀, hw₀⟩ := hne₂
    refine CanForce.oppTurn ⟨.inr w₀, hw₀⟩ fun x hx s ↦ ?_
    cases x with
    | inl v =>
      have hv : pos₁ v = none := hx
      rcases pairSafe_oppStep hSafe hv s with ⟨hSome, _⟩ | ⟨v', hv', hSafe'⟩
      · cases hSome
      · have hve : v' ≠ v := fun h ↦ by rw [h, updatePos_self] at hv'; cases hv'
        have hsum_ne : (Sum.inl v' : Fin (2 * a + off + 1) ⊕ V₂) ≠ .inl v :=
          fun h ↦ hve (Sum.inl.inj h)
        have hv'_pos₁ : pos₁ v' = none := by rwa [updatePos_of_ne _ hve] at hv'
        refine CanForce.myTurn (.inl v')
          (by rw [updatePos_of_ne _ hsum_ne]; exact hv'_pos₁) (matchSign p s) ?_
        rw [updatePos_sum_inl, updatePos_sum_inl]
        have hc1 := card_unassignedFinset_updatePos hv s
        have hc2 := card_unassignedFinset_updatePos hv' (matchSign p s)
        have hlt : (unassignedFinset (updatePos (updatePos pos₁ v s) v' (matchSign p s))).card +
            (unassignedFinset pos₂).card < n := by omega
        exact ih _ hlt (updatePos (updatePos pos₁ v s) v' (matchSign p s))
          pos₂ rfl hSafe' hOdd₂ h₂
    | inr w =>
      have hw : pos₂ w = none := hx
      have hNext₂ := (canForce_oppTurn_iff ⟨w, hw⟩).mp h₂ w hw s
      let pos₂' := updatePos pos₂ w s
      have hc1 : (unassignedFinset pos₂').card + 1 = (unassignedFinset pos₂).card :=
        card_unassignedFinset_updatePos hw s
      have hEven₂' : Even (unassignedFinset pos₂').card := by
        obtain ⟨k, _⟩ := hOdd₂; exact ⟨k, by omega⟩
      by_cases hne₂' : ∃ w', pos₂' w' = none
      · obtain ⟨w', hw', s', h₂''⟩ := (canForce_myTurn_iff hne₂').mp hNext₂
        have hw_ne : w' ≠ w := fun h ↦ by rw [h] at hw'; simp [pos₂'] at hw'
        have hsum_ne : (Sum.inr w' : Fin (2 * a + off + 1) ⊕ V₂) ≠ .inr w :=
          fun h ↦ hw_ne (Sum.inr.inj h)
        have hw'_pos₂ : pos₂ w' = none := by
          dsimp only [pos₂'] at hw'; rwa [updatePos_of_ne _ hw_ne] at hw'
        refine CanForce.myTurn (.inr w')
          (by rw [updatePos_of_ne _ hsum_ne]; exact hw'_pos₂) s' ?_
        rw [updatePos_sum_inr, updatePos_sum_inr]
        have hc2 := card_unassignedFinset_updatePos hw' s'
        have hlt : (unassignedFinset pos₁).card +
            (unassignedFinset (updatePos pos₂' w' s')).card < n := by omega
        exact ih _ hlt pos₁ (updatePos pos₂' w' s') rfl hSafe
          (by obtain ⟨k, _⟩ := hEven₂'; exact ⟨k - 1, by omega⟩) h₂''
      · have hFull₂' : ∀ y, ∃ t, pos₂' y = some t := fun y ↦ by
          cases hpy : pos₂' y with
          | none => exact False.elim (hne₂' ⟨y, hpy⟩)
          | some t => exact ⟨t, rfl⟩
        have hR₂ := (canForce_done_iff hFull₂').mp hNext₂
        rw [updatePos_sum_inr]
        let e : {z : Fin (2 * a + off + 1) ⊕ V₂ // Sum.elim pos₁ pos₂' z = none} ≃
            {v : Fin (2 * a + off + 1) // pos₁ v = none} :=
          { toFun := fun ⟨z, hz⟩ ↦ match z with
              | .inl v => ⟨v, hz⟩
              | .inr y => False.elim (by obtain ⟨t, ht⟩ := hFull₂' y; simp [ht] at hz)
            invFun := fun ⟨v, hv⟩ ↦ ⟨.inl v, hv⟩
            left_inv := fun ⟨z, hz⟩ ↦ by
              cases z with
              | inl _ => rfl
              | inr y => obtain ⟨t, ht⟩ := hFull₂' y; simp [ht] at hz
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        refine canForce_of_completionRel
          (fun ztot z₁ ↦ ztot = z₁ + totalScore G₂ (completeVal pos₂'))
          (fun _ z₁ hz₁ hEqz ↦ hEqz ▸ hSum z₁ _ hz₁ hR₂) p p e ?_
          (canForce_pairSafe_aux hoff p (unassignedFinset pos₁).card p none pos₁ rfl
            ⟨hSafe.1, hSafe.2.1, fun h ↦ absurd rfl h, hSafe.2.2.2⟩)
        intro valtot val₁ hExtTot hExt₁ hAgree
        rw [totalScore_sum]
        have hEq1 : totalScore (SimpleGraph.pathGraph (2 * a + off + 1)) (valtot ∘ Sum.inl) =
            totalScore (SimpleGraph.pathGraph (2 * a + off + 1)) val₁ :=
          totalScore_congr _ fun v ↦ by
          cases hpv : pos₁ v with
          | some t => exact (hExtTot (.inl v) t hpv).trans (hExt₁ v t hpv).symm
          | none => exact hAgree ⟨.inl v, hpv⟩
        have hEq2 : totalScore G₂ (valtot ∘ Sum.inr) = totalScore G₂ (completeVal pos₂') :=
          totalScore_congr _ fun y ↦ by
            obtain ⟨t, ht⟩ := hFull₂' y; rw [completeVal_some _ ht]; exact hExtTot (.inr y) t ht
        rw [hEq1, hEq2]

end Helpers

/-! ### 3. Theorem `\label{thm3}`: Parity Classification for `P_n` -/

section Theorem3

private lemma pathGraph_even_after_first {m : ℕ} (hOdd : Odd m) {p : SignPlayer}
    (hDraw : IsDraw (SimpleGraph.pathGraph m) p.other) (s : Sign) :
    CanForce (SimpleGraph.pathGraph (m + 1)) (fun z ↦ if p = .P then -1 ≤ z else z ≤ 1)
      p p.other (updatePos (emptyPos (Fin (m + 1))) ⟨0, Nat.succ_pos m⟩ s) := by
  obtain ⟨k, rfl⟩ := hOdd
  let pos₁ := updatePos (emptyPos (Fin (2 * k + 2))) ⟨0, by omega⟩ s
  let pos₂ := emptyPos (Fin (2 * k + 1))
  let e : {v : Fin (2 * k + 2) // pos₁ v = none} ≃ {w : Fin (2 * k + 1) // pos₂ w = none} :=
    { toFun := fun ⟨v, hv⟩ ↦ by
        have hv0 : v.1 ≠ 0 := fun h ↦ by
          rw [show v = ⟨0, by omega⟩ from Fin.ext h] at hv; simp [pos₁] at hv
        exact ⟨⟨v.1 - 1, by omega⟩, emptyPos_apply _⟩
      invFun := fun ⟨w, _⟩ ↦ ⟨w.succ, by simp [pos₁]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        have hv0 : v.1 ≠ 0 := fun h ↦ by
          rw [show v = ⟨0, by omega⟩ from Fin.ext h] at hv; simp [pos₁] at hv
        exact Subtype.ext (Fin.ext (by dsimp [Fin.succ]; omega))
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Fin.ext (by simp [Fin.val_succ])) }
  have h2 : CanForce (SimpleGraph.pathGraph (2 * k + 1))
      (fun z ↦ if p = .P then 0 ≤ z else z ≤ 0) p p.other pos₂ := by
    rw [isDraw_def] at hDraw; cases p <;> [exact hDraw.1; exact hDraw.2]
  refine canForce_of_completionRel (fun z₁ z₂ ↦ z₂ - 1 ≤ z₁ ∧ z₁ ≤ z₂ + 1) ?_ p p.other e ?_ h2
  · intro _ _ hz₂ _; split_ifs at hz₂ ⊢ <;> omega
  · intro val₁ val₂ _ _ hAgree
    rw [totalScore_pathGraph_succ (2 * k) val₁]
    have hEq2 : totalScore (SimpleGraph.pathGraph (2 * k + 1)) (val₁ ∘ Fin.succ) =
        totalScore (SimpleGraph.pathGraph (2 * k + 1)) val₂ := totalScore_congr _ fun w ↦ by
      have ha := hAgree (e.symm ⟨w, emptyPos_apply w⟩)
      rw [congrArg Subtype.val (e.apply_symm_apply ⟨w, emptyPos_apply w⟩)] at ha; exact ha
    rw [hEq2]
    have hb := Sign.abs_toInt_le (val₁ ⟨0, by omega⟩) (val₁ ⟨1, by omega⟩)
    omega

private lemma pathGraph_odd_twoFixed_oppTurn {a : ℕ} {p : SignPlayer} {s : Sign}
    (hIH : CanForce (SimpleGraph.pathGraph (2 * a + 1))
      (fun z ↦ if p = .P then 0 ≤ z else z ≤ 0) p p.other (emptyPos (Fin (2 * a + 1)))) :
    CanForce (SimpleGraph.pathGraph (2 * a + 3))
      (fun z ↦ if p = .P then 0 ≤ z else z ≤ 0) p p.other
      (updatePos (updatePos (emptyPos (Fin (2 * a + 3))) ⟨0, by omega⟩ s)
        ⟨1, by omega⟩ (matchSign p s)) := by
  let pos₁ := updatePos (updatePos (emptyPos (Fin (2 * a + 3))) ⟨0, by omega⟩ s)
    ⟨1, by omega⟩ (matchSign p s)
  let pos₂ := emptyPos (Fin (2 * a + 1))
  have h10 : (⟨1, by omega⟩ : Fin (2 * a + 3)) ≠ ⟨0, by omega⟩ :=
    Fin.ne_of_val_ne Nat.one_ne_zero
  let e : {v : Fin (2 * a + 3) // pos₁ v = none} ≃ {w : Fin (2 * a + 1) // pos₂ w = none} :=
    { toFun := fun ⟨v, hv⟩ ↦ by
        have hv0 : v.1 ≠ 0 := fun h ↦ by
          rw [show v = ⟨0, by omega⟩ from Fin.ext h] at hv; simp [pos₁] at hv
        have hv1 : v.1 ≠ 1 := fun h ↦ by
          rw [show v = ⟨1, by omega⟩ from Fin.ext h] at hv; simp [pos₁] at hv
        exact ⟨⟨v.1 - 2, by omega⟩, emptyPos_apply _⟩
      invFun := fun ⟨w, _⟩ ↦ ⟨w.succ.succ, by
        have h0 : w.succ.succ ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne (by simp [Fin.val_succ])
        have h1 : w.succ.succ ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (by simp [Fin.val_succ])
        dsimp only [pos₁]; rw [updatePos_of_ne _ h1, updatePos_of_ne _ h0]
        exact emptyPos_apply _⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        have hv0 : v.1 ≠ 0 := fun h ↦ by
          rw [show v = ⟨0, by omega⟩ from Fin.ext h] at hv; simp [pos₁] at hv
        have hv1 : v.1 ≠ 1 := fun h ↦ by
          rw [show v = ⟨1, by omega⟩ from Fin.ext h] at hv; simp [pos₁] at hv
        exact Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Fin.ext rfl) }
  refine canForce_of_completionRel
    (fun z₁ z₂ ↦ if p = .P then z₂ ≤ z₁ else z₁ ≤ z₂) ?_ p p.other e ?_ hIH
  · intro _ _ hz₂ hRel; split_ifs at hz₂ hRel ⊢ <;> omega
  · intro val₁ val₂ h1 _ hAgree
    rw [totalScore_pathGraph_succ_succ (2 * a) val₁]
    have h0 : val₁ ⟨0, by omega⟩ = s := h1 _ s (by
      rw [updatePos_of_ne _ h10.symm, updatePos_self])
    have h1v : val₁ ⟨1, by omega⟩ = matchSign p s := h1 _ _ (updatePos_self _ _ _)
    have hEq2 : totalScore (SimpleGraph.pathGraph (2 * a + 1)) (val₁ ∘ Fin.succ ∘ Fin.succ) =
        totalScore (SimpleGraph.pathGraph (2 * a + 1)) val₂ := totalScore_congr _ fun w ↦ by
      have ha := hAgree (e.symm ⟨w, emptyPos_apply w⟩)
      rw [congrArg Subtype.val (e.apply_symm_apply ⟨w, emptyPos_apply w⟩)] at ha; exact ha
    rw [h0, h1v, hEq2, toInt_mul_matchSign p s]
    have hb := Sign.abs_toInt_le (matchSign p s) (val₁ ⟨2, by omega⟩)
    split_ifs at hb ⊢ <;> omega

private lemma totalScore_pathGraph_finCongr {m k : ℕ} (h : m = k) (val : Fin k → Sign) :
    totalScore (SimpleGraph.pathGraph m) (val ∘ finCongr h) =
      totalScore (SimpleGraph.pathGraph k) val := by
  subst h; rfl

private lemma pathGraph_odd_isDraw_aux :
    ∀ n : ℕ, Odd n → ∀ p turn : SignPlayer,
      CanForce (SimpleGraph.pathGraph n) (fun z ↦ if p = .P then 0 ≤ z else z ≤ 0)
        p turn (emptyPos (Fin n)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hOdd p turn
    rcases eq_or_ne n 1 with rfl | hn1
    · have hZero : ∀ val : Fin 1 → Sign, totalScore (SimpleGraph.pathGraph 1) val = 0 :=
        fun val ↦ by rw [totalScore_pathGraph]; simp
      by_cases hturn : turn = p
      · subst turn
        refine CanForce.myTurn 0 (emptyPos_apply 0) .pos
          (CanForce.done (fun w ↦ by fin_cases w; exact ⟨.pos, by simp⟩) ?_)
        rw [hZero]; cases p <;> simp
      · have hturn' : turn = p.other := by
          cases p <;> cases turn <;> first | rfl | exact False.elim (hturn rfl)
        subst turn
        refine CanForce.oppTurn ⟨0, emptyPos_apply 0⟩ fun v _ s ↦ ?_
        fin_cases v
        refine CanForce.done (fun w ↦ by fin_cases w; exact ⟨s, by simp⟩) ?_
        rw [hZero]; cases p <;> simp
    · obtain ⟨k, hk⟩ := hOdd
      have hn3 : 3 ≤ n := by omega
      by_cases hturn : turn = p
      · subst turn
        exact CanForce.myTurn ⟨0, by omega⟩ (emptyPos_apply _) .pos
          (pathGraph_odd_oneFixed_oppTurn ⟨k, hk⟩ p .pos)
      · have hturn' : turn = p.other := by
          cases p <;> cases turn <;> first | rfl | exact False.elim (hturn rfl)
        subst turn
        refine CanForce.oppTurn ⟨⟨0, by omega⟩, emptyPos_apply _⟩ fun i _ s ↦ ?_
        have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
          refine CanForce.myTurn ⟨1, by omega⟩
            (by rw [updatePos_of_ne _ h10, emptyPos_apply]) (matchSign p s) ?_
          obtain ⟨a, ha⟩ : ∃ a, n = 2 * a + 3 := ⟨(n - 3) / 2, by omega⟩
          subst ha
          exact pathGraph_odd_twoFixed_oppTurn (ih (2 * a + 1) (by omega) ⟨a, rfl⟩ p p.other)
        · by_cases hin : i.1 + 1 = n
          · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
            refine canForce_of_equiv (SimpleGraph.pathGraph n) (pathGraphRevIso n).toEquiv
              (totalScore_pathGraph_rev n)
              (updatePos (emptyPos (Fin n)) ⟨0, by omega⟩ s) (fun v ↦ ?_) ?_
            · by_cases hv : v = ⟨n - 1, by omega⟩
              · subst hv
                have hz : (pathGraphRevIso n).toEquiv ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ :=
                  Fin.ext (by dsimp [pathGraphRevIso]; omega)
                rw [hz, updatePos_self, updatePos_self]
              · have hne0 : (pathGraphRevIso n).toEquiv v ≠ ⟨0, by omega⟩ :=
                  Fin.ne_of_val_ne (by
                    have := v.isLt; dsimp [pathGraphRevIso]
                    intro h; apply hv; exact Fin.ext (by dsimp; omega))
                rw [updatePos_of_ne _ hv, updatePos_of_ne _ hne0,
                  emptyPos_apply, emptyPos_apply]
            · refine CanForce.myTurn ⟨1, by omega⟩
                (by rw [updatePos_of_ne _ h10, emptyPos_apply]) (matchSign p s) ?_
              obtain ⟨a, ha⟩ : ∃ a, n = 2 * a + 3 := ⟨(n - 3) / 2, by omega⟩
              subst ha
              exact pathGraph_odd_twoFixed_oppTurn (ih (2 * a + 1) (by omega) ⟨a, rfl⟩ p p.other)
          · have hi0' : 0 < i.1 := by omega
            have hin' : i.1 + 1 < n := by omega
            rw [sgEquivalent_canForce_iff (pathGraph_split_sgEquiv i hi0' hin' s) p p]
            let pos₁ := updatePos (emptyPos (Fin (i.1 + 1))) ⟨i.1, Nat.lt_succ_self _⟩ s
            let pos₂ := updatePos (emptyPos (Fin (n - i.1))) ⟨0, by omega⟩ s
            have hne_prev : pos₁ ⟨i.1 - 1, by omega⟩ = none := by
              have hne : (⟨i.1 - 1, by omega⟩ : Fin (i.1 + 1)) ≠ ⟨i.1, Nat.lt_succ_self _⟩ :=
                Fin.ne_of_val_ne (by dsimp; omega)
              dsimp only [pos₁]; rw [updatePos_of_ne _ hne]; exact emptyPos_apply _
            refine CanForce.myTurn (.inl ⟨i.1 - 1, by omega⟩) hne_prev (matchSign p s) ?_
            rw [updatePos_sum_inl]
            let pos₁' := updatePos pos₁ ⟨i.1 - 1, by omega⟩ (matchSign p s)
            rcases Nat.even_or_odd i.1 with ⟨m, hm⟩ | ⟨m, hm⟩
            · obtain ⟨a, ha⟩ : ∃ a, i.1 = 2 * a + 2 := ⟨m - 1, by omega⟩
              obtain ⟨b, hb⟩ : ∃ b, n - i.1 = 2 * b + 0 + 1 := ⟨(n - i.1 - 1) / 2, by omega⟩
              have hi_len : i.1 + 1 = 2 * a + 3 := by omega
              let eSwap :=
                ((pathGraphRevIso (i.1 + 1)).toEquiv.sumCongr (Equiv.refl (Fin (n - i.1)))).trans
                  ((Equiv.sumComm (Fin (i.1 + 1)) (Fin (n - i.1))).trans
                    ((finCongr hb).sumCongr (finCongr hi_len)))
              let pos₂_l := updatePos (emptyPos (Fin (2 * b + 0 + 1))) ⟨0, by omega⟩ s
              let pos₁_r := updatePos (updatePos (emptyPos (Fin (2 * a + 3))) ⟨0, by omega⟩ s)
                ⟨1, by omega⟩ (matchSign p s)
              refine canForce_of_equiv
                (SimpleGraph.pathGraph (2 * b + 0 + 1) ⊕g SimpleGraph.pathGraph (2 * a + 3))
                eSwap (fun val₂ ↦ ?_) (Sum.elim pos₂_l pos₁_r) (fun v ↦ ?_) ?_
              · rw [totalScore_sum, totalScore_sum, add_comm]
                have hl : totalScore (SimpleGraph.pathGraph (i.1 + 1))
                    ((val₂ ∘ eSwap) ∘ Sum.inl) =
                    totalScore (SimpleGraph.pathGraph (2 * a + 3)) (val₂ ∘ Sum.inr) := by
                  rw [← totalScore_pathGraph_finCongr hi_len (val₂ ∘ Sum.inr),
                    totalScore_iso (pathGraphRevIso (i.1 + 1))
                      ((val₂ ∘ Sum.inr) ∘ finCongr hi_len)]
                  exact totalScore_congr _ fun _ ↦ rfl
                have hr : totalScore (SimpleGraph.pathGraph (n - i.1))
                    ((val₂ ∘ eSwap) ∘ Sum.inr) =
                    totalScore (SimpleGraph.pathGraph (2 * b + 0 + 1)) (val₂ ∘ Sum.inl) := by
                  rw [← totalScore_pathGraph_finCongr hb (val₂ ∘ Sum.inl)]
                  exact totalScore_congr _ fun _ ↦ rfl
                rw [hl, hr]
              · cases v with
                | inl j => exact updatePos_rev_finCongr hi0' hi_len s (matchSign p s) j
                | inr w => exact updatePos_zero_finCongr (by omega) hb s w
              · refine disjointSum_pairSafe_odd_aux (off := 0) (Nat.zero_le 1)
                  (fun z ↦ if p = .P then 0 ≤ z else z ≤ 0)
                  (fun z ↦ if p = .P then 0 ≤ z else z ≤ 0) p
                  (fun _ _ hz₁ hz₂ ↦ by
                    dsimp only at hz₁; simp only [↓reduceIte] at hz₁
                    split_ifs at hz₁ hz₂ ⊢ <;> linarith)
                  ((unassignedFinset pos₂_l).card + (unassignedFinset pos₁_r).card)
                  pos₂_l pos₁_r rfl
                  ⟨fun w hw ↦ ⟨s, by
                    rw [show w = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)]
                    exact updatePos_self _ _ _⟩,
                    fun h01 ↦ absurd h01 (by decide), fun h ↦ absurd rfl h,
                    fun j ↦ ⟨(fun h ↦ by cases h), (fun _ ↦ Or.inl ⟨by
                      have hU : pairU b 0 j ≠ ⟨0, by omega⟩ :=
                        Fin.ne_of_val_ne (by dsimp [pairU]; omega)
                      dsimp only [pos₂_l]; rw [updatePos_of_ne _ hU]; exact emptyPos_apply _, by
                      have hV : pairV b 0 j ≠ ⟨0, by omega⟩ :=
                        Fin.ne_of_val_ne (by dsimp [pairV]; omega)
                      dsimp only [pos₂_l]; rw [updatePos_of_ne _ hV]; exact emptyPos_apply _⟩)⟩⟩
                  ?_ (pathGraph_odd_twoFixed_oppTurn
                    (ih (2 * a + 1) (by omega) ⟨a, rfl⟩ p p.other))
                have h10_a : (⟨1, by omega⟩ : Fin (2 * a + 3)) ≠ ⟨0, by omega⟩ :=
                  Fin.ne_of_val_ne Nat.one_ne_zero
                rw [unassignedFinset_updatePos, unassignedFinset_updatePos,
                  unassignedFinset_emptyPos,
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10_a, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
                exact ⟨a, by omega⟩
            · obtain ⟨a, ha⟩ : ∃ a, i.1 = 2 * a + 1 := ⟨m, by omega⟩
              obtain ⟨b, hb⟩ : ∃ b, n - i.1 = 2 * b + 2 := ⟨(n - i.1) / 2 - 1, by omega⟩
              have hi_len : i.1 + 1 = 2 * a + 1 + 1 := by omega
              let eCast :=
                ((pathGraphRevIso (i.1 + 1)).toEquiv.sumCongr (Equiv.refl (Fin (n - i.1)))).trans
                  ((finCongr hi_len).sumCongr (finCongr hb))
              let pos₁_l := updatePos (updatePos (emptyPos (Fin (2 * a + 1 + 1))) ⟨0, by omega⟩ s)
                ⟨1, by omega⟩ (matchSign p s)
              let pos₂_r := updatePos (emptyPos (Fin (2 * b + 2))) ⟨0, by omega⟩ s
              refine canForce_of_equiv
                (SimpleGraph.pathGraph (2 * a + 1 + 1) ⊕g SimpleGraph.pathGraph (2 * b + 2))
                eCast (fun val₂ ↦ ?_) (Sum.elim pos₁_l pos₂_r) (fun v ↦ ?_) ?_
              · rw [totalScore_sum, totalScore_sum]
                have hl : totalScore (SimpleGraph.pathGraph (i.1 + 1))
                    ((val₂ ∘ eCast) ∘ Sum.inl) =
                    totalScore (SimpleGraph.pathGraph (2 * a + 1 + 1)) (val₂ ∘ Sum.inl) := by
                  rw [← totalScore_pathGraph_finCongr hi_len (val₂ ∘ Sum.inl),
                    totalScore_iso (pathGraphRevIso (i.1 + 1))
                      ((val₂ ∘ Sum.inl) ∘ finCongr hi_len)]
                  exact totalScore_congr _ fun _ ↦ rfl
                have hr : totalScore (SimpleGraph.pathGraph (n - i.1))
                    ((val₂ ∘ eCast) ∘ Sum.inr) =
                    totalScore (SimpleGraph.pathGraph (2 * b + 2)) (val₂ ∘ Sum.inr) := by
                  rw [← totalScore_pathGraph_finCongr hb (val₂ ∘ Sum.inr)]
                  exact totalScore_congr _ fun _ ↦ rfl
                rw [hl, hr]
              · cases v with
                | inl j => exact updatePos_rev_finCongr hi0' hi_len s (matchSign p s) j
                | inr w => exact updatePos_zero_finCongr (by omega) hb s w
              · have h10_a : (⟨1, by omega⟩ : Fin (2 * a + 1 + 1)) ≠ ⟨0, by omega⟩ :=
                  Fin.ne_of_val_ne Nat.one_ne_zero
                refine disjointSum_pairSafe_odd_aux (off := 1) le_rfl
                  (fun z ↦ if p = .P then -1 ≤ z else z ≤ 1)
                  (fun z ↦ if p = .P then 0 ≤ z else z ≤ 0) p
                  (fun _ _ hz₁ hz₂ ↦ by
                    dsimp only at hz₁; simp only [Nat.one_ne_zero, ↓reduceIte] at hz₁
                    split_ifs at hz₁ hz₂ ⊢ <;> linarith)
                  ((unassignedFinset pos₁_l).card + (unassignedFinset pos₂_r).card)
                  pos₁_l pos₂_r rfl
                  ⟨fun w hw ↦ by
                      rcases show w.1 = 0 ∨ w.1 = 1 from by omega with h | h
                      · rw [show w = ⟨0, by omega⟩ from Fin.ext h]
                        refine ⟨s, ?_⟩
                        dsimp only [pos₁_l]; rw [updatePos_of_ne _ h10_a.symm, updatePos_self]
                      · rw [show w = ⟨1, by omega⟩ from Fin.ext h]
                        exact ⟨matchSign p s, updatePos_self _ _ _⟩,
                    fun _ ↦ ⟨s,
                      by dsimp only [pos₁_l]; rw [updatePos_of_ne _ h10_a.symm, updatePos_self],
                      updatePos_self _ _ _⟩,
                    fun h ↦ absurd rfl h, fun j ↦ ⟨(fun h ↦ by cases h), (fun _ ↦ Or.inl ⟨by
                      have hU1 : pairU a 1 j ≠ ⟨1, by omega⟩ :=
                        Fin.ne_of_val_ne (show 2 * j.1 + 1 + 1 ≠ 1 from
                          Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_zero _))
                      have hU0 : pairU a 1 j ≠ ⟨0, by omega⟩ :=
                        Fin.ne_of_val_ne (show 2 * j.1 + 1 + 1 ≠ 0 from Nat.succ_ne_zero _)
                      dsimp only [pos₁_l]
                      rw [updatePos_of_ne _ hU1, updatePos_of_ne _ hU0]
                      exact emptyPos_apply _, by
                      have hV1 : pairV a 1 j ≠ ⟨1, by omega⟩ :=
                        Fin.ne_of_val_ne (show 2 * j.1 + 1 + 2 ≠ 1 from
                          Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_zero _))
                      have hV0 : pairV a 1 j ≠ ⟨0, by omega⟩ :=
                        Fin.ne_of_val_ne (show 2 * j.1 + 1 + 2 ≠ 0 from Nat.succ_ne_zero _)
                      dsimp only [pos₁_l]
                      rw [updatePos_of_ne _ hV1, updatePos_of_ne _ hV0]
                      exact emptyPos_apply _⟩)⟩⟩
                  ?_ (pathGraph_even_after_first ⟨b, rfl⟩
                    (by rw [isDraw_def]; exact ⟨ih (2 * b + 1) (by omega) ⟨b, rfl⟩ .P p.other,
                      ih (2 * b + 1) (by omega) ⟨b, rfl⟩ .N p.other⟩) s)
                rw [unassignedFinset_updatePos, unassignedFinset_emptyPos,
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
                exact ⟨b, by omega⟩

/-- Theorem `\label{thm3}` (odd case): when `n` is odd, the Sign Game on `P_n` is a draw. -/
theorem pathGraph_odd_isDraw {n : ℕ} (hOdd : Odd n) (fp : SignPlayer) :
    IsDraw (SimpleGraph.pathGraph n) fp := by
  rw [isDraw_def]
  exact ⟨pathGraph_odd_isDraw_aux n hOdd .P fp, pathGraph_odd_isDraw_aux n hOdd .N fp⟩

/-- Theorem `\label{thm3}` (even case, Player 1 bound): when `n ≥ 2` is even, Player 1 can
guarantee losing by at most `1` point on `P_n`. -/
theorem pathGraph_even_player1_bound {n : ℕ} (hn : 0 < n) (hEven : Even n) (fp : SignPlayer) :
    CanForce (SimpleGraph.pathGraph n) (fun z ↦ if fp = .P then -1 ≤ z else z ≤ 1)
      fp fp (emptyPos (Fin n)) := by
  obtain ⟨k, hk⟩ := hEven
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * (m + 1) := ⟨k - 1, by omega⟩
  refine CanForce.myTurn ⟨0, by omega⟩ (emptyPos_apply _) .pos ?_
  exact pathGraph_even_after_first ⟨m, rfl⟩ (pathGraph_odd_isDraw ⟨m, rfl⟩ fp.other) .pos

/-- Theorem `\label{thm3}`: for `n ≥ 1`, the Sign Game on `P_n` is a draw when `n` is odd, and
when `n` is even Player 2 wins while Player 1 limits the margin to `1` point. -/
theorem pathGraph_thm3 {n : ℕ} (hn : 0 < n) (fp : SignPlayer) :
    (Odd n → IsDraw (SimpleGraph.pathGraph n) fp) ∧
      (Even n → Player2Wins (SimpleGraph.pathGraph n) fp ∧
        CanForce (SimpleGraph.pathGraph n) (fun z ↦ if fp = .P then -1 ≤ z else z ≤ 1)
          fp fp (emptyPos (Fin n))) :=
  ⟨fun hOdd ↦ pathGraph_odd_isDraw hOdd fp,
   fun hEven ↦ ⟨pathGraph_even_player2Wins hn hEven fp,
     pathGraph_even_player1_bound hn hEven fp⟩⟩

end Theorem3

/-! ### 4. Lemma `\label{p5lemma}`: `P_5` First Two Moves and Score Classification -/

section P5Lemma

private lemma totalScore_pathGraph_five (val : Fin 5 → Sign) :
    totalScore (SimpleGraph.pathGraph 5) val =
      (val 0).toInt * (val 1).toInt + (val 1).toInt * (val 2).toInt +
      (val 2).toInt * (val 3).toInt + (val 3).toInt * (val 4).toInt := by
  rw [totalScore_pathGraph]
  have hs := Fin.sum_univ_four (fun k : Fin 4 ↦
    (val ⟨k.1, by omega⟩).toInt * (val ⟨k.1 + 1, by omega⟩).toInt)
  simpa using hs

private lemma p5_twist {R : ℤ → Prop} {p turn : SignPlayer} {s₀ s₄ : Sign}
    (h : CanForce (SimpleGraph.pathGraph 5) R p turn
      (updatePos (updatePos (emptyPos (Fin 5)) 0 s₀) 4 s₄)) :
    CanForce (SimpleGraph.pathGraph 5) (fun z ↦ R (-z)) p.other turn.other
      (updatePos (updatePos (emptyPos (Fin 5)) 0 s₀) 4 s₄) := by
  let ε : Fin 5 → Sign := fun i ↦ if i.1 % 2 = 0 then .pos else .neg
  have hε : ∀ u v : Fin 5, (SimpleGraph.pathGraph 5).Adj u v → ε u ≠ ε v := by
    intro u v huv; rcases SimpleGraph.pathGraph_adj.mp huv with h | h <;>
      fin_cases u <;> fin_cases v <;> simp_all [ε]
  have hEq : (fun v : Fin 5 ↦ (updatePos (updatePos (emptyPos (Fin 5)) 0 s₀) 4 s₄ v).map
      fun t ↦ if ε v = .pos then t else t.flip) =
      updatePos (updatePos (emptyPos (Fin 5)) 0 s₀) 4 s₄ := by
    ext v; fin_cases v <;> simp [ε]
  simpa [hEq] using CanForce.of_twist ε hε h

private lemma p5_opp_pos (fp : SignPlayer) :
    CanForce (SimpleGraph.pathGraph 5) (fun z ↦ if fp = .P then z > 0 else z < 0) fp fp
      (updatePos (updatePos (emptyPos (Fin 5)) 0 .pos) 4 .neg) := by
  have hP : CanForce (SimpleGraph.pathGraph 5) (· > 0) .P .P
      (updatePos (updatePos (emptyPos (Fin 5)) 0 .pos) 4 .neg) := by
    refine CanForce.myTurn 1 (by simp) .pos (CanForce.oppTurn ⟨2, by simp⟩ fun v hv t ↦ ?_)
    have hv23 : v = 2 ∨ v = 3 := by fin_cases v <;> simp at hv ⊢
    rcases hv23 with rfl | rfl
    · refine CanForce.myTurn 3 (by simp) t (CanForce.done (fun w ↦ by fin_cases w <;> simp) ?_)
      rw [totalScore_pathGraph_five]; cases t <;> simp
    · refine CanForce.myTurn 2 (by simp) t (CanForce.done (fun w ↦ by fin_cases w <;> simp) ?_)
      rw [totalScore_pathGraph_five]; cases t <;> simp
  cases fp with
  | P => exact hP
  | N => exact (p5_twist hP).mono fun _ hz ↦ by dsimp at hz ⊢; omega

private lemma p5_same_pos (fp : SignPlayer) :
    CanForce (SimpleGraph.pathGraph 5) (· ≥ 0) .P fp
      (updatePos (updatePos (emptyPos (Fin 5)) 0 .pos) 4 .pos) ∧
    CanForce (SimpleGraph.pathGraph 5) (· ≤ 0) .N fp
      (updatePos (updatePos (emptyPos (Fin 5)) 0 .pos) 4 .pos) := by
  have hN_N : CanForce (SimpleGraph.pathGraph 5) (· ≤ 0) .N .N
      (updatePos (updatePos (emptyPos (Fin 5)) 0 .pos) 4 .pos) := by
    refine CanForce.myTurn 2 (by simp) .neg (CanForce.oppTurn ⟨1, by simp⟩ fun v hv t ↦ ?_)
    have hv13 : v = 1 ∨ v = 3 := by fin_cases v <;> simp at hv ⊢
    rcases hv13 with rfl | rfl
    · refine CanForce.myTurn 3 (by simp) .pos (CanForce.done (fun w ↦ by fin_cases w <;> simp) ?_)
      rw [totalScore_pathGraph_five]; cases t <;> simp
    · refine CanForce.myTurn 1 (by simp) .pos (CanForce.done (fun w ↦ by fin_cases w <;> simp) ?_)
      rw [totalScore_pathGraph_five]; cases t <;> simp
  have hN_P : CanForce (SimpleGraph.pathGraph 5) (· ≤ 0) .N .P
      (updatePos (updatePos (emptyPos (Fin 5)) 0 .pos) 4 .pos) := by
    refine CanForce.oppTurn ⟨1, by simp⟩ fun v hv t ↦ ?_
    have hv123 : v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp at hv ⊢
    rcases hv123 with rfl | rfl | rfl
    · refine CanForce.myTurn 2 (by simp) t.flip (CanForce.oppTurn ⟨3, by simp⟩ fun w hw u ↦ ?_)
      have hw3 : w = 3 := by fin_cases w <;> simp at hw ⊢
      subst hw3; refine CanForce.done (fun x ↦ by fin_cases x <;> simp) ?_
      rw [totalScore_pathGraph_five]; cases t <;> cases u <;> simp
    · refine CanForce.myTurn 1 (by simp) t.flip (CanForce.oppTurn ⟨3, by simp⟩ fun w hw u ↦ ?_)
      have hw3 : w = 3 := by fin_cases w <;> simp at hw ⊢
      subst hw3; refine CanForce.done (fun x ↦ by fin_cases x <;> simp) ?_
      rw [totalScore_pathGraph_five]; cases t <;> cases u <;> simp
    · refine CanForce.myTurn 2 (by simp) t.flip (CanForce.oppTurn ⟨1, by simp⟩ fun w hw u ↦ ?_)
      have hw1 : w = 1 := by fin_cases w <;> simp at hw ⊢
      subst hw1; refine CanForce.done (fun x ↦ by fin_cases x <;> simp) ?_
      rw [totalScore_pathGraph_five]; cases t <;> cases u <;> simp
  cases fp with
  | P => exact ⟨(p5_twist hN_N).mono fun _ hz ↦ by omega, hN_P⟩
  | N => exact ⟨(p5_twist hN_P).mono fun _ hz ↦ by omega, hN_N⟩

/-- Lemma `\label{p5lemma}` Part 1: on `P_5`, if the first two players label `0` and `4` with
opposite signs, Player 1 guarantees a win; if they label `0` and `4` with the same sign, Player 2
(and Player 1) forces a draw. -/
theorem p5_first_two_moves (fp : SignPlayer) (s : Sign) :
    let posOpp := updatePos (updatePos (emptyPos (Fin 5)) 0 s) 4 s.flip
    let posSame := updatePos (updatePos (emptyPos (Fin 5)) 0 s) 4 s
    CanForce (SimpleGraph.pathGraph 5) (fun z ↦ if fp = .P then z > 0 else z < 0) fp fp posOpp ∧
      CanForce (SimpleGraph.pathGraph 5) (· ≥ 0) .P fp posSame ∧
      CanForce (SimpleGraph.pathGraph 5) (· ≤ 0) .N fp posSame := by
  cases s with
  | pos => exact ⟨p5_opp_pos fp, (p5_same_pos fp).1, (p5_same_pos fp).2⟩
  | neg =>
    have hOppEq : (fun v : Fin 5 ↦
        (updatePos (updatePos (emptyPos (Fin 5)) 0 .pos) 4 .neg v).map Sign.flip) =
        updatePos (updatePos (emptyPos (Fin 5)) 0 .neg) 4 .pos := by ext v; fin_cases v <;> simp
    have hSameEq : (fun v : Fin 5 ↦
        (updatePos (updatePos (emptyPos (Fin 5)) 0 .pos) 4 .pos v).map Sign.flip) =
        updatePos (updatePos (emptyPos (Fin 5)) 0 .neg) 4 .neg := by ext v; fin_cases v <;> simp
    exact ⟨by simpa [hOppEq] using CanForce.of_globalFlip (p5_opp_pos fp),
      by simpa [hSameEq] using CanForce.of_globalFlip (p5_same_pos fp).1,
      by simpa [hSameEq] using CanForce.of_globalFlip (p5_same_pos fp).2⟩

/-- Reversing the vertex order on `P_5` (`i ↦ 4 - i`). -/
def p5Rev (val : Fin 5 → Sign) : Fin 5 → Sign := fun i ↦ val ⟨4 - i.1, by omega⟩

/-- Pointwise evaluation of `p5Rev` at vertex `i`. -/
@[simp]
theorem p5Rev_apply (val : Fin 5 → Sign) (i : Fin 5) :
    p5Rev val i = val ⟨4 - i.1, by omega⟩ := by rw [p5Rev]

/-- Global sign flip on `P_5`. -/
def p5Flip (val : Fin 5 → Sign) : Fin 5 → Sign := fun i ↦ (val i).flip

/-- Pointwise evaluation of `p5Flip` at vertex `i`. -/
@[simp]
theorem p5Flip_apply (val : Fin 5 → Sign) (i : Fin 5) :
    p5Flip val i = (val i).flip := by rw [p5Flip]

/-- Symmetry (path reversal) and duality (global sign flip) equivalence on `P_5` signings. -/
def P5Equiv (val₁ val₂ : Fin 5 → Sign) : Prop :=
  val₁ = val₂ ∨ val₁ = p5Rev val₂ ∨ val₁ = p5Flip val₂ ∨ val₁ = p5Rev (p5Flip val₂)

/-- Coordinatewise characterization of `P5Equiv` across the four symmetry/duality orbits. -/
theorem p5Equiv_iff (val₁ val₂ : Fin 5 → Sign) :
    P5Equiv val₁ val₂ ↔
      (val₁ 0 = val₂ 0 ∧ val₁ 1 = val₂ 1 ∧ val₁ 2 = val₂ 2 ∧
        val₁ 3 = val₂ 3 ∧ val₁ 4 = val₂ 4) ∨
      (val₁ 0 = val₂ 4 ∧ val₁ 1 = val₂ 3 ∧ val₁ 2 = val₂ 2 ∧
        val₁ 3 = val₂ 1 ∧ val₁ 4 = val₂ 0) ∨
      (val₁ 0 = (val₂ 0).flip ∧ val₁ 1 = (val₂ 1).flip ∧ val₁ 2 = (val₂ 2).flip ∧
        val₁ 3 = (val₂ 3).flip ∧ val₁ 4 = (val₂ 4).flip) ∨
      (val₁ 0 = (val₂ 4).flip ∧ val₁ 1 = (val₂ 3).flip ∧ val₁ 2 = (val₂ 2).flip ∧
        val₁ 3 = (val₂ 1).flip ∧ val₁ 4 = (val₂ 0).flip) := by
  rw [P5Equiv]; simp only [funext_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl ⟨h 0, h 1, h 2, h 3, h 4⟩
    · exact Or.inr (Or.inl ⟨h 0, h 1, h 2, h 3, h 4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h 0, h 1, h 2, h 3, h 4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h 0, h 1, h 2, h 3, h 4⟩))
  · rintro (⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩)
    · exact Or.inl fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4
    · exact Or.inr (Or.inl fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4)
    · exact Or.inr (Or.inr (Or.inl fun i ↦
        match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4))
    · exact Or.inr (Or.inr (Or.inr fun i ↦
        match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4))

/-- Lemma `\label{p5lemma}` Part 2: up to reversal symmetry and global sign flip, `P_5` has three
signings with positive score (`+++++`, `++++-`, `+++--`), three with negative score (`++-+-`,
`+-++-`, `+-+-+`), and all remaining signings have score `0`. -/
theorem p5_classification (val : Fin 5 → Sign) :
    (0 < totalScore (SimpleGraph.pathGraph 5) val ↔
      P5Equiv val ![.pos, .pos, .pos, .pos, .pos] ∨
      P5Equiv val ![.pos, .pos, .pos, .pos, .neg] ∨
      P5Equiv val ![.pos, .pos, .pos, .neg, .neg]) ∧
    (totalScore (SimpleGraph.pathGraph 5) val < 0 ↔
      P5Equiv val ![.pos, .pos, .neg, .pos, .neg] ∨
      P5Equiv val ![.pos, .neg, .pos, .pos, .neg] ∨
      P5Equiv val ![.pos, .neg, .pos, .neg, .pos]) ∧
    (totalScore (SimpleGraph.pathGraph 5) val = 0 ↔
      ¬ (P5Equiv val ![.pos, .pos, .pos, .pos, .pos] ∨
          P5Equiv val ![.pos, .pos, .pos, .pos, .neg] ∨
          P5Equiv val ![.pos, .pos, .pos, .neg, .neg]) ∧
      ¬ (P5Equiv val ![.pos, .pos, .neg, .pos, .neg] ∨
          P5Equiv val ![.pos, .neg, .pos, .pos, .neg] ∨
          P5Equiv val ![.pos, .neg, .pos, .neg, .pos])) := by
  have hEq : val = ![val 0, val 1, val 2, val 3, val 4] := by ext i; fin_cases i <;> rfl
  rw [hEq, totalScore_pathGraph_five]
  simp only [p5Equiv_iff]
  rcases h0 : val 0 with _ | _ <;> rcases h1 : val 1 with _ | _ <;>
    rcases h2 : val 2 with _ | _ <;> rcases h3 : val 3 with _ | _ <;>
    rcases h4 : val 4 with _ | _ <;>
    simp

end P5Lemma

end Papers.arxiv_2511_05451
