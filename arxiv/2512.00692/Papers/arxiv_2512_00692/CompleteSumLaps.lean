module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerry Seekamp, "Orbits of toric promotion
   on bridge sums", arXiv:2512.00692, https://arxiv.org/abs/2512.00692v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ToricPromotion.Basic
import Papers.arxiv_2512_00692.CompleteSumOrder

/-!
# Lap Evolution and Cyclic Return on `(⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)`

This module establishes the `n`-lap excursion theorem for toric promotion on
`G := (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)` (`|V| = n ≥ 1`, `|W| = e ≥ 1`, `N = n + e`):
starting from any state `s` whose coin lies in `Sum.inl`, the coin stays in `Sum.inl` forever,
and after `n * (N - 1)` steps `G` arrives at `ToricState.cyc^[e] s`.

## Main declarations

- `Papers.arxiv_2512_00692.top_sum_bot_coin_inl`
- `Papers.arxiv_2512_00692.top_sum_bot_return_cyc`

## Source correspondence

Corresponds to the cyclic lap decomposition in Section 2.3 and Section 3.2 of
`OrbitsOfToricPromotionOnBridgeSums.tex` (Lemma 14 proof
`OrbitsOfToricPromotionOnBridgeSums.tex:396-450`, Theorem 10 proof
`OrbitsOfToricPromotionOnBridgeSums.tex:544-605`).
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

/-! ### 1. Pair-Block Lists, Sweep, and Lap Evolution on `⊤ ⊕g ⊥` -/

section Laps

private def stateListP {V W : Type*} (P : List (V × List W)) : List (V ⊕ W) :=
  (P.map fun p ↦ .inl p.1 :: p.2.map .inr).flatten

private lemma stateListP_nil {V W : Type*} : stateListP ([] : List (V × List W)) = [] := rfl

private lemma stateListP_cons {V W : Type*} (k : V) (w : List W) (P : List (V × List W)) :
    stateListP ((k, w) :: P) = .inl k :: (w.map .inr ++ stateListP P) := by
  simp [stateListP]

private lemma stateListP_append {V W : Type*} (P₁ P₂ : List (V × List W)) :
    stateListP (P₁ ++ P₂) = stateListP P₁ ++ stateListP P₂ := by
  simp [stateListP, List.map_append, List.flatten_append]

private lemma length_stateListP {V W : Type*} (P : List (V × List W)) :
    (stateListP P).length = P.length + (P.map fun p ↦ p.2.length).sum := by
  induction P with
  | nil => simp [stateListP]
  | cons p P ih =>
    rcases p with ⟨k, w⟩
    rw [stateListP_cons, List.length_cons, List.length_append, List.length_map, ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma mem_stateListP_inl_iff {V W : Type*} (P : List (V × List W)) (k : V) :
    Sum.inl k ∈ stateListP P ↔ k ∈ P.map Prod.fst := by
  induction P with
  | nil => simp [stateListP]
  | cons p P ih =>
    rcases p with ⟨a, w⟩
    rw [stateListP_cons, List.mem_cons, List.mem_append, List.mem_map, ih, List.map_cons,
      List.mem_cons]
    constructor
    · rintro (h | ⟨⟨w', _, h⟩ | hk⟩)
      · exact Or.inl (Sum.inl.inj h)
      · exact absurd h (by simp)
      · exact Or.inr hk
    · rintro (rfl | hk)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hk)

private lemma nodup_fst_of_nodup_stateListP {V W : Type*} {P : List (V × List W)}
    (hnodup : (stateListP P).Nodup) : (P.map Prod.fst).Nodup := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rcases p with ⟨a, w⟩
    rw [stateListP_cons] at hnodup
    have h1 : Sum.inl a ∉ w.map Sum.inr ++ stateListP P := (List.nodup_cons.mp hnodup).1
    have h2 : (stateListP P).Nodup := (List.nodup_append.mp (List.nodup_cons.mp hnodup).2).2.1
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun ha ↦ h1 (List.mem_append_right _ ((mem_stateListP_inl_iff P a).mpr ha)), ih h2⟩

private def splitBlocks {V W : Type*} : List (V ⊕ W) → List W × List (V × List W)
  | [] => ([], [])
  | .inr w :: xs => let p := splitBlocks xs; (w :: p.1, p.2)
  | .inl k :: xs => let p := splitBlocks xs; ([], (k, p.1) :: p.2)

private lemma splitBlocks_reconstruct {V W : Type*} (l : List (V ⊕ W)) :
    (splitBlocks l).1.map Sum.inr ++ stateListP (splitBlocks l).2 = l := by
  induction l with
  | nil => simp [splitBlocks, stateListP]
  | cons x xs ih =>
    cases x with
    | inr w =>
      dsimp only [splitBlocks]
      rw [List.map_cons, List.cons_append, ih]
    | inl k =>
      dsimp only [splitBlocks]
      rw [List.map_nil, List.nil_append, stateListP_cons, ih]

private lemma splitBlocks_cons_inl {V W : Type*} (k : V) (xs : List (V ⊕ W)) :
    splitBlocks (.inl k :: xs) = ([], (k, (splitBlocks xs).1) :: (splitBlocks xs).2) := rfl

private def appendLast {V W : Type*} : List (V × List W) → List W → List (V × List W)
  | [], _ => []
  | [(k, w₀)], w => [(k, w₀ ++ w)]
  | p :: ps, w => p :: appendLast ps w

private lemma stateListP_appendLast {V W : Type*} {P : List (V × List W)} (hP : P ≠ [])
    (w : List W) :
    stateListP (appendLast P w) = stateListP P ++ w.map .inr := by
  induction P with
  | nil => exact (hP rfl).elim
  | cons p ps ih =>
    cases ps with
    | nil =>
      rcases p with ⟨k, w₀⟩
      simp [appendLast, stateListP_cons, stateListP_nil, List.map_append]
    | cons q qs =>
      rcases p with ⟨k, w₀⟩
      change stateListP ((k, w₀) :: appendLast (q :: qs) w) = _
      rw [stateListP_cons, stateListP_cons, ih (by simp)]
      simp [List.append_assoc]

private lemma appendLast_append_singleton {V W : Type*} (P : List (V × List W)) (k : V)
    (w₀ w : List W) :
    appendLast (P ++ [(k, w₀)]) w = P ++ [(k, w₀ ++ w)] := by
  induction P with
  | nil => simp [appendLast]
  | cons p ps ih =>
    cases ps with
    | nil => simp [appendLast]
    | cons q qs =>
      change p :: appendLast ((q :: qs) ++ [(k, w₀)]) w = p :: ((q :: qs) ++ [(k, w₀ ++ w)])
      rw [ih]

private lemma appendLast_append_nil {V W : Type*} (P : List (V × List W)) (k : V) (w : List W) :
    appendLast (P ++ [(k, [])]) w = P ++ [(k, w)] :=
  appendLast_append_singleton P k [] w

private lemma sweep_inr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]
    (hG : G = (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))
    (hN2 : 2 ≤ Fintype.card (V ⊕ W)) (s : ToricState (V ⊕ W)) (t : ℕ) (k : V)
    (ws : List W) (tail : List (V ⊕ W))
    (hord : orderList (G.toricPromotion^[t] s) = .inl k :: (ws.map .inr ++ tail)) :
    orderList (G.toricPromotion^[t + ws.length] s) = .inl k :: (tail ++ ws.map .inr) := by
  have aux : ∀ (j : ℕ) (ws₁ ws₂ : List W) (t0 : ℕ), ws₁.length = j →
      orderList (G.toricPromotion^[t0] s) =
        .inl k :: (ws₁.map .inr ++ tail ++ ws₂.map .inr) →
      orderList (G.toricPromotion^[t0 + j] s) =
        .inl k :: (tail ++ (ws₂ ++ ws₁).map .inr) := by
    intro j
    induction j with
    | zero =>
      intro ws₁ ws₂ t0 hlen hcur
      have hnil : ws₁ = [] := List.length_eq_zero_iff.mp hlen
      subst hnil
      simpa using hcur
    | succ j ih =>
      intro ws₁ ws₂ t0 hlen hcur
      cases ws₁ with
      | nil => simp at hlen
      | cons w ws₁' =>
        have hstep_ord : orderList (G.toricPromotion^[t0] s) =
            .inl k :: .inr w :: (ws₁'.map .inr ++ tail ++ ws₂.map .inr) := by
          simpa [List.cons_append, List.append_assoc] using hcur
        have hcoin : (G.toricPromotion^[t0] s).coin = .inl k := by
          have h0 := congrArg (fun l : List (V ⊕ W) ↦ l[0]?) hstep_ord
          rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega),
            orderList_get_zero] at h0
          simpa using h0
        have hnext : (G.toricPromotion^[t0] s).nextCoin = .inr w := by
          have h1 := congrArg (fun l : List (V ⊕ W) ↦ l[1]?) hstep_ord
          rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega),
            orderList_get_one _ hN2] at h1
          simpa using h1
        have hnadj :
            ¬ G.Adj (G.toricPromotion^[t0] s).coin (G.toricPromotion^[t0] s).nextCoin := by
          rw [hcoin, hnext, hG]; simp
        have hnext_ord := orderList_toricPromotion_of_not_adj G hN2 hnadj hstep_ord
        rw [← Function.iterate_succ_apply' G.toricPromotion t0 s] at hnext_ord
        have hnext_ord' : orderList (G.toricPromotion^[t0 + 1] s) =
            .inl k :: (ws₁'.map .inr ++ tail ++ (ws₂ ++ [w]).map .inr) := by
          simpa [List.map_append, List.append_assoc] using hnext_ord
        have ih' := ih ws₁' (ws₂ ++ [w]) (t0 + 1) (by simpa using hlen) hnext_ord'
        rw [show t0 + 1 + j = t0 + (j + 1) by omega] at ih'
        simpa [List.append_assoc] using ih'
  simpa using aux ws.length ws [] t rfl (by simpa [List.append_assoc] using hord)

private lemma macroStep_P {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]
    (hG : G = (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))
    (hN2 : 2 ≤ Fintype.card (V ⊕ W)) (s : ToricState (V ⊕ W)) (t : ℕ) (k : V)
    (w : List W) {P' : List (V × List W)} (hP' : P' ≠ [])
    (hord : orderList (G.toricPromotion^[t] s) = stateListP ((k, w) :: P')) :
    orderList (G.toricPromotion^[t + (w.length + 1)] s) =
      stateListP (appendLast P' w ++ [(k, [])]) := by
  rcases List.exists_cons_of_ne_nil hP' with ⟨⟨k', w'⟩, Q, hP'_eq⟩
  have h1 := sweep_inr G hG hN2 s t k w (stateListP P') (by
    rw [← stateListP_cons]; exact hord)
  have h1' : orderList (G.toricPromotion^[t + w.length] s) =
      .inl k :: .inl k' :: (w'.map .inr ++ stateListP Q ++ w.map .inr) := by
    rw [h1, hP'_eq, stateListP_cons]
    simp [List.append_assoc]
  have hnodup := nodup_orderList (G.toricPromotion^[t + w.length] s)
  rw [h1'] at hnodup
  have hne : k ≠ k' := by
    intro heq; subst heq
    exact (List.nodup_cons.mp hnodup).1 List.mem_cons_self
  have hcoin : (G.toricPromotion^[t + w.length] s).coin = .inl k := by
    have h0 := congrArg (fun l : List (V ⊕ W) ↦ l[0]?) h1'
    rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega), orderList_get_zero] at h0
    simpa using h0
  have hnext : (G.toricPromotion^[t + w.length] s).nextCoin = .inl k' := by
    have h1get := congrArg (fun l : List (V ⊕ W) ↦ l[1]?) h1'
    rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega),
      orderList_get_one _ hN2] at h1get
    simpa using h1get
  have hadj : G.Adj (G.toricPromotion^[t + w.length] s).coin
      (G.toricPromotion^[t + w.length] s).nextCoin := by
    rw [hcoin, hnext, hG]; simp [hne]
  have h2 := orderList_toricPromotion_of_adj G hN2 hadj h1'
  rw [← Function.iterate_succ_apply' G.toricPromotion (t + w.length) s] at h2
  change orderList (G.toricPromotion^[t + (w.length + 1)] s) = _ at h2
  rw [h2, stateListP_append, stateListP_appendLast hP', stateListP_cons, stateListP_nil,
    hP'_eq, stateListP_cons]
  simp [List.append_assoc]

private def shiftAcc {V W : Type*} :
    List (V × List W) → List (V × List W) → V → List (V × List W) × V
  | [], done, k_trail => (done, k_trail)
  | (k, w) :: todo, done, k_trail => shiftAcc todo (done ++ [(k_trail, w)]) k

private def shiftTime {V W : Type*} (todo : List (V × List W)) : ℕ :=
  (todo.map fun p ↦ p.2.length + 1).sum

private lemma shiftTime_eq_length_add_sum {V W : Type*} (todo : List (V × List W)) :
    shiftTime todo = todo.length + (todo.map fun p ↦ p.2.length).sum := by
  induction todo with
  | nil => simp [shiftTime]
  | cons p todo ih =>
    simp only [shiftTime, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private lemma shiftAcc_fst {V W : Type*} (todo done : List (V × List W)) (k_trail : V) :
    (shiftAcc todo done k_trail).1.map Prod.fst ++ [(shiftAcc todo done k_trail).2] =
      done.map Prod.fst ++ k_trail :: todo.map Prod.fst := by
  induction todo generalizing done k_trail with
  | nil => simp [shiftAcc]
  | cons p todo ih =>
    rcases p with ⟨k, w⟩
    simp only [shiftAcc, List.map_cons]
    rw [ih (done ++ [(k_trail, w)]) k]
    simp [List.append_assoc]

private lemma shiftAcc_snd {V W : Type*} (todo done : List (V × List W)) (k_trail : V) :
    (shiftAcc todo done k_trail).1.map Prod.snd = done.map Prod.snd ++ todo.map Prod.snd := by
  induction todo generalizing done k_trail with
  | nil => simp [shiftAcc]
  | cons p todo ih =>
    rcases p with ⟨k, w⟩
    simp only [shiftAcc, List.map_cons]
    rw [ih (done ++ [(k_trail, w)]) k]
    simp [List.append_assoc]

private lemma list_eq_of_map_fst_snd {α β : Type*} {l₁ l₂ : List (α × β)}
    (hf : l₁.map Prod.fst = l₂.map Prod.fst) (hs : l₁.map Prod.snd = l₂.map Prod.snd) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons p l₁ ih =>
    cases l₂ with
    | nil => simp at hf
    | cons q l₂ =>
      simp only [List.map_cons, List.cons.injEq] at hf hs
      exact congrArg₂ List.cons (Prod.ext hf.1 hs.1) (ih hf.2 hs.2)

private lemma shiftLoop {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]
    (hG : G = (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))
    (hN2 : 2 ≤ Fintype.card (V ⊕ W)) (s : ToricState (V ⊕ W))
    (todo done : List (V × List W)) (k_trail : V) (t : ℕ)
    (hord : orderList (G.toricPromotion^[t] s) =
      stateListP (todo ++ done ++ [(k_trail, [])])) :
    orderList (G.toricPromotion^[t + shiftTime todo] s) =
      stateListP ((shiftAcc todo done k_trail).1 ++ [((shiftAcc todo done k_trail).2, [])]) := by
  induction todo generalizing done k_trail t with
  | nil => simpa [shiftTime, shiftAcc] using hord
  | cons p todo ih =>
    rcases p with ⟨k, w⟩
    have hP' : todo ++ done ++ [(k_trail, [])] ≠ [] := by simp
    have h1 := macroStep_P G hG hN2 s t k w hP' (by simpa [List.append_assoc] using hord)
    rw [appendLast_append_nil] at h1
    have ih' := ih (done ++ [(k_trail, w)]) k (t + (w.length + 1))
      (by simpa [List.append_assoc] using h1)
    rw [show shiftTime ((k, w) :: todo) = (w.length + 1) + shiftTime todo from rfl,
      ← add_assoc]
    simpa [shiftAcc] using ih'

private lemma oneLap {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]
    (hG : G = (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))
    (hN2 : 2 ≤ Fintype.card (V ⊕ W)) (s : ToricState (V ⊕ W))
    (C : List (V × List W)) (k_trail : V) (hC : C ≠ []) (t : ℕ)
    (hord : orderList (G.toricPromotion^[t] s) = stateListP (C ++ [(k_trail, [])])) :
    let ks := C.map Prod.fst
    let ws := C.map Prod.snd
    let C' := ks.zip (ws.rotate 1)
    orderList (G.toricPromotion^[t + (Fintype.card (V ⊕ W) + (ws.headD []).length)] s) =
      stateListP (C' ++ [(k_trail, [])]) := by
  have h1 := shiftLoop G hG hN2 s C [] k_trail t (by simpa using hord)
  set res := shiftAcc C [] k_trail
  have hfst : res.1.map Prod.fst ++ [res.2] = k_trail :: C.map Prod.fst := by
    simpa [res] using shiftAcc_fst C [] k_trail
  have hsnd : res.1.map Prod.snd = C.map Prod.snd := by
    simpa [res] using shiftAcc_snd C [] k_trail
  rcases List.exists_cons_of_ne_nil hC with ⟨⟨k₀, w₀⟩, C_tail, hC_eq⟩
  have hres_ne : res.1 ≠ [] := by
    intro he
    have := congrArg List.length hsnd
    rw [he, hC_eq] at this
    simp at this
  rcases List.exists_cons_of_ne_nil hres_ne with ⟨⟨r₀, rw₀⟩, R_tail, hR_eq⟩
  have hr₀ : r₀ = k_trail := by
    have := congrArg (fun l : List V ↦ l[0]?) hfst
    rw [hR_eq] at this
    simpa using this
  have hrw₀ : rw₀ = w₀ := by
    have := congrArg (fun l : List (List W) ↦ l[0]?) hsnd
    rw [hR_eq, hC_eq] at this
    simpa using this
  have h1_rw : orderList (G.toricPromotion^[t + shiftTime C] s) =
      stateListP ((r₀, rw₀) :: (R_tail ++ [(res.2, [])])) := by
    rw [hR_eq, List.cons_append] at h1
    exact h1
  have h2 := macroStep_P G hG hN2 s (t + shiftTime C) r₀ rw₀ (by simp) h1_rw
  rw [appendLast_append_nil, hr₀, hrw₀] at h2
  have hlen_ord : Fintype.card (V ⊕ W) =
      (C.length + 1) + (C.map fun p ↦ p.2.length).sum := by
    have := congrArg List.length hord
    rw [length_orderList, length_stateListP] at this
    simpa [List.map_append, List.sum_append] using this
  have htime : shiftTime C + (w₀.length + 1) =
      Fintype.card (V ⊕ W) + ((C.map Prod.snd).headD []).length := by
    rw [shiftTime_eq_length_add_sum, hlen_ord, hC_eq]
    simp only [List.map_cons, List.headD_cons]
    omega
  rw [add_assoc t, htime] at h2
  dsimp only
  rw [h2]
  congr 1
  have hfst_tail : R_tail.map Prod.fst ++ [res.2] = C.map Prod.fst := by
    rw [hR_eq, List.map_cons, List.cons_append, List.cons.injEq] at hfst
    exact hfst.2
  have hsnd_tail : R_tail.map Prod.snd ++ [w₀] = (C.map Prod.snd).rotate 1 := by
    rw [hR_eq, hC_eq] at hsnd
    have hthis : w₀ :: (C_tail.map Prod.snd) = C.map Prod.snd := by simp [hC_eq]
    have hrt : R_tail.map Prod.snd = C_tail.map Prod.snd := by
      simpa [hrw₀] using hsnd
    rw [hrt, ← hthis, List.rotate_cons_succ, List.rotate_zero]
  have hzip : R_tail ++ [(res.2, w₀)] = (C.map Prod.fst).zip ((C.map Prod.snd).rotate 1) := by
    refine list_eq_of_map_fst_snd ?_ ?_
    · rw [List.map_append, List.map_singleton, hfst_tail,
        List.map_fst_zip (by simp [List.length_rotate])]
    · rw [List.map_append, List.map_singleton, hsnd_tail,
        List.map_snd_zip (by simp [List.length_rotate])]
  rw [← hzip]

private lemma headD_rotate_eq {α : Type*} (l : List α) (d : α) (ℓ : ℕ) (hℓ : ℓ < l.length) :
    (l.rotate ℓ).headD d = l[ℓ] := by
  have hne : l.rotate ℓ ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_rotate]; omega)
  rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, hx⟩
  have h0 : (l.rotate ℓ)[0]? = some x := by rw [hx]; rfl
  rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
    List.getElem_rotate, zero_add] at h0
  simp only [Nat.mod_eq_of_lt hℓ, Option.some.injEq] at h0
  rw [hx, List.headD_cons, h0]

private lemma multiLap {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]
    (hG : G = (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))
    (hN2 : 2 ≤ Fintype.card (V ⊕ W)) (s : ToricState (V ⊕ W)) (t₀ : ℕ)
    (ks : List V) (ws : List (List W)) (k_trail : V) (hks : ks ≠ [])
    (hlen : ks.length = ws.length)
    (hord : orderList (G.toricPromotion^[t₀] s) = stateListP (ks.zip ws ++ [(k_trail, [])])) :
    ∀ ℓ : ℕ, ℓ ≤ ws.length →
      let extra := ∑ j ∈ Finset.range ℓ, (ws[j]?.getD []).length
      orderList (G.toricPromotion^[t₀ + (ℓ * Fintype.card (V ⊕ W) + extra)] s) =
        stateListP (ks.zip (ws.rotate ℓ) ++ [(k_trail, [])]) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro _
    simpa using hord
  | succ ℓ ih =>
    intro hℓ
    have hih := ih (Nat.le_of_succ_le hℓ)
    set extra := ∑ j ∈ Finset.range ℓ, (ws[j]?.getD []).length
    set C := ks.zip (ws.rotate ℓ)
    have hC : C ≠ [] := by
      intro he
      have := congrArg List.length he
      rw [List.length_zip, List.length_rotate, ← hlen, min_self] at this
      exact hks (List.length_eq_zero_iff.mp this)
    have h1 := oneLap G hG hN2 s C k_trail hC (t₀ + (ℓ * Fintype.card (V ⊕ W) + extra)) hih
    dsimp only at h1
    have hC_fst : C.map Prod.fst = ks := List.map_fst_zip (by simp [hlen, List.length_rotate])
    have hC_snd : C.map Prod.snd = ws.rotate ℓ :=
      List.map_snd_zip (by simp [hlen, List.length_rotate])
    have hw_idx : (C.map Prod.snd).headD [] = ws[ℓ]'(by omega) := by
      rw [hC_snd, headD_rotate_eq ws [] ℓ (by omega)]
    have hnext_extra : extra + (ws[ℓ]'(by omega)).length =
        ∑ j ∈ Finset.range (ℓ + 1), (ws[j]?.getD []).length := by
      rw [Finset.sum_range_succ, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hC_fst, hC_snd, List.rotate_rotate] at h1
    rw [show t₀ + (ℓ * Fintype.card (V ⊕ W) + extra) +
        (Fintype.card (V ⊕ W) + ((ws.rotate ℓ).headD []).length) =
        t₀ + ((ℓ + 1) * Fintype.card (V ⊕ W) +
          ∑ j ∈ Finset.range (ℓ + 1), (ws[j]?.getD []).length) by
      rw [← hC_snd, hw_idx, ← hnext_extra, Nat.add_mul, one_mul]; omega] at h1
    exact h1

end Laps

/-! ### 2. Public Coin-Invariance and Return Theorems -/

section PublicTheorems

/-- If the coin starts in `Sum.inl` of `(⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)`, it remains
in `Sum.inl` at every future step. -/
theorem top_sum_bot_coin_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableRel (((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))).Adj]
    (s : ToricState (V ⊕ W)) {k₀ : V} (hs : s.coin = .inl k₀) (t : ℕ) :
    ∃ k : V, (((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).toricPromotion^[t] s).coin = .inl k :=
  toricPromotion_sum_coin_inl (⊤ : SimpleGraph V) (⊥ : SimpleGraph W) s hs t

/-- On `G := (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)` with `n = Fintype.card V ≥ 1`,
`e = Fintype.card W ≥ 1`, and `N = n + e`, if `s.coin = .inl k₀`, then after `n * (N - 1)` steps
`G` reaches `ToricState.cyc^[e] s`. -/
theorem top_sum_bot_return_cyc {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W]
    [DecidableRel (((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W))).Adj]
    (s : ToricState (V ⊕ W)) {k₀ : V} (hs : s.coin = .inl k₀) :
    ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).toricPromotion^[
        Fintype.card V * (Fintype.card (V ⊕ W) - 1)] s =
      ToricState.cyc^[Fintype.card W] s := by
  classical
  let G := (⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)
  let n := Fintype.card V
  let e := Fintype.card W
  let N := Fintype.card (V ⊕ W)
  have hn : 1 ≤ n := Fintype.card_pos
  have he : 1 ≤ e := Fintype.card_pos
  have hN_sum : N = n + e := Fintype.card_sum
  have hN2 : 2 ≤ N := by omega
  have hmod_ne : (n * (N - 1)) % N = e % N := by
    have heq : n * (N - 1) + n = n * N := by
      rw [Nat.mul_sub_left_distrib, mul_one,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_right n (by omega))]
    have h1 : (n * (N - 1) + n) % N = 0 := by rw [heq, Nat.mul_mod_left]
    have h2 : (e + n) % N = 0 := by rw [show e + n = N by omega, Nat.mod_self]
    have hadd : (n * (N - 1)) % N + n % N ≡ e % N + n % N [MOD N] := by
      rw [Nat.ModEq, ← Nat.add_mod, ← Nat.add_mod, h1, h2]
    have heq_mod := Nat.ModEq.add_right_cancel' (n % N) hadd
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at heq_mod
    exact heq_mod
  rw [← cyc_iterate_of_mod_eq s hmod_ne]
  refine eq_cyc_of_iterate_orderList_eq G ?_
  obtain ⟨tail, hord_cons⟩ : ∃ tail, orderList s = .inl k₀ :: tail := by
    cases h : orderList s with
    | nil =>
      have := congrArg List.length h
      rw [length_orderList] at this
      exact absurd (by omega : Fintype.card (V ⊕ W) = 0) (by omega)
    | cons x xs =>
      have hx : x = .inl k₀ := by
        have h0 := congrArg (fun l : List (V ⊕ W) ↦ l[0]?) h
        rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega), orderList_get_zero,
          hs] at h0
        simpa using h0.symm
      exact ⟨xs, by rw [hx]⟩
  set P₀ := (splitBlocks (orderList s)).2
  have hP₀_rec : stateListP P₀ = orderList s := by
    have hrec := splitBlocks_reconstruct (orderList s)
    rw [hord_cons, splitBlocks_cons_inl] at hrec
    simpa [P₀, splitBlocks_cons_inl, hord_cons] using hrec
  have hP₀_nodup_k : (P₀.map Prod.fst).Nodup :=
    nodup_fst_of_nodup_stateListP (hP₀_rec.symm ▸ nodup_orderList s)
  have hP₀_mem_k : ∀ k : V, k ∈ P₀.map Prod.fst := fun k ↦
    (mem_stateListP_inl_iff P₀ k).mp (hP₀_rec.symm ▸ mem_orderList s (.inl k))
  have hP₀_len : P₀.length = n := by
    have hset : (P₀.map Prod.fst).toFinset = (Finset.univ : Finset V) :=
      Finset.eq_univ_iff_forall.mpr fun k ↦ List.mem_toFinset.mpr (hP₀_mem_k k)
    have hcard := congrArg Finset.card hset
    rw [List.toFinset_card_of_nodup hP₀_nodup_k, List.length_map, Finset.card_univ] at hcard
    exact hcard
  have hP₀_sum_len : (P₀.map fun p ↦ p.2.length).sum = e := by
    have hlen := congrArg List.length hP₀_rec
    rw [length_stateListP, length_orderList, hP₀_len] at hlen
    omega
  rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
  · have hP₀_single : ∃ A₀ : List W, P₀ = [(k₀, A₀)] := by
      cases hP : P₀ with
      | nil => rw [hP] at hP₀_len; simp at hP₀_len; omega
      | cons p ps =>
        cases ps with
        | nil =>
          rcases p with ⟨k', A₀⟩
          have hk' : k' = k₀ := by
            have := hP₀_rec; rw [hP, stateListP_cons, hord_cons] at this
            simpa using congrArg List.head? this
          exact ⟨A₀, by rw [hk']⟩
        | cons _ _ =>
          rw [hP] at hP₀_len; simp at hP₀_len; omega
    obtain ⟨A₀, hA₀⟩ := hP₀_single
    have hord_A₀ : orderList s = .inl k₀ :: (A₀.map .inr ++ []) := by
      rw [← hP₀_rec, hA₀, stateListP_cons, stateListP_nil]
    have hlen_A₀ : A₀.length = N - 1 := by
      have := congrArg List.length hord_A₀
      rw [length_orderList, List.length_cons, List.length_append, List.length_map,
        List.length_nil] at this
      omega
    have hsw := sweep_inr G rfl hN2 s 0 k₀ A₀ [] (by simpa using hord_A₀)
    have htm : 0 + A₀.length = Fintype.card V * (Fintype.card (V ⊕ W) - 1) := by
      rw [zero_add, hlen_A₀, show Fintype.card V = 1 from hn1.symm, one_mul]
    rw [htm] at hsw
    rw [hsw]
    simpa using hord_A₀.symm
  · have hP₀_split : ∃ (k₀' : V) (A₀ : List W) (Q : List (V × List W))
        (k_last : V) (A_last : List W),
        P₀ = (k₀', A₀) :: Q ++ [(k_last, A_last)] ∧ k₀' = k₀ := by
      have hP₀_ne : P₀ ≠ [] := by intro h; rw [h] at hP₀_len; simp at hP₀_len; omega
      rcases List.exists_cons_of_ne_nil hP₀_ne with ⟨⟨k₀', A₀⟩, tailP, htailP⟩
      have htailP_ne : tailP ≠ [] := by
        intro h; rw [htailP, h] at hP₀_len; simp at hP₀_len; omega
      obtain ⟨Q, ⟨k_last, A_last⟩, hQ⟩ : ∃ Q p, tailP = Q ++ [p] := by
        induction tailP using List.reverseRecOn with
        | nil => exact (htailP_ne rfl).elim
        | append_singleton Q p _ => exact ⟨Q, p, rfl⟩
      have hk₀' : k₀' = k₀ := by
        have := hP₀_rec
        rw [htailP, stateListP_cons, hord_cons] at this
        simpa using congrArg List.head? this
      exact ⟨k₀', A₀, Q, k_last, A_last, by rw [htailP, hQ, List.cons_append], hk₀'⟩
    obtain ⟨k₀', A₀, Q, k_last, A_last, hP₀_eq, hk₀'_eq⟩ := hP₀_split
    rw [hk₀'_eq] at hP₀_eq
    have hQ_len : Q.length = n - 2 := by
      have := congrArg List.length hP₀_eq
      rw [hP₀_len, List.length_append, List.length_cons, List.length_singleton] at this
      omega
    have hsum_A : A₀.length + (Q.map fun p ↦ p.2.length).sum + A_last.length = e := by
      rw [← hP₀_sum_len, hP₀_eq]
      simp [List.map_append, List.sum_append]
      omega
    have hord0 : orderList (G.toricPromotion^[0] s) =
        stateListP ((k₀, A₀) :: (Q ++ [(k_last, A_last)])) := by
      simp [← hP₀_rec, hP₀_eq]
    have hmacro0 := macroStep_P G rfl hN2 s 0 k₀ A₀ (by simp) hord0
    rw [zero_add, appendLast_append_singleton] at hmacro0
    let todo₀ := Q ++ [(k_last, A_last ++ A₀)]
    have hshift := shiftLoop G rfl hN2 s todo₀ [] k₀ (A₀.length + 1)
      (by simpa [todo₀, List.append_assoc] using hmacro0)
    set res := shiftAcc todo₀ [] k₀
    have hfst : res.1.map Prod.fst ++ [res.2] = k₀ :: (Q.map Prod.fst ++ [k_last]) := by
      simpa [res, todo₀, List.map_append] using shiftAcc_fst todo₀ [] k₀
    have hsnd : res.1.map Prod.snd = Q.map Prod.snd ++ [A_last ++ A₀] := by
      simpa [res, todo₀, List.map_append] using shiftAcc_snd todo₀ [] k₀
    have hfst' : res.1.map Prod.fst ++ [res.2] = (k₀ :: Q.map Prod.fst) ++ [k_last] := by
      simpa [List.cons_append] using hfst
    have hlen_res : (res.1.map Prod.fst).length = (k₀ :: Q.map Prod.fst).length := by
      have := congrArg List.length hsnd
      simp [List.length_map, hQ_len] at this ⊢
      omega
    have hres_fst_eq : res.1.map Prod.fst = k₀ :: Q.map Prod.fst :=
      (List.append_inj hfst' hlen_res).1
    have hres_trail_eq : res.2 = k_last :=
      List.singleton_inj.mp (List.append_inj hfst' hlen_res).2
    let ks := k₀ :: Q.map Prod.fst
    let ws := Q.map Prod.snd ++ [A_last ++ A₀]
    have hres_zip : res.1 = ks.zip ws := by
      refine list_eq_of_map_fst_snd ?_ ?_
      · rw [hres_fst_eq, List.map_fst_zip (by simp [ks, ws, hQ_len])]
      · rw [hsnd, List.map_snd_zip (by simp [ks, ws, hQ_len])]
    have hshift_time : shiftTime todo₀ = N - 1 := by
      rw [shiftTime_eq_length_add_sum]
      simp only [todo₀, List.length_append, List.length_singleton, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      omega
    have ht1_eq : (A₀.length + 1) + shiftTime todo₀ = N + A₀.length := by
      rw [hshift_time]; omega
    rw [ht1_eq, hres_zip, hres_trail_eq] at hshift
    have hmulti := multiLap G rfl hN2 s (N + A₀.length) ks ws k_last
      (by simp [ks]) (by simp [ks, ws, hQ_len]) hshift (n - 2) (by simp [ws, hQ_len])
    have hrot_n2 : ws.rotate (n - 2) = (A_last ++ A₀) :: Q.map Prod.snd := by
      have hlen_ws : ws.length = n - 1 := by simp [ws, hQ_len]; omega
      have hlen_Q : (Q.map Prod.snd).length = n - 2 := by rw [List.length_map, hQ_len]
      apply List.ext_getElem
      · simp [hlen_ws, hlen_Q]; omega
      intro i hi1 hi2
      rw [List.getElem_rotate]
      rcases i with _ | j
      · have hidx : (0 + (n - 2)) % ws.length = (Q.map Prod.snd).length := by
          rw [zero_add, hlen_Q, hlen_ws, Nat.mod_eq_of_lt (by omega)]
        have hel : ws[(0 + (n - 2)) % ws.length]'
            (Nat.mod_lt _ (by omega : 0 < ws.length)) = A_last ++ A₀ := by
          simp_rw [hidx]
          dsimp only [ws]
          rw [List.getElem_append_right (le_rfl)]
          simp
        exact hel
      · have hj : j < (Q.map Prod.snd).length := by simp only [List.length_cons] at hi2; omega
        have hidx : (j + 1 + (n - 2)) % ws.length = j := by
          rw [hlen_ws, show j + 1 + (n - 2) = j + (n - 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by rw [hlen_Q] at hj; omega)]
        have hel : ws[(j + 1 + (n - 2)) % ws.length]'
            (Nat.mod_lt _ (by omega : 0 < ws.length)) = (Q.map Prod.snd)[j] := by
          simp_rw [hidx]
          dsimp only [ws]
          exact List.getElem_append_left hj
        exact hel
    have hzip_n2 : ks.zip (ws.rotate (n - 2)) = (k₀, A_last ++ A₀) :: Q := by
      rw [hrot_n2]
      dsimp only [ks]
      rw [List.zip_cons_cons]
      have hzip_self : ∀ (L : List (V × List W)), (L.map Prod.fst).zip (L.map Prod.snd) = L := by
        intro L
        induction L with
        | nil => rfl
        | cons p L' ih => simp [ih]
      rw [hzip_self Q]
    have hextra_n2 : ∑ j ∈ Finset.range (n - 2), (ws[j]?.getD []).length =
        (Q.map fun p ↦ p.2.length).sum := by
      have hsum_range : ∀ (L : List (V × List W)) (tl : List (List W)),
          ∑ j ∈ Finset.range L.length, ((L.map Prod.snd ++ tl)[j]?.getD []).length =
            (L.map fun p ↦ p.2.length).sum := by
        intro L tl
        induction L with
        | nil => simp
        | cons p L' ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.cons_append,
            List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.sum_cons, add_comm]
          simp only [List.getElem?_cons_succ]
          rw [ih]
      rw [← hQ_len]
      exact hsum_range Q [A_last ++ A₀]
    dsimp only at hmulti
    rw [hzip_n2, stateListP_append, stateListP_cons, List.map_append] at hmulti
    have hsw := sweep_inr G rfl hN2 s
      (N + A₀.length + ((n - 2) * N + (Q.map fun p ↦ p.2.length).sum)) k₀ A_last
      (A₀.map .inr ++ stateListP Q ++ stateListP [(k_last, [])])
      (by
        rw [← hextra_n2]
        simpa [N, List.append_assoc] using hmulti)
    have htime_total :
        N + A₀.length + ((n - 2) * N + (Q.map fun p ↦ p.2.length).sum) + A_last.length =
          n * (N - 1) := by
      have hmul1 : N + (n - 2) * N = (n - 1) * N := by
        calc N + (n - 2) * N = 1 * N + (n - 2) * N := by rw [one_mul]
          _ = (1 + (n - 2)) * N := (Nat.add_mul 1 (n - 2) N).symm
          _ = (n - 1) * N := by rw [show 1 + (n - 2) = n - 1 by omega]
      have hmul2 : (n - 1) * N + e = n * (N - 1) := by
        rw [Nat.sub_mul, one_mul, Nat.mul_sub_left_distrib, mul_one]
        have hle1 : N ≤ n * N := Nat.le_mul_of_pos_left N hn
        have hle2 : n ≤ n * N := Nat.le_mul_of_pos_right n (by omega)
        omega
      omega
    rw [htime_total] at hsw
    have hrec_end :
        .inl k₀ :: (A₀.map .inr ++ stateListP Q ++ stateListP [(k_last, [])] ++ A_last.map .inr) =
          orderList s := by
      rw [← hP₀_rec, hP₀_eq, stateListP_cons, stateListP_append, stateListP_cons, stateListP_nil]
      simp [stateListP_cons, stateListP_nil, List.append_assoc]
    rw [hsw, hrec_end]

end PublicTheorems

end Papers.arxiv_2512_00692
