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

/-!
# Cyclic Order Lists of Stone Diagrams

This module defines the cyclic clockwise replica-order list `orderList s` of a `ToricState X`,
relates `orderList` equality to cyclic shifts `ToricState.cyc`, and proves the single-step rewrite
rules for `orderList (G.toricPromotion s)` in both the adjacent and non-adjacent cases.

## Main declarations

- `Papers.arxiv_2512_00692.orderList`, `Papers.arxiv_2512_00692.orderList_def`
- `Papers.arxiv_2512_00692.cyc_iterate_mod_card`
- `Papers.arxiv_2512_00692.cyc_iterate_of_mod_eq`
- `Papers.arxiv_2512_00692.toricPromotion_iterate_label_val`
- `Papers.arxiv_2512_00692.eq_cyc_of_iterate_orderList_eq`
- `Papers.arxiv_2512_00692.orderList_toricPromotion_of_adj`
- `Papers.arxiv_2512_00692.orderList_toricPromotion_of_not_adj`

## Source correspondence

Corresponds to the stone-diagram cyclic-order formalism in Section 2.1 and Section 2.3 of
`OrbitsOfToricPromotionOnBridgeSums.tex` (L224-245, L396-408).
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

section Helpers

private lemma fin_val_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : ((1 : Fin N) : ℕ) = 1 :=
  Nat.mod_eq_of_lt hN

private lemma rotAdd_inj {N : ℕ} (a : ℕ) {i j : ℕ} (hi : i < N) (hj : j < N)
    (heq : (a + i) % N = (a + j) % N) : i = j := by
  have h1 : (a + i) % N = (a % N + i) % N := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have h2 : (a + j) % N = (a % N + j) % N := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [h1, h2] at heq
  set r := a % N
  have hr : r < N := Nat.mod_lt a (by omega)
  by_cases hir : r + i < N <;> by_cases hjr : r + j < N
  · rw [Nat.mod_eq_of_lt hir, Nat.mod_eq_of_lt hjr] at heq; omega
  · have hj1 : (r + j) % N = r + j - N := by
      rw [← Nat.mod_eq_of_lt (by omega : r + j - N < N)]
      have hsub := Nat.add_sub_cancel' (by omega : N ≤ r + j)
      conv_lhs => rw [← hsub]
      rw [Nat.add_mod_left]
    rw [Nat.mod_eq_of_lt hir, hj1] at heq; omega
  · have hi1 : (r + i) % N = r + i - N := by
      rw [← Nat.mod_eq_of_lt (by omega : r + i - N < N)]
      have hsub := Nat.add_sub_cancel' (by omega : N ≤ r + i)
      conv_lhs => rw [← hsub]
      rw [Nat.add_mod_left]
    rw [hi1, Nat.mod_eq_of_lt hjr] at heq; omega
  · have hi1 : (r + i) % N = r + i - N := by
      rw [← Nat.mod_eq_of_lt (by omega : r + i - N < N)]
      have hsub := Nat.add_sub_cancel' (by omega : N ≤ r + i)
      conv_lhs => rw [← hsub]
      rw [Nat.add_mod_left]
    have hj1 : (r + j) % N = r + j - N := by
      rw [← Nat.mod_eq_of_lt (by omega : r + j - N < N)]
      have hsub := Nat.add_sub_cancel' (by omega : N ≤ r + j)
      conv_lhs => rw [← hsub]
      rw [Nat.add_mod_left]
    rw [hi1, hj1] at heq; omega

/-- Arithmetic helper: modular clockwise shift hits any residue modulo `N > 0`. -/
theorem exists_rotAdd_eq {N : ℕ} (hN : 0 < N) (a b : ℕ) (hb : b < N) :
    ∃ j < N, (a + j) % N = b := by
  let j := (N + b - a % N) % N
  refine ⟨j, Nat.mod_lt _ hN, ?_⟩
  have hr : a % N < N := Nat.mod_lt a hN
  by_cases hle : a % N ≤ b
  · have hj : j = b - a % N := by
      dsimp only [j]
      rw [show N + b - a % N = (b - a % N) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hcalc : (a + j) % N = (a % N + j) % N := (Nat.mod_add_mod a N j).symm
    rw [hcalc, hj, Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt hb]
  · have hj : j = N + b - a % N := by dsimp only [j]; exact Nat.mod_eq_of_lt (by omega)
    have hcalc : (a + j) % N = (a % N + j) % N := (Nat.mod_add_mod a N j).symm
    rw [hcalc, hj, show a % N + (N + b - a % N) = b + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hb]

/-- Modular value of iterating `finRotate N` `k` times on `i : Fin N`. -/
theorem finRotate_iterate_val {N : ℕ} [NeZero N] (i : Fin N) (k : ℕ) :
    ((finRotate N)^[k] i).1 = (i.1 + k) % N := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_apply]
    rcases eq_or_ne N 1 with rfl | hne
    · have hi0 : i.1 = 0 := by omega
      have hlt := ((finRotate 1)^[k] i + 1).isLt; omega
    · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
      rw [Fin.val_add, ih, fin_val_one hN2, Nat.mod_add_mod, add_assoc]

end Helpers

section OrderList

/-- Clockwise list of vertices of `X` starting at `s.coin` in the stone diagram of `s`. -/
@[expose] def orderList {X : Type*} [Fintype X] (s : ToricState X) : List X :=
  (List.finRange (Fintype.card X)).map fun j ↦
    s.labeling.symm ⟨(s.label.1 + j.1) % Fintype.card X, Nat.mod_lt _ s.label.pos⟩

/-- Definitional expansion of `orderList`. -/
theorem orderList_def {X : Type*} [Fintype X] (s : ToricState X) :
    orderList s = (List.finRange (Fintype.card X)).map fun j ↦
      s.labeling.symm ⟨(s.label.1 + j.1) % Fintype.card X, Nat.mod_lt _ s.label.pos⟩ := rfl

/-- The clockwise replica list `orderList s` has length `Fintype.card X`. -/
@[simp] theorem length_orderList {X : Type*} [Fintype X] (s : ToricState X) :
    (orderList s).length = Fintype.card X := by
  rw [orderList_def, List.length_map, List.length_finRange]

/-- Entry `i` of `orderList s` holds label `s.label + i (mod |X|)`. -/
theorem getElem_orderList {X : Type*} [Fintype X] (s : ToricState X) (i : ℕ)
    (hi : i < (orderList s).length) :
    (orderList s)[i] =
      s.labeling.symm ⟨(s.label.1 + i) % Fintype.card X, Nat.mod_lt _ s.label.pos⟩ := by
  have hi' : i < Fintype.card X := by simpa [length_orderList] using hi
  simp [orderList_def]

/-- Every vertex appears at most once in `orderList s`. -/
theorem nodup_orderList {X : Type*} [Fintype X] (s : ToricState X) : (orderList s).Nodup := by
  rw [orderList_def]
  refine (List.nodup_finRange (Fintype.card X)).map fun j₁ j₂ h ↦ ?_
  have h1 := congrArg Fin.val (s.labeling.symm.injective h)
  exact Fin.ext (rotAdd_inj s.label.1 j₁.isLt j₂.isLt h1)

/-- Every vertex `x : X` appears in `orderList s`. -/
theorem mem_orderList {X : Type*} [Fintype X] (s : ToricState X) (x : X) :
    x ∈ orderList s := by
  obtain ⟨j, hj, hmod⟩ := exists_rotAdd_eq s.label.pos s.label.1 (s.labeling x).1
    (s.labeling x).isLt
  rw [List.mem_iff_getElem]
  refine ⟨j, by simpa [length_orderList] using hj, ?_⟩
  rw [getElem_orderList s j (by simpa [length_orderList] using hj)]
  exact s.labeling.symm_apply_eq.mpr (Fin.ext hmod)

/-- Index `0` of `orderList s` is `s.coin`. -/
theorem orderList_get_zero {X : Type*} [Fintype X] (s : ToricState X) :
    (orderList s)[0]'(by rw [length_orderList]; exact s.label.pos) = s.coin := by
  rw [getElem_orderList]
  have hfin : (⟨(s.label.1 + 0) % Fintype.card X, Nat.mod_lt _ s.label.pos⟩ :
      Fin (Fintype.card X)) = s.label :=
    Fin.ext (by simp [Nat.mod_eq_of_lt s.label.isLt])
  rw [hfin]
  rfl

/-- Index `1` of `orderList s` is `s.nextCoin` when `2 ≤ Fintype.card X`. -/
theorem orderList_get_one {X : Type*} [Fintype X] (s : ToricState X)
    (hN2 : 2 ≤ Fintype.card X) :
    (orderList s)[1]'(by rw [length_orderList]; omega) = s.nextCoin := by
  rw [getElem_orderList]
  rfl

/-- Applying `ToricState.cyc` preserves `orderList`. -/
@[simp] theorem orderList_cyc {X : Type*} [Fintype X] (s : ToricState X) :
    orderList s.cyc = orderList s := by
  have hnz : NeZero (Fintype.card X) := s.neZeroCard
  apply List.ext_getElem (by simp [length_orderList])
  intro i hi1 _
  have hi : i < Fintype.card X := by simpa [length_orderList] using hi1
  rw [getElem_orderList, getElem_orderList]
  have hlbl : (s.cyc.label.1 + i) % Fintype.card X = (s.label.1 + 1 + i) % Fintype.card X := by
    rw [ToricState.cyc_label]
    change ((s.label.1 + 1) % Fintype.card X + i) % Fintype.card X = _
    rw [Nat.mod_add_mod]
  refine s.cyc.labeling.symm_apply_eq.mpr ?_
  rw [ToricState.cyc_labeling_apply, Equiv.apply_symm_apply, finRotate_apply]
  apply Fin.ext
  rcases eq_or_ne (Fintype.card X) 1 with h1 | hne
  · have hsub : Subsingleton (Fin (Fintype.card X)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact congrArg Fin.val (@Subsingleton.elim _ hsub _ _)
  · have hN2 : 2 ≤ Fintype.card X := by have := s.label.pos; omega
    have hfin : (⟨(s.label.1 + i) % Fintype.card X, Nat.mod_lt _ s.label.pos⟩ +
        (1 : Fin (Fintype.card X))).1 = (s.label.1 + 1 + i) % Fintype.card X := by
      rw [Fin.val_add, fin_val_one hN2, Nat.mod_add_mod, add_assoc, add_comm i 1, ← add_assoc]
    dsimp only
    rw [hlbl, hfin]

/-- Iterating `ToricState.cyc` preserves `orderList`. -/
@[simp] theorem orderList_cyc_iterate {X : Type*} [Fintype X] (s : ToricState X) (d : ℕ) :
    orderList (ToricState.cyc^[d] s) = orderList s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, orderList_cyc]

/-- Active label value after `d` iterations of `ToricState.cyc`. -/
theorem cyc_iterate_label_val {X : Type*} [Fintype X] (s : ToricState X) (d : ℕ) :
    (ToricState.cyc^[d] s).label.1 = (s.label.1 + d) % Fintype.card X := by
  induction d with
  | zero => simp [Nat.mod_eq_of_lt s.label.isLt]
  | succ d ih =>
    rw [Function.iterate_succ_apply', ToricState.cyc_label]
    change ((ToricState.cyc^[d] s).label.1 + 1) % Fintype.card X = _
    rw [ih, Nat.mod_add_mod, add_assoc]

/-- Two `ToricState`s with equal `orderList` differ by an iterate of `ToricState.cyc`. -/
theorem eq_cyc_of_orderList_eq {X : Type*} [Fintype X] {s₁ s₂ : ToricState X}
    (hord : orderList s₂ = orderList s₁) :
    ∃ d : ℕ, s₂ = ToricState.cyc^[d] s₁ := by
  obtain ⟨d, _, hmod⟩ := exists_rotAdd_eq s₁.label.pos s₁.label.1 s₂.label.1 s₂.label.isLt
  refine ⟨d, ?_⟩
  set t := ToricState.cyc^[d] s₁
  have hlbl : s₂.label = t.label := Fin.ext (by rw [cyc_iterate_label_val, hmod])
  have hord' : orderList s₂ = orderList t := by rw [hord, orderList_cyc_iterate]
  apply ToricState.ext _ hlbl
  apply Equiv.ext
  intro x
  refine s₂.labeling.symm.injective ?_
  rw [s₂.labeling.symm_apply_apply]
  obtain ⟨j, hj, hjm⟩ := exists_rotAdd_eq s₂.label.pos s₂.label.1 (t.labeling x).1
    (t.labeling x).isLt
  have hj1 : j < (orderList s₂).length := by simpa [length_orderList] using hj
  have hj2 : j < (orderList t).length := by simpa [length_orderList] using hj
  have hget := congrArg (fun l : List X ↦ l[j]?) hord'
  simp only [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
    Option.some.injEq] at hget
  rw [getElem_orderList s₂ j hj1, getElem_orderList t j hj2, hlbl] at hget
  have ht : t.labeling x = ⟨(t.label.1 + j) % Fintype.card X, Nat.mod_lt _ t.label.pos⟩ :=
    Fin.ext (by dsimp only; rw [← congrArg Fin.val hlbl, hjm])
  calc
    x = t.labeling.symm (t.labeling x) := (t.labeling.symm_apply_apply x).symm
    _ = t.labeling.symm ⟨(t.label.1 + j) % Fintype.card X, Nat.mod_lt _ t.label.pos⟩ :=
      congrArg t.labeling.symm ht
    _ = s₂.labeling.symm ⟨(t.label.1 + j) % Fintype.card X, Nat.mod_lt _ t.label.pos⟩ := hget.symm
    _ = s₂.labeling.symm (t.labeling x) := congrArg s₂.labeling.symm ht.symm

/-- Active label value after `t` iterations of `G.toricPromotion`. -/
theorem toricPromotion_iterate_label_val {X : Type*} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (s : ToricState X) (t : ℕ) :
    (G.toricPromotion^[t] s).label.1 = (s.label.1 + t) % Fintype.card X := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt s.label.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', toricPromotion_label]
    change ((G.toricPromotion^[t] s).label.1 + 1) % Fintype.card X = _
    rw [ih, Nat.mod_add_mod, add_assoc]

/-- Reducing `ToricState.cyc^[k]` modulo `Fintype.card X`. -/
theorem cyc_iterate_mod_card {X : Type*} [Fintype X] (s : ToricState X) (k : ℕ) :
    ToricState.cyc^[k] s = ToricState.cyc^[k % Fintype.card X] s := by
  conv_lhs => rw [← Nat.div_add_mod k (Fintype.card X), add_comm, Function.iterate_add_apply]
  have hmul : ∀ q (y : ToricState X), ToricState.cyc^[Fintype.card X * q] y = y := fun q ↦ by
    induction q with
    | zero => intro y; rfl
    | succ q ihq =>
      intro y
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ToricState.cyc_iterate_card, ihq]
  rw [hmul]

/-- Two iterates of `ToricState.cyc` with congruent exponents modulo `Fintype.card X` are equal. -/
theorem cyc_iterate_of_mod_eq {X : Type*} [Fintype X] (s : ToricState X) {a b : ℕ}
    (hab : a % Fintype.card X = b % Fintype.card X) :
    ToricState.cyc^[a] s = ToricState.cyc^[b] s := by
  rw [cyc_iterate_mod_card s a, cyc_iterate_mod_card s b, hab]

/-- If `orderList (G.toricPromotion^[t] s) = orderList s`, then
`G.toricPromotion^[t] s = ToricState.cyc^[t] s`. -/
theorem eq_cyc_of_iterate_orderList_eq {X : Type*} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] {s : ToricState X} {t : ℕ}
    (hord : orderList (G.toricPromotion^[t] s) = orderList s) :
    G.toricPromotion^[t] s = ToricState.cyc^[t] s := by
  obtain ⟨d, hd⟩ := eq_cyc_of_orderList_eq hord
  have hlbl := congrArg (fun x : ToricState X ↦ x.label.1) hd
  rw [toricPromotion_iterate_label_val, cyc_iterate_label_val] at hlbl
  have h1 : (s.label.1 + t) % Fintype.card X =
      (s.label.1 + t % Fintype.card X) % Fintype.card X := (Nat.add_mod_mod _ _ _).symm
  have h2 : (s.label.1 + d) % Fintype.card X =
      (s.label.1 + d % Fintype.card X) % Fintype.card X := (Nat.add_mod_mod _ _ _).symm
  have hmod : t % Fintype.card X = d % Fintype.card X :=
    rotAdd_inj s.label.1 (Nat.mod_lt _ s.label.pos) (Nat.mod_lt _ s.label.pos) (by omega)
  rw [hd, cyc_iterate_of_mod_eq s hmod.symm]

/-- Adjacent promotion rotates `orderList s` left by one element
(`a :: b :: rest ↦ b :: rest ++ [a]`). -/
theorem orderList_toricPromotion_of_adj {X : Type*} [Fintype X]
    (G : SimpleGraph X) [DecidableRel G.Adj] {s : ToricState X}
    (hN2 : 2 ≤ Fintype.card X) (hadj : G.Adj s.coin s.nextCoin) {a b : X}
    {rest : List X} (hord : orderList s = a :: b :: rest) :
    orderList (G.toricPromotion s) = b :: rest ++ [a] := by
  have hlen : rest.length + 2 = Fintype.card X := by
    have := congrArg List.length hord
    rw [length_orderList, List.length_cons, List.length_cons] at this
    omega
  have ha : s.coin = a := by
    have h0 := congrArg (fun l : List X ↦ l[0]?) hord
    rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega), orderList_get_zero] at h0
    simpa using h0
  apply List.ext_getElem
  · rw [length_orderList, List.length_append, List.length_cons, List.length_singleton]; omega
  intro i hi1 _
  have hi : i < Fintype.card X := by simpa [length_orderList] using hi1
  rw [getElem_orderList, toricPromotion_eq_of_adj G s hadj, ToricState.advanceLabel_labeling,
    ToricState.advanceLabel_label]
  have hnl : (s.nextLabel.1 + i) % Fintype.card X = (s.label.1 + (i + 1)) % Fintype.card X := by
    have := s.neZeroCard
    rw [s.nextLabel_eq_add_one, Fin.val_add, fin_val_one hN2, Nat.mod_add_mod,
      add_assoc, add_comm 1 i]
  have hfin : (⟨(s.nextLabel.1 + i) % Fintype.card X,
      Nat.mod_lt _ s.advanceLabel.label.pos⟩ : Fin (Fintype.card X)) =
      ⟨(s.label.1 + (i + 1)) % Fintype.card X, Nat.mod_lt _ s.label.pos⟩ := Fin.ext hnl
  change s.labeling.symm ⟨(s.nextLabel.1 + i) % Fintype.card X,
    Nat.mod_lt _ s.advanceLabel.label.pos⟩ = _
  rw [hfin]
  by_cases hlast : i + 1 < Fintype.card X
  · have hget := congrArg (fun l : List X ↦ l[i + 1]?) hord
    rw [List.getElem?_eq_getElem (by rw [length_orderList]; exact hlast),
      getElem_orderList s (i + 1) (by rw [length_orderList]; exact hlast)] at hget
    simp only [List.getElem?_cons_succ,
      List.getElem?_eq_getElem (by simp [List.length_cons]; omega : i < (b :: rest).length),
      Option.some.injEq] at hget
    rw [hget]
    change (b :: rest)[i]'(by simp [List.length_cons]; omega) = (b :: rest ++ [a])[i]
    rw [List.getElem_append_left (by simp [List.length_cons]; omega)]
  · have hieq : i = Fintype.card X - 1 := by omega
    subst hieq
    have hfin0 : (⟨(s.label.1 + (Fintype.card X - 1 + 1)) % Fintype.card X,
        Nat.mod_lt _ s.label.pos⟩ : Fin (Fintype.card X)) = s.label := by
      apply Fin.ext
      dsimp only
      rw [show s.label.1 + (Fintype.card X - 1 + 1) = s.label.1 + Fintype.card X by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt s.label.isLt]
    rw [hfin0]
    change s.coin = _
    rw [ha]
    have hidx : Fintype.card X - 1 = rest.length + 1 := by omega
    have hlast_el : (b :: rest ++ [a])[rest.length + 1]'(by simp [List.length_cons]) = a := by
      rw [List.getElem_append_right (by simp [List.length_cons])]
      simp [List.length_cons]
    simp_rw [hidx]
    exact hlast_el.symm

/-- Non-adjacent promotion moves the second element to the end
(`a :: b :: rest ↦ a :: rest ++ [b]`). -/
theorem orderList_toricPromotion_of_not_adj {X : Type*} [Fintype X]
    (G : SimpleGraph X) [DecidableRel G.Adj] {s : ToricState X}
    (hN2 : 2 ≤ Fintype.card X) (hnadj : ¬ G.Adj s.coin s.nextCoin) {a b : X}
    {rest : List X} (hord : orderList s = a :: b :: rest) :
    orderList (G.toricPromotion s) = a :: rest ++ [b] := by
  have hlen : rest.length + 2 = Fintype.card X := by
    have := congrArg List.length hord
    rw [length_orderList, List.length_cons, List.length_cons] at this
    omega
  have ha : s.coin = a := by
    have h0 := congrArg (fun l : List X ↦ l[0]?) hord
    rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega), orderList_get_zero] at h0
    simpa using h0
  have hb : s.nextCoin = b := by
    have h1 := congrArg (fun l : List X ↦ l[1]?) hord
    rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega), orderList_get_one s hN2] at h1
    simpa using h1
  apply List.ext_getElem
  · rw [length_orderList, List.length_append, List.length_cons, List.length_singleton]; omega
  intro i hi1 _
  have hi : i < Fintype.card X := by simpa [length_orderList] using hi1
  rw [getElem_orderList, toricPromotion_eq_of_not_adj G s hnadj]
  have hnl : (s.nextLabel.1 + i) % Fintype.card X = (s.label.1 + (i + 1)) % Fintype.card X := by
    have := s.neZeroCard
    rw [s.nextLabel_eq_add_one, Fin.val_add, fin_val_one hN2, Nat.mod_add_mod,
      add_assoc, add_comm 1 i]
  have hfin : (⟨((s.nextLabel : Fin (Fintype.card X)).1 + i) % Fintype.card X,
      Nat.mod_lt _ s.nextLabel.pos⟩ : Fin (Fintype.card X)) =
      ⟨(s.label.1 + (i + 1)) % Fintype.card X, Nat.mod_lt _ s.label.pos⟩ := Fin.ext hnl
  change s.labeling.symm (Equiv.swap s.label s.nextLabel ⟨((s.nextLabel :
      Fin (Fintype.card X)).1 + i) % Fintype.card X,
    Nat.mod_lt _ s.nextLabel.pos⟩) = _
  rw [hfin]
  rcases i with _ | i
  · have hfin_nl : (⟨(s.label.1 + (0 + 1)) % Fintype.card X,
        Nat.mod_lt _ s.label.pos⟩ : Fin (Fintype.card X)) = s.nextLabel := rfl
    rw [hfin_nl, Equiv.swap_apply_right]
    change s.coin = _
    rw [ha]; simp
  · by_cases hlast : i + 1 < rest.length + 1
    · have hi_lt : i + 2 < Fintype.card X := by omega
      have harg_eq : (s.label.1 + (i + 1 + 1)) % Fintype.card X =
          (s.label.1 + (i + 2)) % Fintype.card X := by simp [add_assoc]
      have harg_fin : (⟨(s.label.1 + (i + 1 + 1)) % Fintype.card X,
          Nat.mod_lt _ s.label.pos⟩ : Fin (Fintype.card X)) =
          ⟨(s.label.1 + (i + 2)) % Fintype.card X, Nat.mod_lt _ s.label.pos⟩ := Fin.ext harg_eq
      rw [harg_fin]
      have hne1 : (⟨(s.label.1 + (i + 2)) % Fintype.card X,
          Nat.mod_lt _ s.label.pos⟩ : Fin (Fintype.card X)) ≠ s.label := by
        intro heq
        have hval : (s.label.1 + (i + 2)) % Fintype.card X =
            (s.label.1 + 0) % Fintype.card X := by
          simpa [Nat.mod_eq_of_lt s.label.isLt] using congrArg Fin.val heq
        exact absurd (rotAdd_inj s.label.1 hi_lt s.label.pos hval) (by omega)
      have hne2 : (⟨(s.label.1 + (i + 2)) % Fintype.card X,
          Nat.mod_lt _ s.label.pos⟩ : Fin (Fintype.card X)) ≠ s.nextLabel := by
        intro heq
        have := s.neZeroCard
        have hnl_val : s.nextLabel.1 = (s.label.1 + 1) % Fintype.card X := by
          rw [s.nextLabel_eq_add_one, Fin.val_add, fin_val_one hN2]
        have hval : (s.label.1 + (i + 2)) % Fintype.card X =
            (s.label.1 + 1) % Fintype.card X := by
          rw [← hnl_val]; exact congrArg Fin.val heq
        exact absurd (rotAdd_inj s.label.1 hi_lt hN2 hval) (by omega)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hget := congrArg (fun l : List X ↦ l[i + 2]?) hord
      rw [List.getElem?_eq_getElem (by rw [length_orderList]; exact hi_lt),
        getElem_orderList s (i + 2) (by rw [length_orderList]; exact hi_lt)] at hget
      simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega : i < rest.length),
        Option.some.injEq] at hget
      rw [hget]
      have hrhs : (a :: rest ++ [b])[i + 1]'(by simp [List.length_cons]; omega) =
          rest[i]'(by omega) := by
        simp [List.getElem_append_left (by omega : i < rest.length)]
      exact hrhs.symm
    · have hieq : i = rest.length := by omega
      subst hieq
      have hfin0 : (⟨(s.label.1 + (rest.length + 1 + 1)) % Fintype.card X,
          Nat.mod_lt _ s.label.pos⟩ : Fin (Fintype.card X)) = s.label := by
        apply Fin.ext
        dsimp only
        rw [show s.label.1 + (rest.length + 1 + 1) = s.label.1 + Fintype.card X by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt s.label.isLt]
      rw [hfin0, Equiv.swap_apply_left]
      change s.nextCoin = _
      rw [hb]
      have hlast_el : (a :: rest ++ [b])[rest.length + 1]'(by simp) = b := by
        simp
      exact hlast_el.symm

end OrderList

end Papers.arxiv_2512_00692
