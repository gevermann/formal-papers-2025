module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "Cuntz algebra automorphisms:
   transpositions", arXiv:2507.18358, https://arxiv.org/abs/2507.18358. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18358.Stability

import Mathlib.Tactic.FinCases

/-!
# Unstable Transpositions in `Equiv.Perm (Fin 3 → α)` and Counterexample

This module establishes the first two non-stability lemmas for transpositions in
`Equiv.Perm (Fin 3 → α)` (the constant-left-word and equal-ends cases) together with an explicit
counterexample and disproof of the un-repaired statement of Lemma 2.7,
formalized from Junyao Pan, "Cuntz algebra automorphisms: transpositions" (`arXiv:2507.18358`), in
standard Lean axioms.

## Main declarations

- `not_isStablePerm_of_eq_all_left`: transpositions with `a₁ = a₂ = a₃` are unstable.
- `not_isStablePerm_of_eq_ends_ne_mid`: transpositions with `a₁ = a₃ ≠ a₂` are unstable outside
  the exceptional case `a₁ = a₃ = b₁ = b₃ ∧ a₁ ≠ a₂ ≠ b₂ ≠ b₁`.
- `exists_isStablePerm_of_eq_ends_ne_mid`: rank-1 stable witness `(0, 1, 0) ↔ (0, 2, 0)` in
  `Fin 3 → Fin 3` showing the omitted exception is necessary.
- `not_forall_unstable_of_eq_ends_ne_mid`: explicit disproof of the un-repaired universal
  non-stability statement for `a₁ = a₃ ≠ a₂`.

## Source correspondence

- `Trans6.tex` Section 2, Lemma 2.6 (, lines 259–282):
  `not_isStablePerm_of_eq_all_left`.
- `Trans6.tex` Section 2, Lemma 2.7 (, lines 288–310) and prose exception
  (lines 250, 298): `not_isStablePerm_of_eq_ends_ne_mid`,
  `exists_isStablePerm_of_eq_ends_ne_mid`, and `not_forall_unstable_of_eq_ends_ne_mid`.

## Formalization Notes

`Trans6.tex` Section 2, Lemma 2.7 (, lines 288–290) omits the exceptional case
`a₁ = a₃ = b₁ = b₃ ∧ a₁ ≠ a₂ ≠ b₂ ≠ b₁`, which is noted in the surrounding prose at lines 250
and 298. The witness `a = (0, 1, 0)`, `b = (0, 2, 0)` in `Fin 3 → Fin 3` is stable of rank `1`
(`exists_isStablePerm_of_eq_ends_ne_mid`), giving an explicit disproof of the un-repaired
universal statement (`not_forall_unstable_of_eq_ends_ne_mid`).
-/

@[expose] public section

namespace Papers.arxiv_2507_18358

section EvalHelpers

private lemma fin_snoc_eq_append {N : ℕ} {α : Type*} (p : Fin N → α) (x : α) :
    Fin.snoc p x = Fin.append p ![x] := by
  ext i
  induction i using Fin.addCases with
  | left j =>
    have h : Fin.castAdd 1 j = j.castSucc := rfl
    conv_lhs => rw [h, Fin.snoc_castSucc]
    rw [Fin.append_left]
  | right j =>
    rw [Fin.eq_zero j]
    have h : Fin.natAdd N (0 : Fin 1) = Fin.last N := Fin.ext (by simp)
    conv_lhs => rw [h, Fin.snoc_last]
    rw [Fin.append_right]
    rfl

private lemma fin_snoc_apply {N : ℕ} {α : Type*} (p : Fin N → α) (x : α)
    (i : Fin (N + 1)) :
    (Fin.snoc p x : Fin (N + 1) → α) i = if h : i.1 < N then p ⟨i.1, h⟩ else x := by
  rw [fin_snoc_eq_append]
  by_cases hi : i.1 < N
  · have hcast : i = Fin.castAdd 1 ⟨i.1, hi⟩ := Fin.ext rfl
    rw [dite_eq_left_of_eq_true (eq_true hi)]
    conv_lhs => rw [hcast]
    rw [Fin.append_left]
  · have hlast : i = Fin.natAdd N 0 := Fin.ext (by dsimp; omega)
    rw [dite_eq_right_of_eq_false (eq_false hi), hlast, Fin.append_right]
    rfl

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl

private lemma fin_snoc_apply_of_lt {N : ℕ} {α : Type*} (p : Fin N → α) (x : α)
    (i : Fin (N + 1)) (hi : i.1 < N) :
    (Fin.snoc p x : Fin (N + 1) → α) i = p ⟨i.1, hi⟩ := by
  rw [fin_snoc_apply, dite_eq_left_of_eq_true (eq_true hi)]

private lemma fin_snoc_apply_of_ge {N : ℕ} {α : Type*} (p : Fin N → α) (x : α)
    (i : Fin (N + 1)) (hi : N ≤ i.1) :
    (Fin.snoc p x : Fin (N + 1) → α) i = x := by
  rw [fin_snoc_apply, dite_eq_right_of_eq_false (eq_false (by omega))]

private lemma of_lt_add {a b c : ℕ} (h : a < b + c) : a < Nat.add b c := h

private lemma of_add_le {a b c : ℕ} (h : b + c ≤ a) : Nat.add b c ≤ a := h

private lemma fin_snoc_mk_lt {n m : ℕ} {α : Type*} (p : Fin n → α) (x : α)
    {hm : m < n + 1} (h : m < n) :
    (Fin.snoc (n := n) (α := fun _ ↦ α) p x) ⟨m, hm⟩ = p ⟨m, h⟩ :=
  fin_snoc_apply_of_lt p x ⟨m, hm⟩ h

private lemma fin_snoc_mk_ge {n m : ℕ} {α : Type*} (p : Fin n → α) (x : α)
    {hm : m < n + 1} (h : n ≤ m) :
    (Fin.snoc (n := n) (α := fun _ ↦ α) p x) ⟨m, hm⟩ = x :=
  fin_snoc_apply_of_ge p x ⟨m, hm⟩ h

private lemma psi_fixed_of_eq {t k₁ k₂ : ℕ} {α : Type*} (u : Equiv.Perm (Fin t → α))
    (hk : k₁ = k₂) {w₁ : Fin (t + k₁) → α} {w₂ : Fin (t + k₂) → α}
    (hw : ∀ i : Fin (t + k₁), w₁ i = w₂ ⟨i.1, by omega⟩)
    (h : psi u k₂ w₂ = w₂) : psi u k₁ w₁ = w₁ := by
  subst hk
  have : w₁ = w₂ := funext fun i ↦ hw i
  subst this
  exact h

private lemma psi_apply_congr {t k₁ k₂ : ℕ} {α : Type*} (u : Equiv.Perm (Fin t → α))
    (hk : k₁ = k₂) (w₁ : Fin (t + k₁) → α) (w₂ : Fin (t + k₂) → α)
    (hw : ∀ i : Fin (t + k₁), w₁ i = w₂ ⟨i.1, by omega⟩) (j : Fin (t + k₁)) :
    psi u k₁ w₁ j = psi u k₂ w₂ ⟨j.1, by omega⟩ := by
  subst hk
  have hw' : w₁ = w₂ := funext fun i ↦ hw i
  subst hw'
  rfl

private lemma wordTensor_one_apply_snoc {N : ℕ} {α : Type*}
    (v : Equiv.Perm (Fin N → α)) (p : Fin N → α) (x : α) :
    wordTensor v (1 : Equiv.Perm (Fin 1 → α)) (Fin.snoc p x) = Fin.snoc (v p) x := by
  rw [fin_snoc_eq_append, wordTensor_apply_append, Equiv.Perm.one_apply, fin_snoc_eq_append]

private lemma wordTensor_one_apply_init_last {N : ℕ} {α : Type*}
    (v : Equiv.Perm (Fin N → α)) (w : Fin (N + 1) → α) :
    wordTensor v (1 : Equiv.Perm (Fin 1 → α)) w =
      Fin.snoc (v (Fin.init w)) (w (Fin.last N)) := by
  conv_lhs => rw [← Fin.snoc_init_self w]
  exact wordTensor_one_apply_snoc v (Fin.init w) (w (Fin.last N))

private lemma psi_swap_succ {t : ℕ} {α : Type*} [DecidableEq α]
    (a b : Fin t → α) (k : ℕ) (w : Fin (t + (k + 1)) → α) :
    psi (Equiv.swap a b) (k + 1) w =
      blockPerm (N := t + (k + 1)) (k + 1) (by omega) (Equiv.swap a b)
        (Fin.snoc
          (psi (Equiv.swap a b) k
            (Fin.init
              (blockPerm (N := t + (k + 1)) (k + 1) (by omega) (Equiv.swap a b) w)))
          (blockPerm (N := t + (k + 1)) (k + 1) (by omega) (Equiv.swap a b) w
            (Fin.last (t + k)))) := by
  rw [psi_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv]
  exact congrArg (blockPerm (N := t + (k + 1)) (k + 1) (by omega) (Equiv.swap a b))
    (wordTensor_one_apply_init_last (N := t + k) (psi (Equiv.swap a b) k) _)

private lemma psi_swap_step {t : ℕ} {α : Type*} [DecidableEq α]
    (a b : Fin t → α) (k : ℕ)
    {w w₁ w₂ : Fin (t + (k + 1)) → α} {p : Fin (t + k) → α}
    (hw₁ : blockPerm (N := t + (k + 1)) (k + 1) (by omega) (Equiv.swap a b) w = w₁)
    (hpsi : psi (Equiv.swap a b) k (Fin.init w₁) = p)
    (hw₂ : blockPerm (N := t + (k + 1)) (k + 1) (by omega) (Equiv.swap a b)
      (Fin.snoc p (w₁ (Fin.last (t + k)))) = w₂) :
    psi (Equiv.swap a b) (k + 1) w = w₂ := by
  rw [psi_swap_succ, hw₁, hpsi, hw₂]

private lemma psi_swap_succ_apply_zero {t : ℕ} {α : Type*} [DecidableEq α]
    (ht : 1 ≤ t) (a b : Fin t → α) (k : ℕ) (w : Fin (t + (k + 1)) → α) :
    psi (Equiv.swap a b) (k + 1) w ⟨0, by omega⟩ =
      psi (Equiv.swap a b) k
        (Fin.init (blockPerm (N := t + (k + 1)) (k + 1) (by omega) (Equiv.swap a b) w))
        ⟨0, by omega⟩ := by
  rw [psi_swap_succ, blockPerm_apply_of_lt _ _ _ _ (by dsimp; omega)]
  have h0 : (⟨0, by omega⟩ : Fin (t + (k + 1))) =
      (⟨0, by omega⟩ : Fin (t + k)).castSucc :=
    Fin.ext rfl
  rw [h0, Fin.snoc_castSucc]

private lemma slice3_eq {N m : ℕ} {α : Type*} (hm : m + 3 ≤ N) (w : Fin N → α)
    {x y z : α} (h0 : w ⟨m, by omega⟩ = x) (h1 : w ⟨m + 1, by omega⟩ = y)
    (h2 : w ⟨m + 2, by omega⟩ = z) :
    (fun j : Fin 3 ↦ w ⟨m + j.1, by omega⟩) = ![x, y, z] := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma slice3_ne_of_zero {N m : ℕ} {α : Type*} (hm : m + 3 ≤ N) (w : Fin N → α)
    (v : Fin 3 → α) (hne : w ⟨m, by omega⟩ ≠ v 0) :
    (fun j : Fin 3 ↦ w ⟨m + j.1, by omega⟩) ≠ v :=
  fun h ↦ hne (congrFun h 0)

private lemma slice3_ne_of_one {N m : ℕ} {α : Type*} (hm : m + 3 ≤ N) (w : Fin N → α)
    (v : Fin 3 → α) (hne : w ⟨m + 1, by omega⟩ ≠ v 1) :
    (fun j : Fin 3 ↦ w ⟨m + j.1, by omega⟩) ≠ v :=
  fun h ↦ hne (congrFun h 1)

private lemma slice3_ne_of_two {N m : ℕ} {α : Type*} (hm : m + 3 ≤ N) (w : Fin N → α)
    (v : Fin 3 → α) (hne : w ⟨m + 2, by omega⟩ ≠ v 2) :
    (fun j : Fin 3 ↦ w ⟨m + j.1, by omega⟩) ≠ v :=
  fun h ↦ hne (congrFun h 2)

private lemma blockPerm_tail_swap_eq_of_eq_left {k : ℕ} {α : Type*} [DecidableEq α]
    (a b : Fin 3 → α) (w w' : Fin (3 + (k + 1)) → α)
    (ha : (fun j : Fin 3 ↦ w ⟨(k + 1) + j.1, by omega⟩) = a)
    (hw_lt : ∀ i : Fin (3 + (k + 1)), i.1 < k + 1 → w' i = w i)
    (hw_ge : ∀ j : Fin 3, w' ⟨(k + 1) + j.1, by omega⟩ = b j) :
    blockPerm (k + 1) (by omega) (Equiv.swap a b) w = w' := by
  ext i
  by_cases hi : i.1 < k + 1
  · rw [blockPerm_apply_of_lt _ _ _ _ hi, hw_lt i hi]
  · have hi_ge : k + 1 ≤ i.1 := by omega
    let j : Fin 3 := ⟨i.1 - (k + 1), by omega⟩
    have hj : i = ⟨(k + 1) + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hj, blockPerm_apply_slice, ha, Equiv.swap_apply_left, hw_ge j]

private lemma blockPerm_tail_swap_eq_of_eq_right {k : ℕ} {α : Type*} [DecidableEq α]
    (a b : Fin 3 → α) (w w' : Fin (3 + (k + 1)) → α)
    (hb : (fun j : Fin 3 ↦ w ⟨(k + 1) + j.1, by omega⟩) = b)
    (hw_lt : ∀ i : Fin (3 + (k + 1)), i.1 < k + 1 → w' i = w i)
    (hw_ge : ∀ j : Fin 3, w' ⟨(k + 1) + j.1, by omega⟩ = a j) :
    blockPerm (k + 1) (by omega) (Equiv.swap a b) w = w' := by
  rw [Equiv.swap_comm]
  exact blockPerm_tail_swap_eq_of_eq_left b a w w' hb hw_lt hw_ge

private lemma psi_zero_swap_eq_left {α : Type*} [DecidableEq α]
    (a b : Fin 3 → α) :
    psi (Equiv.swap a b) 0 a = b := by
  rw [psi_zero, Equiv.swap_inv, Equiv.swap_apply_left]

private lemma psi_zero_swap_eq_right {α : Type*} [DecidableEq α]
    (a b : Fin 3 → α) :
    psi (Equiv.swap a b) 0 b = a := by
  rw [psi_zero, Equiv.swap_inv, Equiv.swap_apply_right]

private lemma psi_zero_swap_eq_self {α : Type*} [DecidableEq α]
    (a b w : Fin 3 → α) (ha : w ≠ a) (hb : w ≠ b) :
    psi (Equiv.swap a b) 0 w = w := by
  rw [psi_zero, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne ha hb]

end EvalHelpers

section Lemma2_6

private lemma eq_all_left_case1_b2_eq {α : Type*} [DecidableEq α]
    (x b₃ : α) (hx : x ≠ b₃) (k : ℕ) :
    psi (Equiv.swap ![x, x, x] ![x, x, b₃]) k (fun _ ↦ x) =
      fun i : Fin (3 + k) ↦ if i.1 < 2 then x else b₃ := by
  let a : Fin 3 → α := ![x, x, x]
  let b : Fin 3 → α := ![x, x, b₃]
  induction k with
  | zero =>
    have h0 : (fun _ : Fin (3 + 0) ↦ x) = a := by ext i; fin_cases i <;> rfl
    rw [h0, psi_zero_swap_eq_left]
    ext i
    fin_cases i <;> rfl
  | succ k ih =>
    let w₁ : Fin (3 + (k + 1)) → α := fun i ↦ if i.1 = k + 3 then b₃ else x
    let p : Fin (3 + k) → α := fun i ↦ if i.1 < 2 then x else b₃
    let w₂ : Fin (3 + (k + 1)) → α := fun i ↦ if i.1 < 2 then x else b₃
    refine psi_swap_step a b k (w₁ := w₁) (p := p) (w₂ := w₂) ?_ ?_ ?_
    · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
        (slice3_eq (N := 3 + (k + 1)) (m := k + 1) (by omega)
          (fun _ : Fin (3 + (k + 1)) ↦ x) rfl rfl rfl) ?_ ?_
      · intro i hi
        dsimp [w₁]
        split_ifs <;> first | omega | rfl
      · intro j
        fin_cases j <;> simp [w₁, b]
    · have hinit : Fin.init w₁ = fun _ ↦ x := by
        ext i
        dsimp [Fin.init, w₁]
        split_ifs <;> first | omega | rfl
      rw [hinit]
      exact ih
    · have hsnoc : Fin.snoc p (w₁ (Fin.last (3 + k))) = w₂ := by
        ext i
        rw [fin_snoc_apply]
        dsimp [w₁, p, w₂]
        split_ifs <;> first | omega | rfl
      rw [hsnoc]
      refine blockPerm_swap_eq_self_of_ne (by omega) a b w₂ ?_ ?_
      · refine slice3_ne_of_two (by omega) w₂ a ?_
        dsimp [w₂]
        split_ifs <;> first | omega | exact hx.symm
      · refine slice3_ne_of_one (by omega) w₂ b ?_
        dsimp [w₂]
        split_ifs <;> first | omega | exact hx.symm

private lemma eq_all_left_case1_b3_eq {α : Type*} [DecidableEq α]
    (x b₂ : α) (hx : x ≠ b₂) :
    let a : Fin 3 → α := ![x, x, x]
    let b : Fin 3 → α := ![x, b₂, x]
    let c0 : ∀ k, Fin (3 + k) → α := fun _ _ ↦ x
    let c1 : ∀ k, Fin (3 + k) → α := fun _ i ↦ if i.1 = 1 then b₂ else x
    let wlast : ∀ k, Fin (3 + k) → α := fun k i ↦ if i.1 = 2 + k then b₂ else x
    ∀ m : ℕ,
      psi (Equiv.swap a b) (2 * m) (c0 (2 * m)) = c1 (2 * m) ∧
      psi (Equiv.swap a b) (2 * m) (wlast (2 * m)) = wlast (2 * m) ∧
      psi (Equiv.swap a b) (2 * m + 1) (c0 (2 * m + 1)) = c0 (2 * m + 1) ∧
      psi (Equiv.swap a b) (2 * m + 1) (wlast (2 * m + 1)) = Fin.snoc (c1 (2 * m)) b₂ := by
  intro a b c0 c1 wlast m
  have step_even_to_odd : ∀ k : ℕ,
      psi (Equiv.swap a b) k (c0 k) = c1 k →
      psi (Equiv.swap a b) k (wlast k) = wlast k →
      psi (Equiv.swap a b) (k + 1) (c0 (k + 1)) = c0 (k + 1) ∧
      psi (Equiv.swap a b) (k + 1) (wlast (k + 1)) = Fin.snoc (c1 k) b₂ := by
    intro k ihc ihw
    constructor
    · let w₁ : Fin (3 + (k + 1)) → α := fun i ↦ if i.1 = k + 2 then b₂ else x
      refine psi_swap_step a b k (w₁ := w₁) (p := wlast k) (w₂ := c0 (k + 1)) ?_ ?_ ?_
      · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
          (slice3_eq (by omega) _ rfl rfl rfl) ?_ ?_
        · intro i hi; dsimp [w₁]; split_ifs <;> first | omega | rfl
        · intro j; fin_cases j <;> simp [w₁, b]
      · have hinit : Fin.init w₁ = wlast k := by
          ext i; dsimp [Fin.init, w₁, wlast]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihw
      · have hsnoc : Fin.snoc (wlast k) (w₁ (Fin.last (3 + k))) = w₁ := by
          ext i; rw [fin_snoc_apply]; dsimp [w₁, wlast]
          split_ifs <;> first | omega | rfl
        rw [hsnoc]
        refine blockPerm_tail_swap_eq_of_eq_right a b w₁ (c0 (k + 1))
          (slice3_eq (by omega) w₁
            (by dsimp [w₁]; split_ifs <;> first | omega | rfl)
            (by dsimp [w₁]; split_ifs <;> first | omega | rfl)
            (by dsimp [w₁]; split_ifs <;> first | omega | rfl)) ?_ ?_
        · intro i hi; dsimp [c0, w₁]; split_ifs <;> first | omega | rfl
        · intro j; fin_cases j <;> rfl
    · refine psi_swap_step a b k (w₁ := wlast (k + 1)) (p := c1 k)
        (w₂ := Fin.snoc (c1 k) b₂) ?_ ?_ ?_
      · refine blockPerm_swap_eq_self_of_ne (by omega) a b (wlast (k + 1)) ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx.symm
        · refine slice3_ne_of_one (by omega) _ b ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx
      · have hinit : Fin.init (wlast (k + 1)) = c0 k := by
          ext i; dsimp [Fin.init, wlast, c0]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihc
      · have hlast : wlast (k + 1) (Fin.last (3 + k)) = b₂ := by
          dsimp [wlast]; split_ifs <;> first | omega | rfl
        rw [hlast]
        refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          rw [fin_snoc_apply]; dsimp; split_ifs <;> first | omega | exact hx.symm
        · refine slice3_ne_of_one (by omega) _ b ?_
          rw [fin_snoc_apply]; dsimp [c1]; split_ifs <;> first | omega | exact hx
  induction m with
  | zero =>
    have hc : psi (Equiv.swap a b) 0 (c0 0) = c1 0 := by
      have h0 : c0 0 = a := by ext i; fin_cases i <;> rfl
      rw [h0, psi_zero_swap_eq_left]
      ext i; fin_cases i <;> rfl
    have hw : psi (Equiv.swap a b) 0 (wlast 0) = wlast 0 := by
      refine psi_zero_swap_eq_self a b (wlast 0) ?_ ?_
      · intro h; exact hx.symm (congrFun h 2)
      · intro h; exact hx (congrFun h 1)
    rcases step_even_to_odd 0 hc hw with ⟨hc1, hw1⟩
    exact ⟨hc, hw, hc1, hw1⟩
  | succ m ihm =>
    have hc_even : psi (Equiv.swap a b) (2 * (m + 1)) (c0 (2 * (m + 1))) =
        c1 (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      let w₁ : Fin (3 + ((2 * m + 1) + 1)) → α :=
        fun i ↦ if i.1 = 2 * m + 3 then b₂ else x
      refine psi_swap_step a b (2 * m + 1)
        (w₁ := w₁) (p := Fin.snoc (c1 (2 * m)) b₂) (w₂ := c1 ((2 * m + 1) + 1)) ?_ ?_ ?_
      · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
          (slice3_eq (by omega) _ rfl rfl rfl) ?_ ?_
        · intro i hi; dsimp [w₁]; split_ifs <;> first | omega | rfl
        · intro j; fin_cases j <;> simp [w₁, b]
      · have hinit : Fin.init w₁ = wlast (2 * m + 1) := by
          ext i; dsimp [Fin.init, w₁, wlast]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihm.2.2.2
      · have hlast : w₁ (Fin.last (3 + (2 * m + 1))) = x := by
          dsimp [w₁]; split_ifs <;> first | omega | rfl
        rw [hlast]
        refine blockPerm_tail_swap_eq_of_eq_right a b _ (c1 ((2 * m + 1) + 1))
          (slice3_eq (by omega) _
            (by simp only [fin_snoc_apply, nat_add_eq]; dsimp [c1]
                split_ifs <;> first | omega | rfl)
            (by simp only [fin_snoc_apply, nat_add_eq]; dsimp [c1]
                split_ifs <;> first | omega | rfl)
            (by simp only [fin_snoc_apply, nat_add_eq]; split_ifs <;> first | omega | rfl)) ?_ ?_
        · intro i hi
          simp only [fin_snoc_apply, nat_add_eq]
          dsimp [c1]
          split_ifs <;> first | omega | rfl
        · intro j; fin_cases j <;> simp [c1, a]
    have hw_even : psi (Equiv.swap a b) (2 * (m + 1)) (wlast (2 * (m + 1))) =
        wlast (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      refine psi_swap_step a b (2 * m + 1)
        (w₁ := wlast ((2 * m + 1) + 1)) (p := c0 (2 * m + 1))
        (w₂ := wlast ((2 * m + 1) + 1)) ?_ ?_ ?_
      · refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx.symm
        · refine slice3_ne_of_one (by omega) _ b ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx
      · have hinit : Fin.init (wlast ((2 * m + 1) + 1)) = c0 (2 * m + 1) := by
          ext i; dsimp [Fin.init, wlast, c0]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihm.2.2.1
      · have hsnoc : Fin.snoc (c0 (2 * m + 1)) (wlast ((2 * m + 1) + 1)
            (Fin.last (3 + (2 * m + 1)))) = wlast ((2 * m + 1) + 1) := by
          ext i; rw [fin_snoc_apply]; dsimp [c0, wlast]
          split_ifs <;> first | omega | rfl
        rw [hsnoc]
        refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx.symm
        · refine slice3_ne_of_one (by omega) _ b ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx
    rcases step_even_to_odd (2 * (m + 1)) hc_even hw_even with ⟨hc_odd, hw_odd⟩
    exact ⟨hc_even, hw_even, hc_odd, hw_odd⟩

private lemma eq_all_left_case1_ne {α : Type*} [DecidableEq α]
    (x b₂ b₃ : α) (hx₂ : x ≠ b₂) (hx₃ : x ≠ b₃) :
    let a : Fin 3 → α := ![x, x, x]
    let b : Fin 3 → α := ![x, b₂, b₃]
    let c0 : ∀ k, Fin (3 + k) → α := fun _ _ ↦ x
    let alt : ∀ k, Fin (3 + k) → α :=
      fun _ i ↦ if i.1 = 0 then x else if i.1 % 2 = 1 then b₂ else b₃
    let wlast : ∀ k, Fin (3 + k) → α := fun k i ↦ if i.1 = 2 + k then b₂ else x
    ∀ m : ℕ,
      psi (Equiv.swap a b) (2 * m) (c0 (2 * m)) = alt (2 * m) ∧
      psi (Equiv.swap a b) (2 * m) (wlast (2 * m)) = wlast (2 * m) ∧
      psi (Equiv.swap a b) (2 * m + 1) (c0 (2 * m + 1)) = c0 (2 * m + 1) ∧
      psi (Equiv.swap a b) (2 * m + 1) (wlast (2 * m + 1)) = Fin.snoc (alt (2 * m)) b₂ := by
  intro a b c0 alt wlast m
  have step_even_to_odd : ∀ k : ℕ, k % 2 = 0 →
      psi (Equiv.swap a b) k (c0 k) = alt k →
      psi (Equiv.swap a b) k (wlast k) = wlast k →
      psi (Equiv.swap a b) (k + 1) (c0 (k + 1)) = c0 (k + 1) ∧
      psi (Equiv.swap a b) (k + 1) (wlast (k + 1)) = Fin.snoc (alt k) b₂ := by
    intro k hk ihc ihw
    constructor
    · let w₁ : Fin (3 + (k + 1)) → α :=
        fun i ↦ if i.1 = k + 2 then b₂ else if i.1 = k + 3 then b₃ else x
      refine psi_swap_step a b k (w₁ := w₁) (p := wlast k) (w₂ := c0 (k + 1)) ?_ ?_ ?_
      · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
          (slice3_eq (by omega) _ rfl rfl rfl) ?_ ?_
        · intro i hi; dsimp [w₁]; split_ifs <;> first | omega | rfl
        · intro j; fin_cases j <;> simp [w₁, b]
      · have hinit : Fin.init w₁ = wlast k := by
          ext i; dsimp [Fin.init, w₁, wlast]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihw
      · have hsnoc : Fin.snoc (wlast k) (w₁ (Fin.last (3 + k))) = w₁ := by
          ext i; rw [fin_snoc_apply]; dsimp [w₁, wlast]
          split_ifs <;> first | omega | rfl
        rw [hsnoc]
        refine blockPerm_tail_swap_eq_of_eq_right a b w₁ (c0 (k + 1))
          (slice3_eq (by omega) w₁
            (by dsimp [w₁]; split_ifs <;> first | omega | rfl)
            (by dsimp [w₁]; split_ifs <;> first | omega | rfl)
            (by dsimp [w₁]; split_ifs <;> first | omega | rfl)) ?_ ?_
        · intro i hi; dsimp [c0, w₁]; split_ifs <;> first | omega | rfl
        · intro j; fin_cases j <;> rfl
    · refine psi_swap_step a b k (w₁ := wlast (k + 1)) (p := alt k)
        (w₂ := Fin.snoc (alt k) b₂) ?_ ?_ ?_
      · refine blockPerm_swap_eq_self_of_ne (by omega) a b (wlast (k + 1)) ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx₂.symm
        · refine slice3_ne_of_one (by omega) _ b ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx₂
      · have hinit : Fin.init (wlast (k + 1)) = c0 k := by
          ext i; dsimp [Fin.init, wlast, c0]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihc
      · have hlast : wlast (k + 1) (Fin.last (3 + k)) = b₂ := by
          dsimp [wlast]; split_ifs <;> first | omega | rfl
        rw [hlast]
        refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          simp only [fin_snoc_apply, nat_add_eq]; split_ifs <;> first | omega | exact hx₂.symm
        · refine slice3_ne_of_zero (by omega) _ b ?_
          simp only [fin_snoc_apply, nat_add_eq]; dsimp [alt]
          split_ifs <;> first | omega | exact hx₂.symm
  induction m with
  | zero =>
    have hc : psi (Equiv.swap a b) 0 (c0 0) = alt 0 := by
      have h0 : c0 0 = a := by ext i; fin_cases i <;> rfl
      rw [h0, psi_zero_swap_eq_left]
      ext i; fin_cases i <;> rfl
    have hw : psi (Equiv.swap a b) 0 (wlast 0) = wlast 0 := by
      refine psi_zero_swap_eq_self a b (wlast 0) ?_ ?_
      · intro h; exact hx₂.symm (congrFun h 2)
      · intro h; exact hx₂ (congrFun h 1)
    rcases step_even_to_odd 0 (by omega) hc hw with ⟨hc1, hw1⟩
    exact ⟨hc, hw, hc1, hw1⟩
  | succ m ihm =>
    have hc_even : psi (Equiv.swap a b) (2 * (m + 1)) (c0 (2 * (m + 1))) =
        alt (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      let w₁ : Fin (3 + ((2 * m + 1) + 1)) → α :=
        fun i ↦ if i.1 = 2 * m + 3 then b₂ else if i.1 = 2 * m + 4 then b₃ else x
      refine psi_swap_step a b (2 * m + 1)
        (w₁ := w₁) (p := Fin.snoc (alt (2 * m)) b₂) (w₂ := alt ((2 * m + 1) + 1)) ?_ ?_ ?_
      · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
          (slice3_eq (by omega) _ rfl rfl rfl) ?_ ?_
        · intro i hi; dsimp [w₁]; split_ifs <;> first | omega | rfl
        · intro j; fin_cases j <;> simp [w₁, b]
      · have hinit : Fin.init w₁ = wlast (2 * m + 1) := by
          ext i; dsimp [Fin.init, w₁, wlast]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihm.2.2.2
      · have hlast : w₁ (Fin.last (3 + (2 * m + 1))) = b₃ := by
          dsimp [w₁]; split_ifs <;> first | omega | rfl
        have hsnoc : Fin.snoc (Fin.snoc (alt (2 * m)) b₂)
            (w₁ (Fin.last (3 + (2 * m + 1)))) = alt ((2 * m + 1) + 1) := by
          ext i; rw [hlast, fin_snoc_apply]; dsimp
          split_ifs with hlt
          · rw [fin_snoc_apply]; dsimp [alt]
            split_ifs <;> first | omega | rfl
          · dsimp [alt]; split_ifs <;> first | omega | rfl
        rw [hsnoc]
        refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_zero (by omega) _ a ?_
          dsimp [alt]; split_ifs <;> first | omega | exact hx₃.symm
        · refine slice3_ne_of_zero (by omega) _ b ?_
          dsimp [alt]; split_ifs <;> first | omega | exact hx₃.symm
    have hw_even : psi (Equiv.swap a b) (2 * (m + 1)) (wlast (2 * (m + 1))) =
        wlast (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      refine psi_swap_step a b (2 * m + 1)
        (w₁ := wlast ((2 * m + 1) + 1)) (p := c0 (2 * m + 1))
        (w₂ := wlast ((2 * m + 1) + 1)) ?_ ?_ ?_
      · refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx₂.symm
        · refine slice3_ne_of_one (by omega) _ b ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx₂
      · have hinit : Fin.init (wlast ((2 * m + 1) + 1)) = c0 (2 * m + 1) := by
          ext i; dsimp [Fin.init, wlast, c0]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihm.2.2.1
      · have hsnoc : Fin.snoc (c0 (2 * m + 1)) (wlast ((2 * m + 1) + 1)
            (Fin.last (3 + (2 * m + 1)))) = wlast ((2 * m + 1) + 1) := by
          ext i; rw [fin_snoc_apply]; dsimp [c0, wlast]
          split_ifs <;> first | omega | rfl
        rw [hsnoc]
        refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx₂.symm
        · refine slice3_ne_of_one (by omega) _ b ?_
          dsimp [wlast]; split_ifs <;> first | omega | exact hx₂
    rcases step_even_to_odd (2 * (m + 1)) (by omega) hc_even hw_even with ⟨hc_odd, hw_odd⟩
    exact ⟨hc_even, hw_even, hc_odd, hw_odd⟩

private lemma eq_all_left_case2 {α : Type*} [DecidableEq α]
    (x b₁ b₂ b₃ : α) (hx : x ≠ b₁) :
    let a : Fin 3 → α := ![x, x, x]
    let b : Fin 3 → α := ![b₁, b₂, b₃]
    let w0 : ∀ k, Fin (3 + k) → α := fun _ _ ↦ x
    let w1 : ∀ k, Fin (3 + k) → α := fun k i ↦ if i.1 = 2 + k then b₁ else x
    let w2 : ∀ k, Fin (3 + (k + 1)) → α := fun k ↦ Fin.snoc (w1 k) b₂
    ∀ m : ℕ,
      (psi (Equiv.swap a b) (3 * m + 1) (w0 (3 * m + 1)) = w0 (3 * m + 1) ∧
       psi (Equiv.swap a b) (3 * m + 2) (w1 (3 * m + 2)) = w1 (3 * m + 2) ∧
       psi (Equiv.swap a b) (3 * m + 3) (w2 (3 * m + 2)) = w2 (3 * m + 2)) ∧
      psi (Equiv.swap a b) (3 * m) (w0 (3 * m)) ⟨0, by omega⟩ = b₁ := by
  intro a b w0 w1 w2 m
  have step_w1 : ∀ k : ℕ,
      psi (Equiv.swap a b) k (w0 k) = w0 k →
      psi (Equiv.swap a b) (k + 1) (w1 (k + 1)) = w1 (k + 1) := by
    intro k ih
    refine psi_swap_step a b k (w₁ := w1 (k + 1)) (p := w0 k) (w₂ := w1 (k + 1)) ?_ ?_ ?_
    · refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
      · refine slice3_ne_of_two (by omega) _ a ?_
        dsimp [w1]; split_ifs <;> first | omega | exact hx.symm
      · refine slice3_ne_of_zero (by omega) _ b ?_
        dsimp [w1]; split_ifs <;> first | omega | exact hx
    · have hinit : Fin.init (w1 (k + 1)) = w0 k := by
        ext i; dsimp [Fin.init, w1, w0]; split_ifs <;> first | omega | rfl
      rw [hinit]; exact ih
    · have hsnoc : Fin.snoc (w0 k) (w1 (k + 1) (Fin.last (3 + k))) = w1 (k + 1) := by
        ext i; rw [fin_snoc_apply]; dsimp [w0, w1]; split_ifs <;> first | omega | rfl
      rw [hsnoc]
      refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
      · refine slice3_ne_of_two (by omega) _ a ?_
        dsimp [w1]; split_ifs <;> first | omega | exact hx.symm
      · refine slice3_ne_of_zero (by omega) _ b ?_
        dsimp [w1]; split_ifs <;> first | omega | exact hx
  have step_w2 : ∀ k : ℕ,
      psi (Equiv.swap a b) (k + 1) (w1 (k + 1)) = w1 (k + 1) →
      psi (Equiv.swap a b) (k + 2) (w2 (k + 1)) = w2 (k + 1) := by
    intro k ih
    refine psi_swap_step a b (k + 1) (w₁ := w2 (k + 1)) (p := w1 (k + 1))
      (w₂ := w2 (k + 1)) ?_ ?_ ?_
    · refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
      · refine slice3_ne_of_one (by omega) _ a ?_
        dsimp [w2]; rw [fin_snoc_apply]; dsimp [w1]; split_ifs <;> first | omega | exact hx.symm
      · refine slice3_ne_of_zero (by omega) _ b ?_
        dsimp [w2]; rw [fin_snoc_apply]; dsimp [w1]; split_ifs <;> first | omega | exact hx
    · rw [show Fin.init (w2 (k + 1)) = w1 (k + 1) from Fin.init_snoc _ _]; exact ih
    · rw [show w2 (k + 1) (Fin.last (3 + (k + 1))) = b₂ from Fin.snoc_last _ _]
      refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
      · refine slice3_ne_of_one (by omega) _ a ?_
        rw [fin_snoc_apply]; dsimp [w1]; split_ifs <;> first | omega | exact hx.symm
      · refine slice3_ne_of_zero (by omega) _ b ?_
        rw [fin_snoc_apply]; dsimp [w1]; split_ifs <;> first | omega | exact hx
  have step_w0 : ∀ k : ℕ,
      psi (Equiv.swap a b) (k + 2) (w2 (k + 1)) = w2 (k + 1) →
      psi (Equiv.swap a b) (k + 3) (w0 (k + 3)) = w0 (k + 3) := by
    intro k ih
    let w₁ : Fin (3 + ((k + 2) + 1)) → α := Fin.snoc (w2 (k + 1)) b₃
    refine psi_swap_step a b (k + 2) (w₁ := w₁) (p := w2 (k + 1)) (w₂ := w0 (k + 3)) ?_ ?_ ?_
    · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
        (slice3_eq (by omega) _ rfl rfl rfl) ?_ ?_
      · intro i hi
        dsimp [w₁, w2]; simp only [fin_snoc_apply]
        dsimp [w1]; split_ifs <;> first | omega | rfl
      · intro j; fin_cases j
        · dsimp [w₁, w2]; simp only [fin_snoc_apply]; dsimp [w1]
          split_ifs <;> first | omega | rfl
        · dsimp [w₁, w2]; simp only [fin_snoc_apply]; dsimp [w1]
          split_ifs <;> first | omega | rfl
        · dsimp [w₁]; simp only [fin_snoc_apply]; split_ifs <;> first | omega | rfl
    · rw [show Fin.init w₁ = w2 (k + 1) from Fin.init_snoc _ _]; exact ih
    · rw [show w₁ (Fin.last (3 + (k + 2))) = b₃ from Fin.snoc_last _ _]
      refine blockPerm_tail_swap_eq_of_eq_right a b _ (w0 (k + 3))
        (slice3_eq (by omega) _
          (by simp only [fin_snoc_apply]; dsimp [w2]
              simp only [fin_snoc_apply]; dsimp [w1]
              split_ifs <;> first | omega | rfl)
          (by simp only [fin_snoc_apply]; dsimp [w2]
              simp only [fin_snoc_apply]; split_ifs <;> first | omega | rfl)
          (by rw [fin_snoc_mk_ge _ _ (by (repeat rw [nat_add_eq]); omega)])) ?_ ?_
      · intro i hi
        simp only [fin_snoc_apply]; dsimp [w2]
        simp only [fin_snoc_apply]; dsimp [w1, w0]
        split_ifs <;> first | omega | rfl
      · intro j; fin_cases j <;> rfl
  induction m with
  | zero =>
    have h01 : psi (Equiv.swap a b) 1 (w0 1) = w0 1 := by
      let w₁ : Fin (3 + 1) → α := ![x, b₁, b₂, b₃]
      refine psi_swap_step a b 0 (w₁ := w₁) (p := ![x, b₁, b₂]) (w₂ := w0 1) ?_ ?_ ?_
      · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
          (slice3_eq (by omega) _ rfl rfl rfl) ?_ ?_
        · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | rfl
        · intro j; fin_cases j <;> rfl
      · have hinit : Fin.init w₁ = ![x, b₁, b₂] := by ext i; fin_cases i <;> rfl
        rw [hinit]
        refine psi_zero_swap_eq_self a b _ ?_ ?_
        · intro h; exact hx (congrFun h 1).symm
        · intro h; exact hx (congrFun h 0)
      · have hsnoc : Fin.snoc (![x, b₁, b₂] : Fin 3 → α) (w₁ (Fin.last 3)) = w₁ := by
          ext i; fin_cases i <;> rfl
        rw [hsnoc]
        refine blockPerm_tail_swap_eq_of_eq_right a b w₁ (w0 1)
          (slice3_eq (by omega) w₁ rfl rfl rfl) ?_ ?_
        · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | rfl
        · intro j; fin_cases j <;> rfl
    have h02 := step_w1 1 h01
    have h03 := step_w2 1 h02
    have hz0 : psi (Equiv.swap a b) 0 (w0 0) ⟨0, by omega⟩ = b₁ := by
      have ha : w0 0 = a := by ext i; fin_cases i <;> rfl
      rw [ha, psi_zero_swap_eq_left]
      rfl
    exact ⟨⟨h01, h02, h03⟩, hz0⟩
  | succ m ihm =>
    have h1 := step_w0 (3 * m + 1) ihm.1.2.2
    have h2 := step_w1 (3 * (m + 1) + 1) h1
    have h3 := step_w2 (3 * (m + 1) + 1) h2
    have hz : psi (Equiv.swap a b) (3 * (m + 1)) (w0 (3 * (m + 1))) ⟨0, by omega⟩ = b₁ := by
      rw [psi_apply_congr _ (by omega : 3 * (m + 1) = (3 * m + 2) + 1) (w0 (3 * (m + 1)))
          (w0 ((3 * m + 2) + 1)) (fun _ ↦ rfl) _,
        psi_swap_succ_apply_zero (by omega) a b (3 * m + 2)]
      have hbw0 : Fin.init (blockPerm (N := 3 + ((3 * m + 2) + 1)) (3 * m + 2 + 1) (by omega)
          (Equiv.swap a b) (w0 ((3 * m + 2) + 1))) = w2 (3 * m + 1) := by
        have hstep : blockPerm (N := 3 + ((3 * m + 2) + 1)) (3 * m + 2 + 1) (by omega)
            (Equiv.swap a b) (w0 ((3 * m + 2) + 1)) = Fin.snoc (w2 (3 * m + 1)) b₃ := by
          refine blockPerm_tail_swap_eq_of_eq_left a b _ _
            (slice3_eq (by omega) _ rfl rfl rfl) ?_ ?_
          · intro i hi; simp only [fin_snoc_apply]; dsimp [w2]
            simp only [fin_snoc_apply]; dsimp [w1]
            split_ifs <;> first | omega | rfl
          · intro j; fin_cases j
            · simp only [fin_snoc_apply]; dsimp [w2]
              simp only [fin_snoc_apply]; dsimp [w1]
              split_ifs <;> first | omega | rfl
            · simp only [fin_snoc_apply]; dsimp [w2]
              simp only [fin_snoc_apply]; split_ifs <;> first | omega | rfl
            · simp only [fin_snoc_apply]
              split_ifs with hlt
              · exact absurd hlt (by rw [nat_add_eq] at hlt; omega)
              · rfl
        rw [hstep, Fin.init_snoc]
      rw [hbw0, psi_apply_congr _ (by omega : 3 * m + 2 = (3 * m + 1) + 1) (w2 (3 * m + 1))
          (w2 (3 * m + 1)) (fun _ ↦ rfl) _,
        psi_swap_succ_apply_zero (by omega) a b (3 * m + 1)]
      have hbw2 : blockPerm (N := 3 + ((3 * m + 1) + 1)) (3 * m + 1 + 1) (by omega)
          (Equiv.swap a b) (w2 (3 * m + 1)) = w2 (3 * m + 1) := by
        refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_one (by omega) _ a ?_
          dsimp [w2]; rw [fin_snoc_apply]; dsimp [w1]; split_ifs <;> first | omega | exact hx.symm
        · refine slice3_ne_of_zero (by omega) _ b ?_
          dsimp [w2]; rw [fin_snoc_apply]; dsimp [w1]; split_ifs <;> first | omega | exact hx
      rw [hbw2, show Fin.init (w2 (3 * m + 1)) = w1 (3 * m + 1) from Fin.init_snoc _ _,
        psi_swap_succ_apply_zero (by omega) a b (3 * m)]
      have hbw1 : blockPerm (N := 3 + (3 * m + 1)) (3 * m + 1) (by omega)
          (Equiv.swap a b) (w1 (3 * m + 1)) = w1 (3 * m + 1) := by
        refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_two (by omega) _ a ?_
          dsimp [w1]; split_ifs <;> first | omega | exact hx.symm
        · refine slice3_ne_of_zero (by omega) _ b ?_
          dsimp [w1]; split_ifs <;> first | omega | exact hx
      rw [hbw1]
      have hinit1 : Fin.init (w1 (3 * m + 1)) = w0 (3 * m) := by
        ext i; dsimp [Fin.init, w1, w0]; split_ifs <;> first | omega | rfl
      rw [hinit1]
      exact ihm.2
    exact ⟨⟨h1, h2, h3⟩, hz⟩

/-- Transpositions in `Equiv.Perm (Fin 3 → Fin n)` whose first word is constant (`a₁ = a₂ = a₃`)
are not stable. -/
theorem not_isStablePerm_of_eq_all_left {n : ℕ} (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]) (h₁₂ : a₁ = a₂) (h₂₃ : a₂ = a₃) :
    ¬ IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) := by
  subst h₁₂ h₂₃
  by_cases hb₁ : a₁ = b₁
  · subst hb₁
    by_cases hb₂ : a₁ = b₂
    · subst hb₂
      have hb₃ : a₁ ≠ b₃ := fun h ↦ hab (by subst h; rfl)
      refine not_isStablePerm_of_forall_exists_not_inTensorRightOne_last (by omega) _ fun H ↦ ?_
      refine ⟨H + 1, by omega, by omega, ?_⟩
      refine not_inTensorRightOne_of_tail_ne _ ⟨fun _ ↦ a₁, ⟨(H + 1) + 2, by omega⟩,
        by dsimp; omega, ?_⟩
      rw [eq_all_left_case1_b2_eq a₁ b₃ hb₃ (H + 1)]
      dsimp
      split_ifs <;> omega
    · by_cases hb₃ : a₁ = b₃
      · subst hb₃
        refine not_isStablePerm_of_forall_exists_not_inTensorRightOne (by omega) _ fun H ↦ ?_
        refine ⟨2 * (H + 1), by omega, by omega, ?_⟩
        refine not_inTensorRightOne_of_prefix_eq_head_ne _
          ⟨fun _ ↦ a₁, fun i ↦ if i.1 = 2 + 2 * (H + 1) then b₂ else a₁, ?_,
            ⟨1, by omega⟩, ?_⟩
        · intro j
          dsimp
          split_ifs <;> omega
        · have hres := eq_all_left_case1_b3_eq a₁ b₂ hb₂ (H + 1)
          rw [hres.1, hres.2.1]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          exact Ne.symm hb₂
      · refine not_isStablePerm_of_forall_exists_not_inTensorRightOne_last (by omega) _ fun H ↦ ?_
        refine ⟨2 * (H + 1), by omega, by omega, ?_⟩
        refine not_inTensorRightOne_of_tail_ne _ ⟨fun _ ↦ a₁, ⟨2 * (H + 1) + 2, by omega⟩,
          by dsimp; omega, ?_⟩
        have hres := eq_all_left_case1_ne a₁ b₂ b₃ hb₂ hb₃ (H + 1)
        rw [hres.1]
        dsimp
        split_ifs <;> omega
  · refine not_isStablePerm_of_forall_exists_not_inTensorRightOne (by omega) _ fun H ↦ ?_
    refine ⟨3 * H + 1, by omega, by omega, ?_⟩
    let w0 : Fin (3 + (3 * H + 1)) → Fin n := fun _ ↦ a₁
    let w1 : Fin (3 + (3 * H + 1)) → Fin n := fun i ↦ if i.1 = 2 + (3 * H + 1) then b₁ else a₁
    refine not_inTensorRightOne_of_prefix_eq_head_ne _ ⟨w0, w1, ?_, ⟨0, by omega⟩, ?_⟩
    · intro j
      dsimp [w0, w1]
      split_ifs <;> omega
    · have hres := eq_all_left_case2 a₁ b₁ b₂ b₃ hb₁ H
      rw [hres.1.1]
      have hw10 : psi (Equiv.swap ![a₁, a₁, a₁] ![b₁, b₂, b₃]) (3 * H + 1) w1 ⟨0, by omega⟩ =
          b₁ := by
        rw [psi_swap_succ_apply_zero (by omega)]
        have hbw1 : blockPerm (N := 3 + (3 * H + 1)) (3 * H + 1) (by omega)
            (Equiv.swap ![a₁, a₁, a₁] ![b₁, b₂, b₃]) w1 = w1 := by
          refine blockPerm_swap_eq_self_of_ne (by omega) _ _ _ ?_ ?_
          · refine slice3_ne_of_two (by omega) _ _ ?_
            dsimp [w1]; split_ifs <;> omega
          · refine slice3_ne_of_zero (by omega) _ _ ?_
            dsimp [w1]; split_ifs <;> omega
        rw [hbw1]
        have hinit : Fin.init w1 = fun _ ↦ a₁ := by
          ext i; dsimp [Fin.init, w1]; split_ifs <;> omega
        rw [hinit]
        exact hres.2
      rw [hw10]
      exact hb₁

end Lemma2_6

section Lemma2_7

private lemma eq_ends_ne_mid_case1_special {α : Type*} [DecidableEq α]
    (x y : α) (hxy : x ≠ y) (k : ℕ) :
    psi (Equiv.swap ![x, y, x] ![x, x, y]) k (fun i ↦ if i.1 = 1 then y else x) =
      fun i : Fin (3 + k) ↦ if i.1 = 2 + k then y else x := by
  let a : Fin 3 → α := ![x, y, x]
  let b : Fin 3 → α := ![x, x, y]
  induction k with
  | zero =>
    have h0 : (fun i : Fin (3 + 0) ↦ if i.1 = 1 then y else x) = a := by
      ext i; fin_cases i <;> rfl
    rw [h0, psi_zero_swap_eq_left]
    ext i; fin_cases i <;> rfl
  | succ k ih =>
    let w : Fin (3 + (k + 1)) → α := fun i ↦ if i.1 = 1 then y else x
    let p : Fin (3 + k) → α := fun i ↦ if i.1 = 2 + k then y else x
    let p_snoc : Fin (3 + (k + 1)) → α := fun i ↦ if i.1 = 2 + k then y else x
    let w₂ : Fin (3 + (k + 1)) → α := fun i ↦ if i.1 = 2 + (k + 1) then y else x
    refine psi_swap_step a b k (w₁ := w) (p := p) (w₂ := w₂) ?_ ?_ ?_
    · refine blockPerm_swap_eq_self_of_ne (by omega) a b w ?_ ?_
      · refine slice3_ne_of_one (by omega) w a ?_
        dsimp [w]; exact hxy
      · refine slice3_ne_of_two (by omega) w b ?_
        dsimp [w]; exact hxy
    · have hinit : Fin.init w = fun i : Fin (3 + k) ↦ if i.1 = 1 then y else x := by
        ext i; dsimp [Fin.init, w]
      rw [hinit]
      exact ih
    · have hsnoc : Fin.snoc p (w (Fin.last (3 + k))) = p_snoc := by
        ext i; rw [fin_snoc_apply]; dsimp [p, w, p_snoc]
        split_ifs <;> first | omega | rfl
      rw [hsnoc]
      refine blockPerm_tail_swap_eq_of_eq_left a b p_snoc w₂
        (slice3_eq (by omega) p_snoc
          (by dsimp [p_snoc]; split_ifs <;> first | omega | rfl)
          (by dsimp [p_snoc]; split_ifs <;> first | omega | rfl)
          (by dsimp [p_snoc]; split_ifs <;> first | omega | rfl)) ?_ ?_
      · intro i hi; dsimp [p_snoc, w₂]; split_ifs <;> first | omega | rfl
      · intro j; fin_cases j <;> dsimp [w₂, b] <;> split_ifs <;> first | omega | rfl

private lemma eq_ends_ne_mid_case1_gen {α : Type*} [DecidableEq α]
    (a₁ a₂ b₂ b₃ : α) (ha₁₂ : a₁ ≠ a₂) (hb₃ : b₃ ≠ a₁)
    (hnot : ¬(b₂ = a₁ ∧ b₃ = a₂)) :
    let a : Fin 3 → α := ![a₁, a₂, a₁]
    let b : Fin 3 → α := ![a₁, b₂, b₃]
    let altA : ∀ k, Fin (3 + k) → α := fun _ i ↦ if i.1 % 2 = 0 then a₁ else a₂
    let altB : ∀ k, Fin (3 + k) → α :=
      fun _ i ↦ if i.1 = 0 then a₁ else if i.1 % 2 = 1 then b₂ else b₃
    let wlast : ∀ k, Fin (3 + k) → α :=
      fun k i ↦ if i.1 = 2 + k then b₂ else if i.1 % 2 = 0 then a₁ else a₂
    ∀ m : ℕ,
      psi (Equiv.swap a b) (2 * m) (altA (2 * m)) = altB (2 * m) ∧
      psi (Equiv.swap a b) (2 * m + 1) (wlast (2 * m + 1)) =
        Fin.snoc (altB (2 * m)) b₂ := by
  intro a b altA altB wlast m
  have tail_ne_odd : ∀ (k : ℕ), k % 2 = 0 →
      (fun j : Fin 3 ↦ (Fin.snoc (altB k) b₂ : Fin (3 + (k + 1)) → α)
        ⟨(k + 1) + j.1, by rw [nat_add_eq]; omega⟩) ≠ a ∧
      (fun j : Fin 3 ↦ (Fin.snoc (altB k) b₂ : Fin (3 + (k + 1)) → α)
        ⟨(k + 1) + j.1, by rw [nat_add_eq]; omega⟩) ≠ b := by
    intro k hk
    have h0 : (Fin.snoc (altB k) b₂ : Fin (3 + (k + 1)) → α)
        ⟨k + 1, by (repeat rw [nat_add_eq]); omega⟩ = b₂ := by
      rw [fin_snoc_mk_lt _ _ (by (repeat rw [nat_add_eq]); omega)]
      dsimp [altB]; split_ifs <;> first | omega | rfl
    have h1 : (Fin.snoc (altB k) b₂ : Fin (3 + (k + 1)) → α)
        ⟨k + 2, by (repeat rw [nat_add_eq]); omega⟩ = b₃ := by
      rw [fin_snoc_mk_lt _ _ (by (repeat rw [nat_add_eq]); omega)]
      dsimp [altB]; split_ifs <;> first | omega | rfl
    have h2 : (Fin.snoc (altB k) b₂ : Fin (3 + (k + 1)) → α)
        ⟨k + 3, by (repeat rw [nat_add_eq]); omega⟩ = b₂ := by
      rw [fin_snoc_mk_ge _ _ (by (repeat rw [nat_add_eq]); omega)]
    constructor
    · intro h
      exact hnot ⟨(congrFun h 0).symm.trans h0 |>.symm, (congrFun h 1).symm.trans h1 |>.symm⟩
    · by_cases hb₂a : b₂ = a₁
      · refine slice3_ne_of_two (N := 3 + (k + 1)) (m := k + 1) (by omega)
          (Fin.snoc (altB k) b₂) b ?_
        rw [h2]; dsimp [b]; rw [hb₂a]; exact hb₃.symm
      · refine slice3_ne_of_zero (N := 3 + (k + 1)) (m := k + 1) (by omega)
          (Fin.snoc (altB k) b₂) b ?_
        rw [h0]; exact hb₂a
  have step_odd : ∀ (k : ℕ), k % 2 = 0 →
      psi (Equiv.swap a b) k (altA k) = altB k →
      psi (Equiv.swap a b) (k + 1) (wlast (k + 1)) = Fin.snoc (altB k) b₂ := by
    intro k hk ih
    refine psi_swap_step a b k (w₁ := wlast (k + 1)) (p := altB k)
      (w₂ := Fin.snoc (altB k) b₂) ?_ ?_ ?_
    · refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
      · refine slice3_ne_of_zero (by omega) _ a ?_
        dsimp [wlast]; split_ifs <;> first | omega | exact ha₁₂.symm
      · refine slice3_ne_of_zero (by omega) _ b ?_
        dsimp [wlast]; split_ifs <;> first | omega | exact ha₁₂.symm
    · have hinit : Fin.init (wlast (k + 1)) = altA k := by
        ext i; dsimp [Fin.init, wlast, altA]; split_ifs <;> first | omega | rfl
      rw [hinit]; exact ih
    · have hlast : wlast (k + 1) (Fin.last (3 + k)) = b₂ := by
        dsimp [wlast]; split_ifs <;> first | omega | rfl
      rw [hlast]
      exact blockPerm_swap_eq_self_of_ne (by omega) a b _
        (tail_ne_odd k hk).1 (tail_ne_odd k hk).2
  induction m with
  | zero =>
    have heven : psi (Equiv.swap a b) 0 (altA 0) = altB 0 := by
      have h0 : altA 0 = a := by ext i; fin_cases i <;> rfl
      rw [h0, psi_zero_swap_eq_left]
      ext i; fin_cases i <;> rfl
    exact ⟨heven, step_odd 0 (by omega) heven⟩
  | succ m ihm =>
    have heven : psi (Equiv.swap a b) (2 * (m + 1)) (altA (2 * (m + 1))) =
        altB (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      let w₁ : Fin (3 + ((2 * m + 1) + 1)) → α :=
        fun i ↦ if i.1 = 2 * m + 3 then b₂ else if i.1 = 2 * m + 4 then b₃
          else if i.1 % 2 = 0 then a₁ else a₂
      refine psi_swap_step a b (2 * m + 1) (w₁ := w₁)
        (p := Fin.snoc (altB (2 * m)) b₂) (w₂ := altB ((2 * m + 1) + 1)) ?_ ?_ ?_
      · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
          (slice3_eq (by omega) (altA ((2 * m + 1) + 1))
            (by dsimp [altA]; split_ifs <;> first | omega | rfl)
            (by dsimp [altA]; split_ifs <;> first | omega | rfl)
            (by dsimp [altA]; split_ifs <;> first | omega | rfl)) ?_ ?_
        · intro i hi; dsimp [w₁, altA]; split_ifs <;> first | omega | rfl
        · intro j; fin_cases j <;> dsimp [w₁, b] <;> split_ifs <;> first | omega | rfl
      · have hinit : Fin.init w₁ = wlast (2 * m + 1) := by
          ext i; dsimp [Fin.init, w₁, wlast]; split_ifs <;> first | omega | rfl
        rw [hinit]; exact ihm.2
      · have hlast : w₁ (Fin.last (3 + (2 * m + 1))) = b₃ := by
          dsimp [w₁]; split_ifs <;> first | omega | rfl
        have hsnoc : Fin.snoc (Fin.snoc (altB (2 * m)) b₂)
            (w₁ (Fin.last (3 + (2 * m + 1)))) = altB ((2 * m + 1) + 1) := by
          ext i; rw [hlast, fin_snoc_apply]; dsimp
          split_ifs with hlt
          · rw [fin_snoc_apply]; dsimp [altB]; split_ifs <;> first | omega | rfl
          · dsimp [altB]; split_ifs <;> first | omega | rfl
        rw [hsnoc]
        refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
        · refine slice3_ne_of_zero (by omega) _ a ?_
          dsimp [altB]; split_ifs <;> first | omega | exact hb₃
        · refine slice3_ne_of_zero (by omega) _ b ?_
          dsimp [altB]; split_ifs <;> first | omega | exact hb₃
    exact ⟨heven, step_odd (2 * (m + 1)) (by omega) heven⟩

private lemma eq_ends_ne_mid_case2_alt2 {α : Type*} [DecidableEq α]
    (a₁ a₂ : α) (ha₁₂ : a₁ ≠ a₂) (m : ℕ) :
    psi (Equiv.swap ![a₁, a₂, a₁] ![a₂, a₁, a₂]) (m + 1)
      (fun i : Fin (3 + (m + 1)) ↦
        if i.1 < m + 2 then a₁ else if i.1 = m + 2 then a₂ else a₁) =
      fun i : Fin (3 + (m + 1)) ↦ if i.1 = 1 then a₁ else a₂ := by
  let a : Fin 3 → α := ![a₁, a₂, a₁]
  let b : Fin 3 → α := ![a₂, a₁, a₂]
  induction m with
  | zero =>
    let w₀ : Fin (3 + 1) → α :=
      fun i ↦ if i.1 < 2 then a₁ else if i.1 = 2 then a₂ else a₁
    let w₁ : Fin (3 + 1) → α := ![a₁, a₂, a₁, a₂]
    let w₂ : Fin (3 + 1) → α := fun i ↦ if i.1 = 1 then a₁ else a₂
    refine psi_swap_step a b 0 (w := w₀) (w₁ := w₁) (p := b) (w₂ := w₂) ?_ ?_ ?_
    · refine blockPerm_tail_swap_eq_of_eq_left a b w₀ w₁
        (slice3_eq (N := 3 + 1) (m := 1) (by omega) w₀ rfl rfl rfl) ?_ ?_
      · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | rfl
      · intro j; fin_cases j <;> rfl
    · have hinit : Fin.init w₁ = a := by ext i; fin_cases i <;> rfl
      rw [hinit, psi_zero_swap_eq_left]
    · have hsnoc : Fin.snoc b (w₁ (Fin.last 3)) = w₂ := by
        ext i; fin_cases i <;> rfl
      rw [hsnoc]
      refine blockPerm_swap_eq_self_of_ne (by omega) a b w₂ ?_ ?_
      · exact slice3_ne_of_two (by omega) w₂ a (by dsimp [w₂]; exact ha₁₂.symm)
      · exact slice3_ne_of_one (by omega) w₂ b (by dsimp [w₂]; exact ha₁₂.symm)
  | succ m ih =>
    let w₀ : Fin (3 + ((m + 1) + 1)) → α :=
      fun i ↦ if i.1 < m + 3 then a₁ else if i.1 = m + 3 then a₂ else a₁
    let w₁ : Fin (3 + ((m + 1) + 1)) → α :=
      fun i ↦ if i.1 < m + 2 then a₁ else if i.1 = m + 2 then a₂
        else if i.1 = m + 3 then a₁ else a₂
    let p : Fin (3 + (m + 1)) → α := fun i ↦ if i.1 = 1 then a₁ else a₂
    let w₂ : Fin (3 + ((m + 1) + 1)) → α := fun i ↦ if i.1 = 1 then a₁ else a₂
    refine psi_swap_step a b (m + 1) (w := w₀) (w₁ := w₁) (p := p) (w₂ := w₂) ?_ ?_ ?_
    · refine blockPerm_tail_swap_eq_of_eq_left a b w₀ w₁
        (slice3_eq (by omega) w₀
          (by dsimp [w₀]; split_ifs <;> first | omega | rfl)
          (by dsimp [w₀]; split_ifs <;> first | omega | rfl)
          (by dsimp [w₀]; split_ifs <;> first | omega | rfl)) ?_ ?_
      · intro i hi; dsimp [w₁, w₀]; split_ifs <;> first | omega | rfl
      · intro j; fin_cases j <;> dsimp [w₁, b] <;> split_ifs <;> first | omega | rfl
    · have hinit : Fin.init w₁ =
          (fun i : Fin (3 + (m + 1)) ↦
            if i.1 < m + 2 then a₁ else if i.1 = m + 2 then a₂ else a₁) := by
        ext i; dsimp [Fin.init, w₁]; split_ifs <;> first | omega | rfl
      rw [hinit]; exact ih
    · have hsnoc : Fin.snoc p (w₁ (Fin.last (3 + (m + 1)))) = w₂ := by
        ext i; rw [fin_snoc_apply]; dsimp [p, w₁, w₂]; split_ifs <;> first | omega | rfl
      rw [hsnoc]
      refine blockPerm_swap_eq_self_of_ne (by omega) a b w₂ ?_ ?_
      · exact slice3_ne_of_zero (by omega) w₂ a (by dsimp [w₂]; exact ha₁₂.symm)
      · exact slice3_ne_of_one (by omega) w₂ b (by dsimp [w₂]; exact ha₁₂.symm)

private lemma eq_ends_ne_mid_case2_hz_step {α : Type*} [DecidableEq α]
    (a₁ a₂ b₁ b₂ b₃ : α) (ha₁₂ : a₁ ≠ a₂) (hb₁ : a₁ ≠ b₁)
    (hnot_b_const : ¬(b₁ = b₂ ∧ b₂ = b₃)) (hnot_alt : ![b₁, b₂, b₃] ≠ ![a₂, a₁, a₂])
    (m : ℕ)
    (ih : psi (Equiv.swap ![a₁, a₂, a₁] ![b₁, b₂, b₃]) (4 * m)
      (fun i : Fin (3 + 4 * m) ↦ if i.1 % 2 = 0 then a₁ else a₂) ⟨0, by omega⟩ = b₁) :
    psi (Equiv.swap ![a₁, a₂, a₁] ![b₁, b₂, b₃]) (4 * (m + 1))
      (fun i : Fin (3 + 4 * (m + 1)) ↦ if i.1 % 2 = 0 then a₁ else a₂) ⟨0, by omega⟩ = b₁ := by
  let a : Fin 3 → α := ![a₁, a₂, a₁]
  let b : Fin 3 → α := ![b₁, b₂, b₃]
  let w1 : ∀ k, Fin (3 + k) → α := fun _ i ↦ if i.1 % 2 = 0 then a₁ else a₂
  let p1 : ∀ k, Fin (3 + (k + 1)) → α := fun k ↦ Fin.snoc (w1 k) b₁
  let p2 : ∀ k, Fin (3 + (k + 2)) → α := fun k ↦ Fin.snoc (p1 k) b₂
  rw [psi_apply_congr _ (by omega : 4 * (m + 1) = (4 * m + 3) + 1) (w1 (4 * (m + 1)))
      (w1 ((4 * m + 3) + 1)) (fun _ ↦ rfl) _,
    psi_swap_succ_apply_zero (by omega) a b (4 * m + 3)]
  have hbw4 : Fin.init (blockPerm (N := 3 + ((4 * m + 3) + 1)) (4 * m + 3 + 1) (by omega)
      (Equiv.swap a b) (w1 ((4 * m + 3) + 1))) = p2 (4 * m + 1) := by
    have hstep : blockPerm (N := 3 + ((4 * m + 3) + 1)) (4 * m + 3 + 1) (by omega)
        (Equiv.swap a b) (w1 ((4 * m + 3) + 1)) = Fin.snoc (p2 (4 * m + 1)) b₃ := by
      refine blockPerm_tail_swap_eq_of_eq_left a b (w1 ((4 * m + 3) + 1)) _
        (slice3_eq (by omega) (w1 ((4 * m + 3) + 1))
          (by dsimp [w1]; split_ifs <;> first | omega | rfl)
          (by dsimp [w1]; split_ifs <;> first | omega | rfl)
          (by dsimp [w1]; split_ifs <;> first | omega | rfl)) ?_ ?_
      · intro i hi
        rw [show i = ⟨i.1, i.isLt⟩ from rfl,
          fin_snoc_mk_lt _ _ (by rw [nat_add_eq]; omega)]; dsimp [p2]
        rw [fin_snoc_mk_lt _ _ (by omega)]; dsimp [p1]
        rw [fin_snoc_mk_lt _ _ (by omega)]
      · intro j; fin_cases j <;> dsimp
        · rw [fin_snoc_mk_lt _ _ (by omega)]; dsimp [p2]
          rw [fin_snoc_mk_lt _ _ (by omega)]; dsimp [p1]
          rw [fin_snoc_mk_ge _ _ (by omega)]; rfl
        · rw [fin_snoc_mk_lt _ _ (by omega)]; dsimp [p2]
          rw [fin_snoc_mk_ge _ _ (by omega)]; rfl
        · rw [fin_snoc_mk_ge _ _ (by omega)]; rfl
    rw [hstep, Fin.init_snoc]
  rw [hbw4, psi_apply_congr _ (by omega : 4 * m + 3 = (4 * m + 2) + 1) (p2 (4 * m + 1))
      (p2 (4 * m + 1)) (fun _ ↦ rfl) _,
    psi_swap_succ_apply_zero (by omega) a b (4 * m + 2)]
  have hbw3 : blockPerm (N := 3 + ((4 * m + 2) + 1)) (4 * m + 2 + 1) (by omega)
      (Equiv.swap a b) (p2 (4 * m + 1)) = p2 (4 * m + 1) := by
    refine blockPerm_swap_eq_self_of_ne (by omega) a b (p2 (4 * m + 1)) ?_ ?_
    · refine slice3_ne_of_zero (by omega) (p2 (4 * m + 1)) a ?_
      dsimp [p2]; rw [fin_snoc_mk_lt _ _ (by omega)]
      dsimp [p1]; rw [fin_snoc_mk_lt _ _ (by omega)]
      dsimp [w1]; split_ifs <;> first | omega | exact ha₁₂.symm
    · intro h
      have h1 : b₁ = b₂ := by
        have := congrFun h 1
        dsimp [p2] at this; rw [fin_snoc_mk_lt _ _ (by omega)] at this
        dsimp [p1] at this; rw [fin_snoc_mk_ge _ _ (by omega)] at this; exact this
      have h2 : b₂ = b₃ := by
        have := congrFun h 2
        dsimp [p2] at this; rw [fin_snoc_mk_ge _ _ (by omega)] at this; exact this
      exact hnot_b_const ⟨h1, h2⟩
  rw [hbw3, show Fin.init (p2 (4 * m + 1)) = p1 (4 * m + 1) from Fin.init_snoc _ _,
    psi_apply_congr _ (by omega : 4 * m + 2 = (4 * m + 1) + 1) (p1 (4 * m + 1))
      (p1 (4 * m + 1)) (fun _ ↦ rfl) _,
    psi_swap_succ_apply_zero (by omega) a b (4 * m + 1)]
  have hbw2 : blockPerm (N := 3 + ((4 * m + 1) + 1)) (4 * m + 1 + 1) (by omega)
      (Equiv.swap a b) (p1 (4 * m + 1)) = p1 (4 * m + 1) := by
    refine blockPerm_swap_eq_self_of_ne (by omega) a b (p1 (4 * m + 1)) ?_ ?_
    · refine slice3_ne_of_two (by omega) (p1 (4 * m + 1)) a ?_
      dsimp [p1]; rw [fin_snoc_mk_ge _ _ (by omega)]; exact hb₁.symm
    · refine slice3_ne_of_zero (by omega) (p1 (4 * m + 1)) b ?_
      dsimp [p1]; rw [fin_snoc_mk_lt _ _ (by omega)]
      dsimp [w1]; split_ifs <;> first | omega | exact hb₁
  rw [hbw2, show Fin.init (p1 (4 * m + 1)) = w1 (4 * m + 1) from Fin.init_snoc _ _,
    psi_swap_succ_apply_zero (by omega) a b (4 * m)]
  have hbw1 : blockPerm (N := 3 + (4 * m + 1)) (4 * m + 1) (by omega)
      (Equiv.swap a b) (w1 (4 * m + 1)) = w1 (4 * m + 1) := by
    refine blockPerm_swap_eq_self_of_ne (by omega) a b (w1 (4 * m + 1)) ?_ ?_
    · refine slice3_ne_of_zero (by omega) (w1 (4 * m + 1)) a ?_
      dsimp [w1]; split_ifs <;> first | omega | exact ha₁₂.symm
    · intro h; apply hnot_alt; funext j; have := congrFun h j
      fin_cases j <;> dsimp [w1] at this <;>
        (split_ifs at this <;> first | omega | exact this.symm)
  rw [hbw1]
  have hinit1 : Fin.init (w1 (4 * m + 1)) = w1 (4 * m) := by ext i; rfl
  rw [hinit1]
  exact ih

private lemma eq_ends_ne_mid_case2_gen {α : Type*} [DecidableEq α]
    (a₁ a₂ b₁ b₂ b₃ : α) (ha₁₂ : a₁ ≠ a₂) (hb₁ : a₁ ≠ b₁)
    (hnot_b_const : ¬(b₁ = b₂ ∧ b₂ = b₃)) (hnot_alt : ![b₁, b₂, b₃] ≠ ![a₂, a₁, a₂]) :
    let a : Fin 3 → α := ![a₁, a₂, a₁]
    let b : Fin 3 → α := ![b₁, b₂, b₃]
    let w1 : ∀ k, Fin (3 + k) → α := fun _ i ↦ if i.1 % 2 = 0 then a₁ else a₂
    let p1 : ∀ k, Fin (3 + (k + 1)) → α := fun k ↦ Fin.snoc (w1 k) b₁
    let p2 : ∀ k, Fin (3 + (k + 2)) → α := fun k ↦ Fin.snoc (p1 k) b₂
    ∀ m : ℕ,
      (psi (Equiv.swap a b) (4 * m + 2) (w1 (4 * m + 2)) = w1 (4 * m + 2) ∧
       psi (Equiv.swap a b) (4 * m + 3) (w1 (4 * m + 3)) = w1 (4 * m + 3) ∧
       psi (Equiv.swap a b) (4 * m + 4) (p1 (4 * m + 3)) = p1 (4 * m + 3) ∧
       psi (Equiv.swap a b) (4 * m + 5) (p2 (4 * m + 3)) = p2 (4 * m + 3)) ∧
      psi (Equiv.swap a b) (4 * m) (w1 (4 * m)) ⟨0, by omega⟩ = b₁ := by
  intro a b w1 p1 p2 m
  have tail_p1_ne : ∀ (k : ℕ), k % 2 = 1 →
      (fun j : Fin 3 ↦ (p1 k : Fin (3 + (k + 1)) → α) ⟨(k + 1) + j.1, by omega⟩) ≠ a ∧
      (fun j : Fin 3 ↦ (p1 k : Fin (3 + (k + 1)) → α) ⟨(k + 1) + j.1, by omega⟩) ≠ b := by
    intro k hk
    constructor
    · refine slice3_ne_of_two (by omega) (p1 k) a ?_
      dsimp [p1]; rw [fin_snoc_mk_ge _ _ (by omega)]; exact hb₁.symm
    · refine slice3_ne_of_zero (by omega) (p1 k) b ?_
      dsimp [p1]; rw [fin_snoc_mk_lt _ _ (by omega)]
      dsimp [w1]; split_ifs <;> first | omega | exact hb₁
  have tail_p2_ne : ∀ (k : ℕ), k % 2 = 1 →
      (fun j : Fin 3 ↦ (p2 k : Fin (3 + (k + 2)) → α) ⟨(k + 2) + j.1, by omega⟩) ≠ a ∧
      (fun j : Fin 3 ↦ (p2 k : Fin (3 + (k + 2)) → α) ⟨(k + 2) + j.1, by omega⟩) ≠ b := by
    intro k hk
    constructor
    · refine slice3_ne_of_zero (by omega) (p2 k) a ?_
      dsimp [p2]; rw [fin_snoc_mk_lt _ _ (by omega)]
      dsimp [p1]; rw [fin_snoc_mk_lt _ _ (by omega)]
      dsimp [w1]; split_ifs <;> first | omega | exact ha₁₂.symm
    · intro h
      have h1 : b₁ = b₂ := by
        have := congrFun h 1
        dsimp [p2] at this
        rw [fin_snoc_mk_lt _ _ (by omega)] at this
        dsimp [p1] at this
        rw [fin_snoc_mk_ge _ _ (by omega)] at this
        exact this
      have h2 : b₂ = b₃ := by
        have := congrFun h 2
        dsimp [p2] at this
        rw [fin_snoc_mk_ge _ _ (by omega)] at this
        exact this
      exact hnot_b_const ⟨h1, h2⟩
  have tail_w1_odd_ne : ∀ (k : ℕ), k % 2 = 1 →
      (fun j : Fin 3 ↦ (w1 k : Fin (3 + k) → α) ⟨k + j.1, by omega⟩) ≠ a ∧
      (fun j : Fin 3 ↦ (w1 k : Fin (3 + k) → α) ⟨k + j.1, by omega⟩) ≠ b := by
    intro k hk
    constructor
    · refine slice3_ne_of_zero (by omega) (w1 k) a ?_
      dsimp [w1]; split_ifs <;> first | omega | exact ha₁₂.symm
    · intro h
      apply hnot_alt
      funext j
      have := congrFun h j
      fin_cases j <;> dsimp [w1] at this <;>
        (split_ifs at this <;> first | omega | exact this.symm)
  have step_w1_odd : ∀ (k : ℕ), k % 2 = 0 →
      psi (Equiv.swap a b) k (w1 k) = w1 k →
      psi (Equiv.swap a b) (k + 1) (w1 (k + 1)) = w1 (k + 1) := by
    intro k hk ih
    refine psi_swap_step a b k (w₁ := w1 (k + 1)) (p := w1 k) (w₂ := w1 (k + 1)) ?_ ?_ ?_
    · exact blockPerm_swap_eq_self_of_ne (by omega) a b _
        (tail_w1_odd_ne (k + 1) (by omega)).1 (tail_w1_odd_ne (k + 1) (by omega)).2
    · have hinit : Fin.init (w1 (k + 1)) = w1 k := by ext i; rfl
      rw [hinit]; exact ih
    · have hsnoc : Fin.snoc (w1 k) (w1 (k + 1) (Fin.last (3 + k))) = w1 (k + 1) := by
        ext i; rw [fin_snoc_apply]; dsimp [w1]; split_ifs <;> first | omega | rfl
      rw [hsnoc]
      exact blockPerm_swap_eq_self_of_ne (by omega) a b _
        (tail_w1_odd_ne (k + 1) (by omega)).1 (tail_w1_odd_ne (k + 1) (by omega)).2
  have step_p1 : ∀ (k : ℕ), k % 2 = 1 →
      psi (Equiv.swap a b) k (w1 k) = w1 k →
      psi (Equiv.swap a b) (k + 1) (p1 k) = p1 k := by
    intro k hk ih
    refine psi_swap_step a b k (w₁ := p1 k) (p := w1 k) (w₂ := p1 k) ?_ ?_ ?_
    · exact blockPerm_swap_eq_self_of_ne (by omega) a b _
        (tail_p1_ne k hk).1 (tail_p1_ne k hk).2
    · rw [show Fin.init (p1 k) = w1 k from Fin.init_snoc _ _]; exact ih
    · rw [show p1 k (Fin.last (3 + k)) = b₁ from Fin.snoc_last _ _]
      exact blockPerm_swap_eq_self_of_ne (by omega) a b _
        (tail_p1_ne k hk).1 (tail_p1_ne k hk).2
  have step_p2 : ∀ (k : ℕ), k % 2 = 1 →
      psi (Equiv.swap a b) (k + 1) (p1 k) = p1 k →
      psi (Equiv.swap a b) (k + 2) (p2 k) = p2 k := by
    intro k hk ih
    refine psi_swap_step a b (k + 1) (w₁ := p2 k) (p := p1 k) (w₂ := p2 k) ?_ ?_ ?_
    · exact blockPerm_swap_eq_self_of_ne (by omega) a b _
        (tail_p2_ne k hk).1 (tail_p2_ne k hk).2
    · rw [show Fin.init (p2 k) = p1 k from Fin.init_snoc _ _]; exact ih
    · rw [show p2 k (Fin.last (3 + (k + 1))) = b₂ from Fin.snoc_last _ _]
      exact blockPerm_swap_eq_self_of_ne (by omega) a b _
        (tail_p2_ne k hk).1 (tail_p2_ne k hk).2
  have step_w1_even : ∀ (k : ℕ), k % 2 = 1 →
      psi (Equiv.swap a b) (k + 2) (p2 k) = p2 k →
      psi (Equiv.swap a b) (k + 3) (w1 (k + 3)) = w1 (k + 3) := by
    intro k hk ih
    let w₁ : Fin (3 + ((k + 2) + 1)) → α := Fin.snoc (p2 k) b₃
    refine psi_swap_step a b (k + 2) (w₁ := w₁) (p := p2 k) (w₂ := w1 (k + 3)) ?_ ?_ ?_
    · refine blockPerm_tail_swap_eq_of_eq_left a b (w1 (k + 3)) w₁
        (slice3_eq (by omega) (w1 (k + 3))
          (by dsimp [w1]; split_ifs <;> first | omega | rfl)
          (by dsimp [w1]; split_ifs <;> first | omega | rfl)
          (by dsimp [w1]; split_ifs <;> first | omega | rfl)) ?_ ?_
      · intro i hi
        dsimp [w₁]
        rw [show i = ⟨i.1, i.isLt⟩ from rfl, fin_snoc_mk_lt _ _ (by omega)]
        dsimp [p2]
        rw [fin_snoc_mk_lt _ _ (by omega)]
        dsimp [p1]
        rw [fin_snoc_mk_lt _ _ (by omega)]
      · intro j; fin_cases j <;> dsimp
        · dsimp [w₁]; rw [fin_snoc_mk_lt _ _ (by omega)]
          dsimp [p2]; rw [fin_snoc_mk_lt _ _ (by omega)]
          dsimp [p1]; rw [fin_snoc_mk_ge _ _ (by omega)]; rfl
        · dsimp [w₁]; rw [fin_snoc_mk_lt _ _ (by omega)]
          dsimp [p2]; rw [fin_snoc_mk_ge _ _ (by omega)]; rfl
        · dsimp [w₁]; rw [fin_snoc_mk_ge _ _ (by omega)]; rfl
    · rw [show Fin.init w₁ = p2 k from Fin.init_snoc _ _]; exact ih
    · rw [show w₁ (Fin.last (3 + (k + 2))) = b₃ from Fin.snoc_last _ _]
      refine blockPerm_tail_swap_eq_of_eq_right a b _ (w1 (k + 3))
        (slice3_eq (by omega) _
          (by rw [fin_snoc_mk_lt _ _ (by rw [nat_add_eq]; omega)]; dsimp [p2]
              rw [fin_snoc_mk_lt _ _ (by omega)]; dsimp [p1]
              rw [fin_snoc_mk_ge _ _ (by omega)])
          (by rw [fin_snoc_mk_lt _ _ (by rw [nat_add_eq]; omega)]; dsimp [p2]
              rw [fin_snoc_mk_ge _ _ (by omega)])
          (by rw [fin_snoc_mk_ge _ _ (by rw [nat_add_eq]; omega)])) ?_ ?_
      · intro i hi
        rw [show i = ⟨i.1, i.isLt⟩ from rfl,
          fin_snoc_mk_lt _ _ (by rw [nat_add_eq]; omega)]; dsimp [p2]
        rw [fin_snoc_mk_lt _ _ (by omega)]; dsimp [p1]
        rw [fin_snoc_mk_lt _ _ (by omega)]
      · intro j; fin_cases j <;> dsimp [w1, a] <;> split_ifs <;> first | omega | rfl
  induction m with
  | zero =>
    have h2 : psi (Equiv.swap a b) 2 (w1 2) = w1 2 := by
      let w₁ : Fin (3 + 2) → α := ![a₁, a₂, b₁, b₂, b₃]
      refine psi_swap_step a b 1 (w₁ := w₁) (p := ![a₁, a₂, b₁, b₂]) (w₂ := w1 2) ?_ ?_ ?_
      · refine blockPerm_tail_swap_eq_of_eq_left a b _ w₁
          (slice3_eq (N := 3 + 2) (m := 2) (by omega) (w1 2) rfl rfl rfl) ?_ ?_
        · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | rfl
        · intro j; fin_cases j <;> rfl
      · have hinit1 : Fin.init w₁ = ![a₁, a₂, b₁, b₂] := by ext i; fin_cases i <;> rfl
        rw [hinit1]
        refine psi_swap_step a b 0 (w₁ := ![a₁, a₂, b₁, b₂]) (p := ![a₁, a₂, b₁])
          (w₂ := ![a₁, a₂, b₁, b₂]) ?_ ?_ ?_
        · refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
          · exact slice3_ne_of_zero (by omega) _ a (by dsimp; exact ha₁₂.symm)
          · intro h
            exact hnot_b_const ⟨congrFun h 1, congrFun h 2⟩
        · have h0 : Fin.init (![a₁, a₂, b₁, b₂] : Fin 4 → α) = ![a₁, a₂, b₁] := by
            ext i; fin_cases i <;> rfl
          rw [h0]
          refine psi_zero_swap_eq_self a b _ ?_ ?_
          · intro h; exact hb₁.symm (congrFun h 2)
          · intro h; exact hb₁ (congrFun h 0)
        · have hsnoc : Fin.snoc (![a₁, a₂, b₁] : Fin 3 → α)
              ((![a₁, a₂, b₁, b₂] : Fin 4 → α) (Fin.last 3)) = ![a₁, a₂, b₁, b₂] := by
            ext i; fin_cases i <;> rfl
          rw [hsnoc]
          refine blockPerm_swap_eq_self_of_ne (by omega) a b _ ?_ ?_
          · exact slice3_ne_of_zero (by omega) _ a (by dsimp; exact ha₁₂.symm)
          · intro h
            exact hnot_b_const ⟨congrFun h 1, congrFun h 2⟩
      · have hsnoc : Fin.snoc (![a₁, a₂, b₁, b₂] : Fin 4 → α) (w₁ (Fin.last 4)) = w₁ := by
          ext i; fin_cases i <;> rfl
        rw [hsnoc]
        refine blockPerm_tail_swap_eq_of_eq_right a b w₁ (w1 2)
          (slice3_eq (by omega) w₁ rfl rfl rfl) ?_ ?_
        · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | rfl
        · intro j; fin_cases j <;> rfl
    have h3 := step_w1_odd 2 (by omega) h2
    have h4 := step_p1 3 (by omega) h3
    have h5 := step_p2 3 (by omega) h4
    have hz0 : psi (Equiv.swap a b) 0 (w1 0) ⟨0, by omega⟩ = b₁ := by
      have ha : w1 0 = a := by ext i; fin_cases i <;> rfl
      rw [ha, psi_zero_swap_eq_left]
      rfl
    exact ⟨⟨h2, h3, h4, h5⟩, hz0⟩
  | succ m ihm =>
    have h2 : psi (Equiv.swap a b) (4 * (m + 1) + 2) (w1 (4 * (m + 1) + 2)) =
        w1 (4 * (m + 1) + 2) :=
      psi_fixed_of_eq _ (by omega : 4 * (m + 1) + 2 = (4 * m + 3) + 3) (fun _ ↦ rfl)
        (step_w1_even (4 * m + 3) (by omega) ihm.1.2.2.2)
    have h3 : psi (Equiv.swap a b) (4 * (m + 1) + 3) (w1 (4 * (m + 1) + 3)) =
        w1 (4 * (m + 1) + 3) :=
      step_w1_odd (4 * (m + 1) + 2) (by omega) h2
    have h4 : psi (Equiv.swap a b) (4 * (m + 1) + 4) (p1 (4 * (m + 1) + 3)) =
        p1 (4 * (m + 1) + 3) :=
      psi_fixed_of_eq _ (by omega : 4 * (m + 1) + 4 = (4 * (m + 1) + 3) + 1) (fun _ ↦ rfl)
        (step_p1 (4 * (m + 1) + 3) (by omega) h3)
    have h5 : psi (Equiv.swap a b) (4 * (m + 1) + 5) (p2 (4 * (m + 1) + 3)) =
        p2 (4 * (m + 1) + 3) :=
      psi_fixed_of_eq _ (by omega : 4 * (m + 1) + 5 = (4 * (m + 1) + 3) + 2) (fun _ ↦ rfl)
        (step_p2 (4 * (m + 1) + 3) (by omega) h4)
    exact ⟨⟨h2, h3, h4, h5⟩,
      eq_ends_ne_mid_case2_hz_step a₁ a₂ b₁ b₂ b₃ ha₁₂ hb₁ hnot_b_const hnot_alt m ihm.2⟩

/-- Repaired non-stability result for transpositions in `Equiv.Perm (Fin 3 → Fin n)` with
`a₁ = a₃` and `a₁ ≠ a₂`, excluding the genuine rank-`1` stable exception
`a₁ = a₃ = b₁ = b₃ ∧ a₁ ≠ a₂ ≠ b₂ ≠ b₁`. -/
theorem not_isStablePerm_of_eq_ends_ne_mid {n : ℕ} (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]) (h₁₃ : a₁ = a₃) (h₁₂ : a₁ ≠ a₂)
    (hnot : ¬(a₁ = a₃ ∧ a₃ = b₁ ∧ b₁ = b₃ ∧ a₁ ≠ a₂ ∧ a₂ ≠ b₂ ∧ b₂ ≠ b₁)) :
    ¬ IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) := by
  subst a₃
  by_cases hbc : b₁ = b₂ ∧ b₂ = b₃
  · rw [Equiv.swap_comm]
    exact not_isStablePerm_of_eq_all_left b₁ b₂ b₃ a₁ a₂ a₁ (Ne.symm hab) hbc.1 hbc.2
  · by_cases hb₁ : a₁ = b₁
    · subst b₁
      have hb₃ : b₃ ≠ a₁ := by
        intro hb₃_eq
        apply hnot
        refine ⟨rfl, rfl, hb₃_eq.symm, h₁₂, ?_, ?_⟩
        · intro ha₂b₂; apply hab; rw [ha₂b₂, hb₃_eq]
        · intro hb₂a₁; apply hbc; exact ⟨hb₂a₁.symm, hb₂a₁.trans hb₃_eq.symm⟩
      by_cases hspec : b₂ = a₁ ∧ b₃ = a₂
      · rcases hspec with ⟨hb₂_eq, hb₃_eq⟩
        subst b₂ b₃
        refine not_isStablePerm_of_forall_exists_not_inTensorRightOne_last (by omega) _ fun H ↦ ?_
        refine ⟨H + 1, by omega, by omega, ?_⟩
        refine not_inTensorRightOne_of_tail_ne _
          ⟨fun i ↦ if i.1 = 1 then a₂ else a₁, ⟨(H + 1) + 2, by omega⟩, by dsimp; omega, ?_⟩
        rw [eq_ends_ne_mid_case1_special a₁ a₂ h₁₂ (H + 1)]
        dsimp
        split_ifs <;> omega
      · refine not_isStablePerm_of_forall_exists_not_inTensorRightOne_last (by omega) _ fun H ↦ ?_
        refine ⟨2 * (H + 1), by omega, by omega, ?_⟩
        refine not_inTensorRightOne_of_tail_ne _
          ⟨fun i ↦ if i.1 % 2 = 0 then a₁ else a₂, ⟨2 * (H + 1) + 2, by omega⟩,
            by dsimp; omega, ?_⟩
        have hres := eq_ends_ne_mid_case1_gen a₁ a₂ b₂ b₃ h₁₂ hb₃ hspec (H + 1)
        rw [hres.1]
        dsimp
        split_ifs <;> omega
    · by_cases halt : ![b₁, b₂, b₃] = ![a₂, a₁, a₂]
      · have hb₁' : b₁ = a₂ := congrFun halt 0
        have hb₂' : b₂ = a₁ := congrFun halt 1
        have hb₃' : b₃ = a₂ := congrFun halt 2
        subst b₁ b₂ b₃
        refine not_isStablePerm_of_forall_exists_not_inTensorRightOne_last (by omega) _ fun H ↦ ?_
        refine ⟨H + 1, by omega, by omega, ?_⟩
        refine not_inTensorRightOne_of_tail_ne _
          ⟨fun i ↦ if i.1 < H + 2 then a₁ else if i.1 = H + 2 then a₂ else a₁,
            ⟨(H + 1) + 2, by omega⟩, by dsimp; omega, ?_⟩
        rw [eq_ends_ne_mid_case2_alt2 a₁ a₂ h₁₂ H]
        dsimp
        split_ifs <;> omega
      · refine not_isStablePerm_of_forall_exists_not_inTensorRightOne (by omega) _ fun H ↦ ?_
        refine ⟨4 * H + 2, by omega, by omega, ?_⟩
        let w1 : Fin (3 + (4 * H + 2)) → Fin n := fun i ↦ if i.1 % 2 = 0 then a₁ else a₂
        let w2 : Fin (3 + (4 * H + 2)) → Fin n :=
          Fin.snoc (fun i : Fin (3 + (4 * H + 1)) ↦ if i.1 % 2 = 0 then a₁ else a₂) a₂
        refine not_inTensorRightOne_of_prefix_eq_head_ne _ ⟨w1, w2, ?_, ⟨0, by omega⟩, ?_⟩
        · intro j
          dsimp [w1, w2]
          rw [show j = ⟨j.1, j.isLt⟩ from rfl, fin_snoc_mk_lt _ _ (by omega)]
        · have hres := eq_ends_ne_mid_case2_gen a₁ a₂ b₁ b₂ b₃ h₁₂ hb₁ hbc halt H
          rw [hres.1.1]
          have hw20 : psi (Equiv.swap ![a₁, a₂, a₁] ![b₁, b₂, b₃]) (4 * H + 2) w2
              ⟨0, by omega⟩ = b₁ := by
            rw [psi_swap_succ_apply_zero (by omega)]
            have hbw2 : blockPerm (N := 3 + (4 * H + 2)) (4 * H + 2) (by omega)
                (Equiv.swap ![a₁, a₂, a₁] ![b₁, b₂, b₃]) w2 = w2 := by
              refine blockPerm_swap_eq_self_of_ne (by omega) _ _ _ ?_ ?_
              · refine slice3_ne_of_two (by omega) w2 _ ?_
                dsimp [w2]; rw [fin_snoc_mk_ge _ _ (by omega)]
                exact h₁₂.symm
              · refine slice3_ne_of_zero (by omega) w2 _ ?_
                dsimp [w2]; rw [fin_snoc_mk_lt _ _ (by omega)]
                dsimp
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd h (by omega))]
                exact hb₁
            rw [hbw2, show Fin.init w2 =
                fun i : Fin (3 + (4 * H + 1)) ↦ if i.1 % 2 = 0 then a₁ else a₂ from
              Fin.init_snoc _ _]
            rw [psi_swap_succ_apply_zero (by omega)]
            have hbw1 : blockPerm (N := 3 + (4 * H + 1)) (4 * H + 1) (by omega)
                (Equiv.swap ![a₁, a₂, a₁] ![b₁, b₂, b₃])
                (fun i ↦ if i.1 % 2 = 0 then a₁ else a₂) =
                fun i ↦ if i.1 % 2 = 0 then a₁ else a₂ := by
              refine blockPerm_swap_eq_self_of_ne (by omega) _ _ _ ?_ ?_
              · refine slice3_ne_of_zero (N := 3 + (4 * H + 1)) (m := 4 * H + 1) (by omega)
                  (fun i ↦ if i.1 % 2 = 0 then a₁ else a₂) _ ?_
                dsimp
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
                exact h₁₂.symm
              · intro h; apply halt; funext j; have := congrFun h j
                fin_cases j <;> dsimp at this <;>
                  (split_ifs at this <;> first | omega | exact this.symm)
            rw [hbw1]
            exact hres.2
          rw [hw20]
          dsimp [w1]
          exact hb₁

/-- Counterexample witnessing the omitted exceptional case for equal-ends transpositions: the
transposition swapping `(0, 1, 0)` and `(0, 2, 0)` in `Fin 3 → Fin 3` satisfies `a₁ = a₃` and
`a₁ ≠ a₂`, yet is stable of rank `1`. -/
theorem exists_isStablePerm_of_eq_ends_ne_mid :
    ∃ (a₁ a₂ a₃ b₁ b₂ b₃ : Fin 3),
      ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃] ∧ a₁ = a₃ ∧ a₁ ≠ a₂ ∧
        IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) := by
  let a : Fin 3 → Fin 3 := ![0, 1, 0]
  let b : Fin 3 → Fin 3 := ![0, 2, 0]
  have hab : a ≠ b := by decide
  have hrank : IsStablePermOfRank (Equiv.swap a b) 1 := by
    rw [isStablePermOfRank_one_iff]
    have h₁ : psi (Equiv.swap a b) 1 =
        wordTensor (psi (Equiv.swap a b) 0) (1 : Equiv.Perm (Fin 1 → Fin 3)) := by
      rw [psi_one_of_swap hab, psi_zero, Equiv.swap_inv, wordTensor_swap_one_finOne hab]
      refine Finset.noncommProd_congr rfl (fun x _ ↦ ?_) _
      have hux : Equiv.swap a b ![1, 0, x] = ![1, 0, x] :=
        Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrFun h 0; simp [a] at this)
          (fun h ↦ by have := congrFun h 0; simp [b] at this)
      have huy : Equiv.swap a b ![2, 0, x] = ![2, 0, x] :=
        Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrFun h 0; simp [a] at this)
          (fun h ↦ by have := congrFun h 0; simp [b] at this)
      change Equiv.swap (Fin.append ![0] (Equiv.swap a b ![1, 0, x]))
          (Fin.append ![0] (Equiv.swap a b ![2, 0, x])) =
        Equiv.swap (Fin.append a ![x]) (Fin.append b ![x])
      rw [hux, huy]
      change Equiv.swap (Fin.append ![a 0] ![a 1, a 2, x]) (Fin.append ![b 0] ![b 1, b 2, x]) = _
      rw [← fin_append_head_tail_finOne a x, ← fin_append_head_tail_finOne b x]
    refine ⟨h₁, ?_⟩
    rw [psi_two_of_swap hab h₁, h₁, psi_zero, Equiv.swap_inv, wordTensor_swap_one_finTwo hab]
    let e : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 := Equiv.swap (1, 0) (2, 0)
    have he : ∀ p : Fin 3 × Fin 3, Equiv.swap a b ![0, p.1, p.2] = ![0, (e p).1, (e p).2] := by
      intro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> decide
    have hcongr : Finset.univ.noncommProd
        (fun p : Fin 3 × Fin 3 ↦
          Equiv.swap (Fin.append ![a 0, a 1] (Equiv.swap a b ![a 2, p.1, p.2]))
            (Fin.append ![b 0, b 1] (Equiv.swap a b ![b 2, p.1, p.2])))
        ((psi_two_of_swap_commute hab (Equiv.swap a b)).mono (Set.subset_univ _)) =
      Finset.univ.noncommProd
        ((fun q : Fin 3 × Fin 3 ↦ Equiv.swap (Fin.append a ![q.1, q.2])
          (Fin.append b ![q.1, q.2])) ∘ e)
        (fun _ _ _ _ hpq ↦ wordTensor_swap_one_finTwo_commute hab (Set.mem_univ _)
          (Set.mem_univ _) (e.injective.ne hpq)) := by
      refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
      dsimp [Function.comp]
      change Equiv.swap (Fin.append ![0, 1] (Equiv.swap a b ![0, p.1, p.2]))
          (Fin.append ![0, 2] (Equiv.swap a b ![0, p.1, p.2])) =
        Equiv.swap (Fin.append a ![(e p).1, (e p).2]) (Fin.append b ![(e p).1, (e p).2])
      rw [he p]
      change Equiv.swap (Fin.append ![a 0, a 1] ![a 2, (e p).1, (e p).2])
          (Fin.append ![b 0, b 1] ![b 2, (e p).1, (e p).2]) = _
      rw [← fin_append_head_tail_finTwo a (e p).1 (e p).2,
        ← fin_append_head_tail_finTwo b (e p).1 (e p).2]
    exact hcongr.trans (noncommProd_univ_equiv e _ (wordTensor_swap_one_finTwo_commute hab))
  exact ⟨0, 1, 0, 0, 2, 0, hab, rfl, by decide, ⟨1, hrank.1, hrank.2.1⟩⟩

/-- Disproof of the un-repaired universal non-stability claim for equal-ends transpositions
`Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]` under all standing (`2 ≤ n`) and local hypotheses
(`![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]`, `a₁ = a₃`, `a₁ ≠ a₂`). -/
theorem not_forall_unstable_of_eq_ends_ne_mid :
    ¬ ∀ {n : ℕ}, 2 ≤ n → ∀ (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n),
      ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃] → a₁ = a₃ → a₁ ≠ a₂ →
        ¬ IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) := by
  intro h
  rcases exists_isStablePerm_of_eq_ends_ne_mid with ⟨a₁, a₂, a₃, b₁, b₂, b₃, hab, h₁₃, h₁₂, hs⟩
  exact h (by decide) a₁ a₂ a₃ b₁ b₂ b₃ hab h₁₃ h₁₂ hs

end Lemma2_7

end Papers.arxiv_2507_18358
