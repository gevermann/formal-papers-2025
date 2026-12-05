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

public import Papers.arxiv_2507_18358.RankOne
public import Papers.arxiv_2507_18358.Unstable

import Mathlib.Tactic.FinCases

/-!
# Non-Stability of Overlapping Transpositions

This module completes the non-stability case analysis for transpositions in
`Equiv.Perm (Fin 3 → Fin n)` by treating the cross-endpoint coincidence `a₁ = b₃` and the two
overlapping-triple cases (`(a₂, a₃) = (b₁, b₂)` and `(b₂, b₃) = (a₁, a₂)`), formalized from
Junyao Pan, "Cuntz algebra automorphisms: transpositions" (`arXiv:2507.18358`), in Lean with
standard axioms.

## Main declarations

- `not_isStablePerm_of_fst_eq_snd_last`: transpositions with `a₁ = b₃`, `a₁ ≠ a₃`, and `b₁ ≠ b₃`
  are not stable.
- `not_isStablePerm_of_overlap_left`: transpositions with `a₂ = b₁`, `a₃ = b₂`, and
  `{a₁, b₁} ∩ {a₃, b₃} = ∅` are not stable.
- `not_isStablePerm_of_overlap_right`: transpositions with `b₂ = a₁` and `b₃ = a₂` are not
  stable.

## Source correspondence

- `Trans6.tex` Section 2, Lemma 2.8 (, lines 315–318):
  `not_isStablePerm_of_fst_eq_snd_last`.
- `Trans6.tex` Section 2, Lemma 2.9 (, lines 325–328):
  `not_isStablePerm_of_overlap_left`.
- `Trans6.tex` Section 2, Lemma 2.10 (, lines 333–335):
  `not_isStablePerm_of_overlap_right`.

## Formalization Notes

None in this module.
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

private lemma psi_eq_of_eq {t k₁ k₂ : ℕ} {α : Type*} (u : Equiv.Perm (Fin t → α))
    (hk : k₁ = k₂) {w₁ v₁ : Fin (t + k₁) → α} {w₂ v₂ : Fin (t + k₂) → α}
    (hw : ∀ i : Fin (t + k₁), w₁ i = w₂ ⟨i.1, by omega⟩)
    (hv : ∀ i : Fin (t + k₁), v₁ i = v₂ ⟨i.1, by omega⟩)
    (h : psi u k₂ w₂ = v₂) : psi u k₁ w₁ = v₁ := by
  subst hk
  have hw' : w₁ = w₂ := funext fun i ↦ hw i
  have hv' : v₁ = v₂ := funext fun i ↦ hv i
  subst hw' hv'
  exact h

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

section Lemma2_8

private lemma fst_eq_snd_last_eval {α : Type*} [DecidableEq α]
    (a₁ a₂ a₃ b₁ b₂ b₃ : α) (ha₁b₃ : a₁ = b₃) (ha₁a₃ : a₁ ≠ a₃) (hb₁b₃ : b₁ ≠ b₃)
    (r : ℕ) :
    let a : Fin 3 → α := ![a₁, a₂, a₃]
    let b : Fin 3 → α := ![b₁, b₂, b₃]
    let inp : ∀ k, Fin (3 + 2 * k) → α :=
      fun k i ↦ if i.1 = 2 * k + 2 then b₃ else if i.1 % 2 = 0 then b₁ else b₂
    let out : ∀ k, Fin (3 + 2 * k) → α :=
      fun _ i ↦ if i.1 = 0 then a₁ else if i.1 % 2 = 1 then a₂ else a₃
    psi (Equiv.swap a b) (2 * r) (inp r) = out r := by
  intro a b inp out
  induction r with
  | zero =>
    have h0 : inp 0 = b := by ext i; fin_cases i <;> rfl
    have h1 : out 0 = a := by ext i; fin_cases i <;> rfl
    rw [h0, h1, psi_zero_swap_eq_right]
  | succ r ih =>
    let w₀ : Fin (3 + ((2 * r + 1) + 1)) → α :=
      fun i ↦ if i.1 = 2 * r + 4 then b₃ else if i.1 % 2 = 0 then b₁ else b₂
    let w₁ : Fin (3 + ((2 * r + 1) + 1)) → α :=
      fun i ↦ if i.1 = 2 * r + 2 then a₁ else if i.1 = 2 * r + 3 then a₂
        else if i.1 = 2 * r + 4 then a₃ else if i.1 % 2 = 0 then b₁ else b₂
    let p : Fin (3 + (2 * r + 1)) → α := Fin.snoc (out r) a₂
    let w₂ : Fin (3 + ((2 * r + 1) + 1)) → α :=
      fun i ↦ if i.1 = 0 then a₁ else if i.1 % 2 = 1 then a₂ else a₃
    refine psi_eq_of_eq (Equiv.swap a b) (by omega : 2 * (r + 1) = (2 * r + 1) + 1)
      (w₂ := w₀) (v₂ := w₂) ?_ ?_ ?_
    · intro i
      dsimp [inp, w₀]
      split_ifs <;> first | omega | rfl
    · intro i
      rfl
    · refine psi_swap_step a b (2 * r + 1) (w := w₀) (w₁ := w₁) (p := p) (w₂ := w₂) ?_ ?_ ?_
      · refine blockPerm_tail_swap_eq_of_eq_right a b w₀ w₁
          (slice3_eq (by omega) w₀
            (by dsimp [w₀]; split_ifs <;> first | omega | rfl)
            (by dsimp [w₀]; split_ifs <;> first | omega | rfl)
            (by dsimp [w₀]; split_ifs <;> first | omega | rfl)) ?_ ?_
        · intro i hi
          dsimp [w₁, w₀]
          split_ifs <;> first | omega | rfl
        · intro j
          fin_cases j <;> dsimp [w₁, a] <;> split_ifs <;> first | omega | rfl
      · refine psi_swap_step a b (2 * r) (w := Fin.init w₁) (w₁ := Fin.init w₁)
          (p := out r) (w₂ := p) ?_ ?_ ?_
        · refine blockPerm_swap_eq_self_of_ne (Nat.add_comm _ _).le a b (Fin.init w₁) ?_ ?_
          · intro h
            have h₁ : a₁ = a₂ := by
              have := congrFun h 1
              dsimp [Fin.init, w₁, a] at this
              split_ifs at this <;> omega
            have h₂ : a₂ = a₃ := by
              have := congrFun h 2
              dsimp [Fin.init, w₁, a] at this
              split_ifs at this <;> omega
            exact ha₁a₃ (h₁.trans h₂)
          · intro h
            have h₀ : b₂ = b₁ := by
              have := congrFun h 0
              dsimp [Fin.init, w₁, b] at this
              split_ifs at this <;> omega
            have h₁ : a₁ = b₂ := by
              have := congrFun h 1
              dsimp [Fin.init, w₁, b] at this
              split_ifs at this <;> omega
            exact hb₁b₃ ((h₀.symm.trans h₁.symm).trans ha₁b₃)
        · have hinit : Fin.init (Fin.init w₁) = inp r := by
            ext i
            dsimp [Fin.init, w₁, inp]
            split_ifs <;> first | omega | rfl
          rw [hinit]
          exact ih
        · have hlast : (Fin.init w₁) (Fin.last (3 + 2 * r)) = a₂ := by
            dsimp [Fin.init, w₁]
            split_ifs <;> first | omega | rfl
          rw [hlast]
          change blockPerm (2 * r + 1) (by omega) (Equiv.swap a b) p = p
          refine blockPerm_swap_eq_self_of_ne (by omega) a b p ?_ ?_
          · intro h
            have h₀ : a₂ = a₁ := by
              have := congrFun h 0
              dsimp [p] at this
              rw [fin_snoc_apply] at this
              dsimp [out, a] at this
              split_ifs at this <;> omega
            have h₂ : a₂ = a₃ := by
              have := congrFun h 2
              dsimp [p] at this
              rw [fin_snoc_apply] at this
              dsimp [a] at this
              split_ifs at this <;> omega
            exact ha₁a₃ (h₀.symm.trans h₂)
          · intro h
            have h₀ : a₂ = b₁ := by
              have := congrFun h 0
              dsimp [p] at this
              rw [fin_snoc_apply] at this
              dsimp [out, b] at this
              split_ifs at this <;> omega
            have h₂ : a₂ = b₃ := by
              have := congrFun h 2
              dsimp [p] at this
              rw [fin_snoc_apply] at this
              dsimp [b] at this
              split_ifs at this <;> omega
            exact hb₁b₃ (h₀.symm.trans h₂)
      · have hlast : w₁ (Fin.last (3 + (2 * r + 1))) = a₃ := by
          dsimp [w₁]
          split_ifs <;> first | omega | rfl
        have hsnoc : Fin.snoc p (w₁ (Fin.last (3 + (2 * r + 1)))) = w₂ := by
          ext i
          rw [hlast, fin_snoc_apply]
          dsimp [p]
          split_ifs with hlt
          · rw [fin_snoc_apply]
            dsimp [out, w₂]
            split_ifs <;> first | omega | rfl
          · dsimp [w₂]
            split_ifs <;> first | omega | rfl
        rw [hsnoc]
        refine blockPerm_swap_eq_self_of_ne (by omega) a b w₂ ?_ ?_
        · refine slice3_ne_of_zero (by omega) w₂ a ?_
          dsimp [w₂, a]
          split_ifs <;> first | omega | exact ha₁a₃.symm
        · refine slice3_ne_of_two (by omega) w₂ b ?_
          dsimp [w₂, b]
          split_ifs <;> first | omega | exact fun h ↦ ha₁a₃ (ha₁b₃.trans h.symm)

/-- Transpositions in `Equiv.Perm (Fin 3 → Fin n)` satisfying `a₁ = b₃`, `a₁ ≠ a₃`, and
`b₁ ≠ b₃` are not stable. -/
theorem not_isStablePerm_of_fst_eq_snd_last {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃])
    (ha₁b₃ : a₁ = b₃) (ha₁a₃ : a₁ ≠ a₃) (hb₁b₃ : b₁ ≠ b₃) :
    ¬ IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) := by
  subst ha₁b₃
  refine not_isStablePerm_of_forall_exists_not_inTensorRightOne_last (by omega) _ fun H ↦ ?_
  refine ⟨2 * (H + 1), by omega, by omega, ?_⟩
  let inp : Fin (3 + 2 * (H + 1)) → Fin n :=
    fun i ↦ if i.1 = 2 * (H + 1) + 2 then a₁ else if i.1 % 2 = 0 then b₁ else b₂
  refine not_inTensorRightOne_of_tail_ne _ ⟨inp, ⟨2 * (H + 1) + 2, by omega⟩,
    by dsimp; omega, ?_⟩
  rw [fst_eq_snd_last_eval a₁ a₂ a₃ b₁ b₂ a₁ rfl ha₁a₃ hb₁b₃ (H + 1)]
  dsimp [inp]
  split_ifs <;> omega

end Lemma2_8

section Lemma2_9

private lemma overlap_left_all_fst {α : Type*} [DecidableEq α]
    (a₁ a₂ a₃ b₁ b₂ b₃ : α) (ha₁a₃ : a₁ ≠ a₃) (ha₁b₃ : a₁ ≠ b₃) (k : ℕ) :
    psi (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) k (fun _ : Fin (3 + k) ↦ a₁) =
      fun _ ↦ a₁ := by
  let a : Fin 3 → α := ![a₁, a₂, a₃]
  let b : Fin 3 → α := ![b₁, b₂, b₃]
  induction k with
  | zero =>
    refine psi_zero_swap_eq_self a b _ ?_ ?_
    · exact fun h ↦ ha₁a₃ (congrFun h 2)
    · exact fun h ↦ ha₁b₃ (congrFun h 2)
  | succ k ih =>
    let w : Fin (3 + (k + 1)) → α := fun _ ↦ a₁
    refine psi_swap_step a b k (w := w) (w₁ := w) (p := fun _ ↦ a₁) (w₂ := w) ?_ ?_ ?_
    · refine blockPerm_swap_eq_self_of_ne (by omega) a b w ?_ ?_
      · exact slice3_ne_of_two (m := k + 1) (by omega) w a ha₁a₃
      · exact slice3_ne_of_two (m := k + 1) (by omega) w b ha₁b₃
    · exact ih
    · have hsnoc : Fin.snoc (fun _ : Fin (3 + k) ↦ a₁) (w (Fin.last (3 + k))) = w := by
        ext i
        rw [fin_snoc_apply]
        split_ifs <;> rfl
      rw [hsnoc]
      refine blockPerm_swap_eq_self_of_ne (by omega) a b w ?_ ?_
      · exact slice3_ne_of_two (m := k + 1) (by omega) w a ha₁a₃
      · exact slice3_ne_of_two (m := k + 1) (by omega) w b ha₁b₃

private lemma overlap_left_all_fst_snoc {α : Type*} [DecidableEq α]
    (a₁ a₂ a₃ b₁ b₂ b₃ : α)
    (ha₁a₃ : a₁ ≠ a₃) (ha₁b₃ : a₁ ≠ b₃) (hb₁a₃ : b₁ ≠ a₃) (hb₁b₃ : b₁ ≠ b₃)
    (k : ℕ) :
    psi (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) k
        (fun i : Fin (3 + k) ↦ if i.1 = 2 + k then b₁ else a₁) =
      fun i : Fin (3 + k) ↦ if i.1 = 2 + k then b₁ else a₁ := by
  let a : Fin 3 → α := ![a₁, a₂, a₃]
  let b : Fin 3 → α := ![b₁, b₂, b₃]
  let w : ∀ m, Fin (3 + m) → α := fun m i ↦ if i.1 = 2 + m then b₁ else a₁
  cases k with
  | zero =>
    refine psi_zero_swap_eq_self a b (w 0) ?_ ?_
    · intro h
      have := congrFun h 2
      dsimp [w, a] at this
      exact hb₁a₃ this
    · intro h
      have := congrFun h 2
      dsimp [w, b] at this
      exact hb₁b₃ this
  | succ k =>
    refine psi_swap_step a b k (w := w (k + 1)) (w₁ := w (k + 1))
      (p := fun _ : Fin (3 + k) ↦ a₁) (w₂ := w (k + 1)) ?_ ?_ ?_
    · refine blockPerm_swap_eq_self_of_ne (by omega) a b (w (k + 1)) ?_ ?_
      · refine slice3_ne_of_two (by omega) (w (k + 1)) a ?_
        dsimp [w, a]
        split_ifs <;> omega
      · refine slice3_ne_of_two (by omega) (w (k + 1)) b ?_
        dsimp [w, b]
        split_ifs <;> omega
    · have hinit : Fin.init (w (k + 1)) = fun _ : Fin (3 + k) ↦ a₁ := by
        ext i
        dsimp [Fin.init, w]
        split_ifs <;> first | omega | rfl
      rw [hinit]
      exact overlap_left_all_fst a₁ a₂ a₃ b₁ b₂ b₃ ha₁a₃ ha₁b₃ k
    · have hlast : (w (k + 1)) (Fin.last (3 + k)) = b₁ := by
        dsimp [w]
        split_ifs <;> first | omega | rfl
      have hsnoc : Fin.snoc (fun _ : Fin (3 + k) ↦ a₁)
          ((w (k + 1)) (Fin.last (3 + k))) = w (k + 1) := by
        ext i
        rw [hlast, fin_snoc_apply]
        dsimp [w]
        split_ifs <;> first | omega | rfl
      rw [hsnoc]
      refine blockPerm_swap_eq_self_of_ne (by omega) a b (w (k + 1)) ?_ ?_
      · refine slice3_ne_of_two (by omega) (w (k + 1)) a ?_
        dsimp [w, a]
        split_ifs <;> omega
      · refine slice3_ne_of_two (by omega) (w (k + 1)) b ?_
        dsimp [w, b]
        split_ifs <;> omega

private lemma overlap_left_shift {α : Type*} [DecidableEq α]
    (a₁ b₁ b₂ b₃ : α)
    (ha₁b₂ : a₁ ≠ b₂) (ha₁b₃ : a₁ ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃)
    (k : ℕ) :
    let a : Fin 3 → α := ![a₁, b₁, b₂]
    let b : Fin 3 → α := ![b₁, b₂, b₃]
    let lhs : ∀ m, Fin (3 + m) → α :=
      fun m i ↦ if i.1 ≤ m then a₁ else if i.1 = m + 1 then b₁ else b₂
    let rhs : ∀ m, Fin (3 + m) → α :=
      fun _ i ↦ if i.1 = 0 then b₁ else if i.1 = 1 then b₂ else b₃
    psi (Equiv.swap a b) k (lhs k) = rhs k := by
  intro a b lhs rhs
  induction k with
  | zero =>
    have h0 : lhs 0 = a := by ext i; fin_cases i <;> rfl
    have h1 : rhs 0 = b := by ext i; fin_cases i <;> rfl
    rw [h0, h1, psi_zero_swap_eq_left]
  | succ k ih =>
    let w₁ : Fin (3 + (k + 1)) → α :=
      fun i ↦ if i.1 ≤ k then a₁ else if i.1 = k + 1 then b₁
        else if i.1 = k + 2 then b₂ else b₃
    refine psi_swap_step a b k (w := lhs (k + 1)) (w₁ := w₁)
      (p := rhs k) (w₂ := rhs (k + 1)) ?_ ?_ ?_
    · refine blockPerm_tail_swap_eq_of_eq_left a b (lhs (k + 1)) w₁
        (slice3_eq (by omega) (lhs (k + 1))
          (by dsimp [lhs]; split_ifs <;> first | omega | rfl)
          (by dsimp [lhs]; split_ifs <;> first | omega | rfl)
          (by dsimp [lhs]; split_ifs <;> first | omega | rfl)) ?_ ?_
      · intro i hi
        dsimp [w₁, lhs]
        split_ifs <;> first | omega | rfl
      · intro j
        fin_cases j <;> dsimp [w₁, b] <;> split_ifs <;> first | omega | rfl
    · have hinit : Fin.init w₁ = lhs k := by
        ext i
        dsimp [Fin.init, w₁, lhs]
        split_ifs <;> first | omega | rfl
      rw [hinit]
      exact ih
    · have hlast : w₁ (Fin.last (3 + k)) = b₃ := by
        dsimp [w₁]
        split_ifs <;> first | omega | rfl
      have hsnoc : Fin.snoc (rhs k) (w₁ (Fin.last (3 + k))) = rhs (k + 1) := by
        ext i
        rw [hlast, fin_snoc_apply]
        dsimp [rhs]
        split_ifs <;> first | omega | rfl
      rw [hsnoc]
      refine blockPerm_swap_eq_self_of_ne (by omega) a b (rhs (k + 1)) ?_ ?_
      · refine slice3_ne_of_zero (by omega) (rhs (k + 1)) a ?_
        dsimp [rhs, a]
        split_ifs <;> first | omega | exact ha₁b₂.symm | exact ha₁b₃.symm
      · refine slice3_ne_of_zero (by omega) (rhs (k + 1)) b ?_
        dsimp [rhs, b]
        split_ifs <;> first | omega | exact hb₁b₂.symm | exact hb₁b₃.symm

private lemma overlap_left_eval_w1 {α : Type*} [DecidableEq α]
    (a₁ b₁ b₂ b₃ : α)
    (ha₁b₂ : a₁ ≠ b₂) (ha₁b₃ : a₁ ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃)
    (k : ℕ) :
    let a : Fin 3 → α := ![a₁, b₁, b₂]
    let b : Fin 3 → α := ![b₁, b₂, b₃]
    let w1 : Fin (3 + (k + 1)) → α :=
      fun i ↦ if i.1 ≤ k then a₁ else if i.1 = k + 1 then b₁
        else if i.1 = k + 2 then b₂ else b₁
    let rhs : Fin (3 + k) → α :=
      fun i ↦ if i.1 = 0 then b₁ else if i.1 = 1 then b₂ else b₃
    psi (Equiv.swap a b) (k + 1) w1 = Fin.snoc rhs b₁ := by
  intro a b w1 rhs
  refine psi_swap_step a b k (w := w1) (w₁ := w1) (p := rhs) (w₂ := Fin.snoc rhs b₁) ?_ ?_ ?_
  · refine blockPerm_swap_eq_self_of_ne (by omega) a b w1 ?_ ?_
    · refine slice3_ne_of_two (by omega) w1 a ?_
      dsimp [w1, a]
      split_ifs <;> omega
    · refine slice3_ne_of_two (by omega) w1 b ?_
      dsimp [w1, b]
      split_ifs <;> omega
  · have hinit : Fin.init w1 =
        (fun i : Fin (3 + k) ↦ if i.1 ≤ k then a₁ else if i.1 = k + 1 then b₁ else b₂) := by
      ext i
      dsimp [Fin.init, w1]
      split_ifs <;> first | omega | rfl
    rw [hinit]
    exact overlap_left_shift a₁ b₁ b₂ b₃ ha₁b₂ ha₁b₃ hb₁b₂ hb₁b₃ k
  · have hlast : w1 (Fin.last (3 + k)) = b₁ := by
      dsimp [w1]
      split_ifs <;> first | omega | rfl
    rw [hlast]
    refine blockPerm_swap_eq_self_of_ne (by omega) a b (Fin.snoc rhs b₁) ?_ ?_
    · refine slice3_ne_of_zero (by omega) (Fin.snoc rhs b₁) a ?_
      rw [fin_snoc_apply]
      dsimp [rhs, a]
      split_ifs <;> first | omega | exact ha₁b₂.symm | exact ha₁b₃.symm
    · refine slice3_ne_of_zero (by omega) (Fin.snoc rhs b₁) b ?_
      rw [fin_snoc_apply]
      dsimp [rhs, b]
      split_ifs <;> first | omega | exact hb₁b₂.symm | exact hb₁b₃.symm

private lemma overlap_left_eval_w2 {α : Type*} [DecidableEq α]
    (a₁ b₁ b₂ b₃ : α)
    (ha₁b₂ : a₁ ≠ b₂) (ha₁b₃ : a₁ ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃)
    (k : ℕ) :
    let a : Fin 3 → α := ![a₁, b₁, b₂]
    let b : Fin 3 → α := ![b₁, b₂, b₃]
    let w2 : Fin (3 + (k + 1)) → α :=
      fun i ↦ if i.1 ≤ k then a₁ else if i.1 = k + 1 then b₁
        else if i.1 = k + 2 then b₂ else b₃
    psi (Equiv.swap a b) (k + 1) w2 = w2 := by
  intro a b w2
  let v₁ : Fin (3 + (k + 1)) → α :=
    fun i ↦ if i.1 ≤ k + 1 then a₁ else if i.1 = k + 2 then b₁ else b₂
  refine psi_swap_step a b k (w := w2) (w₁ := v₁) (p := Fin.init v₁) (w₂ := w2) ?_ ?_ ?_
  · refine blockPerm_tail_swap_eq_of_eq_right a b w2 v₁
      (slice3_eq (by omega) w2
        (by dsimp [w2]; split_ifs <;> first | omega | rfl)
        (by dsimp [w2]; split_ifs <;> first | omega | rfl)
        (by dsimp [w2]; split_ifs <;> first | omega | rfl)) ?_ ?_
    · intro i hi
      dsimp [v₁, w2]
      split_ifs <;> first | omega | rfl
    · intro j
      fin_cases j <;> dsimp [v₁, a] <;> split_ifs <;> first | omega | rfl
  · have hinit : Fin.init v₁ = fun i : Fin (3 + k) ↦ if i.1 = 2 + k then b₁ else a₁ := by
      ext i
      dsimp [Fin.init, v₁]
      split_ifs <;> first | omega | rfl
    rw [hinit]
    exact overlap_left_all_fst_snoc a₁ b₁ b₂ b₁ b₂ b₃ ha₁b₂ ha₁b₃ hb₁b₂ hb₁b₃ k
  · have hsnoc : Fin.snoc (Fin.init v₁) (v₁ (Fin.last (3 + k))) = v₁ := Fin.snoc_init_self v₁
    rw [hsnoc]
    refine blockPerm_tail_swap_eq_of_eq_left a b v₁ w2
      (slice3_eq (by omega) v₁
        (by dsimp [v₁]; split_ifs <;> first | omega | rfl)
        (by dsimp [v₁]; split_ifs <;> first | omega | rfl)
        (by dsimp [v₁]; split_ifs <;> first | omega | rfl)) ?_ ?_
    · intro i hi
      dsimp [w2, v₁]
      split_ifs <;> first | omega | rfl
    · intro j
      fin_cases j <;> dsimp [w2, b] <;> split_ifs <;> first | omega | rfl

/-- Transpositions in `Equiv.Perm (Fin 3 → Fin n)` satisfying `a₂ = b₁`, `a₃ = b₂`, and
`{a₁, b₁} ∩ {a₃, b₃} = ∅` are not stable. -/
theorem not_isStablePerm_of_overlap_left {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃])
    (ha₂b₁ : a₂ = b₁) (ha₃b₂ : a₃ = b₂)
    (hdisj : ({a₁, b₁} : Set (Fin n)) ∩ {a₃, b₃} = ∅) :
    ¬ IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) := by
  subst a₂ a₃
  obtain ⟨ha₁b₂, ha₁b₃, hb₁b₂, hb₁b₃⟩ := (disjoint_pair_iff_ne a₁ b₁ b₂ b₃).mp hdisj
  refine not_isStablePerm_of_forall_exists_not_inTensorRightOne (by omega) _ fun H ↦ ?_
  refine ⟨H + 1, by omega, by omega, ?_⟩
  let w1 : Fin (3 + (H + 1)) → Fin n :=
    fun i ↦ if i.1 ≤ H then a₁ else if i.1 = H + 1 then b₁
      else if i.1 = H + 2 then b₂ else b₁
  let w2 : Fin (3 + (H + 1)) → Fin n :=
    fun i ↦ if i.1 ≤ H then a₁ else if i.1 = H + 1 then b₁
      else if i.1 = H + 2 then b₂ else b₃
  refine not_inTensorRightOne_of_prefix_eq_head_ne _ ⟨w1, w2, ?_, ⟨1, by omega⟩, ?_⟩
  · intro j
    dsimp [w1, w2]
    split_ifs <;> omega
  · rw [overlap_left_eval_w1 a₁ b₁ b₂ b₃ ha₁b₂ ha₁b₃ hb₁b₂ hb₁b₃ H,
      overlap_left_eval_w2 a₁ b₁ b₂ b₃ ha₁b₂ ha₁b₃ hb₁b₂ hb₁b₃ H,
      fin_snoc_apply]
    change (if _ : 1 < 3 + H then b₂ else b₁) ≠
      if 1 ≤ H then a₁ else if 1 = H + 1 then b₁ else b₃
    split_ifs <;> omega

end Lemma2_9

section Lemma2_10

/-- Transpositions in `Equiv.Perm (Fin 3 → Fin n)` satisfying `b₂ = a₁` and `b₃ = a₂` are not
stable. -/
theorem not_isStablePerm_of_overlap_right {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃])
    (hb₂a₁ : b₂ = a₁) (hb₃a₂ : b₃ = a₂) :
    ¬ IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) := by
  by_cases ha₁a₃ : a₁ = a₃
  · by_cases ha₁a₂ : a₁ = a₂
    · exact not_isStablePerm_of_eq_all_left a₁ a₂ a₃ b₁ b₂ b₃ hab ha₁a₂ (ha₁a₂.symm.trans ha₁a₃)
    · refine not_isStablePerm_of_eq_ends_ne_mid a₁ a₂ a₃ b₁ b₂ b₃ hab ha₁a₃ ha₁a₂ ?_
      rintro ⟨h₁, h₂, h₃, _, _, _⟩
      exact ha₁a₂ (((h₁.trans h₂).trans h₃).trans hb₃a₂)
  · by_cases hb₁b₃ : b₁ = b₃
    · rw [Equiv.swap_comm]
      by_cases hb₁b₂ : b₁ = b₂
      · exact not_isStablePerm_of_eq_all_left b₁ b₂ b₃ a₁ a₂ a₃ hab.symm
          hb₁b₂ (hb₁b₂.symm.trans hb₁b₃)
      · refine not_isStablePerm_of_eq_ends_ne_mid b₁ b₂ b₃ a₁ a₂ a₃ hab.symm hb₁b₃ hb₁b₂ ?_
        rintro ⟨h₁, h₂, _, _, _, _⟩
        exact hb₁b₂ ((h₁.trans h₂).trans hb₂a₁.symm)
    · by_cases ha₁b₃ : a₁ = b₃
      · exact not_isStablePerm_of_fst_eq_snd_last a₁ a₂ a₃ b₁ b₂ b₃ hab ha₁b₃ ha₁a₃ hb₁b₃
      · by_cases hb₁a₃ : b₁ = a₃
        · rw [Equiv.swap_comm]
          exact not_isStablePerm_of_fst_eq_snd_last b₁ b₂ b₃ a₁ a₂ a₃ hab.symm
            hb₁a₃ hb₁b₃ ha₁a₃
        · rw [Equiv.swap_comm]
          exact not_isStablePerm_of_overlap_left b₁ b₂ b₃ a₁ a₂ a₃ hab.symm hb₂a₁ hb₃a₂
            ((disjoint_pair_iff_ne b₁ a₁ b₃ a₃).mpr ⟨hb₁b₃, hb₁a₃, ha₁b₃, ha₁a₃⟩)

end Lemma2_10

end Papers.arxiv_2507_18358
