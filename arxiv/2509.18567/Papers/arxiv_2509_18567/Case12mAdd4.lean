module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, Yibo Ren, Hehui Wu,
   "Decomposition of Cliques into $k$-Star-Forests", arXiv:2509.18567,
   https://arxiv.org/abs/2509.18567. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StarForest
public import Mathlib.Data.ZMod.Basic

/-!
# 4-Star-Forest Decompositions for $n = 12m + 4$ ($m \ge 1$)

This module formalizes (under standard Lean axioms) the explicit $(6m + 4)$-forest $4$-star-forest
decomposition of $K_{12m+4}$ for every integer $m \ge 1$ from
`main.tex` (Section 3, Subsections `\label{subsec:12m+4}` through
`\label{4sfCon}`).

## Main declarations

- **Vertex and forest carriers**: `Papers.arxiv_2509_18567.V12m4`,
  `Papers.arxiv_2509_18567.card_V12m4`, `Papers.arxiv_2509_18567.F12m4`,
  `Papers.arxiv_2509_18567.card_F12m4`.
- **Centers, parents, and forests**: `Papers.arxiv_2509_18567.centers12m4`,
  `Papers.arxiv_2509_18567.centers12m4_def`, `Papers.arxiv_2509_18567.mem_centers12m4_fB`,
  `Papers.arxiv_2509_18567.mem_centers12m4_fC`, `Papers.arxiv_2509_18567.mem_centers12m4_fX`,
  `Papers.arxiv_2509_18567.mem_centers12m4_fY`, `Papers.arxiv_2509_18567.mem_centers12m4_fZ`,
  `Papers.arxiv_2509_18567.card_centers12m4_le`, `Papers.arxiv_2509_18567.parent12m4`,
  `Papers.arxiv_2509_18567.parent12m4_def`, `Papers.arxiv_2509_18567.parent12m4_fB`,
  `Papers.arxiv_2509_18567.parent12m4_fC`, `Papers.arxiv_2509_18567.parent12m4_fX`,
  `Papers.arxiv_2509_18567.parent12m4_fY`, `Papers.arxiv_2509_18567.parent12m4_fZ`,
  `Papers.arxiv_2509_18567.forest12m4`, `Papers.arxiv_2509_18567.forest12m4_def`,
  `Papers.arxiv_2509_18567.forest12m4_adj`.
- **Covering and upper bound**: `Papers.arxiv_2509_18567.isKStarForest_forest12m4`,
  `Papers.arxiv_2509_18567.iSup_forest12m4_eq_top`,
  `Papers.arxiv_2509_18567.completeKStarForestNumber_four_12m_add_4_le`.

## Source correspondence

Corresponds to Section 3 of `main.tex`:
- `\label{subsec:12m+4}`, and `\label{4sfCon}` (lines 432–697): `V12m4`, `F12m4`,
  `centers12m4`, `parent12m4`, `forest12m4`, `isKStarForest_forest12m4`,
  `iSup_forest12m4_eq_top`, and `completeKStarForestNumber_four_12m_add_4_le`.

## Formalization Notes

For `n = 12m + 4` (`\label{subsec:short-dist}`, and
`\label{subsec:boundary}`), `parent12m4` follows the root hypergraph and the edge-distribution
diagrams (`\label{fig:long-distance-distribution}` and `\label{fig:A0Am}`), making the boundary
index guards (`k ≥ 1` and `k ≤ m - 2` in `\label{subsec:short-dist}`) explicit and using the
root center `C_k(i)` in `S_{X_{ki}}` together with the leaf-offset shifts depicted in
`\label{fig:long-distance-distribution}` and `\label{fig:A0Am}`. See
`README.md#formalization-notes` and `Papers.arxiv_2509_18567.Counterexamples`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_18567

/-! ### 1. Modular Helpers for `ZMod 4` -/

private lemma z4_sub_add_cancel_one (t : ZMod 4) : t - (t + 1) = 3 := by
  rw [sub_add_cancel_left]; decide

private lemma z4_sub_add_cancel_two (t : ZMod 4) : t - (t + 2) = 2 := by
  rw [sub_add_cancel_left]; decide

private lemma z4_sub_add_cancel_three (t : ZMod 4) : t - (t + 3) = 1 := by
  rw [sub_add_cancel_left]; decide

private lemma z4_add_three_one (t : ZMod 4) : (t + 3) + 1 = t := by
  rw [add_assoc, (by decide : (3 : ZMod 4) + 1 = 0), add_zero]

private lemma z4_add_two_two (t : ZMod 4) : (t + 2) + 2 = t := by
  rw [add_assoc, (by decide : (2 : ZMod 4) + 2 = 0), add_zero]

private lemma z4_add_one_three (t : ZMod 4) : (t + 1) + 3 = t := by
  rw [add_assoc, (by decide : (1 : ZMod 4) + 3 = 0), add_zero]

private lemma z4_cases (t : ZMod 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  match t with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

private lemma z4_cases_sub (t₁ t₂ : ZMod 4) :
    t₂ = t₁ ∨ t₂ = t₁ + 1 ∨ t₂ = t₁ + 2 ∨ t₂ = t₁ + 3 := by
  rcases z4_cases (t₂ - t₁) with h | h | h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (Or.inl ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _)))
  · exact Or.inr (Or.inr (Or.inl ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))))
  · exact Or.inr (Or.inr (Or.inr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))))

private lemma z4_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a :=
  ite_eq_left hp

private lemma z4_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b :=
  ite_eq_right hp

/-! ### 2. Vertex and Forest Carriers for `K_{12m+4}` (`m ≥ 1`) -/

/-- The `(12m + 4)`-element vertex set `A₀,…,A_m, B₀,…,B_{m-1}, C₀,…,C_{m-1}` of `4`-blocks. -/
inductive V12m4 (m : ℕ) : Type
  | A (k : Fin (m + 1)) (t : ZMod 4)
  | B (k : Fin m) (t : ZMod 4)
  | C (k : Fin m) (t : ZMod 4)
  deriving DecidableEq, Fintype

private def v12m4SumEquiv (m : ℕ) :
    V12m4 m ≃ (Fin (m + 1) × ZMod 4) ⊕ (Fin m × ZMod 4) ⊕ (Fin m × ZMod 4) where
  toFun
    | .A k t => Sum.inl (k, t)
    | .B k t => Sum.inr (Sum.inl (k, t))
    | .C k t => Sum.inr (Sum.inr (k, t))
  invFun
    | Sum.inl (k, t) => .A k t
    | Sum.inr (Sum.inl (k, t)) => .B k t
    | Sum.inr (Sum.inr (k, t)) => .C k t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | x | x <;> rfl

/-- The cardinality of `V12m4 m` is `12 * m + 4`. -/
theorem card_V12m4 (m : ℕ) : Fintype.card (V12m4 m) = 12 * m + 4 := by
  rw [Fintype.card_congr (v12m4SumEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  ring

private noncomputable def v12m4Equiv (m : ℕ) : V12m4 m ≃ Fin (12 * m + 4) :=
  Fintype.equivFinOfCardEq (card_V12m4 m)

/-- Index type for the `6 * m + 4` star forests in the `n = 12 * m + 4` construction. -/
inductive F12m4 (m : ℕ) : Type
  | fB (k : Fin m)
  | fC (k : Fin m)
  | fX (k : Fin m) (i : ZMod 4)
  | fY (i : Fin 2)
  | fZ (i : Fin 2)
  deriving DecidableEq, Fintype

private def f12m4SumEquiv (m : ℕ) :
    F12m4 m ≃ Fin m ⊕ Fin m ⊕ (Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 where
  toFun
    | .fB k => Sum.inl k
    | .fC k => Sum.inr (Sum.inl k)
    | .fX k i => Sum.inr (Sum.inr (Sum.inl (k, i)))
    | .fY i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .fZ i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
  invFun
    | Sum.inl k => .fB k
    | Sum.inr (Sum.inl k) => .fC k
    | Sum.inr (Sum.inr (Sum.inl (k, i))) => .fX k i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .fY i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .fZ i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | x | x | x | x <;> rfl

/-- The cardinality of `F12m4 m` is `6 * m + 4`. -/
theorem card_F12m4 (m : ℕ) : Fintype.card (F12m4 m) = 6 * m + 4 := by
  rw [Fintype.card_congr (f12m4SumEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  ring

private noncomputable def f12m4Equiv (m : ℕ) : F12m4 m ≃ Fin (6 * m + 4) :=
  Fintype.equivFinOfCardEq (card_F12m4 m)

/-! ### 3. Centers, Parents, and Star Forests for `K_{12m+4}` -/

private def yBase (i : Fin 2) : ZMod 4 :=
  if i = 0 then 0 else 2

private def zBase (i : Fin 2) : ZMod 4 :=
  if i = 0 then 0 else 1

/-- The center set of each star forest in the `n = 12 * m + 4` construction. -/
def centers12m4 (m : ℕ) : F12m4 m → Finset (V12m4 m)
  | .fB k => {.B k 0, .B k 1, .B k 2, .B k 3}
  | .fC k => {.C k 0, .C k 1, .C k 2, .C k 3}
  | .fX k i => {.A k.castSucc i, .B k i, .C k i, .A k.succ i}
  | .fY i => {.A 0 (yBase i), .A 0 (yBase i + 1)}
  | .fZ i => {.A (Fin.last m) (zBase i), .A (Fin.last m) (zBase i + 2)}

/-- Definitional expansion of `centers12m4`. -/
lemma centers12m4_def (m : ℕ) (f : F12m4 m) :
    centers12m4 m f = match f with
      | .fB k => {.B k 0, .B k 1, .B k 2, .B k 3}
      | .fC k => {.C k 0, .C k 1, .C k 2, .C k 3}
      | .fX k i => {.A k.castSucc i, .B k i, .C k i, .A k.succ i}
      | .fY i =>
        let y₀ : ZMod 4 := if i = 0 then 0 else 2
        {.A 0 y₀, .A 0 (y₀ + 1)}
      | .fZ i =>
        let z₀ : ZMod 4 := if i = 0 then 0 else 1
        {.A (Fin.last m) z₀, .A (Fin.last m) (z₀ + 2)} := by
  cases f <;> rfl

/-- Membership characterization for `centers12m4 m (.fB k)`. -/
@[simp, grind =]
lemma mem_centers12m4_fB (m : ℕ) (k : Fin m) (u : V12m4 m) :
    u ∈ centers12m4 m (.fB k) ↔ ∃ t : ZMod 4, u = .B k t := by
  rw [centers12m4_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    rcases z4_cases t with rfl | rfl | rfl | rfl <;> simp

/-- Membership characterization for `centers12m4 m (.fC k)`. -/
@[simp, grind =]
lemma mem_centers12m4_fC (m : ℕ) (k : Fin m) (u : V12m4 m) :
    u ∈ centers12m4 m (.fC k) ↔ ∃ t : ZMod 4, u = .C k t := by
  rw [centers12m4_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    rcases z4_cases t with rfl | rfl | rfl | rfl <;> simp

/-- Membership characterization for `centers12m4 m (.fX k i)`. -/
@[simp, grind =]
lemma mem_centers12m4_fX (m : ℕ) (k : Fin m) (i : ZMod 4) (u : V12m4 m) :
    u ∈ centers12m4 m (.fX k i) ↔
      u = .A k.castSucc i ∨ u = .B k i ∨ u = .C k i ∨ u = .A k.succ i := by
  rw [centers12m4_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Membership characterization for `centers12m4 m (.fY i)`. -/
@[simp, grind =]
lemma mem_centers12m4_fY (m : ℕ) (i : Fin 2) (u : V12m4 m) :
    u ∈ centers12m4 m (.fY i) ↔
      u = .A 0 (if i = 0 then 0 else 2) ∨ u = .A 0 (if i = 0 then 1 else 3) := by
  rw [centers12m4_def]
  fin_cases i <;>
    simp [Finset.mem_insert, Finset.mem_singleton, show (2 : ZMod 4) + 1 = 3 by decide]

/-- Membership characterization for `centers12m4 m (.fZ i)`. -/
@[simp, grind =]
lemma mem_centers12m4_fZ (m : ℕ) (i : Fin 2) (u : V12m4 m) :
    u ∈ centers12m4 m (.fZ i) ↔
      u = .A (Fin.last m) (if i = 0 then 0 else 1) ∨
        u = .A (Fin.last m) (if i = 0 then 2 else 3) := by
  rw [centers12m4_def]
  fin_cases i <;>
    simp [Finset.mem_insert, Finset.mem_singleton, show (1 : ZMod 4) + 2 = 3 by decide]

/-- Every star forest in `F12m4 m` has at most `4` centers. -/
theorem card_centers12m4_le (m : ℕ) (f : F12m4 m) : (centers12m4 m f).card ≤ 4 := by
  rcases f with k | k | ⟨k, i⟩ | i | i
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)

private def yPick (m : ℕ) (i : Fin 2) (b : Bool) : V12m4 m :=
  .A 0 (if b then yBase i else yBase i + 1)

private def zPick (m : ℕ) (i : Fin 2) (b : Bool) : V12m4 m :=
  .A (Fin.last m) (if b then zBase i else zBase i + 2)

private def parentB (m : ℕ) (k : Fin m) : V12m4 m → V12m4 m
  | .A l t => if l.val = m ∧ k.val + 1 < m then .B k (t + 2) else .B k t
  | .B l t => if l.val < k.val then .B k t else .B k (t + 1)
  | .C l t =>
    if l.val + 1 < k.val then .B k (t + 3)
    else if l.val + 1 = k.val then .B k (t + 1)
    else if l = k then .B k (t + 2)
    else .B k (t + 1)

private def parentC (m : ℕ) (k : Fin m) : V12m4 m → V12m4 m
  | .A l t =>
    if l.val < k.val then .C k (t + 2)
    else if l.val = k.val then .C k (t + 1)
    else if l.val = k.val + 1 then .C k t
    else if l.val < m then .C k (t + 3)
    else .C k (t + 1)
  | .B l t =>
    if l.val + 1 < k.val then .C k (t + 1)
    else if l.val + 1 = k.val then .C k (t + 2)
    else if l = k then .C k t
    else .C k (t + 2)
  | .C l t => if l.val < k.val then .C k (t + 2) else .C k (t + 3)

private def parentY (m : ℕ) (i : Fin 2) : V12m4 m → V12m4 m
  | .A l t =>
    if l.val = m then yPick m i (decide (t = 0 ∨ t = 1))
    else yPick m i (decide (t = 0 ∨ t = 2))
  | .B _ t => yPick m i (decide (t = 1 ∨ t = 3))
  | .C l t =>
    if l.val = 0 then yPick m i (decide (t = 0 ∨ t = 2))
    else yPick m i (decide (t = 1 ∨ t = 3))

private def parentZ (m : ℕ) (hm : 1 ≤ m) (i : Fin 2) : V12m4 m → V12m4 m
  | .A l t =>
    let d := t - zBase i
    if l.val = 0 then zPick m i (decide (t = 1 ∨ t = 3))
    else if l.val = m then .A (Fin.last m) (t + 1)
    else zPick m i (decide (d = 0 ∨ d = 3))
  | .B l t =>
    let d := t - zBase i
    if l = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ then zPick m i (decide (d = 1 ∨ d = 2))
    else zPick m i (decide (d = 0 ∨ d = 1))
  | .C _ t =>
    let d := t - zBase i
    zPick m i (decide (d = 2 ∨ d = 3))

private def parentX_A (m : ℕ) (k : Fin m) (i d : ZMod 4) (l : Fin (m + 1)) : V12m4 m :=
  if l.val < k.val then
    if d = 1 ∨ d = 3 then .A k.castSucc i else if d = 2 then .B k i else .C k i
  else if l.val = k.val then
    if d = 3 then .A k.castSucc i else if d = 2 then .B k i else .C k i
  else if l.val = k.val + 1 then
    if d = 1 then .B k i else if d = 3 then .C k i else .A k.succ i
  else if l.val < m then
    if d = 0 ∨ d = 2 then .A k.succ i else if d = 1 then .B k i else .C k i
  else
    if d = 2 ∨ d = 3 then .A k.succ i else if d = 1 then .B k i else .C k i

private def parentX_B (m : ℕ) (k : Fin m) (i d : ZMod 4) (l : Fin m) : V12m4 m :=
  if l.val < k.val then
    if d = 1 ∨ d = 2 then .A k.castSucc i else if d = 3 then .B k i else .C k i
  else if l.val = k.val then
    if d = 2 ∨ d = 3 then .B k i else .C k i
  else
    if d = 1 ∨ d = 3 then .A k.succ i else if d = 2 then .B k i else .C k i

private def parentX_C (m : ℕ) (k : Fin m) (i d : ZMod 4) (l : Fin m) : V12m4 m :=
  if l.val + 1 < k.val then
    if d = 0 ∨ d = 2 then .A k.castSucc i else if d = 3 then .B k i else .C k i
  else if l.val + 1 = k.val then
    if d = 2 ∨ d = 3 then .A k.castSucc i else if d = 1 then .B k i else .C k i
  else if l.val = k.val then
    if d = 1 then .B k i else .C k i
  else if l.val = k.val + 1 then
    if d = 0 ∨ d = 2 then .A k.succ i else if d = 1 then .B k i else .C k i
  else
    if d = 1 ∨ d = 3 then .A k.succ i else if d = 2 then .B k i else .C k i

private def parentX (m : ℕ) (k : Fin m) (i : ZMod 4) : V12m4 m → V12m4 m
  | .A l t => parentX_A m k i (t - i) l
  | .B l t => parentX_B m k i (t - i) l
  | .C l t => parentX_C m k i (t - i) l

/-- The repaired parent assignment for each star forest `f : F12m4 m` when `1 ≤ m`. -/
def parent12m4 (m : ℕ) (hm : 1 ≤ m) : F12m4 m → V12m4 m → V12m4 m
  | .fB k => parentB m k
  | .fC k => parentC m k
  | .fX k i => parentX m k i
  | .fY i => parentY m i
  | .fZ i => parentZ m hm i

/-- Evaluation of `parent12m4` on `.fB k`. -/
@[simp, grind =]
lemma parent12m4_fB (m : ℕ) (hm : 1 ≤ m) (k : Fin m) (u : V12m4 m) :
    parent12m4 m hm (.fB k) u = match u with
      | .A l t => if l.val = m ∧ k.val + 1 < m then .B k (t + 2) else .B k t
      | .B l t => if l.val < k.val then .B k t else .B k (t + 1)
      | .C l t =>
        if l.val + 1 < k.val then .B k (t + 3)
        else if l.val + 1 = k.val then .B k (t + 1)
        else if l = k then .B k (t + 2)
        else .B k (t + 1) := by
  cases u <;> rfl

/-- Evaluation of `parent12m4` on `.fC k`. -/
@[simp, grind =]
lemma parent12m4_fC (m : ℕ) (hm : 1 ≤ m) (k : Fin m) (u : V12m4 m) :
    parent12m4 m hm (.fC k) u = match u with
      | .A l t =>
        if l.val < k.val then .C k (t + 2)
        else if l.val = k.val then .C k (t + 1)
        else if l.val = k.val + 1 then .C k t
        else if l.val < m then .C k (t + 3)
        else .C k (t + 1)
      | .B l t =>
        if l.val + 1 < k.val then .C k (t + 1)
        else if l.val + 1 = k.val then .C k (t + 2)
        else if l = k then .C k t
        else .C k (t + 2)
      | .C l t => if l.val < k.val then .C k (t + 2) else .C k (t + 3) := by
  cases u <;> rfl

/-- Evaluation of `parent12m4` on `.fX k i`. -/
@[simp, grind =]
lemma parent12m4_fX (m : ℕ) (hm : 1 ≤ m) (k : Fin m) (i : ZMod 4) (u : V12m4 m) :
    parent12m4 m hm (.fX k i) u = match u with
      | .A l t =>
        let d := t - i
        if l.val < k.val then
          if d = 1 ∨ d = 3 then .A k.castSucc i else if d = 2 then .B k i else .C k i
        else if l.val = k.val then
          if d = 3 then .A k.castSucc i else if d = 2 then .B k i else .C k i
        else if l.val = k.val + 1 then
          if d = 1 then .B k i else if d = 3 then .C k i else .A k.succ i
        else if l.val < m then
          if d = 0 ∨ d = 2 then .A k.succ i else if d = 1 then .B k i else .C k i
        else
          if d = 2 ∨ d = 3 then .A k.succ i else if d = 1 then .B k i else .C k i
      | .B l t =>
        let d := t - i
        if l.val < k.val then
          if d = 1 ∨ d = 2 then .A k.castSucc i else if d = 3 then .B k i else .C k i
        else if l.val = k.val then
          if d = 2 ∨ d = 3 then .B k i else .C k i
        else
          if d = 1 ∨ d = 3 then .A k.succ i else if d = 2 then .B k i else .C k i
      | .C l t =>
        let d := t - i
        if l.val + 1 < k.val then
          if d = 0 ∨ d = 2 then .A k.castSucc i else if d = 3 then .B k i else .C k i
        else if l.val + 1 = k.val then
          if d = 2 ∨ d = 3 then .A k.castSucc i else if d = 1 then .B k i else .C k i
        else if l.val = k.val then
          if d = 1 then .B k i else .C k i
        else if l.val = k.val + 1 then
          if d = 0 ∨ d = 2 then .A k.succ i else if d = 1 then .B k i else .C k i
        else
          if d = 1 ∨ d = 3 then .A k.succ i else if d = 2 then .B k i else .C k i := by
  cases u <;> rfl

/-- Evaluation of `parent12m4` on `.fY i`. -/
@[simp, grind =]
lemma parent12m4_fY (m : ℕ) (hm : 1 ≤ m) (i : Fin 2) (u : V12m4 m) :
    parent12m4 m hm (.fY i) u =
      let y₀ : ZMod 4 := if i = 0 then 0 else 2
      match u with
      | .A l t =>
        if l.val = m then .A 0 (y₀ + if t = 0 ∨ t = 1 then 0 else 1)
        else .A 0 (y₀ + if t = 0 ∨ t = 2 then 0 else 1)
      | .B _ t => .A 0 (y₀ + if t = 1 ∨ t = 3 then 0 else 1)
      | .C l t =>
        if l.val = 0 then .A 0 (y₀ + if t = 0 ∨ t = 2 then 0 else 1)
        else .A 0 (y₀ + if t = 1 ∨ t = 3 then 0 else 1) := by
  cases u <;> simp [parent12m4, parentY, yPick, yBase] <;> split_ifs <;> rfl

/-- Evaluation of `parent12m4` on `.fZ i`. -/
@[simp, grind =]
lemma parent12m4_fZ (m : ℕ) (hm : 1 ≤ m) (i : Fin 2) (u : V12m4 m) :
    parent12m4 m hm (.fZ i) u =
      let z₀ : ZMod 4 := if i = 0 then 0 else 1
      match u with
      | .A l t =>
        let d := t - z₀
        if l.val = 0 then .A (Fin.last m) (z₀ + if t = 1 ∨ t = 3 then 0 else 2)
        else if l.val = m then .A (Fin.last m) (t + 1)
        else .A (Fin.last m) (z₀ + if d = 0 ∨ d = 3 then 0 else 2)
      | .B l t =>
        let d := t - z₀
        if l = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ then
          .A (Fin.last m) (z₀ + if d = 1 ∨ d = 2 then 0 else 2)
        else .A (Fin.last m) (z₀ + if d = 0 ∨ d = 1 then 0 else 2)
      | .C _ t =>
        let d := t - z₀
        .A (Fin.last m) (z₀ + if d = 2 ∨ d = 3 then 0 else 2) := by
  fin_cases i <;> rcases u with ⟨l, t⟩ | ⟨l, t⟩ | ⟨l, t⟩ <;>
    rcases z4_cases t with rfl | rfl | rfl | rfl <;>
    simp [parent12m4, parentZ, zPick, zBase] <;> split_ifs <;> rfl

/-- Definitional expansion of `parent12m4`. -/
lemma parent12m4_def (m : ℕ) (hm : 1 ≤ m) (f : F12m4 m) (u : V12m4 m) :
    parent12m4 m hm f u = match f with
      | .fB k => match u with
        | .A l t => if l.val = m ∧ k.val + 1 < m then .B k (t + 2) else .B k t
        | .B l t => if l.val < k.val then .B k t else .B k (t + 1)
        | .C l t =>
          if l.val + 1 < k.val then .B k (t + 3)
          else if l.val + 1 = k.val then .B k (t + 1)
          else if l = k then .B k (t + 2)
          else .B k (t + 1)
      | .fC k => match u with
        | .A l t =>
          if l.val < k.val then .C k (t + 2)
          else if l.val = k.val then .C k (t + 1)
          else if l.val = k.val + 1 then .C k t
          else if l.val < m then .C k (t + 3)
          else .C k (t + 1)
        | .B l t =>
          if l.val + 1 < k.val then .C k (t + 1)
          else if l.val + 1 = k.val then .C k (t + 2)
          else if l = k then .C k t
          else .C k (t + 2)
        | .C l t => if l.val < k.val then .C k (t + 2) else .C k (t + 3)
      | .fX k i => match u with
        | .A l t =>
          let d := t - i
          if l.val < k.val then
            if d = 1 ∨ d = 3 then .A k.castSucc i else if d = 2 then .B k i else .C k i
          else if l.val = k.val then
            if d = 3 then .A k.castSucc i else if d = 2 then .B k i else .C k i
          else if l.val = k.val + 1 then
            if d = 1 then .B k i else if d = 3 then .C k i else .A k.succ i
          else if l.val < m then
            if d = 0 ∨ d = 2 then .A k.succ i else if d = 1 then .B k i else .C k i
          else
            if d = 2 ∨ d = 3 then .A k.succ i else if d = 1 then .B k i else .C k i
        | .B l t =>
          let d := t - i
          if l.val < k.val then
            if d = 1 ∨ d = 2 then .A k.castSucc i else if d = 3 then .B k i else .C k i
          else if l.val = k.val then
            if d = 2 ∨ d = 3 then .B k i else .C k i
          else
            if d = 1 ∨ d = 3 then .A k.succ i else if d = 2 then .B k i else .C k i
        | .C l t =>
          let d := t - i
          if l.val + 1 < k.val then
            if d = 0 ∨ d = 2 then .A k.castSucc i else if d = 3 then .B k i else .C k i
          else if l.val + 1 = k.val then
            if d = 2 ∨ d = 3 then .A k.castSucc i else if d = 1 then .B k i else .C k i
          else if l.val = k.val then
            if d = 1 then .B k i else .C k i
          else if l.val = k.val + 1 then
            if d = 0 ∨ d = 2 then .A k.succ i else if d = 1 then .B k i else .C k i
          else
            if d = 1 ∨ d = 3 then .A k.succ i else if d = 2 then .B k i else .C k i
      | .fY i =>
        let y₀ : ZMod 4 := if i = 0 then 0 else 2
        match u with
        | .A l t =>
          if l.val = m then .A 0 (y₀ + if t = 0 ∨ t = 1 then 0 else 1)
          else .A 0 (y₀ + if t = 0 ∨ t = 2 then 0 else 1)
        | .B _ t => .A 0 (y₀ + if t = 1 ∨ t = 3 then 0 else 1)
        | .C l t =>
          if l.val = 0 then .A 0 (y₀ + if t = 0 ∨ t = 2 then 0 else 1)
          else .A 0 (y₀ + if t = 1 ∨ t = 3 then 0 else 1)
      | .fZ i =>
        let z₀ : ZMod 4 := if i = 0 then 0 else 1
        match u with
        | .A l t =>
          let d := t - z₀
          if l.val = 0 then .A (Fin.last m) (z₀ + if t = 1 ∨ t = 3 then 0 else 2)
          else if l.val = m then .A (Fin.last m) (t + 1)
          else .A (Fin.last m) (z₀ + if d = 0 ∨ d = 3 then 0 else 2)
        | .B l t =>
          let d := t - z₀
          if l = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ then
            .A (Fin.last m) (z₀ + if d = 1 ∨ d = 2 then 0 else 2)
          else .A (Fin.last m) (z₀ + if d = 0 ∨ d = 1 then 0 else 2)
        | .C _ t =>
          let d := t - z₀
          .A (Fin.last m) (z₀ + if d = 2 ∨ d = 3 then 0 else 2) := by
  cases f with
  | fB k => exact parent12m4_fB m hm k u
  | fC k => exact parent12m4_fC m hm k u
  | fX k i => exact parent12m4_fX m hm k i u
  | fY i => exact parent12m4_fY m hm i u
  | fZ i => exact parent12m4_fZ m hm i u

/-- The `f`-th `4`-star-forest on `V12m4 m` in the `n = 12 * m + 4` construction (`1 ≤ m`). -/
def forest12m4 (m : ℕ) (hm : 1 ≤ m) (f : F12m4 m) : SimpleGraph (V12m4 m) :=
  SimpleGraph.starForestOfMap (centers12m4 m f) (parent12m4 m hm f)

/-- Definitional expansion of `forest12m4`. -/
lemma forest12m4_def (m : ℕ) (hm : 1 ≤ m) (f : F12m4 m) :
    forest12m4 m hm f = SimpleGraph.starForestOfMap (centers12m4 m f) (parent12m4 m hm f) := by
  rfl

/-- Adjacency characterization of `forest12m4`. -/
@[simp, grind =]
lemma forest12m4_adj (m : ℕ) (hm : 1 ≤ m) (f : F12m4 m) (u v : V12m4 m) :
    (forest12m4 m hm f).Adj u v ↔
      u ≠ v ∧ ((u ∈ centers12m4 m f ∧ v ∉ centers12m4 m f ∧ parent12m4 m hm f v = u) ∨
        (v ∈ centers12m4 m f ∧ u ∉ centers12m4 m f ∧ parent12m4 m hm f u = v)) := by
  rw [forest12m4_def, SimpleGraph.starForestOfMap_adj]

/-- Each `forest12m4 m hm f` is a `4`-star-forest. -/
theorem isKStarForest_forest12m4 (m : ℕ) (hm : 1 ≤ m) (f : F12m4 m) :
    (forest12m4 m hm f).IsKStarForest 4 :=
  SimpleGraph.isKStarForest_starForestOfMap_of_le (centers12m4 m f) (parent12m4 m hm f)
    (card_centers12m4_le m f)

/-! ### 4. Adjacency Helpers for `forest12m4` -/

private lemma B_mem_fB {m : ℕ} (k : Fin m) (t : ZMod 4) :
    V12m4.B k t ∈ centers12m4 m (.fB k) := by
  rcases z4_cases t with rfl | rfl | rfl | rfl <;> simp [centers12m4]

private lemma C_mem_fC {m : ℕ} (k : Fin m) (t : ZMod 4) :
    V12m4.C k t ∈ centers12m4 m (.fC k) := by
  rcases z4_cases t with rfl | rfl | rfl | rfl <;> simp [centers12m4]

private lemma adj_fB_of {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (t : ZMod 4) {u : V12m4 m}
    (hu : u ∉ centers12m4 m (.fB k)) (hπ : parentB m k u = .B k t) :
    (forest12m4 m hm (.fB k)).Adj (.B k t) u :=
  SimpleGraph.starForestOfMap_adj_of_mem (B_mem_fB k t) hu (by simpa [parent12m4] using hπ)

private lemma adj_fC_of {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (t : ZMod 4) {u : V12m4 m}
    (hu : u ∉ centers12m4 m (.fC k)) (hπ : parentC m k u = .C k t) :
    (forest12m4 m hm (.fC k)).Adj (.C k t) u :=
  SimpleGraph.starForestOfMap_adj_of_mem (C_mem_fC k t) hu (by simpa [parent12m4] using hπ)

private lemma A_notMem_fB {m : ℕ} (k : Fin m) (l : Fin (m + 1)) (t : ZMod 4) :
    V12m4.A l t ∉ centers12m4 m (.fB k) := by simp [centers12m4]

private lemma C_notMem_fB {m : ℕ} (k l : Fin m) (t : ZMod 4) :
    V12m4.C l t ∉ centers12m4 m (.fB k) := by simp [centers12m4]

private lemma B_notMem_fB {m : ℕ} {k l : Fin m} (hne : l ≠ k) (t : ZMod 4) :
    V12m4.B l t ∉ centers12m4 m (.fB k) := by simp [centers12m4, hne]

private lemma A_notMem_fC {m : ℕ} (k : Fin m) (l : Fin (m + 1)) (t : ZMod 4) :
    V12m4.A l t ∉ centers12m4 m (.fC k) := by simp [centers12m4]

private lemma B_notMem_fC {m : ℕ} (k l : Fin m) (t : ZMod 4) :
    V12m4.B l t ∉ centers12m4 m (.fC k) := by simp [centers12m4]

private lemma C_notMem_fC {m : ℕ} {k l : Fin m} (hne : l ≠ k) (t : ZMod 4) :
    V12m4.C l t ∉ centers12m4 m (.fC k) := by simp [centers12m4, hne]

private lemma adj_fB_A_of_not {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (l : Fin (m + 1)) (t : ZMod 4)
    (h : ¬ (l.val = m ∧ k.val + 1 < m)) :
    (forest12m4 m hm (.fB k)).Adj (.B k t) (.A l t) :=
  adj_fB_of hm k t (A_notMem_fB k l t) (by simp [parentB, h])

private lemma adj_fB_A_last {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (l : Fin (m + 1)) (t : ZMod 4)
    (hl : l.val = m) (hk : k.val + 1 < m) :
    (forest12m4 m hm (.fB k)).Adj (.B k (t + 2)) (.A l t) :=
  adj_fB_of hm k (t + 2) (A_notMem_fB k l t) (by simp [parentB, hl, hk])

private lemma adj_fB_B_lt {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : l.val < k.val) (t : ZMod 4) :
    (forest12m4 m hm (.fB k)).Adj (.B k t) (.B l t) :=
  adj_fB_of hm k t (B_notMem_fB (Fin.ne_of_lt h) t) (by simp [parentB, h])

private lemma adj_fB_B_gt {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : k.val < l.val) (t : ZMod 4) :
    (forest12m4 m hm (.fB k)).Adj (.B k (t + 1)) (.B l t) :=
  adj_fB_of hm k (t + 1) (B_notMem_fB (Fin.ne_of_gt h) t)
    (by simp only [parentB, ite_eq_right_iff]; exact fun h' ↦ absurd h' (by omega))

private lemma adj_fB_C_lt_pred {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : l.val + 1 < k.val)
    (t : ZMod 4) : (forest12m4 m hm (.fB k)).Adj (.B k (t + 3)) (.C l t) :=
  adj_fB_of hm k (t + 3) (C_notMem_fB k l t) (by simp [parentB, h])

private lemma adj_fB_C_eq_pred {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : l.val + 1 = k.val)
    (t : ZMod 4) : (forest12m4 m hm (.fB k)).Adj (.B k (t + 1)) (.C l t) :=
  adj_fB_of hm k (t + 1) (C_notMem_fB k l t) (by simp [parentB, h])

private lemma adj_fB_C_eq {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (t : ZMod 4) :
    (forest12m4 m hm (.fB k)).Adj (.B k (t + 2)) (.C k t) :=
  adj_fB_of hm k (t + 2) (C_notMem_fB k k t) (by simp [parentB])

private lemma adj_fB_C_gt {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : k.val < l.val) (t : ZMod 4) :
    (forest12m4 m hm (.fB k)).Adj (.B k (t + 1)) (.C l t) :=
  adj_fB_of hm k (t + 1) (C_notMem_fB k l t)
    (by simp only [parentB, Fin.ext_iff]; split_ifs <;> first | rfl | omega)

private lemma adj_fC_A_lt {m : ℕ} (hm : 1 ≤ m) (k : Fin m) {l : Fin (m + 1)}
    (h : l.val < k.val) (t : ZMod 4) : (forest12m4 m hm (.fC k)).Adj (.C k (t + 2)) (.A l t) :=
  adj_fC_of hm k (t + 2) (A_notMem_fC k l t) (by simp [parentC, h])

private lemma adj_fC_A_eq {m : ℕ} (hm : 1 ≤ m) (k : Fin m) {l : Fin (m + 1)}
    (h : l.val = k.val) (t : ZMod 4) : (forest12m4 m hm (.fC k)).Adj (.C k (t + 1)) (.A l t) :=
  adj_fC_of hm k (t + 1) (A_notMem_fC k l t) (by simp [parentC, h])

private lemma adj_fC_A_succ {m : ℕ} (hm : 1 ≤ m) (k : Fin m) {l : Fin (m + 1)}
    (h : l.val = k.val + 1) (t : ZMod 4) : (forest12m4 m hm (.fC k)).Adj (.C k t) (.A l t) :=
  adj_fC_of hm k t (A_notMem_fC k l t) (by simp [parentC, h])

private lemma adj_fC_A_mid {m : ℕ} (hm : 1 ≤ m) (k : Fin m) {l : Fin (m + 1)}
    (h1 : k.val + 1 < l.val) (h2 : l.val < m) (t : ZMod 4) :
    (forest12m4 m hm (.fC k)).Adj (.C k (t + 3)) (.A l t) :=
  adj_fC_of hm k (t + 3) (A_notMem_fC k l t)
    (by simp only [parentC, h2]; split_ifs <;> first | rfl | omega)

private lemma adj_fC_A_last {m : ℕ} (hm : 1 ≤ m) (k : Fin m) {l : Fin (m + 1)}
    (h1 : k.val + 1 < m) (h2 : l.val = m) (t : ZMod 4) :
    (forest12m4 m hm (.fC k)).Adj (.C k (t + 1)) (.A l t) :=
  adj_fC_of hm k (t + 1) (A_notMem_fC k l t)
    (by simp only [parentC, h2]; split_ifs <;> first | rfl | omega)

private lemma adj_fC_B_lt_pred {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : l.val + 1 < k.val)
    (t : ZMod 4) : (forest12m4 m hm (.fC k)).Adj (.C k (t + 1)) (.B l t) :=
  adj_fC_of hm k (t + 1) (B_notMem_fC k l t) (by simp [parentC, h])

private lemma adj_fC_B_eq_pred {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : l.val + 1 = k.val)
    (t : ZMod 4) : (forest12m4 m hm (.fC k)).Adj (.C k (t + 2)) (.B l t) :=
  adj_fC_of hm k (t + 2) (B_notMem_fC k l t) (by simp [parentC, h])

private lemma adj_fC_B_eq {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (t : ZMod 4) :
    (forest12m4 m hm (.fC k)).Adj (.C k t) (.B k t) :=
  adj_fC_of hm k t (B_notMem_fC k k t) (by simp [parentC])

private lemma adj_fC_B_gt {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : k.val < l.val) (t : ZMod 4) :
    (forest12m4 m hm (.fC k)).Adj (.C k (t + 2)) (.B l t) :=
  adj_fC_of hm k (t + 2) (B_notMem_fC k l t)
    (by simp only [parentC, Fin.ext_iff]; split_ifs <;> first | rfl | omega)

private lemma adj_fC_C_lt {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : l.val < k.val) (t : ZMod 4) :
    (forest12m4 m hm (.fC k)).Adj (.C k (t + 2)) (.C l t) :=
  adj_fC_of hm k (t + 2) (C_notMem_fC (Fin.ne_of_lt h) t) (by simp [parentC, h])

private lemma adj_fC_C_gt {m : ℕ} (hm : 1 ≤ m) {k l : Fin m} (h : k.val < l.val) (t : ZMod 4) :
    (forest12m4 m hm (.fC k)).Adj (.C k (t + 3)) (.C l t) :=
  adj_fC_of hm k (t + 3) (C_notMem_fC (Fin.ne_of_gt h) t)
    (by simp only [parentC, ite_eq_right_iff]; exact fun h' ↦ absurd h' (by omega))

private lemma adj_fX_A {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (i t d : ZMod 4)
    (l : Fin (m + 1)) {c : V12m4 m}
    (hc : c ∈ centers12m4 m (.fX k i)) (hd : t - i = d)
    (hnot : (l = k.castSucc ∨ l = k.succ) → d ≠ 0) (hpar : parentX_A m k i d l = c) :
    (forest12m4 m hm (.fX k i)).Adj c (.A l t) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem hc ?_ ?_
  · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.A.injEq,
      reduceCtorEq, false_or]
    rintro (⟨hl, ht⟩ | ⟨hl, ht⟩)
    · exact hnot (Or.inl hl) (by rw [← hd, ht, sub_self])
    · exact hnot (Or.inr hl) (by rw [← hd, ht, sub_self])
  · simpa [parent12m4, parentX, hd] using hpar

private lemma adj_fX_B {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (i t d : ZMod 4)
    (l : Fin m) {c : V12m4 m}
    (hc : c ∈ centers12m4 m (.fX k i)) (hd : t - i = d)
    (hnot : l = k → d ≠ 0) (hpar : parentX_B m k i d l = c) :
    (forest12m4 m hm (.fX k i)).Adj c (.B l t) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem hc ?_ ?_
  · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.B.injEq,
      reduceCtorEq, or_false, false_or]
    rintro ⟨hl, ht⟩
    exact hnot hl (by rw [← hd, ht, sub_self])
  · simpa [parent12m4, parentX, hd] using hpar

private lemma adj_fX_C {m : ℕ} (hm : 1 ≤ m) (k : Fin m) (i t d : ZMod 4)
    (l : Fin m) {c : V12m4 m}
    (hc : c ∈ centers12m4 m (.fX k i)) (hd : t - i = d)
    (hnot : l = k → d ≠ 0) (hpar : parentX_C m k i d l = c) :
    (forest12m4 m hm (.fX k i)).Adj c (.C l t) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem hc ?_ ?_
  · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.C.injEq,
      reduceCtorEq, or_false, false_or]
    rintro ⟨hl, ht⟩
    exact hnot hl (by rw [← hd, ht, sub_self])
  · simpa [parent12m4, parentX, hd] using hpar

private lemma mem_fX_A0 {m : ℕ} (k : Fin m) (i : ZMod 4) :
    V12m4.A k.castSucc i ∈ centers12m4 m (.fX k i) := by simp [centers12m4]

private lemma mem_fX_B {m : ℕ} (k : Fin m) (i : ZMod 4) :
    V12m4.B k i ∈ centers12m4 m (.fX k i) := by simp [centers12m4]

private lemma mem_fX_C {m : ℕ} (k : Fin m) (i : ZMod 4) :
    V12m4.C k i ∈ centers12m4 m (.fX k i) := by simp [centers12m4]

private lemma mem_fX_A1 {m : ℕ} (k : Fin m) (i : ZMod 4) :
    V12m4.A k.succ i ∈ centers12m4 m (.fX k i) := by simp [centers12m4]

private lemma pXA_lt {m : ℕ} {k : Fin m} {i d : ZMod 4} {l : Fin (m + 1)} (h : l.val < k.val) :
    parentX_A m k i d l =
      if d = 1 ∨ d = 3 then .A k.castSucc i else if d = 2 then .B k i else .C k i :=
  ite_eq_left h

private lemma pXA_eq {m : ℕ} {k : Fin m} {i d : ZMod 4} {l : Fin (m + 1)} (h : l.val = k.val) :
    parentX_A m k i d l =
      if d = 3 then .A k.castSucc i else if d = 2 then .B k i else .C k i := by
  simp only [parentX_A, h]
  split_ifs <;> first | rfl | omega

private lemma pXA_succ {m : ℕ} {k : Fin m} {i d : ZMod 4} {l : Fin (m + 1)}
    (h : l.val = k.val + 1) :
    parentX_A m k i d l =
      if d = 1 then .B k i else if d = 3 then .C k i else .A k.succ i := by
  simp only [parentX_A, h]
  split_ifs <;> first | rfl | omega

private lemma pXA_mid {m : ℕ} {k : Fin m} {i d : ZMod 4} {l : Fin (m + 1)}
    (h1 : k.val + 1 < l.val) (h2 : l.val < m) :
    parentX_A m k i d l =
      if d = 0 ∨ d = 2 then .A k.succ i else if d = 1 then .B k i else .C k i := by
  simp only [parentX_A, h2]
  split_ifs <;> first | rfl | omega

private lemma pXA_last {m : ℕ} {k : Fin m} {i d : ZMod 4} {l : Fin (m + 1)}
    (h1 : k.val + 1 < m) (h2 : l.val = m) :
    parentX_A m k i d l =
      if d = 2 ∨ d = 3 then .A k.succ i else if d = 1 then .B k i else .C k i := by
  simp only [parentX_A, h2]
  split_ifs <;> first | rfl | omega

private lemma pXB_lt {m : ℕ} {k l : Fin m} {i d : ZMod 4} (h : l.val < k.val) :
    parentX_B m k i d l =
      if d = 1 ∨ d = 2 then .A k.castSucc i else if d = 3 then .B k i else .C k i :=
  ite_eq_left h

private lemma pXB_eq {m : ℕ} {k l : Fin m} {i d : ZMod 4} (h : l.val = k.val) :
    parentX_B m k i d l = if d = 2 ∨ d = 3 then .B k i else .C k i := by
  simp only [parentX_B, h]
  split_ifs <;> first | rfl | omega

private lemma pXB_gt {m : ℕ} {k l : Fin m} {i d : ZMod 4} (h : k.val < l.val) :
    parentX_B m k i d l =
      if d = 1 ∨ d = 3 then .A k.succ i else if d = 2 then .B k i else .C k i := by
  simp only [parentX_B]
  split_ifs <;> first | rfl | omega

private lemma pXC_lt_pred {m : ℕ} {k l : Fin m} {i d : ZMod 4} (h : l.val + 1 < k.val) :
    parentX_C m k i d l =
      if d = 0 ∨ d = 2 then .A k.castSucc i else if d = 3 then .B k i else .C k i :=
  ite_eq_left h

private lemma pXC_eq_pred {m : ℕ} {k l : Fin m} {i d : ZMod 4} (h : l.val + 1 = k.val) :
    parentX_C m k i d l =
      if d = 2 ∨ d = 3 then .A k.castSucc i else if d = 1 then .B k i else .C k i := by
  simp only [parentX_C, h]
  split_ifs <;> first | rfl | omega

private lemma pXC_eq {m : ℕ} {k l : Fin m} {i d : ZMod 4} (h : l.val = k.val) :
    parentX_C m k i d l = if d = 1 then .B k i else .C k i := by
  simp only [parentX_C, h]
  split_ifs <;> first | rfl | omega

private lemma pXC_succ {m : ℕ} {k l : Fin m} {i d : ZMod 4} (h : l.val = k.val + 1) :
    parentX_C m k i d l =
      if d = 0 ∨ d = 2 then .A k.succ i else if d = 1 then .B k i else .C k i := by
  simp only [parentX_C, h]
  split_ifs <;> first | rfl | omega

private lemma pXC_gt {m : ℕ} {k l : Fin m} {i d : ZMod 4} (h : k.val + 1 < l.val) :
    parentX_C m k i d l =
      if d = 1 ∨ d = 3 then .A k.succ i else if d = 2 then .B k i else .C k i := by
  simp only [parentX_C]
  split_ifs <;> first | rfl | omega

private def yHalf (t : ZMod 4) : Fin 2 :=
  if t = 0 ∨ t = 1 then 0 else 1

private def zParity (t : ZMod 4) : Fin 2 :=
  if t = 0 ∨ t = 2 then 0 else 1

private lemma A0_mem_fY {m : ℕ} (t : ZMod 4) :
    V12m4.A 0 t ∈ centers12m4 m (.fY (yHalf t)) := by
  rcases z4_cases t with rfl | rfl | rfl | rfl <;>
    · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.A.injEq, true_and]
      first | exact Or.inl (by decide) | exact Or.inr (by decide)

private lemma Am_mem_fZ {m : ℕ} (t : ZMod 4) :
    V12m4.A (Fin.last m) t ∈ centers12m4 m (.fZ (zParity t)) := by
  rcases z4_cases t with rfl | rfl | rfl | rfl <;>
    · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.A.injEq, true_and]
      first | exact Or.inl (by decide) | exact Or.inr (by decide)

private lemma adj_fY_A0_self {m : ℕ} (hm : 1 ≤ m) (t : ZMod 4) :
    (forest12m4 m hm (.fY (yHalf t))).Adj (.A 0 t) (.A 0 (t + 2)) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (A0_mem_fY t) ?_ ?_
  · rcases z4_cases t with rfl | rfl | rfl | rfl <;>
      · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.A.injEq,
          true_and, not_or]
        constructor <;> decide
  · have hm0 : (0 : Fin (m + 1)).val ≠ m := by rw [Fin.val_zero]; omega
    rcases z4_cases t with rfl | rfl | rfl | rfl <;>
      · simp only [parent12m4, parentY, hm0, ite_false, yPick]
        exact congrArg (V12m4.A 0) (by decide)

private lemma adj_fY_A_mid {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin (m + 1))
    (h1 : 0 < l.val) (h2 : l.val < m) (hd : t₂ = t₁ ∨ t₂ = t₁ + 2) :
    (forest12m4 m hm (.fY (yHalf t₁))).Adj (.A 0 t₁) (.A l t₂) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (A0_mem_fY t₁) ?_ ?_
  · simp [centers12m4, Fin.ext_iff, Nat.ne_of_gt h1]
  · have hlm : l.val ≠ m := Nat.ne_of_lt h2
    rcases hd with h | h <;>
      · subst t₂
        rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
          · simp only [parent12m4, parentY, hlm, ite_false, yPick]
            exact congrArg (V12m4.A 0) (by decide)

private lemma adj_fY_A_last {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin (m + 1))
    (hl : l.val = m) (hpar : t₁.val % 2 = t₂.val / 2) :
    (forest12m4 m hm (.fY (yHalf t₁))).Adj (.A 0 t₁) (.A l t₂) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (A0_mem_fY t₁) ?_ ?_
  · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.A.injEq]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
      · have h' := congrArg Fin.val h
        rw [Fin.val_zero] at h'
        omega
  · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
      rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; revert hpar; decide)
      | (simp only [parent12m4, parentY, hl, ite_true, yPick]
         exact congrArg (V12m4.A 0) (by decide))

private lemma adj_fY_B {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin m)
    (hd : t₂ = t₁ + 1 ∨ t₂ = t₁ + 3) :
    (forest12m4 m hm (.fY (yHalf t₁))).Adj (.A 0 t₁) (.B l t₂) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (A0_mem_fY t₁) (by simp [centers12m4]) ?_
  rcases hd with h | h <;>
    · subst t₂
      rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        · simp only [parent12m4, parentY, yPick]
          exact congrArg (V12m4.A 0) (by decide)

private lemma adj_fY_C0 {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin m) (hl : l.val = 0)
    (hd : t₂ = t₁ ∨ t₂ = t₁ + 2) :
    (forest12m4 m hm (.fY (yHalf t₁))).Adj (.A 0 t₁) (.C l t₂) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (A0_mem_fY t₁) (by simp [centers12m4]) ?_
  rcases hd with h | h <;>
    · subst t₂
      rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        · simp only [parent12m4, parentY, hl, ite_true, yPick]
          exact congrArg (V12m4.A 0) (by decide)

private lemma adj_fY_C_pos {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin m) (hl : 0 < l.val)
    (hd : t₂ = t₁ + 1 ∨ t₂ = t₁ + 3) :
    (forest12m4 m hm (.fY (yHalf t₁))).Adj (.A 0 t₁) (.C l t₂) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (A0_mem_fY t₁) (by simp [centers12m4]) ?_
  have hl0 : l.val ≠ 0 := Nat.ne_of_gt hl
  rcases hd with h | h <;>
    · subst t₂
      rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        · simp only [parent12m4, parentY, hl0, ite_false, yPick]
          exact congrArg (V12m4.A 0) (by decide)

private lemma adj_fZ_Am_self {m : ℕ} (hm : 1 ≤ m) (t : ZMod 4) :
    (forest12m4 m hm (.fZ (zParity (t + 1)))).Adj (.A (Fin.last m) (t + 1))
      (.A (Fin.last m) t) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (Am_mem_fZ (t + 1)) ?_ ?_
  · rcases z4_cases t with rfl | rfl | rfl | rfl <;>
      · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.A.injEq,
          true_and, not_or]
        constructor <;> decide
  · have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    rcases z4_cases t with rfl | rfl | rfl | rfl <;>
      simp only [parent12m4, parentZ, Fin.val_last, hm0, ite_false, ite_true]

private lemma adj_fZ_A0 {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin (m + 1))
    (hl : l.val = 0) (hpar : t₁.val % 2 ≠ t₂.val / 2) :
    (forest12m4 m hm (.fZ (zParity t₂))).Adj (.A (Fin.last m) t₂) (.A l t₁) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (Am_mem_fZ t₂) ?_ ?_
  · simp only [centers12m4, Finset.mem_insert, Finset.mem_singleton, V12m4.A.injEq]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
      · have h' := congrArg Fin.val h
        rw [Fin.val_last] at h'
        omega
  · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
      rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; exact hpar (by decide))
      | (simp only [parent12m4, parentZ, hl, ite_true, zPick]
         exact congrArg (V12m4.A (Fin.last m)) (by decide))

private lemma adj_fZ_A_mid {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin (m + 1))
    (h1 : 0 < l.val) (h2 : l.val < m) (hd : t₂ = t₁ ∨ t₂ = t₁ + 1) :
    (forest12m4 m hm (.fZ (zParity t₂))).Adj (.A (Fin.last m) t₂) (.A l t₁) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (Am_mem_fZ t₂) ?_ ?_
  · simp [centers12m4, Fin.ext_iff, Nat.ne_of_lt h2]
  · have hl0 : l.val ≠ 0 := Nat.ne_of_gt h1
    have hlm : l.val ≠ m := Nat.ne_of_lt h2
    rcases hd with h | h <;>
      · subst t₂
        rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
          · simp only [parent12m4, parentZ, hl0, hlm, ite_false, zPick]
            exact congrArg (V12m4.A (Fin.last m)) (by decide)

private lemma adj_fZ_B_lt {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin m)
    (hl : l.val + 1 < m) (hd : t₂ = t₁ ∨ t₂ = t₁ + 1) :
    (forest12m4 m hm (.fZ (zParity t₁))).Adj (.A (Fin.last m) t₁) (.B l t₂) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (Am_mem_fZ t₁) (by simp [centers12m4]) ?_
  have hne : l ≠ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
    intro h
    have h' := congrArg Fin.val h
    dsimp at h'
    omega
  rcases hd with h | h <;>
    · subst t₂
      rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        · simp only [parent12m4, parentZ, hne, ite_false, zPick]
          exact congrArg (V12m4.A (Fin.last m)) (by decide)

private lemma adj_fZ_B_last {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin m)
    (hl : l.val + 1 = m) (hd : t₂ = t₁ + 1 ∨ t₂ = t₁ + 2) :
    (forest12m4 m hm (.fZ (zParity t₁))).Adj (.A (Fin.last m) t₁) (.B l t₂) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (Am_mem_fZ t₁) (by simp [centers12m4]) ?_
  have heq : l = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
  rcases hd with h | h <;>
    · subst t₂
      rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        · simp only [parent12m4, parentZ, heq, ite_true, zPick]
          exact congrArg (V12m4.A (Fin.last m)) (by decide)

private lemma adj_fZ_C {m : ℕ} (hm : 1 ≤ m) (t₁ t₂ : ZMod 4) (l : Fin m)
    (hd : t₂ = t₁ + 2 ∨ t₂ = t₁ + 3) :
    (forest12m4 m hm (.fZ (zParity t₁))).Adj (.A (Fin.last m) t₁) (.C l t₂) := by
  refine SimpleGraph.starForestOfMap_adj_of_mem (Am_mem_fZ t₁) (by simp [centers12m4]) ?_
  rcases hd with h | h <;>
    · subst t₂
      rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        · simp only [parent12m4, parentZ, zPick]
          exact congrArg (V12m4.A (Fin.last m)) (by decide)

/-! ### 5. Block-Pair Covering Lemmas and Upper Bound `F_4(12m + 4) ≤ 6m + 4` -/

private lemma cover_AA_le (m : ℕ) (hm : 1 ≤ m) (l₁ l₂ : Fin (m + 1)) (hle : l₁.val ≤ l₂.val)
    (t₁ t₂ : ZMod 4) (hne : V12m4.A l₁ t₁ ≠ .A l₂ t₂) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.A l₁ t₁) (.A l₂ t₂) := by
  rcases eq_or_lt_of_le hle with hEq | hLt
  · have hlEq : l₁ = l₂ := Fin.ext hEq
    subst hlEq
    rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
    · exact absurd (congrArg (V12m4.A l₁) h0.symm) hne
    · by_cases hlm : l₁.val < m
      · let k : Fin m := ⟨l₁.val, hlm⟩
        have hkcast : k.castSucc = l₁ := Fin.ext rfl
        refine ⟨.fX k (t₁ + 1), (adj_fX_A hm k (t₁ + 1) t₁ 3 l₁ (hkcast ▸ mem_fX_A0 k _)
          (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
        rw [pXA_eq rfl, z4_pos (by decide), hkcast]
      · have hlast : l₁ = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hlast]
        exact ⟨_, (adj_fZ_Am_self hm t₁).symm⟩
    · by_cases hl0 : l₁.val = 0
      · have hlz : l₁ = 0 := Fin.ext hl0
        rw [hlz]
        exact ⟨_, adj_fY_A0_self hm t₁⟩
      · let k : Fin m := ⟨l₁.val - 1, by omega⟩
        have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
        refine ⟨.fX k t₁, adj_fX_A hm k t₁ (t₁ + 2) 2 l₁ (hksucc ▸ mem_fX_A1 k t₁)
          (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
        rw [pXA_succ (by simp only [k]; omega), z4_neg (by decide), z4_neg (by decide), hksucc]
    · by_cases hlm : l₁.val < m
      · let k : Fin m := ⟨l₁.val, hlm⟩
        have hkcast : k.castSucc = l₁ := Fin.ext rfl
        refine ⟨.fX k t₁, adj_fX_A hm k t₁ (t₁ + 3) 3 l₁ (hkcast ▸ mem_fX_A0 k t₁)
          (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
        rw [pXA_eq rfl, z4_pos (by decide), hkcast]
      · have hlast : l₁ = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
        have h' := adj_fZ_Am_self hm (t₁ + 3)
        rw [z4_add_three_one t₁, ← hlast] at h'
        exact ⟨_, h'⟩
  · by_cases hl1 : l₁.val = 0
    · have hlz : l₁ = 0 := Fin.ext hl1
      by_cases hl2 : l₂.val = m
      · have hlast : l₂ = Fin.last m := Fin.ext hl2
        rw [hlz, hlast]
        by_cases hpar : t₁.val % 2 = t₂.val / 2
        · exact ⟨_, adj_fY_A_last hm t₁ t₂ (Fin.last m) rfl hpar⟩
        · exact ⟨_, (adj_fZ_A0 hm t₁ t₂ 0 rfl hpar).symm⟩
      · have hl2_lt : l₂.val < m := by omega
        rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          exact ⟨_, hlz ▸ adj_fY_A_mid hm t₁ t₁ l₂ (by omega) hl2_lt (Or.inl rfl)⟩
        · let k : Fin m := ⟨l₂.val, hl2_lt⟩
          have hkcast : k.castSucc = l₂ := Fin.ext rfl
          refine ⟨.fX k (t₁ + 1), (adj_fX_A hm k (t₁ + 1) t₁ 3 l₁ (hkcast ▸ mem_fX_A0 k _)
            (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
          rw [pXA_lt (by simp only [k]; omega), z4_pos (by decide), hkcast]
        · exact ⟨_, hlz ▸ adj_fY_A_mid hm t₁ (t₁ + 2) l₂ (by omega) hl2_lt (Or.inr rfl)⟩
        · let k : Fin m := ⟨l₂.val, hl2_lt⟩
          have hkcast : k.castSucc = l₂ := Fin.ext rfl
          refine ⟨.fX k (t₁ + 3), (adj_fX_A hm k (t₁ + 3) t₁ 1 l₁ (hkcast ▸ mem_fX_A0 k _)
            (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
          rw [pXA_lt (by simp only [k]; omega), z4_pos (by decide), hkcast]
    · by_cases hl2 : l₂.val = m
      · have hlast : l₂ = Fin.last m := Fin.ext hl2
        rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          exact ⟨_, hlast ▸ (adj_fZ_A_mid hm t₁ t₁ l₁ (by omega) (by omega) (Or.inl rfl)).symm⟩
        · exact ⟨_, hlast ▸ (adj_fZ_A_mid hm t₁ (t₁ + 1) l₁ (by omega) (by omega)
            (Or.inr rfl)).symm⟩
        · let k : Fin m := ⟨l₁.val - 1, by omega⟩
          have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
          refine ⟨.fX k t₁, adj_fX_A hm k t₁ (t₁ + 2) 2 l₂ (hksucc ▸ mem_fX_A1 k t₁)
            (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
          rw [pXA_last (by simp only [k]; omega) hl2, z4_pos (by decide), hksucc]
        · let k : Fin m := ⟨l₁.val - 1, by omega⟩
          have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
          refine ⟨.fX k t₁, adj_fX_A hm k t₁ (t₁ + 3) 3 l₂ (hksucc ▸ mem_fX_A1 k t₁)
            (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
          rw [pXA_last (by simp only [k]; omega) hl2, z4_pos (by decide), hksucc]
      · have hl2_lt : l₂.val < m := by omega
        rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          let k : Fin m := ⟨l₁.val - 1, by omega⟩
          have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
          refine ⟨.fX k t₁, adj_fX_A hm k t₁ t₁ 0 l₂ (hksucc ▸ mem_fX_A1 k t₁) (sub_self t₁)
            (fun h ↦ by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, k] at h; omega)
            ?_⟩
          rw [pXA_mid (by simp only [k]; omega) hl2_lt, z4_pos (by decide), hksucc]
        · let k : Fin m := ⟨l₂.val, hl2_lt⟩
          have hkcast : k.castSucc = l₂ := Fin.ext rfl
          refine ⟨.fX k (t₁ + 1), (adj_fX_A hm k (t₁ + 1) t₁ 3 l₁ (hkcast ▸ mem_fX_A0 k _)
            (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
          rw [pXA_lt (by simp only [k]; omega), z4_pos (by decide), hkcast]
        · let k : Fin m := ⟨l₁.val - 1, by omega⟩
          have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
          refine ⟨.fX k t₁, adj_fX_A hm k t₁ (t₁ + 2) 2 l₂ (hksucc ▸ mem_fX_A1 k t₁)
            (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
          rw [pXA_mid (by simp only [k]; omega) hl2_lt, z4_pos (by decide), hksucc]
        · let k : Fin m := ⟨l₂.val, hl2_lt⟩
          have hkcast : k.castSucc = l₂ := Fin.ext rfl
          refine ⟨.fX k (t₁ + 3), (adj_fX_A hm k (t₁ + 3) t₁ 1 l₁ (hkcast ▸ mem_fX_A0 k _)
            (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
          rw [pXA_lt (by simp only [k]; omega), z4_pos (by decide), hkcast]

private lemma cover_AA (m : ℕ) (hm : 1 ≤ m) (l₁ l₂ : Fin (m + 1)) (t₁ t₂ : ZMod 4)
    (hne : V12m4.A l₁ t₁ ≠ .A l₂ t₂) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.A l₁ t₁) (.A l₂ t₂) := by
  by_cases h : l₁.val ≤ l₂.val
  · exact cover_AA_le m hm l₁ l₂ h t₁ t₂ hne
  · obtain ⟨f, hf⟩ := cover_AA_le m hm l₂ l₁ (Nat.le_of_not_ge h) t₂ t₁ hne.symm
    exact ⟨f, hf.symm⟩

private lemma cover_AB (m : ℕ) (hm : 1 ≤ m) (l₁ : Fin (m + 1)) (t₁ : ZMod 4)
    (l₂ : Fin m) (t₂ : ZMod 4) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.A l₁ t₁) (.B l₂ t₂) := by
  by_cases hl1 : l₁.val = 0
  · have hlz : l₁ = 0 := Fin.ext hl1
    rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
    · subst t₂
      exact ⟨.fB l₂, (adj_fB_A_of_not hm l₂ l₁ t₁ (by omega)).symm⟩
    · exact ⟨_, hlz ▸ adj_fY_B hm t₁ (t₁ + 1) l₂ (Or.inl rfl)⟩
    · refine ⟨.fX l₂ (t₁ + 2), (adj_fX_A hm l₂ (t₁ + 2) t₁ 2 l₁ (mem_fX_B l₂ _)
        (z4_sub_add_cancel_two t₁) (fun _ ↦ by decide) ?_).symm⟩
      by_cases h0 : l₁.val = l₂.val
      · rw [pXA_eq h0, z4_neg (by decide), z4_pos (by decide)]
      · rw [pXA_lt (by omega), z4_neg (by decide), z4_pos (by decide)]
    · exact ⟨_, hlz ▸ adj_fY_B hm t₁ (t₁ + 3) l₂ (Or.inr rfl)⟩
  · by_cases hlm : l₁.val = m
    · have hlast : l₁ = Fin.last m := Fin.ext hlm
      by_cases hl2 : l₂.val + 1 < m
      · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          exact ⟨_, hlast ▸ adj_fZ_B_lt hm t₁ t₁ l₂ hl2 (Or.inl rfl)⟩
        · exact ⟨_, hlast ▸ adj_fZ_B_lt hm t₁ (t₁ + 1) l₂ hl2 (Or.inr rfl)⟩
        · exact ⟨.fB l₂, (adj_fB_A_last hm l₂ l₁ t₁ hlm hl2).symm⟩
        · refine ⟨.fX l₂ (t₁ + 3), (adj_fX_A hm l₂ (t₁ + 3) t₁ 1 l₁ (mem_fX_B l₂ _)
            (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
          rw [pXA_last hl2 hlm, z4_neg (by decide), z4_pos (by decide)]
      · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          exact ⟨.fB l₂, (adj_fB_A_of_not hm l₂ l₁ t₁ (by omega)).symm⟩
        · exact ⟨_, hlast ▸ adj_fZ_B_last hm t₁ (t₁ + 1) l₂ (by omega) (Or.inl rfl)⟩
        · exact ⟨_, hlast ▸ adj_fZ_B_last hm t₁ (t₁ + 2) l₂ (by omega) (Or.inr rfl)⟩
        · refine ⟨.fX l₂ (t₁ + 3), (adj_fX_A hm l₂ (t₁ + 3) t₁ 1 l₁ (mem_fX_B l₂ _)
            (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
          rw [pXA_succ (by omega), z4_pos (by decide)]
    · have hl1_lt : l₁.val < m := by omega
      by_cases h12 : l₁.val ≤ l₂.val
      · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          exact ⟨.fB l₂, (adj_fB_A_of_not hm l₂ l₁ t₁ (by omega)).symm⟩
        · let k : Fin m := ⟨l₁.val - 1, by omega⟩
          have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
          refine ⟨.fX k t₁, adj_fX_B hm k t₁ (t₁ + 1) 1 l₂ (hksucc ▸ mem_fX_A1 k t₁)
            (add_sub_cancel_left t₁ 1) (fun _ ↦ by decide) ?_⟩
          rw [pXB_gt (by simp only [k]; omega), z4_pos (by decide), hksucc]
        · refine ⟨.fX l₂ (t₁ + 2), (adj_fX_A hm l₂ (t₁ + 2) t₁ 2 l₁ (mem_fX_B l₂ _)
            (z4_sub_add_cancel_two t₁) (fun _ ↦ by decide) ?_).symm⟩
          by_cases heq : l₁.val = l₂.val
          · rw [pXA_eq heq, z4_neg (by decide), z4_pos (by decide)]
          · rw [pXA_lt (by omega), z4_neg (by decide), z4_pos (by decide)]
        · let k : Fin m := ⟨l₁.val - 1, by omega⟩
          have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
          refine ⟨.fX k t₁, adj_fX_B hm k t₁ (t₁ + 3) 3 l₂ (hksucc ▸ mem_fX_A1 k t₁)
            (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
          rw [pXB_gt (by simp only [k]; omega), z4_pos (by decide), hksucc]
      · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          exact ⟨.fB l₂, (adj_fB_A_of_not hm l₂ l₁ t₁ (by omega)).symm⟩
        · let k : Fin m := ⟨l₁.val, hl1_lt⟩
          have hkcast : k.castSucc = l₁ := Fin.ext rfl
          refine ⟨.fX k t₁, adj_fX_B hm k t₁ (t₁ + 1) 1 l₂ (hkcast ▸ mem_fX_A0 k t₁)
            (add_sub_cancel_left t₁ 1) (fun _ ↦ by decide) ?_⟩
          rw [pXB_lt (by simp only [k]; omega), z4_pos (by decide), hkcast]
        · let k : Fin m := ⟨l₁.val, hl1_lt⟩
          have hkcast : k.castSucc = l₁ := Fin.ext rfl
          refine ⟨.fX k t₁, adj_fX_B hm k t₁ (t₁ + 2) 2 l₂ (hkcast ▸ mem_fX_A0 k t₁)
            (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
          rw [pXB_lt (by simp only [k]; omega), z4_pos (by decide), hkcast]
        · refine ⟨.fX l₂ (t₁ + 3), (adj_fX_A hm l₂ (t₁ + 3) t₁ 1 l₁ (mem_fX_B l₂ _)
            (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
          by_cases hsucc : l₁.val = l₂.val + 1
          · rw [pXA_succ hsucc, z4_pos (by decide)]
          · rw [pXA_mid (by omega) hl1_lt, z4_neg (by decide), z4_pos (by decide)]

private lemma cover_AC (m : ℕ) (hm : 1 ≤ m) (l₁ : Fin (m + 1)) (t₁ : ZMod 4)
    (l₂ : Fin m) (t₂ : ZMod 4) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.A l₁ t₁) (.C l₂ t₂) := by
  by_cases hl1 : l₁.val = 0
  · have hlz : l₁ = 0 := Fin.ext hl1
    by_cases hl2 : l₂.val = 0
    · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
      · subst t₂
        exact ⟨_, hlz ▸ adj_fY_C0 hm t₁ t₁ l₂ hl2 (Or.inl rfl)⟩
      · exact ⟨.fC l₂, (adj_fC_A_eq hm l₂ (by omega) t₁).symm⟩
      · exact ⟨_, hlz ▸ adj_fY_C0 hm t₁ (t₁ + 2) l₂ hl2 (Or.inr rfl)⟩
      · refine ⟨.fX l₂ (t₁ + 3), (adj_fX_A hm l₂ (t₁ + 3) t₁ 1 l₁ (mem_fX_C l₂ _)
          (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
        rw [pXA_eq (by omega), z4_neg (by decide), z4_neg (by decide)]
    · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
      · subst t₂
        refine ⟨.fX l₂ t₁, (adj_fX_A hm l₂ t₁ t₁ 0 l₁ (mem_fX_C l₂ t₁) (sub_self t₁)
          (fun h ↦ by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega)
          ?_).symm⟩
        rw [pXA_lt (by omega), z4_neg (by decide), z4_neg (by decide)]
      · exact ⟨_, hlz ▸ adj_fY_C_pos hm t₁ (t₁ + 1) l₂ (by omega) (Or.inl rfl)⟩
      · exact ⟨.fC l₂, (adj_fC_A_lt hm l₂ (by omega) t₁).symm⟩
      · exact ⟨_, hlz ▸ adj_fY_C_pos hm t₁ (t₁ + 3) l₂ (by omega) (Or.inr rfl)⟩
  · by_cases hlm : l₁.val = m
    · have hlast : l₁ = Fin.last m := Fin.ext hlm
      by_cases hl2 : l₂.val + 1 < m
      · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          refine ⟨.fX l₂ t₁, (adj_fX_A hm l₂ t₁ t₁ 0 l₁ (mem_fX_C l₂ t₁) (sub_self t₁)
            (fun h ↦ by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega)
            ?_).symm⟩
          rw [pXA_last hl2 hlm, z4_neg (by decide), z4_neg (by decide)]
        · exact ⟨.fC l₂, (adj_fC_A_last hm l₂ hl2 hlm t₁).symm⟩
        · exact ⟨_, hlast ▸ adj_fZ_C hm t₁ (t₁ + 2) l₂ (Or.inl rfl)⟩
        · exact ⟨_, hlast ▸ adj_fZ_C hm t₁ (t₁ + 3) l₂ (Or.inr rfl)⟩
      · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          exact ⟨.fC l₂, (adj_fC_A_succ hm l₂ (by omega) t₁).symm⟩
        · refine ⟨.fX l₂ (t₁ + 1), (adj_fX_A hm l₂ (t₁ + 1) t₁ 3 l₁ (mem_fX_C l₂ _)
            (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
          rw [pXA_succ (by omega), z4_neg (by decide), z4_pos (by decide)]
        · exact ⟨_, hlast ▸ adj_fZ_C hm t₁ (t₁ + 2) l₂ (Or.inl rfl)⟩
        · exact ⟨_, hlast ▸ adj_fZ_C hm t₁ (t₁ + 3) l₂ (Or.inr rfl)⟩
    · have hl1_lt : l₁.val < m := by omega
      by_cases hlt : l₁.val < l₂.val
      · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
        · subst t₂
          refine ⟨.fX l₂ t₁, (adj_fX_A hm l₂ t₁ t₁ 0 l₁ (mem_fX_C l₂ t₁) (sub_self t₁)
            (fun h ↦ by simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega)
            ?_).symm⟩
          rw [pXA_lt hlt, z4_neg (by decide), z4_neg (by decide)]
        · let k : Fin m := ⟨l₁.val - 1, by omega⟩
          have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
          refine ⟨.fX k t₁, adj_fX_C hm k t₁ (t₁ + 1) 1 l₂ (hksucc ▸ mem_fX_A1 k t₁)
            (add_sub_cancel_left t₁ 1) (fun _ ↦ by decide) ?_⟩
          rw [pXC_gt (by simp only [k]; omega), z4_pos (by decide), hksucc]
        · exact ⟨.fC l₂, (adj_fC_A_lt hm l₂ hlt t₁).symm⟩
        · let k : Fin m := ⟨l₁.val - 1, by omega⟩
          have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
          refine ⟨.fX k t₁, adj_fX_C hm k t₁ (t₁ + 3) 3 l₂ (hksucc ▸ mem_fX_A1 k t₁)
            (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
          rw [pXC_gt (by simp only [k]; omega), z4_pos (by decide), hksucc]
      · by_cases heq : l₁.val = l₂.val
        · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
          · subst t₂
            let k : Fin m := ⟨l₁.val - 1, by omega⟩
            have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
            refine ⟨.fX k t₁, adj_fX_C hm k t₁ t₁ 0 l₂ (hksucc ▸ mem_fX_A1 k t₁) (sub_self t₁)
              (fun h ↦ by simp only [Fin.ext_iff, k] at h; omega) ?_⟩
            rw [pXC_succ (by simp only [k]; omega), z4_pos (by decide), hksucc]
          · exact ⟨.fC l₂, (adj_fC_A_eq hm l₂ heq t₁).symm⟩
          · let k : Fin m := ⟨l₁.val - 1, by omega⟩
            have hksucc : k.succ = l₁ := Fin.ext (by simp only [Fin.val_succ, k]; omega)
            refine ⟨.fX k t₁, adj_fX_C hm k t₁ (t₁ + 2) 2 l₂ (hksucc ▸ mem_fX_A1 k t₁)
              (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
            rw [pXC_succ (by simp only [k]; omega), z4_pos (by decide), hksucc]
          · refine ⟨.fX l₂ (t₁ + 3), (adj_fX_A hm l₂ (t₁ + 3) t₁ 1 l₁ (mem_fX_C l₂ _)
              (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
            rw [pXA_eq heq, z4_neg (by decide), z4_neg (by decide)]
        · by_cases hsucc : l₁.val = l₂.val + 1
          · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
            · subst t₂
              exact ⟨.fC l₂, (adj_fC_A_succ hm l₂ hsucc t₁).symm⟩
            · refine ⟨.fX l₂ (t₁ + 1), (adj_fX_A hm l₂ (t₁ + 1) t₁ 3 l₁ (mem_fX_C l₂ _)
                (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
              rw [pXA_succ hsucc, z4_neg (by decide), z4_pos (by decide)]
            · let k : Fin m := ⟨l₁.val, hl1_lt⟩
              have hkcast : k.castSucc = l₁ := Fin.ext rfl
              refine ⟨.fX k t₁, adj_fX_C hm k t₁ (t₁ + 2) 2 l₂ (hkcast ▸ mem_fX_A0 k t₁)
                (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
              rw [pXC_eq_pred (by simp only [k]; omega), z4_pos (by decide), hkcast]
            · let k : Fin m := ⟨l₁.val, hl1_lt⟩
              have hkcast : k.castSucc = l₁ := Fin.ext rfl
              refine ⟨.fX k t₁, adj_fX_C hm k t₁ (t₁ + 3) 3 l₂ (hkcast ▸ mem_fX_A0 k t₁)
                (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
              rw [pXC_eq_pred (by simp only [k]; omega), z4_pos (by decide), hkcast]
          · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
            · subst t₂
              let k : Fin m := ⟨l₁.val, hl1_lt⟩
              have hkcast : k.castSucc = l₁ := Fin.ext rfl
              refine ⟨.fX k t₁, adj_fX_C hm k t₁ t₁ 0 l₂ (hkcast ▸ mem_fX_A0 k t₁) (sub_self t₁)
                (fun h ↦ by simp only [Fin.ext_iff, k] at h; omega) ?_⟩
              rw [pXC_lt_pred (by simp only [k]; omega), z4_pos (by decide), hkcast]
            · refine ⟨.fX l₂ (t₁ + 1), (adj_fX_A hm l₂ (t₁ + 1) t₁ 3 l₁ (mem_fX_C l₂ _)
                (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
              rw [pXA_mid (by omega) hl1_lt, z4_neg (by decide), z4_neg (by decide)]
            · let k : Fin m := ⟨l₁.val, hl1_lt⟩
              have hkcast : k.castSucc = l₁ := Fin.ext rfl
              refine ⟨.fX k t₁, adj_fX_C hm k t₁ (t₁ + 2) 2 l₂ (hkcast ▸ mem_fX_A0 k t₁)
                (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
              rw [pXC_lt_pred (by simp only [k]; omega), z4_pos (by decide), hkcast]
            · exact ⟨.fC l₂, (adj_fC_A_mid hm l₂ (by omega) hl1_lt t₁).symm⟩

private lemma cover_BB_le (m : ℕ) (hm : 1 ≤ m) (l₁ l₂ : Fin m) (hle : l₁.val ≤ l₂.val)
    (t₁ t₂ : ZMod 4) (hne : V12m4.B l₁ t₁ ≠ .B l₂ t₂) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.B l₁ t₁) (.B l₂ t₂) := by
  rcases eq_or_lt_of_le hle with hEq | hLt
  · have hlEq : l₁ = l₂ := Fin.ext hEq
    subst hlEq
    rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
    · exact absurd (congrArg (V12m4.B l₁) h0.symm) hne
    · refine ⟨.fX l₁ (t₁ + 1), (adj_fX_B hm l₁ (t₁ + 1) t₁ 3 l₁ (mem_fX_B l₁ _)
        (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
      rw [pXB_eq rfl, z4_pos (by decide)]
    · refine ⟨.fX l₁ t₁, adj_fX_B hm l₁ t₁ (t₁ + 2) 2 l₁ (mem_fX_B l₁ t₁)
        (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
      rw [pXB_eq rfl, z4_pos (by decide)]
    · refine ⟨.fX l₁ t₁, adj_fX_B hm l₁ t₁ (t₁ + 3) 3 l₁ (mem_fX_B l₁ t₁)
        (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
      rw [pXB_eq rfl, z4_pos (by decide)]
  · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
    · subst t₂
      exact ⟨.fB l₂, (adj_fB_B_lt hm hLt t₁).symm⟩
    · refine ⟨.fX l₂ (t₁ + 1), (adj_fX_B hm l₂ (t₁ + 1) t₁ 3 l₁ (mem_fX_B l₂ _)
        (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
      rw [pXB_lt hLt, z4_neg (by decide), z4_pos (by decide)]
    · refine ⟨.fX l₁ t₁, adj_fX_B hm l₁ t₁ (t₁ + 2) 2 l₂ (mem_fX_B l₁ t₁)
        (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
      rw [pXB_gt hLt, z4_neg (by decide), z4_pos (by decide)]
    · have h' := adj_fB_B_gt hm (k := l₁) (l := l₂) hLt (t₁ + 3)
      rw [z4_add_three_one t₁] at h'
      exact ⟨.fB l₁, h'⟩

private lemma cover_BB (m : ℕ) (hm : 1 ≤ m) (l₁ l₂ : Fin m) (t₁ t₂ : ZMod 4)
    (hne : V12m4.B l₁ t₁ ≠ .B l₂ t₂) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.B l₁ t₁) (.B l₂ t₂) := by
  by_cases h : l₁.val ≤ l₂.val
  · exact cover_BB_le m hm l₁ l₂ h t₁ t₂ hne
  · obtain ⟨f, hf⟩ := cover_BB_le m hm l₂ l₁ (Nat.le_of_not_ge h) t₂ t₁ hne.symm
    exact ⟨f, hf.symm⟩

private lemma cover_BC (m : ℕ) (hm : 1 ≤ m) (l₁ : Fin m) (t₁ : ZMod 4)
    (l₂ : Fin m) (t₂ : ZMod 4) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.B l₁ t₁) (.C l₂ t₂) := by
  by_cases hEq : l₁.val = l₂.val
  · have hlEq : l₁ = l₂ := Fin.ext hEq
    subst hlEq
    rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
    · subst t₂
      exact ⟨.fC l₁, (adj_fC_B_eq hm l₁ t₁).symm⟩
    · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ (t₁ + 1) 1 l₁ (mem_fX_B l₁ t₁)
        (add_sub_cancel_left t₁ 1) (fun _ ↦ by decide) ?_⟩
      rw [pXC_eq rfl, z4_pos (by decide)]
    · have h' := adj_fB_C_eq hm l₁ (t₁ + 2)
      rw [z4_add_two_two t₁] at h'
      exact ⟨.fB l₁, h'⟩
    · refine ⟨.fX l₁ (t₁ + 3), (adj_fX_B hm l₁ (t₁ + 3) t₁ 1 l₁ (mem_fX_C l₁ _)
        (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
      rw [pXB_eq rfl, z4_neg (by decide)]
  · by_cases hLt : l₁.val < l₂.val
    · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
      · subst t₂
        refine ⟨.fX l₂ t₁, (adj_fX_B hm l₂ t₁ t₁ 0 l₁ (mem_fX_C l₂ t₁) (sub_self t₁)
          (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hLt)) ?_).symm⟩
        rw [pXB_lt hLt, z4_neg (by decide), z4_neg (by decide)]
      · by_cases hsucc : l₁.val + 1 = l₂.val
        · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ (t₁ + 1) 1 l₂ (mem_fX_B l₁ t₁)
            (add_sub_cancel_left t₁ 1) (fun _ ↦ by decide) ?_⟩
          rw [pXC_succ hsucc.symm, z4_neg (by decide), z4_pos (by decide)]
        · exact ⟨.fC l₂, (adj_fC_B_lt_pred hm (by omega) t₁).symm⟩
      · by_cases hsucc : l₁.val + 1 = l₂.val
        · exact ⟨.fC l₂, (adj_fC_B_eq_pred hm hsucc t₁).symm⟩
        · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ (t₁ + 2) 2 l₂ (mem_fX_B l₁ t₁)
            (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
          rw [pXC_gt (by omega), z4_neg (by decide), z4_pos (by decide)]
      · have h' := adj_fB_C_gt hm (k := l₁) (l := l₂) hLt (t₁ + 3)
        rw [z4_add_three_one t₁] at h'
        exact ⟨.fB l₁, h'⟩
    · have hGt : l₂.val < l₁.val := by omega
      rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
      · subst t₂
        refine ⟨.fX l₂ t₁, (adj_fX_B hm l₂ t₁ t₁ 0 l₁ (mem_fX_C l₂ t₁) (sub_self t₁)
          (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hGt)) ?_).symm⟩
        rw [pXB_gt hGt, z4_neg (by decide), z4_neg (by decide)]
      · by_cases hsucc : l₂.val + 1 = l₁.val
        · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ (t₁ + 1) 1 l₂ (mem_fX_B l₁ t₁)
            (add_sub_cancel_left t₁ 1) (fun _ ↦ by decide) ?_⟩
          rw [pXC_eq_pred hsucc, z4_neg (by decide), z4_pos (by decide)]
        · have h' := adj_fB_C_lt_pred hm (k := l₁) (l := l₂) (by omega) (t₁ + 1)
          rw [z4_add_one_three t₁] at h'
          exact ⟨.fB l₁, h'⟩
      · exact ⟨.fC l₂, (adj_fC_B_gt hm hGt t₁).symm⟩
      · by_cases hsucc : l₂.val + 1 = l₁.val
        · have h' := adj_fB_C_eq_pred hm (k := l₁) (l := l₂) hsucc (t₁ + 3)
          rw [z4_add_three_one t₁] at h'
          exact ⟨.fB l₁, h'⟩
        · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ (t₁ + 3) 3 l₂ (mem_fX_B l₁ t₁)
            (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
          rw [pXC_lt_pred (by omega), z4_neg (by decide), z4_pos (by decide)]

private lemma cover_CC_le (m : ℕ) (hm : 1 ≤ m) (l₁ l₂ : Fin m) (hle : l₁.val ≤ l₂.val)
    (t₁ t₂ : ZMod 4) (hne : V12m4.C l₁ t₁ ≠ .C l₂ t₂) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.C l₁ t₁) (.C l₂ t₂) := by
  rcases eq_or_lt_of_le hle with hEq | hLt
  · have hlEq : l₁ = l₂ := Fin.ext hEq
    subst hlEq
    rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
    · exact absurd (congrArg (V12m4.C l₁) h0.symm) hne
    · refine ⟨.fX l₁ (t₁ + 1), (adj_fX_C hm l₁ (t₁ + 1) t₁ 3 l₁ (mem_fX_C l₁ _)
        (z4_sub_add_cancel_one t₁) (fun _ ↦ by decide) ?_).symm⟩
      rw [pXC_eq rfl, z4_neg (by decide)]
    · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ (t₁ + 2) 2 l₁ (mem_fX_C l₁ t₁)
        (add_sub_cancel_left t₁ 2) (fun _ ↦ by decide) ?_⟩
      rw [pXC_eq rfl, z4_neg (by decide)]
    · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ (t₁ + 3) 3 l₁ (mem_fX_C l₁ t₁)
        (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
      rw [pXC_eq rfl, z4_neg (by decide)]
  · rcases z4_cases_sub t₁ t₂ with h0 | rfl | rfl | rfl
    · subst t₂
      by_cases hsucc : l₁.val + 1 = l₂.val
      · refine ⟨.fX l₂ t₁, (adj_fX_C hm l₂ t₁ t₁ 0 l₁ (mem_fX_C l₂ t₁) (sub_self t₁)
          (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hLt)) ?_).symm⟩
        rw [pXC_eq_pred hsucc, z4_neg (by decide), z4_neg (by decide)]
      · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ t₁ 0 l₂ (mem_fX_C l₁ t₁) (sub_self t₁)
          (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hLt)) ?_⟩
        rw [pXC_gt (by omega), z4_neg (by decide), z4_neg (by decide)]
    · have h' := adj_fC_C_gt hm (k := l₁) (l := l₂) hLt (t₁ + 1)
      rw [z4_add_one_three t₁] at h'
      exact ⟨.fC l₁, h'⟩
    · exact ⟨.fC l₂, (adj_fC_C_lt hm hLt t₁).symm⟩
    · by_cases hsucc : l₁.val + 1 = l₂.val
      · refine ⟨.fX l₁ t₁, adj_fX_C hm l₁ t₁ (t₁ + 3) 3 l₂ (mem_fX_C l₁ t₁)
          (add_sub_cancel_left t₁ 3) (fun _ ↦ by decide) ?_⟩
        rw [pXC_succ hsucc.symm, z4_neg (by decide), z4_neg (by decide)]
      · refine ⟨.fX l₂ (t₁ + 3), (adj_fX_C hm l₂ (t₁ + 3) t₁ 1 l₁ (mem_fX_C l₂ _)
          (z4_sub_add_cancel_three t₁) (fun _ ↦ by decide) ?_).symm⟩
        rw [pXC_lt_pred (by omega), z4_neg (by decide), z4_neg (by decide)]

private lemma cover_CC (m : ℕ) (hm : 1 ≤ m) (l₁ l₂ : Fin m) (t₁ t₂ : ZMod 4)
    (hne : V12m4.C l₁ t₁ ≠ .C l₂ t₂) :
    ∃ f : F12m4 m, (forest12m4 m hm f).Adj (.C l₁ t₁) (.C l₂ t₂) := by
  by_cases h : l₁.val ≤ l₂.val
  · exact cover_CC_le m hm l₁ l₂ h t₁ t₂ hne
  · obtain ⟨f, hf⟩ := cover_CC_le m hm l₂ l₁ (Nat.le_of_not_ge h) t₂ t₁ hne.symm
    exact ⟨f, hf.symm⟩

/-- The `6 * m + 4` star forests `forest12m4 m hm f` cover all edges of the complete graph on
`V12m4 m` for every `m ≥ 1`. -/
theorem iSup_forest12m4_eq_top (m : ℕ) (hm : 1 ≤ m) :
    ⨆ f : F12m4 m, forest12m4 m hm f = ⊤ := by
  ext u v
  rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
  refine ⟨fun ⟨f, hf⟩ ↦ (forest12m4 m hm f).ne_of_adj hf, fun huv ↦ ?_⟩
  rcases u with ⟨l₁, t₁⟩ | ⟨l₁, t₁⟩ | ⟨l₁, t₁⟩ <;>
    rcases v with ⟨l₂, t₂⟩ | ⟨l₂, t₂⟩ | ⟨l₂, t₂⟩
  · exact cover_AA m hm l₁ l₂ t₁ t₂ huv
  · exact cover_AB m hm l₁ t₁ l₂ t₂
  · exact cover_AC m hm l₁ t₁ l₂ t₂
  · obtain ⟨f, hf⟩ := cover_AB m hm l₂ t₂ l₁ t₁
    exact ⟨f, hf.symm⟩
  · exact cover_BB m hm l₁ l₂ t₁ t₂ huv
  · exact cover_BC m hm l₁ t₁ l₂ t₂
  · obtain ⟨f, hf⟩ := cover_AC m hm l₂ t₂ l₁ t₁
    exact ⟨f, hf.symm⟩
  · obtain ⟨f, hf⟩ := cover_BC m hm l₂ t₂ l₁ t₁
    exact ⟨f, hf.symm⟩
  · exact cover_CC m hm l₁ l₂ t₁ t₂ huv

/-- Upper bound `F_4(12m + 4) ≤ 6m + 4` for every `m ≥ 1` via the `6m + 4` explicit
`4`-star-forests on `V12m4 m`. -/
theorem completeKStarForestNumber_four_12m_add_4_le (m : ℕ) (hm : 1 ≤ m) :
    SimpleGraph.completeKStarForestNumber 4 (12 * m + 4) ≤ 6 * m + 4 := by
  let iso : (⊤ : SimpleGraph (V12m4 m)) ≃g (⊤ : SimpleGraph (Fin (12 * m + 4))) :=
    { toEquiv := v12m4Equiv m
      map_rel_iff' := fun {u v} ↦ by simp [SimpleGraph.top_adj] }
  rw [SimpleGraph.completeKStarForestNumber_def, ← iso.kStarForestNumber_eq (by decide)]
  refine SimpleGraph.kStarForestNumber_le_of_cover (by decide)
    (fun j : Fin (6 * m + 4) ↦ forest12m4 m hm ((f12m4Equiv m).symm j))
    (fun j ↦ isKStarForest_forest12m4 m hm ((f12m4Equiv m).symm j)) (fun _ ↦ le_top) ?_
  ext u v
  rw [SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨j, hj⟩
    exact (forest12m4 m hm _).ne_of_adj hj
  · intro huv
    have huv' : (⨆ f : F12m4 m, forest12m4 m hm f).Adj u v :=
      iSup_forest12m4_eq_top m hm ▸ huv
    rw [SimpleGraph.iSup_adj] at huv'
    obtain ⟨f, hf⟩ := huv'
    exact ⟨f12m4Equiv m f, by simpa using hf⟩

end Papers.arxiv_2509_18567
