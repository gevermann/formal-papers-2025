module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "A higher arithmetic on
   the ordinals", arXiv:2508.13334, https://arxiv.org/abs/2508.13334v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13334.CantorNormalForm
public import Papers.arxiv_2508_13334.Hyperoperations

/-!
# Ordinal Hyperoperations

This module formalizes Section 4 of Adrian Ducourtial's *"A higher arithmetic on the ordinals"*
(`arXiv:2508.13334` v3, `main.tex` lines 153–313), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_13334.fold`, `fold_zero`, `fold_of_cnfHead_eq_one`,
  `fold_of_one_lt_cnfHead`, `fold_one`, `fold_of_isAdditivePrincipal`, `fold_of_two_le_length`,
  `eq_fold_of_spec`: transfinite CNF fold operator amended with `ordLiminf`
  for totality as described in the Section 4 remark (`lines 225–227`).
- `Papers.arxiv_2508_13334.ordinalHyperop`: the 0-indexed sequence of ordinal hyperoperations
  `⟨α, β⟩_n` starting from ordinal addition `ordinalHyperop 0 α β = α + β` and iterating `fold`
  with right identity `0` at `n = 0` and `1` at `1 ≤ n`, together with branch equations and
  uniqueness (`eq_ordinalHyperop_of_spec`, `eq_ordinalHyperop_of_fold_spec`).
- `Papers.arxiv_2508_13334.ordLiminf_add_one_ne_mul`: counterexample demonstrating that an
  outer-scoped limit over `(α *' γ) * (α *' β_T)` in line 219 fails even for multiplication.
- `Papers.arxiv_2508_13334.ordinalHyperop_natCast`, `ordinalHyperop_natCast_lt_omega0`:
  embedding of Goodstein's 0-indexed natural hyperoperations `natHyperop` for all `n : ℕ`.
- `Papers.arxiv_2508_13334.ordinalHyperop_zero_eq_add`, `ordinalHyperop_one_eq_mul`,
  `ordinalHyperop_two_eq_opow`, `ordinalHyperop_zero_one_two`: unconditional identification of the
  first three operations with ordinal addition, multiplication, and exponentiation (`paperMul` and
  `paperOpow`, agreeing with `α * β` and `α ^ β` everywhere, including `α = 0` and limit `β`).
- `Papers.arxiv_2508_13334.ordinalHyperop_strictMono`, `ordinalHyperop_left_cancel`,
  `zero_unique_rightId_ordinalHyperop_zero`, `one_unique_rightId_ordinalHyperop`: strict
  monotonicity in the second argument for all `n : ℕ` and `1 < α`, left cancellativity, and
  uniqueness of right identity elements (`0` for `n = 0`, `1` for `1 ≤ n`).
- `Papers.arxiv_2508_13334.ordinalHyperop_zero_base_lt_two`,
  `ordinalHyperop_zero_base_add_one`, `ordinalHyperop_zero_base_of_isAdditivePrincipal`,
  `ordinalHyperop_zero_base_not_hasOrdLimit`, `ordinalHyperop_one_base`,
  `ordinalHyperop_hasOrdLimit_of_pos_base`, `ordinalHyperop_hasOrdLimit_of_le_two`: Section 4
  remark analysis of the `0`–`1` oscillation at `α = 0`, `3 ≤ n` and limit existence elsewhere.
- `Papers.arxiv_2508_13334.rightAssocFold`, `natHyperop_succ_eq_rightAssocFold`,
  `ordinalHyperop_succ_eq_rightAssocFold_cnf`: finite and ordinal CNF right-associative
  distributive identities.

## Source correspondence

Formalizes `main.tex`, Section 4 (lines 153–313):

- Finite right-associative distributive identity (lines 155–160): `rightAssocFold`,
  `natHyperop_succ_eq_rightAssocFold`.
- Ordinal CNF right-associative distributive identity (lines 201–205):
  `ordinalHyperop_succ_eq_rightAssocFold_cnf`.
- Transfinite fold operator (`\label{def:fold}`, lines 214–221): `fold` and its branch/uniqueness
  lemmas; scoping disambiguation `ordLiminf_add_one_ne_mul` (line 219).
- Recursive sequence `ordinalHyperop` and unique right identities (line 223): `ordinalHyperop`,
  `zero_unique_rightId_ordinalHyperop_zero`, `one_unique_rightId_ordinalHyperop`,
  `eq_ordinalHyperop_of_spec`.
- Edge-case and limit-existence remark (lines 225–227): `ordinalHyperop_zero_base_lt_two`,
  `ordinalHyperop_zero_base_add_one`, `ordinalHyperop_zero_base_of_isAdditivePrincipal`,
  `ordinalHyperop_zero_base_not_hasOrdLimit`, `ordinalHyperop_one_base` (for `2 ≤ n`),
  `ordinalHyperop_hasOrdLimit_of_pos_base`, `ordinalHyperop_hasOrdLimit_of_le_two`.
- Embedding of finite hyperoperations (lines 233–235): `ordinalHyperop_natCast`,
  `ordinalHyperop_natCast_lt_omega0`.
- Embedding of ordinal arithmetic (lines 258–265, 312): `ordinalHyperop_zero_eq_add`,
  `ordinalHyperop_one_eq_mul`, `ordinalHyperop_one_eq_paperMul`, `ordinalHyperop_two_eq_opow`,
  `ordinalHyperop_two_eq_paperOpow`, `ordinalHyperop_zero_one_two`.

## Formalization notes

See `Papers/arxiv_2508_13334/README.md` (`## Formalization Notes`) for the parenthesization note on
line 219 of Definition `\label{def:fold}` (`Papers.arxiv_2508_13334.ordLiminf_add_one_ne_mul`)
and well-foundedness justification.
-/

public section

namespace Papers.arxiv_2508_13334

open Ordinal
open scoped Ordinal

universe u

/-! ### Transfinite CNF fold operator -/

/-- The transfinite CNF fold `fold op ε α β` of a binary ordinal operation `op` with right
identity `ε` (Definition `\label{def:fold}`, amended with `ordLiminf` for totality). -/
noncomputable def fold (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (ε α β : Ordinal.{u}) : Ordinal.{u} :=
  if _h0 : β = 0 then
    ε
  else if _h1 : cnfHead β = 1 then
    op α (fold op ε α (cnfTail β))
  else
    op (ordLiminf (cnfHead β) (fun γ ↦ if _hγ : γ < cnfHead β then fold op ε α γ else 0))
      (fold op ε α (cnfTail β))
termination_by β
decreasing_by
  · exact cnfTail_lt_self_of_ne_zero ‹β ≠ 0›
  · exact ‹_ < cnfHead β›.trans_le (cnfHead_def β ▸ Ordinal.opow_log_le_self ω ‹β ≠ 0›)
  · exact cnfTail_lt_self_of_ne_zero ‹β ≠ 0›

/-- Base case of `fold` at `β = 0`. -/
@[simp]
theorem fold_zero (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) (ε α : Ordinal.{u}) :
    fold op ε α 0 = ε := by
  rw [fold]
  simp

/-- Evaluation of `fold` when `β ≠ 0` and `cnfHead β = 1`. -/
theorem fold_of_cnfHead_eq_one (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (ε α : Ordinal.{u}) {β : Ordinal.{u}} (h0 : β ≠ 0) (h1 : cnfHead β = 1) :
    fold op ε α β = op α (fold op ε α (cnfTail β)) := by
  rw [fold]
  split_ifs with h0'
  · exact absurd h0' h0
  · rfl

/-- Evaluation of `fold` when `β ≠ 0` and `1 < cnfHead β`. -/
theorem fold_of_one_lt_cnfHead (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (ε α : Ordinal.{u}) {β : Ordinal.{u}} (h0 : β ≠ 0) (h1 : 1 < cnfHead β) :
    fold op ε α β =
      op (ordLiminf (cnfHead β) (fold op ε α)) (fold op ε α (cnfTail β)) := by
  rw [fold]
  split_ifs with h0' h1'
  · exact absurd h0' h0
  · exact absurd h1' h1.ne'
  · congr 1
    exact ordLiminf_congr fun γ hγ ↦ by split_ifs; rfl

/-- If `ε` is a right identity of `op`, then `1` is a right identity of `fold op ε`. -/
theorem fold_one {op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}} {ε : Ordinal.{u}}
    (he : ∀ x : Ordinal.{u}, op x ε = x) (α : Ordinal.{u}) :
    fold op ε α 1 = α := by
  have hc : cnfHead (1 : Ordinal.{u}) = 1 := by simpa using cnfHead_natCast 1
  have ht : cnfTail (1 : Ordinal.{u}) = 0 := cnfTail_eq_zero_of_length_eq_one (by simp)
  rw [fold_of_cnfHead_eq_one op ε α one_ne_zero hc, ht, fold_zero, he]

/-- Limit evaluation of `fold` at an additive principal ordinal `β > 1` when `ε` is a right
identity of `op`. -/
theorem fold_of_isAdditivePrincipal {op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    {ε : Ordinal.{u}} (he : ∀ x : Ordinal.{u}, op x ε = x) (α : Ordinal.{u})
    {β : Ordinal.{u}} (h1 : 1 < β) (hp : Ordinal.IsPrincipal (· + ·) β) :
    fold op ε α β = ordLiminf β (fold op ε α) := by
  have hlen : (cnfExps β).length = 1 :=
    cnfExps_length_eq_one_iff.2 (isAdditivePrincipal_iff.2 ⟨zero_lt_one.trans h1, hp⟩)
  have hhead : cnfHead β = β := cnfHead_eq_self_of_length_eq_one hlen
  have htail : cnfTail β = 0 := cnfTail_eq_zero_of_length_eq_one hlen
  have h0 : β ≠ 0 := (zero_lt_one.trans h1).ne'
  rw [fold_of_one_lt_cnfHead op ε α h0 (hhead.symm ▸ h1), hhead, htail, fold_zero, he]

/-- Head/tail distributive decomposition of `fold` when `2 ≤ (cnfExps β).length` and `ε` is a
right identity of `op`. -/
theorem fold_of_two_le_length {op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    {ε : Ordinal.{u}} (he : ∀ x : Ordinal.{u}, op x ε = x) (α : Ordinal.{u})
    {β : Ordinal.{u}} (hlen : 2 ≤ (cnfExps β).length) :
    fold op ε α β = op (fold op ε α (cnfHead β)) (fold op ε α (cnfTail β)) := by
  have h0 : β ≠ 0 := (two_le_length_cnfExps_iff.1 hlen).1
  rcases eq_or_lt_of_le (one_le_cnfHead β) with hc | hc
  · rw [fold_of_cnfHead_eq_one op ε α h0 hc.symm, ← hc, fold_one he α]
  · rw [fold_of_one_lt_cnfHead op ε α h0 hc, cnfHead_def,
      fold_of_isAdditivePrincipal he α (cnfHead_def β ▸ hc) (isPrincipal_add_omega0_opow _)]

/-- Uniqueness of `fold`: any binary operation satisfying the three defining clauses of
Definition `\label{def:fold}` coincides with `fold op ε`. -/
theorem eq_fold_of_spec {op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}} {ε : Ordinal.{u}}
    {F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (h0 : ∀ α : Ordinal.{u}, F α 0 = ε)
    (h1 : ∀ α β : Ordinal.{u}, β ≠ 0 → cnfHead β = 1 → F α β = op α (F α (cnfTail β)))
    (h2 : ∀ α β : Ordinal.{u}, β ≠ 0 → 1 < cnfHead β →
      F α β = op (ordLiminf (cnfHead β) (F α)) (F α (cnfTail β)))
    (α β : Ordinal.{u}) :
    F α β = fold op ε α β := by
  refine WellFoundedLT.induction (motive := fun β ↦ F α β = fold op ε α β) β fun β ih ↦ ?_
  rcases eq_or_ne β 0 with rfl | hβ0
  · rw [h0, fold_zero]
  · rcases eq_or_lt_of_le (one_le_cnfHead β) with hc | hc
    · rw [h1 α β hβ0 hc.symm, fold_of_cnfHead_eq_one op ε α hβ0 hc.symm,
        ih (cnfTail β) (cnfTail_lt_self_of_ne_zero hβ0)]
    · rw [h2 α β hβ0 hc, fold_of_one_lt_cnfHead op ε α hβ0 hc,
        ih (cnfTail β) (cnfTail_lt_self_of_ne_zero hβ0)]
      congr 1
      refine ordLiminf_congr fun γ hγ ↦ ?_
      exact ih γ (hγ.trans_le (cnfHead_def β ▸ Ordinal.opow_log_le_self ω hβ0))

/-! ### 0-indexed ordinal hyperoperations -/

/-- The 0-indexed sequence of ordinal hyperoperations `⟨α, β⟩_n`, where `ordinalHyperop 0` is
ordinal addition and `ordinalHyperop (n + 1)` is `fold (ordinalHyperop n) (if n = 0 then 0 else 1)`.
-/
noncomputable def ordinalHyperop : ℕ → Ordinal.{u} → Ordinal.{u} → Ordinal.{u}
  | 0 => (· + ·)
  | n + 1 => fold (ordinalHyperop n) (if n = 0 then 0 else 1)

/-- At index `0`, `ordinalHyperop 0 α β` is ordinal addition `α + β`. -/
@[simp]
theorem ordinalHyperop_zero_index (α β : Ordinal.{u}) : ordinalHyperop 0 α β = α + β := by
  conv_lhs => unfold ordinalHyperop

/-- Successor-index unfolding of `ordinalHyperop` in terms of `fold`. -/
theorem ordinalHyperop_succ_eq_fold (n : ℕ) :
    ordinalHyperop (n + 1) = fold (ordinalHyperop n) (if n = 0 then 0 else 1) := by
  conv_lhs => unfold ordinalHyperop

/-- Right identity of `ordinalHyperop n`: `0` for `n = 0` and `1` for `1 ≤ n`. -/
theorem ordinalHyperop_rightId (n : ℕ) (α : Ordinal.{u}) :
    ordinalHyperop n α (if n = 0 then 0 else 1) = α := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [ite_eq_right_iff.2 (by omega), ordinalHyperop_succ_eq_fold]
    exact fold_one ih α

/-- Base case of `ordinalHyperop 1` at `β = 0`. -/
@[simp]
theorem ordinalHyperop_one_zero (α : Ordinal.{u}) : ordinalHyperop 1 α 0 = 0 := by
  rw [ordinalHyperop_succ_eq_fold, fold_zero]
  simp

/-- Base case of `ordinalHyperop n` at `β = 0` for `2 ≤ n`. -/
theorem ordinalHyperop_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) (α : Ordinal.{u}) :
    ordinalHyperop n α 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 = (m + 1) + 1 from rfl, ordinalHyperop_succ_eq_fold, fold_zero,
    ite_eq_right_iff.2 (by omega)]

/-- Base value of `ordinalHyperop (n + 1) α 0`: `0` when `n = 0` and `1` when `n ≠ 0`. -/
theorem ordinalHyperop_succ_zero (n : ℕ) (α : Ordinal.{u}) :
    ordinalHyperop (n + 1) α 0 = if n = 0 then 0 else 1 := by
  rw [ordinalHyperop_succ_eq_fold, fold_zero]

/-- For `1 ≤ n`, `1` is a right identity of `ordinalHyperop n`. -/
theorem ordinalHyperop_one_right {n : ℕ} (hn : 1 ≤ n) (α : Ordinal.{u}) :
    ordinalHyperop n α 1 = α := by
  have h := ordinalHyperop_rightId n α
  rwa [ite_eq_right_iff.2 (by omega)] at h

/-- `0` is the unique right identity element for `ordinalHyperop 0`. -/
theorem zero_unique_rightId_ordinalHyperop_zero :
    ∀ e : Ordinal.{u}, (∀ α : Ordinal.{u}, ordinalHyperop 0 α e = α) ↔ e = 0 := fun e ↦
  ⟨fun h ↦ by simpa using h 0, fun h α ↦ by simp [h]⟩

/-- Limit clause of `ordinalHyperop n` for `1 ≤ n` when `β > 1` is additive principal. -/
theorem ordinalHyperop_of_isAdditivePrincipal {n : ℕ} (hn : 1 ≤ n) (α : Ordinal.{u})
    {β : Ordinal.{u}} (h1 : 1 < β) (hp : Ordinal.IsPrincipal (· + ·) β) :
    ordinalHyperop n α β = ordLiminf β (ordinalHyperop n α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ordinalHyperop_succ_eq_fold]
  exact fold_of_isAdditivePrincipal (ordinalHyperop_rightId m) α h1 hp

/-- Limit clause of `ordinalHyperop n` for `1 ≤ n` when `β > 1` has CNF length `1`. -/
theorem ordinalHyperop_of_length_eq_one {n : ℕ} (hn : 1 ≤ n) (α : Ordinal.{u})
    {β : Ordinal.{u}} (h1 : 1 < β) (hlen : (cnfExps β).length = 1) :
    ordinalHyperop n α β = ordLiminf β (ordinalHyperop n α) :=
  ordinalHyperop_of_isAdditivePrincipal hn α h1
    (isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 hlen)).2

/-- Limit clause of `ordinalHyperop n` for `1 ≤ n` at an additive principal limit ordinal. -/
theorem ordinalHyperop_of_isSuccLimit_isPrincipal {n : ℕ} (hn : 1 ≤ n) (α : Ordinal.{u})
    {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β) (hp : Ordinal.IsPrincipal (· + ·) β) :
    ordinalHyperop n α β = ordLiminf β (ordinalHyperop n α) :=
  ordinalHyperop_of_isAdditivePrincipal hn α
    (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim)) hp

/-- Distributive CNF head/tail clause of `ordinalHyperop n` for `1 ≤ n` when `β ≠ 0` is not
additive principal. -/
theorem ordinalHyperop_of_not_isPrincipal {n : ℕ} (hn : 1 ≤ n) (α : Ordinal.{u})
    {β : Ordinal.{u}} (h0 : β ≠ 0) (hp : ¬ Ordinal.IsPrincipal (· + ·) β) :
    ordinalHyperop n α β =
      ordinalHyperop (n - 1) (ordinalHyperop n α (cnfHead β)) (ordinalHyperop n α (cnfTail β)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, ordinalHyperop_succ_eq_fold]
  exact fold_of_two_le_length (ordinalHyperop_rightId m) α (two_le_length_cnfExps_iff.2 ⟨h0, hp⟩)

/-- Distributive CNF head/tail clause of `ordinalHyperop n` for `1 ≤ n` when
`2 ≤ (cnfExps β).length`. -/
theorem ordinalHyperop_of_two_le_length {n : ℕ} (hn : 1 ≤ n) (α : Ordinal.{u})
    {β : Ordinal.{u}} (hlen : 2 ≤ (cnfExps β).length) :
    ordinalHyperop n α β =
      ordinalHyperop (n - 1) (ordinalHyperop n α (cnfHead β)) (ordinalHyperop n α (cnfTail β)) := by
  obtain ⟨h0, hp⟩ := two_le_length_cnfExps_iff.1 hlen
  exact ordinalHyperop_of_not_isPrincipal hn α h0 hp

/-- Successor-index form of the distributive CNF head/tail clause for all `n : ℕ` when
`2 ≤ (cnfExps β).length`. -/
theorem ordinalHyperop_succ_of_two_le_length (n : ℕ) (α : Ordinal.{u})
    {β : Ordinal.{u}} (hlen : 2 ≤ (cnfExps β).length) :
    ordinalHyperop (n + 1) α β =
      ordinalHyperop n (ordinalHyperop (n + 1) α (cnfHead β))
        (ordinalHyperop (n + 1) α (cnfTail β)) := by
  simpa using ordinalHyperop_of_two_le_length (Nat.succ_pos n) α hlen

/-- Evaluation of `ordinalHyperop (n + 1)` at `cnfHead β + ξ` for `0 < ξ < cnfTail β`. -/
theorem ordinalHyperop_succ_cnfHead_add (n : ℕ) (α : Ordinal.{u})
    {β ξ : Ordinal.{u}} (h0 : 0 < ξ) (hξ : ξ < cnfTail β) :
    ordinalHyperop (n + 1) α (cnfHead β + ξ) =
      ordinalHyperop n (ordinalHyperop (n + 1) α (cnfHead β)) (ordinalHyperop (n + 1) α ξ) := by
  rw [ordinalHyperop_succ_of_two_le_length n α (two_le_length_cnfExps_cnfHead_add h0 hξ),
    cnfHead_cnfHead_add hξ, cnfTail_cnfHead_add hξ]

/-- Successor evaluation of `ordinalHyperop (n + 1)` at `β + 1` when `β` has CNF length `1`. -/
theorem ordinalHyperop_succ_add_one_of_length_eq_one (n : ℕ) (α : Ordinal.{u})
    {β : Ordinal.{u}} (hlen : (cnfExps β).length = 1) :
    ordinalHyperop (n + 1) α (β + 1) = ordinalHyperop n (ordinalHyperop (n + 1) α β) α := by
  have h1 : 1 ≤ β :=
    Order.one_le_iff_pos.2 (isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 hlen)).1
  rw [ordinalHyperop_succ_of_two_le_length n α (two_le_length_cnfExps_add_one h1),
    cnfHead_add_one, cnfHead_eq_self_of_length_eq_one hlen, cnfTail_add_one h1,
    cnfTail_eq_zero_of_length_eq_one hlen, zero_add,
    ordinalHyperop_one_right (Nat.succ_pos n)]

/-- Successor evaluation of `ordinalHyperop (n + 1)` at `β + 1` when `2 ≤ (cnfExps β).length`. -/
theorem ordinalHyperop_succ_add_one_of_two_le_length (n : ℕ) (α : Ordinal.{u})
    {β : Ordinal.{u}} (hlen : 2 ≤ (cnfExps β).length) :
    ordinalHyperop (n + 1) α (β + 1) =
      ordinalHyperop n (ordinalHyperop (n + 1) α (cnfHead β))
        (ordinalHyperop (n + 1) α (cnfTail β + 1)) := by
  have h1 : 1 ≤ β := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (two_le_length_cnfExps_iff.1 hlen).1)
  rw [ordinalHyperop_succ_of_two_le_length n α (two_le_length_cnfExps_add_one h1),
    cnfHead_add_one, cnfTail_add_one h1]

/-- Finite successor recursion for `ordinalHyperop (n + 1)` on natural numbers `b + 1`. -/
theorem ordinalHyperop_succ_natCast_add_one (n : ℕ) (α : Ordinal.{u}) (b : ℕ) :
    ordinalHyperop (n + 1) α ((b + 1 : ℕ) : Ordinal.{u}) =
      ordinalHyperop n α (ordinalHyperop (n + 1) α (b : Ordinal.{u})) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.zero_add, Nat.cast_one, Nat.cast_zero,
      ordinalHyperop_one_right (Nat.succ_pos n), ordinalHyperop_succ_zero n,
      ordinalHyperop_rightId n]
  · rw [ordinalHyperop_succ_of_two_le_length n α (two_le_length_cnfExps_natCast_add_one hb),
      cnfHead_natCast_add_one, cnfTail_natCast_add_one,
      ordinalHyperop_one_right (Nat.succ_pos n)]

/-! ### Embedding of finite hyperoperations -/

/-- For all `n, a, b : ℕ`, `ordinalHyperop n a b` coincides with Goodstein's 0-indexed
natural-number hyperoperation `natHyperop n a b`. -/
theorem ordinalHyperop_natCast (n a b : ℕ) :
    ordinalHyperop n (a : Ordinal.{u}) (b : Ordinal.{u}) = (natHyperop n a b : Ordinal.{u}) := by
  induction n generalizing a b with
  | zero =>
    rw [ordinalHyperop_zero_index, natHyperop_zero, Nat.cast_add]
  | succ n ih =>
    induction b with
    | zero =>
      rw [Nat.cast_zero, ordinalHyperop_succ_zero n]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [natHyperop_one_zero]
      · rw [ite_eq_right_iff.2 (by omega),
          natHyperop_zero_of_two_le (Nat.succ_le_succ hn), Nat.cast_one]
    | succ b ihb =>
      rw [ordinalHyperop_succ_natCast_add_one n, ihb, ih, natHyperop_succ_eq]

/-- On natural numbers, `ordinalHyperop n a b` is strictly below `ω` for all `n : ℕ`. -/
theorem ordinalHyperop_natCast_lt_omega0 (n a b : ℕ) :
    ordinalHyperop n (a : Ordinal.{u}) (b : Ordinal.{u}) < ω := by
  rw [ordinalHyperop_natCast]
  exact natCast_lt_omega0 _

/-! ### Embedding of ordinal arithmetic -/

/-- The `0`-th ordinal hyperoperation is ordinal addition. -/
theorem ordinalHyperop_zero_eq_add (α β : Ordinal.{u}) :
    ordinalHyperop 0 α β = α + β :=
  ordinalHyperop_zero_index α β

/-- The `1`-st ordinal hyperoperation coincides with ordinal multiplication. -/
theorem ordinalHyperop_one_eq_mul (α β : Ordinal.{u}) :
    ordinalHyperop 1 α β = α * β := by
  refine WellFoundedLT.induction (motive := fun β ↦ ordinalHyperop 1 α β = α * β) β fun β ih ↦ ?_
  rcases Nat.lt_trichotomy (cnfExps β).length 1 with h0 | h1 | h2
  · have hβ0 : β = 0 := cnfExps_length_eq_zero_iff.1 (Nat.lt_one_iff.1 h0)
    subst hβ0
    simp
  · obtain ⟨hpos, hp⟩ := isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 h1)
    rcases lt_or_eq_of_le (Order.one_le_iff_pos.2 hpos) with hgt1 | rfl
    · have hlim : Order.IsSuccLimit β := isSuccLimit_of_isPrincipal_add hgt1 hp
      rw [ordinalHyperop_of_isAdditivePrincipal (le_refl 1) α hgt1 hp,
        ordLiminf_congr fun γ hγ ↦ ih γ hγ,
        ordLiminf_congr fun γ _ ↦ (paperMul_eq_mul α γ).symm,
        ← paperMul_limit α hlim, paperMul_eq_mul]
    · rw [ordinalHyperop_one_right (le_refl 1), mul_one]
  · have hβ0 : β ≠ 0 := (two_le_length_cnfExps_iff.1 h2).1
    rw [ordinalHyperop_of_two_le_length (le_refl 1) α h2, ordinalHyperop_zero_index,
      ih (cnfHead β) (cnfHead_lt_self h2), ih (cnfTail β) (cnfTail_lt_self h2),
      ← mul_add, cnfHead_add_cnfTail hβ0]

/-- The `1`-st ordinal hyperoperation coincides with `paperMul`. -/
theorem ordinalHyperop_one_eq_paperMul (α β : Ordinal.{u}) :
    ordinalHyperop 1 α β = paperMul α β := by
  rw [ordinalHyperop_one_eq_mul, paperMul_eq_mul]

/-- Counterexample showing that an outer-scoped `\lim_{\gamma < \beta_H}` in line 219 of
`main.tex` over `(α *' γ) * (α *' β_T)` fails even for multiplication (`1 * (ω + 1) = ω + 1 ≠ ω`).
-/
theorem ordLiminf_add_one_ne_mul :
    ordLiminf ω (fun γ : Ordinal.{u} ↦ ordinalHyperop 1 1 γ + ordinalHyperop 1 1 1) = ω ∧
      ordLiminf ω (fun γ : Ordinal.{u} ↦ ordinalHyperop 1 1 γ + ordinalHyperop 1 1 1) ≠
        1 * (ω + 1) := by
  have hcongr : ∀ γ < (ω : Ordinal.{u}),
      ordinalHyperop 1 1 γ + ordinalHyperop 1 1 1 = γ + 1 := fun γ _ ↦ by
    rw [ordinalHyperop_one_eq_mul, ordinalHyperop_one_eq_mul, one_mul, mul_one]
  have hmono : MonotoneOn (fun γ : Ordinal.{u} ↦ γ + 1) (Set.Iio ω) :=
    fun _ _ _ _ h ↦ add_le_add_left h 1
  have hlim : ordLiminf ω
      (fun γ : Ordinal.{u} ↦ ordinalHyperop 1 1 γ + ordinalHyperop 1 1 1) = ω := by
    rw [ordLiminf_congr hcongr, ordLiminf_eq_iSup_of_monotoneOn Ordinal.omega0_pos hmono]
    refine le_antisymm (Ordinal.iSup_le fun γ ↦ ?_) ?_
    · exact (Ordinal.isSuccLimit_omega0.succ_lt γ.2).le
    · by_contra! hlt
      have hle : (⨆ γ : Set.Iio (ω : Ordinal.{u}), γ.1 + 1) + 1 ≤
          ⨆ γ : Set.Iio (ω : Ordinal.{u}), γ.1 + 1 :=
        Ordinal.le_iSup (fun γ : Set.Iio (ω : Ordinal.{u}) ↦ γ.1 + 1) ⟨_, hlt⟩
      exact (lt_add_one _).not_ge hle
  refine ⟨hlim, ?_⟩
  rw [hlim, one_mul]
  exact (lt_add_one ω).ne

/-- The `2`-nd ordinal hyperoperation coincides unconditionally with ordinal exponentiation
`α ^ β` (including at `α = 0` and limit exponents `β`). -/
theorem ordinalHyperop_two_eq_opow (α β : Ordinal.{u}) :
    ordinalHyperop 2 α β = α ^ β := by
  refine WellFoundedLT.induction (motive := fun β ↦ ordinalHyperop 2 α β = α ^ β) β fun β ih ↦ ?_
  rcases Nat.lt_trichotomy (cnfExps β).length 1 with h0 | h1 | h2
  · have hβ0 : β = 0 := cnfExps_length_eq_zero_iff.1 (Nat.lt_one_iff.1 h0)
    subst hβ0
    rw [ordinalHyperop_zero_of_two_le (le_refl 2), opow_zero]
  · obtain ⟨hpos, hp⟩ := isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 h1)
    rcases lt_or_eq_of_le (Order.one_le_iff_pos.2 hpos) with hgt1 | rfl
    · have hlim : Order.IsSuccLimit β := isSuccLimit_of_isPrincipal_add hgt1 hp
      rw [ordinalHyperop_of_isAdditivePrincipal (by decide) α hgt1 hp,
        ordLiminf_congr fun γ hγ ↦ ih γ hγ,
        ordLiminf_congr fun γ _ ↦ (paperOpow_eq_opow α γ).symm,
        ← paperOpow_limit α hlim, paperOpow_eq_opow]
    · rw [ordinalHyperop_one_right (by decide), opow_one]
  · have hβ0 : β ≠ 0 := (two_le_length_cnfExps_iff.1 h2).1
    rw [ordinalHyperop_of_two_le_length (by decide) α h2, ordinalHyperop_one_eq_mul,
      ih (cnfHead β) (cnfHead_lt_self h2), ih (cnfTail β) (cnfTail_lt_self h2)]
    rcases eq_or_ne α 0 with rfl | hα
    · rw [Ordinal.zero_opow (cnfHead_pos β).ne', Ordinal.zero_opow (cnfTail_pos h2).ne',
        Ordinal.zero_opow hβ0, mul_zero]
    · rw [← Ordinal.opow_add, cnfHead_add_cnfTail hβ0]

/-- The `2`-nd ordinal hyperoperation coincides unconditionally with `paperOpow`. -/
theorem ordinalHyperop_two_eq_paperOpow (α β : Ordinal.{u}) :
    ordinalHyperop 2 α β = paperOpow α β := by
  rw [ordinalHyperop_two_eq_opow, paperOpow_eq_opow]

/-- Simultaneous identification of the first three ordinal hyperoperations with ordinal addition,
multiplication, and exponentiation. -/
theorem ordinalHyperop_zero_one_two (α β : Ordinal.{u}) :
    ordinalHyperop 0 α β = α + β ∧
      ordinalHyperop 1 α β = α * β ∧
      ordinalHyperop 2 α β = α ^ β :=
  ⟨ordinalHyperop_zero_eq_add α β, ordinalHyperop_one_eq_mul α β,
    ordinalHyperop_two_eq_opow α β⟩

/-! ### Strict monotonicity, left cancellativity, and unique right identity -/

private theorem cnfTail_add_one_le_self {β : Ordinal.{u}} (h2 : 2 ≤ (cnfExps β).length) :
    cnfTail β + 1 ≤ β := by
  have hβ0 : β ≠ 0 := (two_le_length_cnfExps_iff.1 h2).1
  rcases eq_or_ne (Ordinal.log ω β) 0 with he | he
  · have hlt_ω : β < ω := by
      simpa [he] using Ordinal.lt_opow_succ_log_self one_lt_omega0 β
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt_ω
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b + 1 :=
      Nat.exists_eq_succ_of_ne_zero (fun h ↦ hβ0 (by simp [h]))
    rw [cnfTail_natCast_add_one, Nat.cast_add_one]
  · set e := Ordinal.log ω β
    have hhead_pos : (0 : Ordinal.{u}) < ω ^ e := opow_pos e omega0_pos
    have hlim_head : Order.IsSuccLimit (ω ^ e) :=
      Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 he
    set k := β / ω ^ e
    set r := β % ω ^ e
    have hdiv_lt : k < ω := by
      rw [← Ordinal.lt_mul_iff_div_lt hhead_pos.ne', ← opow_add_one]
      simpa only [Order.succ_eq_add_one] using Ordinal.lt_opow_succ_log_self one_lt_omega0 β
    have hk_ge : 1 ≤ k := by
      rw [← Ordinal.mul_le_iff_le_div hhead_pos.ne', mul_one]
      exact opow_log_le_self ω hβ0
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv_lt
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h ↦ ?_
      rw [h, Nat.cast_zero] at hn
      exact (zero_lt_one.trans_le hk_ge).ne' hn
    have hβ_eq : ω ^ e + (ω ^ e * (m : Ordinal.{u}) + r) = β := by
      calc
        ω ^ e + (ω ^ e * (m : Ordinal.{u}) + r)
            = ω ^ e * 1 + ω ^ e * (m : Ordinal.{u}) + r := by rw [mul_one, add_assoc]
        _ = ω ^ e * ((1 : Ordinal.{u}) + m) + r := by rw [← mul_add]
        _ = ω ^ e * ((m + 1 : ℕ) : Ordinal.{u}) + r := by
          rw [Nat.add_comm m 1, Nat.cast_add, Nat.cast_one]
        _ = ω ^ e * k + r := by rw [hn]
        _ = β := Ordinal.div_add_mod β (ω ^ e)
    have htail_eq : cnfTail β = ω ^ e * (m : Ordinal.{u}) + r := by
      apply add_left_cancel (a := cnfHead β)
      rw [cnfHead_add_cnfTail hβ0, cnfHead_def]
      exact hβ_eq.symm
    have hr_lt : r < ω ^ e := Ordinal.mod_lt β hhead_pos.ne'
    have hr_succ : r + 1 < ω ^ e := by
      simpa only [Order.succ_eq_add_one] using hlim_head.succ_lt hr_lt
    have hlt_mul : ω ^ e * (m : Ordinal.{u}) + (r + 1) < ω ^ e * ((m + 1 : ℕ) : Ordinal.{u}) := by
      rw [Nat.cast_add_one, mul_add_one]
      exact (add_lt_add_iff_left (ω ^ e * (m : Ordinal.{u}))).2 hr_succ
    calc
      cnfTail β + 1 = ω ^ e * (m : Ordinal.{u}) + (r + 1) := by rw [htail_eq, add_assoc]
      _ ≤ ω ^ e * ((m + 1 : ℕ) : Ordinal.{u}) := hlt_mul.le
      _ ≤ ω ^ e * ((m + 1 : ℕ) : Ordinal.{u}) + r := le_self_add
      _ = β := by rw [← hn, Ordinal.div_add_mod]

private theorem ordinalHyperop_succ_strictMonoOn_Iic (n : ℕ)
    (ih_n : ∀ {γ : Ordinal.{u}}, 1 < γ → StrictMono (ordinalHyperop n γ))
    {α : Ordinal.{u}} (hα : 1 < α) (β : Ordinal.{u}) :
    StrictMonoOn (ordinalHyperop (n + 1) α) (Set.Iic β) := by
  let f : Ordinal.{u} → Ordinal.{u} := ordinalHyperop (n + 1) α
  have h1 : f 1 = α := ordinalHyperop_one_right (Nat.succ_pos n) α
  have h_one_lt_of_one_le : ∀ {δ γ : Ordinal.{u}},
      StrictMonoOn f (Set.Iic δ) → 1 ≤ γ → γ ≤ δ → 1 < f γ := by
    intro δ γ hsm h1γ hγδ
    rcases eq_or_lt_of_le h1γ with rfl | hgt1
    · rwa [h1]
    · have h1δ : (1 : Ordinal.{u}) ≤ δ := h1γ.trans hγδ
      exact hα.trans (by simpa only [h1] using hsm h1δ hγδ hgt1)
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro x hx y hy hxy
    have hx0 : x = 0 := nonpos_iff_eq_zero.1 hx
    have hy0 : y = 0 := nonpos_iff_eq_zero.1 hy
    exact (lt_irrefl 0 (hx0 ▸ hy0 ▸ hxy)).elim
  | add_one β ih =>
    have hstep : f β < f (β + 1) := by
      rcases Nat.lt_trichotomy (cnfExps β).length 1 with hlen0 | hlen1 | hlen2
      · have hβ0 : β = 0 := cnfExps_length_eq_zero_iff.1 (Nat.lt_one_iff.1 hlen0)
        subst hβ0
        rw [zero_add]
        change ordinalHyperop (n + 1) α 0 < f 1
        rw [h1, ordinalHyperop_succ_zero n]
        split_ifs
        · exact zero_lt_one.trans hα
        · exact hα
      · have h1β : 1 ≤ β :=
          Order.one_le_iff_pos.2 (isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 hlen1)).1
        have hfβ : 1 < f β := h_one_lt_of_one_le ih h1β le_rfl
        have hlt_eps : (if n = 0 then (0 : Ordinal.{u}) else 1) < α := by
          split_ifs
          · exact zero_lt_one.trans hα
          · exact hα
        dsimp only [f]
        rw [ordinalHyperop_succ_add_one_of_length_eq_one n α hlen1]
        conv_lhs => rw [← ordinalHyperop_rightId n (ordinalHyperop (n + 1) α β)]
        exact ih_n hfβ hlt_eps
      · have hhead_lt : cnfHead β < β := cnfHead_lt_self hlen2
        have h1head : 1 ≤ cnfHead β := one_le_cnfHead β
        have hfhead : 1 < f (cnfHead β) := h_one_lt_of_one_le ih h1head hhead_lt.le
        have htail_le : cnfTail β + 1 ≤ β := cnfTail_add_one_le_self hlen2
        have hftail : f (cnfTail β) < f (cnfTail β + 1) :=
          ih (Set.mem_Iic.2 (le_self_add.trans htail_le)) (Set.mem_Iic.2 htail_le) (lt_add_one _)
        dsimp only [f]
        rw [ordinalHyperop_succ_of_two_le_length n α hlen2,
          ordinalHyperop_succ_add_one_of_two_le_length n α hlen2]
        exact ih_n hfhead hftail
    intro x hx y hy hxy
    rcases le_or_gt y β with hyβ | hβy
    · exact ih (Set.mem_Iic.2 (hxy.le.trans hyβ)) (Set.mem_Iic.2 hyβ) hxy
    · have hy_eq : y = β + 1 := le_antisymm hy (Order.succ_le_of_lt hβy)
      have hx_le : x ≤ β := by
        rw [← Order.lt_succ_iff, Order.succ_eq_add_one, ← hy_eq]
        exact hxy
      rcases eq_or_lt_of_le hx_le with rfl | hx_lt
      · simpa only [hy_eq] using hstep
      · exact (ih (Set.mem_Iic.2 hx_lt.le) (Set.mem_Iic.2 le_rfl) hx_lt).trans
          (by simpa only [hy_eq] using hstep)
  | limit β hlim ih =>
    have hlt_lim : ∀ x < β, f x < f β := by
      have hβ0 : β ≠ 0 := hlim.ne_bot
      have hlen_pos : 0 < (cnfExps β).length := by
        rw [Nat.pos_iff_ne_zero]
        exact mt cnfExps_length_eq_zero_iff.1 hβ0
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlen_pos) with hlen1 | hlen2
      · intro x hx
        have hlen1' : (cnfExps β).length = 1 := hlen1.symm
        have hp : Ordinal.IsPrincipal (· + ·) β :=
          (isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 hlen1')).2
        have hmono : MonotoneOn f (Set.Iio β) := by
          intro a ha b hb hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (ih b hb (Set.mem_Iic.2 hlt.le) (Set.mem_Iic.2 le_rfl) hlt).le
        have hsucc : x + 1 < β := by
          simpa only [Order.succ_eq_add_one] using hlim.succ_lt hx
        have hfx : f x < f (x + 1) :=
          ih (x + 1) hsucc (Set.mem_Iic.2 le_self_add) (Set.mem_Iic.2 le_rfl) (lt_add_one x)
        have hle_sup : f (x + 1) ≤ f β := by
          dsimp only [f]
          rw [ordinalHyperop_of_isSuccLimit_isPrincipal (Nat.succ_pos n) α hlim hp,
            ordLiminf_eq_iSup_of_monotoneOn hlim.pos hmono]
          exact Ordinal.le_iSup (fun γ : Set.Iio β ↦ f γ.1) ⟨x + 1, hsucc⟩
        exact hfx.trans_le hle_sup
      · have hlen2' : 2 ≤ (cnfExps β).length := hlen2
        have hhead_lt : cnfHead β < β := cnfHead_lt_self hlen2'
        have h1head : 1 < cnfHead β := one_lt_cnfHead_of_isSuccLimit hlim
        have hfhead : 1 < f (cnfHead β) :=
          h_one_lt_of_one_le (ih (cnfHead β) hhead_lt) h1head.le le_rfl
        have hlim_tail : Order.IsSuccLimit (cnfTail β) :=
          isSuccLimit_cnfTail_of_isSuccLimit hlim hlen2'
        have htail_lt : cnfTail β < β := cnfTail_lt_self hlen2'
        have h1tail : 1 < cnfTail β := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim_tail)
        have hftail : α < f (cnfTail β) := by
          rw [← h1]
          exact ih (cnfTail β) htail_lt (Set.mem_Iic.2 h1tail.le) (Set.mem_Iic.2 le_rfl) h1tail
        have hhead_lt_β : f (cnfHead β) < f β := by
          have h_eps : (if n = 0 then (0 : Ordinal.{u}) else 1) < f (cnfTail β) := by
            refine lt_trans ?_ hftail
            split_ifs
            · exact zero_lt_one.trans hα
            · exact hα
          dsimp only [f]
          rw [ordinalHyperop_succ_of_two_le_length n α hlen2']
          conv_lhs => rw [← ordinalHyperop_rightId n (ordinalHyperop (n + 1) α (cnfHead β))]
          exact ih_n hfhead h_eps
        intro x hx
        rcases le_or_gt x (cnfHead β) with hx_le | hx_gt
        · rcases eq_or_lt_of_le hx_le with rfl | hx_lt
          · exact hhead_lt_β
          · exact (ih (cnfHead β) hhead_lt (Set.mem_Iic.2 hx_lt.le) (Set.mem_Iic.2 le_rfl)
              hx_lt).trans hhead_lt_β
        · set ξ := x - cnfHead β
          have hξ_pos : 0 < ξ := pos_iff_ne_zero.2 (Ordinal.sub_ne_zero_iff_lt.2 hx_gt)
          have hx_eq : cnfHead β + ξ = x := Ordinal.add_sub_cancel_of_le hx_gt.le
          have hξ_lt_tail : ξ < cnfTail β := by
            rw [← add_lt_add_iff_left (cnfHead β), hx_eq, cnfHead_add_cnfTail hβ0]
            exact hx
          have hfξ : f ξ < f (cnfTail β) :=
            ih (cnfTail β) htail_lt (Set.mem_Iic.2 hξ_lt_tail.le) (Set.mem_Iic.2 le_rfl)
              hξ_lt_tail
          dsimp only [f]
          rw [← hx_eq, ordinalHyperop_succ_cnfHead_add n α hξ_pos hξ_lt_tail,
            ordinalHyperop_succ_of_two_le_length n α hlen2']
          exact ih_n hfhead hfξ
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (Set.mem_Iic.1 hy) with h_eq | hy_lt
    · subst h_eq
      exact hlt_lim x hxy
    · exact ih y hy_lt (Set.mem_Iic.2 hxy.le) (Set.mem_Iic.2 le_rfl) hxy

/-- For every `n : ℕ` and `α > 1`, `ordinalHyperop n α` is strictly increasing in its second
argument. -/
theorem ordinalHyperop_strictMono (n : ℕ) {α : Ordinal.{u}} (hα : 1 < α) :
    StrictMono (ordinalHyperop n α) := by
  induction n generalizing α with
  | zero =>
    intro β γ hβγ
    rw [ordinalHyperop_zero_index, ordinalHyperop_zero_index]
    exact (isNormal_add_right α).strictMono hβγ
  | succ n ih =>
    intro β γ hβγ
    exact ordinalHyperop_succ_strictMonoOn_Iic n (fun hγ ↦ ih hγ) hα γ
      (Set.mem_Iic.2 hβγ.le) (Set.mem_Iic.2 le_rfl) hβγ

/-- For every `n : ℕ` and `α > 1`, `ordinalHyperop n α` is monotone in its second argument. -/
theorem ordinalHyperop_monotone (n : ℕ) {α : Ordinal.{u}} (hα : 1 < α) :
    Monotone (ordinalHyperop n α) :=
  (ordinalHyperop_strictMono n hα).monotone

/-- Order equivalence for `ordinalHyperop n α` when `1 < α`. -/
theorem ordinalHyperop_lt_iff {n : ℕ} {α β γ : Ordinal.{u}} (hα : 1 < α) :
    ordinalHyperop n α β < ordinalHyperop n α γ ↔ β < γ :=
  (ordinalHyperop_strictMono n hα).lt_iff_lt

/-- Weak order equivalence for `ordinalHyperop n α` when `1 < α`. -/
theorem ordinalHyperop_le_iff {n : ℕ} {α β γ : Ordinal.{u}} (hα : 1 < α) :
    ordinalHyperop n α β ≤ ordinalHyperop n α γ ↔ β ≤ γ :=
  (ordinalHyperop_strictMono n hα).le_iff_le

/-- Injectivity of `ordinalHyperop n α` in its second argument for `1 < α`. -/
theorem ordinalHyperop_injective (n : ℕ) {α : Ordinal.{u}} (hα : 1 < α) :
    Function.Injective (ordinalHyperop n α) :=
  (ordinalHyperop_strictMono n hα).injective

/-- Left cancellativity of `ordinalHyperop n` for `1 < α`. -/
theorem ordinalHyperop_left_cancel {n : ℕ} {α : Ordinal.{u}} (hα : 1 < α)
    {β γ : Ordinal.{u}} (h : ordinalHyperop n α β = ordinalHyperop n α γ) : β = γ :=
  (ordinalHyperop_injective n hα) h

/-- Equality equivalence for `ordinalHyperop n α` when `1 < α`. -/
theorem ordinalHyperop_eq_iff {n : ℕ} {α β γ : Ordinal.{u}} (hα : 1 < α) :
    ordinalHyperop n α β = ordinalHyperop n α γ ↔ β = γ :=
  (ordinalHyperop_injective n hα).eq_iff

/-- For every `1 ≤ n`, `1` is the unique right identity element of `ordinalHyperop n`. -/
theorem one_unique_rightId_ordinalHyperop {n : ℕ} (hn : 1 ≤ n) :
    ∀ e : Ordinal.{u}, (∀ α : Ordinal.{u}, ordinalHyperop n α e = α) ↔ e = 1 := by
  intro e
  refine ⟨fun h ↦ ?_, fun h α ↦ h ▸ ordinalHyperop_one_right hn α⟩
  have he : ordinalHyperop n (2 : Ordinal.{u}) e = ordinalHyperop n (2 : Ordinal.{u}) 1 := by
    rw [h 2, ordinalHyperop_one_right hn 2]
  exact ordinalHyperop_left_cancel one_lt_two he

/-! ### Section 4 remark: zero-base oscillation and limit existence -/

private theorem eq_zero_or_eq_one_of_le_one {x : Ordinal.{u}} (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  rcases eq_zero_or_pos x with rfl | hpos
  · exact Or.inl rfl
  · exact Or.inr (le_antisymm hx (Order.one_le_iff_pos.2 hpos))

/-- For `3 ≤ n` and every ordinal `β`, `ordinalHyperop n 0 β` takes only the values `0` or `1`. -/
theorem ordinalHyperop_zero_base_lt_two {n : ℕ} (hn : 3 ≤ n) (β : Ordinal.{u}) :
    ordinalHyperop n 0 β = 0 ∨ ordinalHyperop n 0 β = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine WellFoundedLT.induction
    (motive := fun β ↦ ordinalHyperop (m + 3) 0 β = 0 ∨ ordinalHyperop (m + 3) 0 β = 1)
    β fun β ih ↦ ?_
  rcases Nat.lt_trichotomy (cnfExps β).length 1 with h0 | h1 | h2
  · have hβ0 : β = 0 := cnfExps_length_eq_zero_iff.1 (Nat.lt_one_iff.1 h0)
    subst hβ0
    exact Or.inr (ordinalHyperop_zero_of_two_le (by omega) 0)
  · obtain ⟨hpos, hp⟩ := isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 h1)
    rcases lt_or_eq_of_le (Order.one_le_iff_pos.2 hpos) with hgt1 | rfl
    · rw [ordinalHyperop_of_isAdditivePrincipal (by omega) 0 hgt1 hp]
      have hle1 : ∀ ξ < β, ordinalHyperop (m + 3) 0 ξ ≤ 1 := fun ξ hξ ↦ by
        rcases ih ξ hξ with h0' | h1'
        · exact h0'.le.trans zero_le_one
        · exact h1'.le
      have hord : ordLiminf β (ordinalHyperop (m + 3) 0) ≤ 1 :=
        (ordLiminf_le_ordLimsup hpos _).trans
          (ordLimsup_le_of_eventually hpos fun ξ _ hξ ↦ hle1 ξ hξ)
      exact eq_zero_or_eq_one_of_le_one hord
    · exact Or.inl (ordinalHyperop_one_right (by omega) 0)
  · rw [ordinalHyperop_succ_of_two_le_length (m + 2) 0 h2]
    rcases ih (cnfTail β) (cnfTail_lt_self h2) with hy0 | hy1
    · rw [hy0]
      exact Or.inr (ordinalHyperop_zero_of_two_le (by omega) _)
    · rw [hy1, ordinalHyperop_one_right (by omega)]
      exact ih (cnfHead β) (cnfHead_lt_self h2)

private theorem ordinalHyperop_zero_base_ap_and_add_one {n : ℕ} (hn : 3 ≤ n) (β : Ordinal.{u}) :
    (1 < β → Ordinal.IsPrincipal (· + ·) β → ordinalHyperop n 0 β = 0) ∧
      ordinalHyperop n 0 (β + 1) = if ordinalHyperop n 0 β = 0 then 1 else 0 := by
  refine WellFoundedLT.induction
    (motive := fun β ↦
      (1 < β → Ordinal.IsPrincipal (· + ·) β → ordinalHyperop n 0 β = 0) ∧
        ordinalHyperop n 0 (β + 1) = if ordinalHyperop n 0 β = 0 then 1 else 0)
    β fun β ih ↦ ?_
  have hap : 1 < β → Ordinal.IsPrincipal (· + ·) β → ordinalHyperop n 0 β = 0 := by
    intro h1 hp
    have hlim : Order.IsSuccLimit β := isSuccLimit_of_isPrincipal_add h1 hp
    rw [ordinalHyperop_of_isAdditivePrincipal (by omega) 0 h1 hp]
    refine nonpos_iff_eq_zero.1 (ordLiminf_le_of_cofinal fun δ hδ ↦ ?_)
    rcases ordinalHyperop_zero_base_lt_two hn δ with h0' | h1'
    · exact ⟨δ, ⟨le_rfl, hδ⟩, h0'.le⟩
    · have hsucc : δ + 1 < β := by
        simpa only [Order.succ_eq_add_one] using hlim.succ_lt hδ
      have h0'' : ordinalHyperop n 0 (δ + 1) = 0 := by
        rw [(ih δ hδ).2, ite_eq_right_iff.2 (by simp [h1'])]
      exact ⟨δ + 1, ⟨le_self_add, hsucc⟩, h0''.le⟩
  refine ⟨hap, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases Nat.lt_trichotomy (cnfExps β).length 1 with h0 | h1 | h2
  · have hβ0 : β = 0 := cnfExps_length_eq_zero_iff.1 (Nat.lt_one_iff.1 h0)
    subst hβ0
    rw [zero_add, ordinalHyperop_one_right (by omega),
      ordinalHyperop_zero_of_two_le (by omega), ite_eq_right_iff.2 (by simp)]
  · obtain ⟨hpos, hp⟩ := isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 h1)
    have hsucc : ordinalHyperop (m + 3) 0 (β + 1) = 1 := by
      rw [ordinalHyperop_succ_add_one_of_length_eq_one (m + 2) 0 h1]
      exact ordinalHyperop_zero_of_two_le (by omega) _
    have hβz : ordinalHyperop (m + 3) 0 β = 0 := by
      rcases lt_or_eq_of_le (Order.one_le_iff_pos.2 hpos) with hgt1 | rfl
      · exact hap hgt1 hp
      · exact ordinalHyperop_one_right (by omega) 0
    rw [hsucc, hβz]
    simp
  · have hhead_zero : ordinalHyperop (m + 3) 0 (cnfHead β) = 0 := by
      rcases eq_or_lt_of_le (one_le_cnfHead β) with hc | hc
      · rw [← hc]
        exact ordinalHyperop_one_right (by omega) 0
      · exact (ih (cnfHead β) (cnfHead_lt_self h2)).1 hc
          (cnfHead_def β ▸ isPrincipal_add_omega0_opow _)
    have htail_succ : ordinalHyperop (m + 3) 0 (cnfTail β + 1) =
        if ordinalHyperop (m + 3) 0 (cnfTail β) = 0 then 1 else 0 :=
      (ih (cnfTail β) (cnfTail_lt_self h2)).2
    rw [ordinalHyperop_succ_add_one_of_two_le_length (m + 2) 0 h2,
      ordinalHyperop_succ_of_two_le_length (m + 2) 0 h2, hhead_zero, htail_succ]
    rcases ordinalHyperop_zero_base_lt_two (by omega : 3 ≤ m + 3) (cnfTail β) with hy0 | hy1
    · rw [hy0, ordinalHyperop_zero_of_two_le (by omega : 2 ≤ m + 2)]
      simp [ordinalHyperop_one_right (by omega : 1 ≤ m + 2)]
    · rw [hy1, ite_eq_right_iff.2 (by simp), ordinalHyperop_zero_of_two_le (by omega),
        ordinalHyperop_one_right (by omega)]
      simp

/-- For `3 ≤ n`, `ordinalHyperop n 0 (β + 1)` alternates between `0` and `1` at every step. -/
theorem ordinalHyperop_zero_base_add_one {n : ℕ} (hn : 3 ≤ n) (β : Ordinal.{u}) :
    ordinalHyperop n 0 (β + 1) = if ordinalHyperop n 0 β = 0 then 1 else 0 :=
  (ordinalHyperop_zero_base_ap_and_add_one hn β).2

/-- For `3 ≤ n` and any additive principal ordinal `β > 1`, the `ordLiminf` continuation sets
`ordinalHyperop n 0 β = 0`. -/
theorem ordinalHyperop_zero_base_of_isAdditivePrincipal {n : ℕ} (hn : 3 ≤ n)
    {β : Ordinal.{u}} (h1 : 1 < β) (hp : Ordinal.IsPrincipal (· + ·) β) :
    ordinalHyperop n 0 β = 0 :=
  (ordinalHyperop_zero_base_ap_and_add_one hn β).1 h1 hp

/-- For `3 ≤ n` and any additive principal ordinal `β > 1`, the `β`-sequence `ordinalHyperop n 0`
oscillates cofinally between `0` and `1`, so `ordLiminf = 0`, `ordLimsup = 1`, and `HasOrdLimit`
fails. -/
theorem ordinalHyperop_zero_base_not_hasOrdLimit {n : ℕ} (hn : 3 ≤ n)
    {β : Ordinal.{u}} (h1 : 1 < β) (hp : Ordinal.IsPrincipal (· + ·) β) :
    ordLiminf β (ordinalHyperop n 0) = 0 ∧
      ordLimsup β (ordinalHyperop n 0) = 1 ∧
      ¬ HasOrdLimit β (ordinalHyperop n 0) := by
  have hlim : Order.IsSuccLimit β := isSuccLimit_of_isPrincipal_add h1 hp
  refine not_hasOrdLimit_of_cofinal_zero_one (zero_lt_one.trans h1) ?_ ?_
  · intro ξ _
    rcases ordinalHyperop_zero_base_lt_two hn ξ with h0 | h1'
    · exact h0.le.trans zero_le_one
    · exact h1'.le
  · intro δ hδ
    have hsucc : δ + 1 < β := by
      simpa only [Order.succ_eq_add_one] using hlim.succ_lt hδ
    rcases ordinalHyperop_zero_base_lt_two hn δ with h0 | h1'
    · refine ⟨⟨δ, ⟨le_rfl, hδ⟩, h0⟩, ⟨δ + 1, ⟨le_self_add, hsucc⟩, ?_⟩⟩
      rw [ordinalHyperop_zero_base_add_one hn δ, h0]
      simp
    · refine ⟨⟨δ + 1, ⟨le_self_add, hsucc⟩, ?_⟩, ⟨δ, ⟨le_rfl, hδ⟩, h1'⟩⟩
      rw [ordinalHyperop_zero_base_add_one hn δ, ite_eq_right_iff.2 (by simp [h1'])]

/-- For `2 ≤ n` and every ordinal `β`, `ordinalHyperop n 1 β = 1`. -/
theorem ordinalHyperop_one_base {n : ℕ} (hn : 2 ≤ n) (β : Ordinal.{u}) :
    ordinalHyperop n 1 β = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine WellFoundedLT.induction
    (motive := fun β ↦ ordinalHyperop (m + 2) 1 β = 1) β fun β ih ↦ ?_
  rcases Nat.lt_trichotomy (cnfExps β).length 1 with h0 | h1 | h2
  · have hβ0 : β = 0 := cnfExps_length_eq_zero_iff.1 (Nat.lt_one_iff.1 h0)
    subst hβ0
    exact ordinalHyperop_zero_of_two_le (by omega) 1
  · obtain ⟨hpos, hp⟩ := isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 h1)
    rcases lt_or_eq_of_le (Order.one_le_iff_pos.2 hpos) with hgt1 | rfl
    · rw [ordinalHyperop_of_isAdditivePrincipal (by omega) 1 hgt1 hp]
      exact ordLiminf_eq_of_eventually_eq ⟨0, hpos, fun ξ _ hξ ↦ ih ξ hξ⟩
    · exact ordinalHyperop_one_right (by omega) 1
  · rw [ordinalHyperop_succ_of_two_le_length (m + 1) 1 h2,
      ih (cnfHead β) (cnfHead_lt_self h2), ih (cnfTail β) (cnfTail_lt_self h2)]
    exact ordinalHyperop_one_right (by omega) 1

/-- For every `1 ≤ n`, every positive base `0 < α`, and every limit ordinal `β`, the sequence
`ordinalHyperop n α` has an ordinal limit at `β`. -/
theorem ordinalHyperop_hasOrdLimit_of_pos_base {n : ℕ} (hn : 1 ≤ n)
    {α : Ordinal.{u}} (hα : 0 < α) {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β) :
    HasOrdLimit β (ordinalHyperop n α) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hasOrdLimit_congr fun γ _ ↦ ordinalHyperop_one_eq_paperMul α γ]
    exact paperMul_hasOrdLimit α hlim
  · rcases eq_or_lt_of_le (Order.one_le_iff_pos.2 hα) with rfl | hgt1
    · rw [hasOrdLimit_congr fun γ _ ↦ ordinalHyperop_one_base hn2 γ]
      exact hasOrdLimit_of_eventually_eq ⟨0, hlim.pos, fun _ _ _ ↦ rfl⟩
    · exact hasOrdLimit_of_monotoneOn hlim.pos
        fun _ _ _ _ h ↦ (ordinalHyperop_strictMono n hgt1).monotone h

/-- For `n ≤ 2`, every base `α` (including `α = 0`), and every limit ordinal `β`, the sequence
`ordinalHyperop n α` has an ordinal limit at `β`. -/
theorem ordinalHyperop_hasOrdLimit_of_le_two {n : ℕ} (hn : n ≤ 2) (α : Ordinal.{u})
    {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β) :
    HasOrdLimit β (ordinalHyperop n α) := by
  rcases Nat.lt_or_eq_of_le hn with hn2 | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hn2) with hn1 | rfl
    · have hn0 : n = 0 := by omega
      subst hn0
      exact hasOrdLimit_of_monotoneOn hlim.pos
        fun _ _ _ _ h ↦ (isNormal_add_right α).strictMono.monotone h
    · rw [hasOrdLimit_congr fun γ _ ↦ ordinalHyperop_one_eq_paperMul α γ]
      exact paperMul_hasOrdLimit α hlim
  · rw [hasOrdLimit_congr fun γ _ ↦ ordinalHyperop_two_eq_paperOpow α γ]
    exact paperOpow_hasOrdLimit α hlim

/-! ### Right-associative distributive identities -/

/-- Right-associative fold of a binary operation `op` over a non-empty list, associating
`[x₁, x₂, ..., xₖ]` as `op x₁ (op x₂ (... xₖ))`. -/
def rightAssocFold {α : Type*} (op : α → α → α) : (l : List α) → l ≠ [] → α
  | [x], _ => x
  | x :: y :: rest, _ => op x (rightAssocFold op (y :: rest) (List.cons_ne_nil y rest))

/-- Evaluating `rightAssocFold` on a singleton list returns its sole element. -/
@[simp]
theorem rightAssocFold_singleton {α : Type*} (op : α → α → α) (x : α) (h : [x] ≠ []) :
    rightAssocFold op [x] h = x := by
  conv_lhs => unfold rightAssocFold

/-- Evaluating `rightAssocFold` on a list of length at least `2` associates to the right. -/
@[simp]
theorem rightAssocFold_cons_cons {α : Type*} (op : α → α → α) (x y : α) (rest : List α)
    (h : x :: y :: rest ≠ []) :
    rightAssocFold op (x :: y :: rest) h =
      op x (rightAssocFold op (y :: rest) (List.cons_ne_nil y rest)) := by
  conv_lhs => unfold rightAssocFold

/-- For all `n : ℕ` and `0 < b`, `natHyperop (n + 1) a b` distributes over `b = 1 + ⋯ + 1` as
the right-associative fold of `natHyperop n` over `b` copies of `natHyperop (n + 1) a 1`. -/
theorem natHyperop_succ_eq_rightAssocFold (n a : ℕ) {b : ℕ} (hb : 0 < b) :
    natHyperop (n + 1) a b =
      rightAssocFold (natHyperop n)
        (List.replicate b (natHyperop (n + 1) a 1))
        (by simp [hb.ne']) := by
  have h1 : natHyperop (n + 1) a 1 = a := by
    have h := natHyperop_rightId (n + 1) a
    rwa [ite_eq_right_iff.2 (by omega)] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have ih' := ih (Nat.succ_pos k)
    rw [natHyperop_succ_eq, ih']
    simp only [h1, List.replicate_succ, rightAssocFold_cons_cons]

/-- For all `n : ℕ` and every non-zero ordinal `β`, `ordinalHyperop (n + 1) α β` distributes over
the Cantor Normal Form `β = ω ^ β₁ + ⋯ + ω ^ βₖ` as the right-associative fold of
`ordinalHyperop n` applied to `[ordinalHyperop (n + 1) α (ω ^ β₁), ...]`. -/
theorem ordinalHyperop_succ_eq_rightAssocFold_cnf (n : ℕ) (α : Ordinal.{u})
    {β : Ordinal.{u}} (hβ : β ≠ 0) :
    ordinalHyperop (n + 1) α β =
      rightAssocFold (ordinalHyperop n)
        ((cnfExps β).map fun e ↦ ordinalHyperop (n + 1) α (ω ^ e))
        (by simp [cnfExps_eq_nil_iff, hβ]) := by
  refine WellFoundedLT.induction
    (motive := fun β ↦ (hβ : β ≠ 0) →
      ordinalHyperop (n + 1) α β =
        rightAssocFold (ordinalHyperop n)
          ((cnfExps β).map fun e ↦ ordinalHyperop (n + 1) α (ω ^ e))
          (by simp [cnfExps_eq_nil_iff, hβ]))
    β (fun β ih hβ ↦ ?_) hβ
  have hcases : cnfExps β = [] ∨ (∃ e₁, cnfExps β = [e₁]) ∨
      ∃ e₁ e₂ rest', cnfExps β = e₁ :: e₂ :: rest' := by
    cases cnfExps β with
    | nil => exact Or.inl rfl
    | cons e₁ r =>
      cases r with
      | nil => exact Or.inr (Or.inl ⟨e₁, rfl⟩)
      | cons e₂ rest' => exact Or.inr (Or.inr ⟨e₁, e₂, rest', rfl⟩)
  rcases hcases with hnil | ⟨e₁, hsingle⟩ | ⟨e₁, e₂, rest', hlist⟩
  · exact (hβ (cnfExps_eq_nil_iff.1 hnil)).elim
  · have hβ_eq : β = ω ^ e₁ := by
      rw [← sum_map_omega0_opow_cnfExps β, hsingle]
      simp
    simp only [hβ_eq, cnfExps_omega0_opow, List.map_cons, List.map_nil, rightAssocFold_singleton]
  · have hlen : 2 ≤ (cnfExps β).length := by
      simp [hlist]
    have hhead : cnfHead β = ω ^ e₁ := cnfHead_eq_of_cnfExps_eq_cons hlist
    have htail_sum : cnfTail β = ((e₂ :: rest').map (ω ^ ·)).sum :=
      cnfTail_eq_of_cnfExps_eq_cons hlist
    have htail_sorted : (e₂ :: rest').SortedGE := by
      have hs : (e₁ :: e₂ :: rest').SortedGE := hlist ▸ sortedGE_cnfExps β
      exact (List.sortedGE_cons.1 hs).2
    have htail_cnf : cnfExps (cnfTail β) = e₂ :: rest' :=
      (eq_cnfExps_of_isCNF (isCNF_iff.2 ⟨htail_sorted, htail_sum.symm⟩)).symm
    have htail_ne : cnfTail β ≠ 0 := (cnfTail_pos hlen).ne'
    have htail_lt : cnfTail β < β := cnfTail_lt_self hlen
    rw [ordinalHyperop_succ_of_two_le_length n α hlen, hhead, ih (cnfTail β) htail_lt htail_ne]
    simp only [hlist, htail_cnf, List.map_cons, rightAssocFold_cons_cons]

/-! ### Uniqueness of the recursive specification -/

/-- Uniqueness of the 0-indexed `ordinalHyperop` specification in terms of CNF length cases: any
operation family satisfying the base, identity, additive-principal `ordLiminf`, and head/tail
splitting clauses coincides with `ordinalHyperop` for all `n : ℕ`. -/
theorem eq_ordinalHyperop_of_spec {F : ℕ → Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (h0 : ∀ α β : Ordinal.{u}, F 0 α β = α + β)
    (h10 : ∀ α : Ordinal.{u}, F 1 α 0 = 0)
    (h20 : ∀ n : ℕ, 2 ≤ n → ∀ α : Ordinal.{u}, F n α 0 = 1)
    (hone : ∀ n : ℕ, 1 ≤ n → ∀ α : Ordinal.{u}, F n α 1 = α)
    (hlim : ∀ n : ℕ, 1 ≤ n → ∀ α β : Ordinal.{u},
      1 < β → (cnfExps β).length = 1 → F n α β = ordLiminf β (F n α))
    (hsplit : ∀ n : ℕ, 1 ≤ n → ∀ α β : Ordinal.{u},
      2 ≤ (cnfExps β).length →
      F n α β = F (n - 1) (F n α (cnfHead β)) (F n α (cnfTail β)))
    (n : ℕ) (α β : Ordinal.{u}) :
    F n α β = ordinalHyperop n α β := by
  induction n generalizing α β with
  | zero => exact (h0 α β).trans (ordinalHyperop_zero_index α β).symm
  | succ m ihm =>
    refine WellFoundedLT.induction
      (motive := fun β ↦ F (m + 1) α β = ordinalHyperop (m + 1) α β) β fun β ihβ ↦ ?_
    rcases Nat.lt_trichotomy (cnfExps β).length 1 with hlen0 | hlen1 | hlen2
    · have hβ0 : β = 0 := cnfExps_length_eq_zero_iff.1 (Nat.lt_one_iff.1 hlen0)
      subst hβ0
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact (h10 α).trans (ordinalHyperop_one_zero α).symm
      · exact (h20 (m + 1) (Nat.succ_le_succ hm) α).trans
          (ordinalHyperop_zero_of_two_le (Nat.succ_le_succ hm) α).symm
    · have hpos : 0 < β :=
        (isAdditivePrincipal_iff.1 (cnfExps_length_eq_one_iff.1 hlen1)).1
      rcases lt_or_eq_of_le (Order.one_le_iff_pos.2 hpos) with hgt1 | rfl
      · rw [hlim (m + 1) (Nat.succ_pos m) α β hgt1 hlen1,
          ordinalHyperop_of_length_eq_one (Nat.succ_pos m) α hgt1 hlen1,
          ordLiminf_congr fun γ hγ ↦ ihβ γ hγ]
      · exact (hone (m + 1) (Nat.succ_pos m) α).trans
          (ordinalHyperop_one_right (Nat.succ_pos m) α).symm
    · rw [hsplit (m + 1) (Nat.succ_pos m) α β hlen2,
        ordinalHyperop_of_two_le_length (Nat.succ_pos m) α hlen2, Nat.add_sub_cancel,
        ihβ (cnfHead β) (cnfHead_lt_self hlen2), ihβ (cnfTail β) (cnfTail_lt_self hlen2), ihm]

/-- Uniqueness of `ordinalHyperop` directly from Definition `\label{def:fold}`'s head/tail
clauses. -/
theorem eq_ordinalHyperop_of_fold_spec {F : ℕ → Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (h0 : ∀ α β : Ordinal.{u}, F 0 α β = α + β)
    (hz : ∀ n : ℕ, ∀ α : Ordinal.{u}, F (n + 1) α 0 = if n = 0 then 0 else 1)
    (hh1 : ∀ n : ℕ, ∀ α β : Ordinal.{u}, β ≠ 0 → cnfHead β = 1 →
      F (n + 1) α β = F n α (F (n + 1) α (cnfTail β)))
    (hhgt : ∀ n : ℕ, ∀ α β : Ordinal.{u}, β ≠ 0 → 1 < cnfHead β →
      F (n + 1) α β = F n (ordLiminf (cnfHead β) (F (n + 1) α)) (F (n + 1) α (cnfTail β)))
    (n : ℕ) (α β : Ordinal.{u}) :
    F n α β = ordinalHyperop n α β := by
  induction n generalizing α β with
  | zero => exact (h0 α β).trans (ordinalHyperop_zero_index α β).symm
  | succ m ihm =>
    rw [ordinalHyperop_succ_eq_fold, eq_fold_of_spec (hz m) (hh1 m) (hhgt m)]
    congr 1
    funext x y
    exact ihm x y

end Papers.arxiv_2508_13334
