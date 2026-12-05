module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibashis Guha, Anirban Majumdar, Prince
   Mathew, A. V. Sreejith, "Scalable Learning of One-Counter Automata via State-Merging
   Algorithms", arXiv:2509.05762, https://arxiv.org/abs/2509.05762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Shortlex

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Passive and Active Learning of One-Counter Automata

This module formalizes Section 2 of *Scalable Learning of One-Counter Automata via State-Merging
Algorithms* (`arXiv:2509.05762`):

- Counter signs (`counterSign`) and counter operations (`ZeroCounterOp`, `CounterOp`)
- Length-lexicographic ordering on words and pairs of words (`llex`, `pairLlex`) via
  `List.Shortlex`
- Prefix sets (`prefixes`) and consistent sample sets (`SampleSet`)
- Deterministic real-time one-counter automata (`DROCA`, Definition 1, `def:droca`)
- Visibly one-counter automata (`VOCA`, Definition 2, `defdroca`)

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_05762

open Cslib.Automata

/-! ## Counter Signs and Counter Operations -/

/-- The sign of a non-negative integer `d`, returning `0` if `d = 0` and `1` otherwise
(Section 2, `main.tex:240`). -/
def counterSign (d : ℕ) : Fin 2 :=
  if d = 0 then 0 else 1

@[simp]
theorem counterSign_zero : counterSign 0 = 0 := by rfl

theorem counterSign_of_pos {d : ℕ} (hd : 0 < d) : counterSign d = 1 := by
  simp [counterSign, Nat.ne_of_gt hd]

theorem counterSign_eq_zero_iff {d : ℕ} : counterSign d = 0 ↔ d = 0 := by
  unfold counterSign
  split_ifs with h
  · simp [h]
  · simp [h]

theorem counterSign_eq_one_iff {d : ℕ} : counterSign d = 1 ↔ 0 < d := by
  unfold counterSign
  split_ifs with h
  · simp [h]
  · simp [Nat.pos_of_ne_zero h]

/-- Counter operations allowed from counter value zero: `{0, +1}` (Definition 1, `def:droca`). -/
inductive ZeroCounterOp : Type
  /-- Leave the counter unchanged (`0`). -/
  | zero
  /-- Increment the counter (`+1`). -/
  | inc
  deriving DecidableEq, Repr

/-- Counter operations allowed from a positive counter value: `{-1, 0, +1}`
(Definition 1, `def:droca`). -/
inductive CounterOp : Type
  /-- Decrement the counter (`-1`). -/
  | dec
  /-- Leave the counter unchanged (`0`). -/
  | zero
  /-- Increment the counter (`+1`). -/
  | inc
  deriving DecidableEq, Repr

namespace ZeroCounterOp

/-- Integer counter-effect of a zero-level counter operation. -/
def toInt : ZeroCounterOp → ℤ
  | .zero => 0
  | .inc => 1

/-- Embed a zero-level counter operation `{0, +1}` into `{-1, 0, +1}`. -/
def toCounterOp : ZeroCounterOp → CounterOp
  | .zero => .zero
  | .inc => .inc

/-- Apply a zero-level counter operation to a natural number counter value. -/
def applyNat (n : ℕ) : ZeroCounterOp → ℕ
  | .zero => n
  | .inc => n + 1

@[simp]
theorem toInt_zero : ZeroCounterOp.zero.toInt = 0 := by rfl

@[simp]
theorem toInt_inc : ZeroCounterOp.inc.toInt = 1 := by rfl

@[simp]
theorem toCounterOp_zero : ZeroCounterOp.zero.toCounterOp = .zero := by rfl

@[simp]
theorem toCounterOp_inc : ZeroCounterOp.inc.toCounterOp = .inc := by rfl

@[simp]
theorem applyNat_zero (n : ℕ) : ZeroCounterOp.zero.applyNat n = n := by rfl

@[simp]
theorem applyNat_inc (n : ℕ) : ZeroCounterOp.inc.applyNat n = n + 1 := by rfl

theorem toInt_injective : Function.Injective ZeroCounterOp.toInt := by
  intro a b h
  cases a <;> cases b <;> simp_all [toInt]

theorem toCounterOp_injective : Function.Injective ZeroCounterOp.toCounterOp := by
  intro a b h
  cases a <;> cases b <;> simp_all [toCounterOp]

theorem applyNat_int_sub (n : ℕ) (op : ZeroCounterOp) :
    (op.applyNat n : ℤ) - (n : ℤ) = op.toInt := by
  cases op <;> simp [applyNat, toInt]

/-- Canonical equivalence `ZeroCounterOp ≃ Fin 2`. -/
def equivFin2 : ZeroCounterOp ≃ Fin 2 where
  toFun
    | .zero => 0
    | .inc => 1
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .inc
  left_inv a := by cases a <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl

instance instFintypeZeroCounterOp : Fintype ZeroCounterOp :=
  Fintype.ofEquiv (Fin 2) equivFin2.symm

instance instLinearOrderZeroCounterOp : LinearOrder ZeroCounterOp :=
  LinearOrder.lift' equivFin2 equivFin2.injective

end ZeroCounterOp

namespace CounterOp

/-- Integer counter-effect of a counter operation in `{-1, 0, +1}`. -/
def toInt : CounterOp → ℤ
  | .dec => -1
  | .zero => 0
  | .inc => 1

/-- Partial conversion from `{-1, 0, +1}` to `{0, +1}`. -/
def toZero? : CounterOp → Option ZeroCounterOp
  | .dec => none
  | .zero => some .zero
  | .inc => some .inc

/-- Apply a counter operation to a counter value, returning `none` if decrementing from `0`. -/
def applyChecked (n : ℕ) : CounterOp → Option ℕ
  | .dec => if n = 0 then none else some (n - 1)
  | .zero => some n
  | .inc => some (n + 1)

/-- Apply a counter operation to a positive counter value `n` (totalized by `ℕ` subtraction at
`0`). -/
def applyPos (n : ℕ) : CounterOp → ℕ
  | .dec => n - 1
  | .zero => n
  | .inc => n + 1

@[simp]
theorem toInt_dec : CounterOp.dec.toInt = -1 := by rfl

@[simp]
theorem toInt_zero : CounterOp.zero.toInt = 0 := by rfl

@[simp]
theorem toInt_inc : CounterOp.inc.toInt = 1 := by rfl

@[simp]
theorem applyPos_dec (n : ℕ) : CounterOp.dec.applyPos n = n - 1 := by rfl

@[simp]
theorem applyPos_zero (n : ℕ) : CounterOp.zero.applyPos n = n := by rfl

@[simp]
theorem applyPos_inc (n : ℕ) : CounterOp.inc.applyPos n = n + 1 := by rfl

@[simp]
theorem applyChecked_dec (n : ℕ) :
    CounterOp.dec.applyChecked n = if n = 0 then none else some (n - 1) := by rfl

@[simp]
theorem applyChecked_zero (n : ℕ) : CounterOp.zero.applyChecked n = some n := by rfl

@[simp]
theorem applyChecked_inc (n : ℕ) : CounterOp.inc.applyChecked n = some (n + 1) := by rfl

@[simp]
theorem toInt_ofZero (op : ZeroCounterOp) : op.toCounterOp.toInt = op.toInt := by
  cases op <;> rfl

@[simp]
theorem toZero?_ofZero (op : ZeroCounterOp) : op.toCounterOp.toZero? = some op := by
  cases op <;> rfl

theorem toInt_injective : Function.Injective CounterOp.toInt := by
  intro a b h
  cases a <;> cases b <;> simp_all [toInt]

theorem applyChecked_ofZero (n : ℕ) (op : ZeroCounterOp) :
    op.toCounterOp.applyChecked n = some (op.applyNat n) := by
  cases op <;> rfl

theorem applyChecked_of_pos {n : ℕ} (hn : 0 < n) (op : CounterOp) :
    op.applyChecked n = some (op.applyPos n) := by
  cases op <;> simp [applyChecked, applyPos, Nat.ne_of_gt hn]

theorem applyPos_int_sub {n : ℕ} (hn : 0 < n) (op : CounterOp) :
    (op.applyPos n : ℤ) - (n : ℤ) = op.toInt := by
  cases op
  · simp only [applyPos, toInt]
    omega
  · simp [applyPos, toInt]
  · simp [applyPos, toInt]

theorem applyChecked_int_sub {n m : ℕ} {op : CounterOp}
    (h : op.applyChecked n = some m) :
    (m : ℤ) - (n : ℤ) = op.toInt := by
  cases op
  · by_cases hn : n = 0
    · simp [applyChecked, hn] at h
    · simp only [applyChecked, hn, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [toInt]
      omega
  · simp only [applyChecked, Option.some.injEq] at h
    subst h
    simp [toInt]
  · simp only [applyChecked, Option.some.injEq] at h
    subst h
    simp [toInt]

/-- Canonical equivalence `CounterOp ≃ Fin 3`. -/
def equivFin3 : CounterOp ≃ Fin 3 where
  toFun
    | .dec => 0
    | .zero => 1
    | .inc => 2
  invFun
    | ⟨0, _⟩ => .dec
    | ⟨1, _⟩ => .zero
    | ⟨2, _⟩ => .inc
  left_inv a := by cases a <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

instance instFintypeCounterOp : Fintype CounterOp :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

instance instLinearOrderCounterOp : LinearOrder CounterOp :=
  LinearOrder.lift' equivFin3 equivFin3.injective

end CounterOp

/-! ## Length-Lexicographic Order on Words and Pairs of Words -/

/-- The length-lexicographic order `<_llex` on words over an ordered alphabet
(Section 2, `main.tex:245-249`), reusing `List.Shortlex`. -/
abbrev llex {α : Type*} [LT α] : List α → List α → Prop :=
  List.Shortlex (· < ·)

/-- The length-lexicographic order `<_llex` extended lexicographically to pairs of words
(Section 2, `main.tex:249`). -/
abbrev pairLlex {α : Type*} [LT α] : List α × List α → List α × List α → Prop :=
  Prod.Lex llex llex

private theorem list_lex_iff_factor {α : Type*} [LinearOrder α] :
    ∀ {u v : List α}, u.length = v.length →
      (List.Lex (· < ·) u v ↔
        ∃ x y z : List α, ∃ σ₁ σ₂ : α,
          u = x ++ σ₁ :: y ∧ v = x ++ σ₂ :: z ∧ σ₁ < σ₂)
  | [], [], _ => by
      constructor
      · intro h; cases h
      · rintro ⟨x, y, z, σ₁, σ₂, hu, _, _⟩
        cases x <;> simp at hu
  | a :: u, b :: v, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      constructor
      · intro h
        cases h with
        | rel hab => exact ⟨[], u, v, a, b, rfl, rfl, hab⟩
        | cons htail =>
            obtain ⟨x, y, z, σ₁, σ₂, hu, hv, hlt⟩ := (list_lex_iff_factor hlen).mp htail
            exact ⟨a :: x, y, z, σ₁, σ₂, by simp [hu], by simp [hv], hlt⟩
      · rintro ⟨x, y, z, σ₁, σ₂, hu, hv, hlt⟩
        cases x with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hu hv
            rcases hu with ⟨rfl, rfl⟩
            rcases hv with ⟨rfl, rfl⟩
            exact List.Lex.rel hlt
        | cons c xs =>
            simp only [List.cons_append, List.cons.injEq] at hu hv
            rcases hu with ⟨rfl, rfl⟩
            rcases hv with ⟨rfl, rfl⟩
            exact List.Lex.cons ((list_lex_iff_factor hlen).mpr ⟨xs, y, z, σ₁, σ₂, rfl, rfl, hlt⟩)

/-- Characterization of `llex` matching the inductive factor definition in Section 2
(`main.tex:247`). -/
theorem llex_iff_factor {α : Type*} [LinearOrder α] (u v : List α) :
    llex u v ↔
      u.length < v.length ∨
        (u.length = v.length ∧
          ∃ x y z : List α, ∃ σ₁ σ₂ : α,
            u = x ++ σ₁ :: y ∧ v = x ++ σ₂ :: z ∧ σ₁ < σ₂) := by
  unfold llex
  rw [List.shortlex_def]
  constructor
  · rintro (hlt | ⟨heq, hlex⟩)
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, (list_lex_iff_factor heq).mp hlex⟩
  · rintro (hlt | ⟨heq, hfac⟩)
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, (list_lex_iff_factor heq).mpr hfac⟩

private theorem list_lex_trans {α : Type*} [LinearOrder α] {u v w : List α}
    (h₁ : List.Lex (· < ·) u v) (h₂ : List.Lex (· < ·) v w) : List.Lex (· < ·) u w := by
  induction h₁ generalizing w with
  | nil =>
      cases h₂ with
      | cons _ => exact List.Lex.nil
      | rel _ => exact List.Lex.nil
  | rel hab =>
      cases h₂ with
      | cons _ => exact List.Lex.rel hab
      | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
  | cons _ ih =>
      cases h₂ with
      | cons htail => exact List.Lex.cons (ih htail)
      | rel hbc => exact List.Lex.rel hbc

theorem llex_irrefl {α : Type*} [LinearOrder α] (u : List α) : ¬ llex u u :=
  asymm_of (llex (α := α)) (a := u) (b := u) |> fun h hu => h hu hu

theorem llex_trans {α : Type*} [LinearOrder α] {u v w : List α}
    (h₁ : llex u v) (h₂ : llex v w) : llex u w := by
  rcases List.shortlex_def.mp h₁ with hlt₁ | ⟨heq₁, hlex₁⟩
  · rcases List.shortlex_def.mp h₂ with hlt₂ | ⟨heq₂, _⟩
    · exact List.Shortlex.of_length_lt (lt_trans hlt₁ hlt₂)
    · exact List.Shortlex.of_length_lt (heq₂ ▸ hlt₁)
  · rcases List.shortlex_def.mp h₂ with hlt₂ | ⟨heq₂, hlex₂⟩
    · exact List.Shortlex.of_length_lt (heq₁.symm ▸ hlt₂)
    · exact List.Shortlex.of_lex (heq₁.trans heq₂) (list_lex_trans hlex₁ hlex₂)

theorem llex_total {α : Type*} [LinearOrder α] (u v : List α) :
    llex u v ∨ u = v ∨ llex v u :=
  trichotomous_of (llex (α := α)) u v

/-- On any finite linearly ordered alphabet, `llex` is well-founded (Section 2, `main.tex:249`). -/
theorem llex_wf {α : Type*} [LinearOrder α] [Finite α] :
    WellFounded (llex (α := α)) :=
  List.Shortlex.wf (Finite.wellFounded_of_trans_of_irrefl (· < ·))

theorem pairLlex_irrefl {α : Type*} [LinearOrder α] (p : List α × List α) : ¬ pairLlex p p := by
  intro h
  cases h with
  | left _ _ h₁ => exact llex_irrefl _ h₁
  | right _ h₂ => exact llex_irrefl _ h₂

theorem pairLlex_trans {α : Type*} [LinearOrder α] {p q r : List α × List α}
    (h₁ : pairLlex p q) (h₂ : pairLlex q r) : pairLlex p r := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  rcases r with ⟨r₁, r₂⟩
  cases h₁ with
  | left _ _ hpq =>
      cases h₂ with
      | left _ _ hqr => exact Prod.Lex.left _ _ (llex_trans hpq hqr)
      | right _ _ => exact Prod.Lex.left _ _ hpq
  | right _ hpq =>
      cases h₂ with
      | left _ _ hqr => exact Prod.Lex.left _ _ hqr
      | right _ hqr => exact Prod.Lex.right _ (llex_trans hpq hqr)

theorem pairLlex_total {α : Type*} [LinearOrder α] (p q : List α × List α) :
    pairLlex p q ∨ p = q ∨ pairLlex q p := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  rcases llex_total p₁ q₁ with h | rfl | h
  · exact Or.inl (Prod.Lex.left _ _ h)
  · rcases llex_total p₂ q₂ with h₂ | rfl | h₂
    · exact Or.inl (Prod.Lex.right _ h₂)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Prod.Lex.right _ h₂))
  · exact Or.inr (Or.inr (Prod.Lex.left _ _ h))

/-- On any finite linearly ordered alphabet, `pairLlex` is well-founded
(Section 2, `main.tex:249`). -/
theorem pairLlex_wf {α : Type*} [LinearOrder α] [Finite α] :
    WellFounded (pairLlex (α := α)) :=
  WellFounded.prod_lex llex_wf llex_wf

/-- Decidable Boolean comparison implementing `llex`. -/
def llexBool {α : Type*} [LinearOrder α] (u v : List α) : Bool :=
  decide (u.length < v.length) ||
    (decide (u.length = v.length) && go u v)
where
  go : List α → List α → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | a :: xs, b :: ys => decide (a < b) || (decide (a = b) && go xs ys)

private theorem llexBool_go_iff {α : Type*} [LinearOrder α] :
    ∀ u v : List α, llexBool.go u v = true ↔ List.Lex (· < ·) u v
  | [], [] => by simp [llexBool.go]
  | [], b :: ys => by simp [llexBool.go]
  | a :: xs, [] => by simp [llexBool.go]
  | a :: xs, b :: ys => by
      simp only [llexBool.go, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        llexBool_go_iff xs ys]
      constructor
      · rintro (hab | ⟨rfl, htail⟩)
        · exact List.Lex.rel hab
        · exact List.Lex.cons htail
      · intro h
        cases h with
        | rel hab => exact Or.inl hab
        | cons htail => exact Or.inr ⟨rfl, htail⟩

theorem llexBool_eq_true_iff {α : Type*} [LinearOrder α] (u v : List α) :
    llexBool u v = true ↔ llex u v := by
  simp only [llexBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    llexBool_go_iff, List.shortlex_def]

instance instDecidableRelLlex {α : Type*} [LinearOrder α] :
    DecidableRel (llex (α := α)) :=
  fun u v => decidable_of_iff (llexBool u v = true) (llexBool_eq_true_iff u v)

/-- Decidable `≤` relation for `pairLlex` used to sort pairs of prefixes in RPNI. -/
def pairLlexLE {α : Type*} [LT α] (p q : List α × List α) : Prop :=
  pairLlex p q ∨ p = q

instance instDecidableRelPairLlex {α : Type*} [LinearOrder α] :
    DecidableRel (pairLlex (α := α)) :=
  fun p q =>
    decidable_of_iff (llex p.1 q.1 ∨ (p.1 = q.1 ∧ llex p.2 q.2)) Prod.lex_def.symm

instance instDecidableRelPairLlexLE {α : Type*} [LinearOrder α] :
    DecidableRel (pairLlexLE (α := α)) :=
  fun p q => inferInstanceAs (Decidable (pairLlex p q ∨ p = q))

theorem pairLlexLE_refl {α : Type*} [LT α] (p : List α × List α) : pairLlexLE p p :=
  Or.inr rfl

theorem pairLlexLE_trans {α : Type*} [LinearOrder α] {p q r : List α × List α}
    (h₁ : pairLlexLE p q) (h₂ : pairLlexLE q r) : pairLlexLE p r := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (pairLlex_trans h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

theorem pairLlexLE_antisymm {α : Type*} [LinearOrder α] {p q : List α × List α}
    (h₁ : pairLlexLE p q) (h₂ : pairLlexLE q p) : p = q := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact (pairLlex_irrefl p (pairLlex_trans h₁ h₂)).elim
    · rfl
  · rfl

theorem pairLlexLE_total {α : Type*} [LinearOrder α] (p q : List α × List α) :
    pairLlexLE p q ∨ pairLlexLE q p := by
  rcases pairLlex_total p q with h | rfl | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl h)

/-! ## Prefixes and Sample Sets -/

/-- Finite set of all prefixes of a single word `w`. -/
def wordPrefixes {α : Type*} [DecidableEq α] (w : List α) : Finset (List α) :=
  w.inits.toFinset

theorem mem_wordPrefixes {α : Type*} [DecidableEq α] {u w : List α} :
    u ∈ wordPrefixes w ↔ u <+: w := by
  simp [wordPrefixes, List.mem_inits]

/-- Finite prefix closure `Pref(W)` of a finite set of words `W` (Section 2, `main.tex:243`). -/
def prefixes {α : Type*} [DecidableEq α] (W : Finset (List α)) : Finset (List α) :=
  W.biUnion wordPrefixes

theorem mem_prefixes {α : Type*} [DecidableEq α] {W : Finset (List α)} {u : List α} :
    u ∈ prefixes W ↔ ∃ w ∈ W, u <+: w := by
  simp [prefixes, mem_wordPrefixes]

theorem subset_prefixes {α : Type*} [DecidableEq α] (W : Finset (List α)) :
    W ⊆ prefixes W := by
  intro w hw
  exact mem_prefixes.mpr ⟨w, hw, List.prefix_rfl⟩

theorem prefixes_prefix_closed {α : Type*} [DecidableEq α] {W : Finset (List α)}
    {u v : List α} (hv : v ∈ prefixes W) (huv : u <+: v) :
    u ∈ prefixes W := by
  obtain ⟨w, hw, hvw⟩ := mem_prefixes.mp hv
  exact mem_prefixes.mpr ⟨w, hw, huv.trans hvw⟩

theorem nil_mem_prefixes {α : Type*} [DecidableEq α] {W : Finset (List α)}
    (hW : W.Nonempty) : ([] : List α) ∈ prefixes W := by
  obtain ⟨w, hw⟩ := hW
  exact mem_prefixes.mpr ⟨w, hw, List.nil_prefix⟩

theorem prefixes_mono {α : Type*} [DecidableEq α] {W₁ W₂ : Finset (List α)}
    (h : W₁ ⊆ W₂) : prefixes W₁ ⊆ prefixes W₂ := by
  intro u hu
  obtain ⟨w, hw, huw⟩ := mem_prefixes.mp hu
  exact mem_prefixes.mpr ⟨w, h hw, huw⟩

theorem prefixes_union {α : Type*} [DecidableEq α] (W₁ W₂ : Finset (List α)) :
    prefixes (W₁ ∪ W₂) = prefixes W₁ ∪ prefixes W₂ := by
  ext u
  simp only [mem_prefixes, Finset.mem_union]
  constructor
  · rintro ⟨w, hw | hw, huw⟩
    · exact Or.inl ⟨w, hw, huw⟩
    · exact Or.inr ⟨w, hw, huw⟩
  · rintro (⟨w, hw, huw⟩ | ⟨w, hw, huw⟩)
    · exact ⟨w, Or.inl hw, huw⟩
    · exact ⟨w, Or.inr hw, huw⟩

/-- A finite sample set `S = (S_+, S_-)` of positive and negative words over an alphabet `α`
(Section 2.1, `main.tex:303`). -/
@[ext]
structure SampleSet (α : Type*) where
  /-- Positive (accepting) sample words `S_+`. -/
  pos : Finset (List α)
  /-- Negative (rejecting) sample words `S_-`. -/
  neg : Finset (List α)

namespace SampleSet

/-- The combined finite set of all sample words `S_+ ∪ S_-`. -/
def all {α : Type*} [DecidableEq α] (S : SampleSet α) : Finset (List α) :=
  S.pos ∪ S.neg

/-- A sample set is consistent if `S_+` and `S_-` are disjoint (Section 2.1, `main.tex:304`). -/
def IsConsistent {α : Type*} (S : SampleSet α) : Prop :=
  Disjoint S.pos S.neg

theorem mem_all {α : Type*} [DecidableEq α] {S : SampleSet α} {w : List α} :
    w ∈ S.all ↔ w ∈ S.pos ∨ w ∈ S.neg :=
  Finset.mem_union

theorem isConsistent_iff {α : Type*} {S : SampleSet α} :
    S.IsConsistent ↔ ∀ w, w ∈ S.pos → w ∉ S.neg :=
  Finset.disjoint_left

end SampleSet

/-! ## Deterministic Real-Time One-Counter Automata (DROCA) -/

/-- A deterministic real-time one-counter automaton (DROCA) `A = (Q, α, q_0, δ_0, δ_1, F)`
(Definition 1, `def:droca`, `main.tex:263-266`).

Transitions at counter value `0` use `delta0` with counter updates in `{0, +1}`, and transitions
at positive counter values use `delta1` with counter updates in `{-1, 0, +1}`, ensuring the
counter always remains non-negative and every word has a unique run. -/
@[ext]
structure DROCA (Q : Type*) (α : Type*) where
  /-- Initial state `q_0 ∈ Q`. -/
  start : Q
  /-- Transition function at counter value zero: `δ_0 : Q × α → Q × {0, +1}`. -/
  delta0 : Q → α → Q × ZeroCounterOp
  /-- Transition function at positive counter values: `δ_1 : Q × α → Q × {-1, 0, +1}`. -/
  delta1 : Q → α → Q × CounterOp
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q

namespace DROCA

variable {Q Q' α : Type*}

/-- Single-step configuration transition `(p, n) --a--> (q, n + e)` of a DROCA
(`main.tex:268`). -/
def stepConfig (A : DROCA Q α) (cfg : Q × ℕ) (a : α) : Q × ℕ :=
  if cfg.2 = 0 then
    let res := A.delta0 cfg.1 a
    (res.1, res.2.applyNat 0)
  else
    let res := A.delta1 cfg.1 a
    (res.1, res.2.applyPos cfg.2)

/-- Run a DROCA from a configuration `cfg` on a word `w` (`main.tex:269`). -/
def runFrom (A : DROCA Q α) : Q × ℕ → List α → Q × ℕ
  | cfg, [] => cfg
  | cfg, a :: w => A.runFrom (A.stepConfig cfg a) w

/-- Run a DROCA from its initial configuration `(q_0, 0)` on a word `w`. -/
def run (A : DROCA Q α) (w : List α) : Q × ℕ :=
  A.runFrom (A.start, 0) w

/-- State `A(w)` reached by a DROCA after reading `w` (`main.tex:274`). -/
def evalState (A : DROCA Q α) (w : List α) : Q :=
  (A.run w).1

/-- Counter-effect `ce_A(w)` reached by a DROCA after reading `w` (`main.tex:269`). -/
def ce (A : DROCA Q α) (w : List α) : ℕ :=
  (A.run w).2

/-- Acceptance predicate of a DROCA: `w` is accepted iff `A(w) ∈ F` (`main.tex:271`). -/
def Accepts (A : DROCA Q α) (w : List α) : Prop :=
  A.evalState w ∈ A.accept

/-- Characterization of DROCA acceptance. -/
theorem accepts_iff (A : DROCA Q α) (w : List α) :
    A.Accepts w ↔ A.evalState w ∈ A.accept := by rfl

/-- Characterization of `evalState` as the first projection of `run`. -/
theorem evalState_eq_fst (A : DROCA Q α) (w : List α) :
    A.evalState w = (A.run w).1 := by rfl

/-- Characterization of `ce` as the second projection of `run`. -/
theorem ce_eq_snd (A : DROCA Q α) (w : List α) :
    A.ce w = (A.run w).2 := by rfl

/-- Pair decomposition of `run` into `evalState` and `ce`. -/
theorem run_eq_pair (A : DROCA Q α) (w : List α) :
    A.run w = (A.evalState w, A.ce w) := by rfl

instance instAcceptorDROCA : Acceptor (DROCA Q α) α where
  Accepts := DROCA.Accepts

@[simp]
theorem runFrom_nil (A : DROCA Q α) (cfg : Q × ℕ) : A.runFrom cfg [] = cfg := by rfl

@[simp]
theorem runFrom_cons (A : DROCA Q α) (cfg : Q × ℕ) (a : α) (w : List α) :
    A.runFrom cfg (a :: w) = A.runFrom (A.stepConfig cfg a) w := by rfl

@[simp]
theorem run_nil (A : DROCA Q α) : A.run [] = (A.start, 0) := by rfl

/-- Characterization of `DROCA.run` in terms of `runFrom`. -/
theorem run_eq_runFrom (A : DROCA Q α) (w : List α) :
    A.run w = A.runFrom (A.start, 0) w := by rfl

@[simp]
theorem evalState_nil (A : DROCA Q α) : A.evalState [] = A.start := by rfl

@[simp]
theorem ce_nil (A : DROCA Q α) : A.ce [] = 0 := by rfl

theorem runFrom_append (A : DROCA Q α) (cfg : Q × ℕ) (u v : List α) :
    A.runFrom cfg (u ++ v) = A.runFrom (A.runFrom cfg u) v := by
  induction u generalizing cfg with
  | nil => rfl
  | cons a u ih => exact ih (A.stepConfig cfg a)

theorem run_append (A : DROCA Q α) (u v : List α) :
    A.run (u ++ v) = A.runFrom (A.run u) v :=
  A.runFrom_append (A.start, 0) u v

theorem run_append_singleton (A : DROCA Q α) (u : List α) (a : α) :
    A.run (u ++ [a]) = A.stepConfig (A.run u) a := by
  rw [run_append]
  rfl

theorem stepConfig_zero (A : DROCA Q α) (q : Q) (a : α) :
    A.stepConfig (q, 0) a = ((A.delta0 q a).1, (A.delta0 q a).2.applyNat 0) := by
  simp [stepConfig]

theorem stepConfig_pos (A : DROCA Q α) {q : Q} {n : ℕ} (hn : 0 < n) (a : α) :
    A.stepConfig (q, n) a = ((A.delta1 q a).1, (A.delta1 q a).2.applyPos n) := by
  simp [stepConfig, Nat.ne_of_gt hn]

theorem run_append_singleton_zero (A : DROCA Q α) {u : List α} (hu : A.ce u = 0) (a : α) :
    A.run (u ++ [a]) =
      ((A.delta0 (A.evalState u) a).1, (A.delta0 (A.evalState u) a).2.applyNat 0) := by
  rw [run_append_singleton]
  change A.stepConfig (A.evalState u, A.ce u) a = _
  rw [hu]
  exact A.stepConfig_zero _ a

theorem run_append_singleton_pos (A : DROCA Q α) {u : List α} (hu : 0 < A.ce u) (a : α) :
    A.run (u ++ [a]) =
      ((A.delta1 (A.evalState u) a).1, (A.delta1 (A.evalState u) a).2.applyPos (A.ce u)) := by
  rw [run_append_singleton]
  change A.stepConfig (A.evalState u, A.ce u) a = _
  exact A.stepConfig_pos hu a

theorem ce_append_singleton_zero_diff (A : DROCA Q α) {u : List α} (hu : A.ce u = 0) (a : α) :
    (A.ce (u ++ [a]) : ℤ) - (A.ce u : ℤ) = (A.delta0 (A.evalState u) a).2.toInt := by
  unfold ce at hu ⊢
  rw [A.run_append_singleton_zero hu a, hu]
  exact (A.delta0 (A.evalState u) a).2.applyNat_int_sub 0

theorem ce_append_singleton_pos_diff (A : DROCA Q α) {u : List α} (hu : 0 < A.ce u) (a : α) :
    (A.ce (u ++ [a]) : ℤ) - (A.ce u : ℤ) = (A.delta1 (A.evalState u) a).2.toInt := by
  unfold ce
  rw [A.run_append_singleton_pos hu a]
  exact (A.delta1 (A.evalState u) a).2.applyPos_int_sub hu

/-- Two DROCAs are language-equivalent if they recognize the same language (`main.tex:275`). -/
def LanguageEquiv (A : DROCA Q α) (B : DROCA Q' α) : Prop :=
  Acceptor.language A = Acceptor.language B

/-- Pointwise characterization of DROCA language equivalence. -/
theorem languageEquiv_iff (A : DROCA Q α) (B : DROCA Q' α) :
    A.LanguageEquiv B ↔ ∀ w : List α, A.Accepts w ↔ B.Accepts w := by
  constructor
  · intro h w
    rw [LanguageEquiv] at h
    have hw : w ∈ Acceptor.language A ↔ w ∈ Acceptor.language B := by rw [h]
    exact hw
  · intro h
    unfold LanguageEquiv
    ext w
    exact h w

/-- Two DROCAs are counter-synchronous if `ce_A(w) = ce_B(w)` for all words `w`
(`main.tex:276`). -/
def CounterSynchronous (A : DROCA Q α) (B : DROCA Q' α) : Prop :=
  ∀ w : List α, A.ce w = B.ce w

/-- Pointwise characterization of counter-synchrony. -/
theorem counterSynchronous_iff (A : DROCA Q α) (B : DROCA Q' α) :
    A.CounterSynchronous B ↔ ∀ w : List α, A.ce w = B.ce w := by rfl

/-- A DROCA is consistent with `(S, ce)` if it accepts `S.pos`, rejects `S.neg`, and matches
`ce` on every prefix in `Pref(S)` (Section 3, `main.tex:352-353`). -/
def ConsistentWith [DecidableEq α] (A : DROCA Q α) (S : SampleSet α) (ce : List α → ℕ) : Prop :=
  (∀ w ∈ S.pos, A.Accepts w) ∧
  (∀ w ∈ S.neg, ¬ A.Accepts w) ∧
  (∀ w ∈ prefixes S.all, A.ce w = ce w)

/-- Characterization of DROCA consistency with `(S, ce)`. -/
theorem consistentWith_iff [DecidableEq α] (A : DROCA Q α) (S : SampleSet α) (ce : List α → ℕ) :
    A.ConsistentWith S ce ↔
      (∀ w ∈ S.pos, A.Accepts w) ∧
      (∀ w ∈ S.neg, ¬ A.Accepts w) ∧
      (∀ w ∈ prefixes S.all, A.ce w = ce w) := by rfl

end DROCA

/-! ## Visibly One-Counter Automata (VOCA) -/

/-- Classification of input symbols of a visibly one-counter automaton into call (`+1`),
return (`-1`), and internal (`0`) symbols (Section 2, `main.tex:278-298`). -/
inductive VisiblyKind : Type
  /-- Call symbol (`Σ_call`, counter effect `+1`). -/
  | call
  /-- Return symbol (`Σ_ret`, counter effect `-1`). -/
  | ret
  /-- Internal symbol (`Σ_int`, counter effect `0`). -/
  | int
  deriving DecidableEq, Repr

/-- The fixed counter operation determined by a visibly alphabet partition
(`main.tex:293-297`). -/
def visiblyDelta {α : Type*} (kind : α → VisiblyKind) (a : α) : CounterOp :=
  match kind a with
  | .call => .inc
  | .ret => .dec
  | .int => .zero

/-- `visiblyDelta` on a call symbol is `.inc`. -/
theorem visiblyDelta_of_call {α : Type*} {kind : α → VisiblyKind} {a : α}
    (h : kind a = .call) : visiblyDelta kind a = .inc := by
  simp [visiblyDelta, h]

/-- `visiblyDelta` on a return symbol is `.dec`. -/
theorem visiblyDelta_of_ret {α : Type*} {kind : α → VisiblyKind} {a : α}
    (h : kind a = .ret) : visiblyDelta kind a = .dec := by
  simp [visiblyDelta, h]

/-- `visiblyDelta` on an internal symbol is `.zero`. -/
theorem visiblyDelta_of_int {α : Type*} {kind : α → VisiblyKind} {a : α}
    (h : kind a = .int) : visiblyDelta kind a = .zero := by
  simp [visiblyDelta, h]

/-- Visibly counter-effect accumulated from an initial counter value `n`, returning `none` if
the counter would drop below `0` at any step (`main.tex:298`). -/
def visiblyCounterFrom {α : Type*} (kind : α → VisiblyKind) : ℕ → List α → Option ℕ
  | n, [] => some n
  | n, a :: w => ((visiblyDelta kind a).applyChecked n).bind fun n' ↦ visiblyCounterFrom kind n' w

/-- Visibly counter-effect of a word `w` starting from `0`, or `none` if `w` has no valid run
(`main.tex:298`). -/
def visiblyCounter {α : Type*} (kind : α → VisiblyKind) (w : List α) : Option ℕ :=
  visiblyCounterFrom kind 0 w

/-- A word has a valid counter trajectory under a visibly partition iff every prefix keeps the
counter non-negative. -/
def IsVisiblyValid {α : Type*} (kind : α → VisiblyKind) (w : List α) : Prop :=
  (visiblyCounter kind w).isSome

@[simp]
theorem visiblyCounterFrom_nil {α : Type*} (kind : α → VisiblyKind) (n : ℕ) :
    visiblyCounterFrom kind n [] = some n := by rfl

@[simp]
theorem visiblyCounterFrom_cons {α : Type*} (kind : α → VisiblyKind) (n : ℕ) (a : α)
    (w : List α) :
    visiblyCounterFrom kind n (a :: w) =
      ((visiblyDelta kind a).applyChecked n).bind fun n' ↦ visiblyCounterFrom kind n' w := by rfl

@[simp]
theorem visiblyCounter_nil {α : Type*} (kind : α → VisiblyKind) :
    visiblyCounter kind [] = some 0 := by rfl

/-- Characterization of `visiblyCounter` in terms of `visiblyCounterFrom`. -/
theorem visiblyCounter_eq_from {α : Type*} (kind : α → VisiblyKind) (w : List α) :
    visiblyCounter kind w = visiblyCounterFrom kind 0 w := by rfl

theorem visiblyCounterFrom_append {α : Type*} (kind : α → VisiblyKind) (n : ℕ)
    (u v : List α) :
    visiblyCounterFrom kind n (u ++ v) =
      (visiblyCounterFrom kind n u).bind fun m ↦ visiblyCounterFrom kind m v := by
  induction u generalizing n with
  | nil => rfl
  | cons a u ih =>
      simp only [List.cons_append, visiblyCounterFrom]
      cases h : (visiblyDelta kind a).applyChecked n with
      | none => rfl
      | some n' => exact ih n'

theorem visiblyCounter_append_singleton {α : Type*} (kind : α → VisiblyKind)
    (u : List α) (a : α) :
    visiblyCounter kind (u ++ [a]) =
      (visiblyCounter kind u).bind fun m ↦ (visiblyDelta kind a).applyChecked m := by
  unfold visiblyCounter
  rw [visiblyCounterFrom_append]
  cases visiblyCounterFrom kind 0 u with
  | none => rfl
  | some m =>
      simp only [Option.bind_some, visiblyCounterFrom]
      cases (visiblyDelta kind a).applyChecked m <;> rfl

theorem visiblyCounter_prefix_valid {α : Type*} (kind : α → VisiblyKind) {u v : List α}
    (huv : u <+: v) (hv : IsVisiblyValid kind v) : IsVisiblyValid kind u := by
  obtain ⟨t, rfl⟩ := huv
  unfold IsVisiblyValid visiblyCounter at hv ⊢
  rw [visiblyCounterFrom_append] at hv
  cases h : visiblyCounterFrom kind 0 u with
  | none => simp [h] at hv
  | some _ => simp

theorem visiblyCounter_eq_sum_int {α : Type*} (kind : α → VisiblyKind) {w : List α} {m : ℕ}
    (h : visiblyCounter kind w = some m) :
    (m : ℤ) = (w.map fun a ↦ (visiblyDelta kind a).toInt).sum := by
  induction w using List.reverseRecOn generalizing m with
  | nil =>
      injection h with hm
      subst hm
      rfl
  | append_singleton u a ih =>
      rw [visiblyCounter_append_singleton] at h
      cases hu : visiblyCounter kind u with
      | none => simp [hu] at h
      | some k =>
          simp only [hu, Option.bind_some] at h
          have hsub := CounterOp.applyChecked_int_sub h
          have ihk := ih hu
          simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          linarith

/-- A visibly one-counter automaton (VOCA) `A = (Q, Σ_call ∪ Σ_ret ∪ Σ_int, q_0, δ_0, δ_1, F)`
(Definition 2, `defdroca`, `main.tex:280-298`), where the counter operation of every transition
is fixed by the alphabet partition `kind`. -/
@[ext]
structure VOCA (Q : Type*) (α : Type*) where
  /-- Visibly alphabet partition into call, return, and internal letters. -/
  kind : α → VisiblyKind
  /-- Initial state `q_0 ∈ Q`. -/
  start : Q
  /-- Transition function at counter value `0`. -/
  delta0 : Q → α → Q × CounterOp
  /-- Transition function at positive counter values. -/
  delta1 : Q → α → Q × CounterOp
  /-- Counter operations at counter `0` agree with the alphabet partition. -/
  delta0_op : ∀ q a, (delta0 q a).2 = visiblyDelta kind a
  /-- Counter operations at positive counter values agree with the alphabet partition. -/
  delta1_op : ∀ q a, (delta1 q a).2 = visiblyDelta kind a
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q

namespace VOCA

variable {Q α : Type*}

/-- Single-step configuration transition of a VOCA, returning `none` if a return symbol is read
at counter value `0` (`main.tex:298`). -/
def stepConfig? (A : VOCA Q α) (cfg : Q × ℕ) (a : α) : Option (Q × ℕ) :=
  let res := if cfg.2 = 0 then A.delta0 cfg.1 a else A.delta1 cfg.1 a
  (res.2.applyChecked cfg.2).map fun n' ↦ (res.1, n')

/-- Run a VOCA from a configuration `cfg` on a word `w`, returning `none` if the run becomes
invalid. -/
def runFrom? (A : VOCA Q α) : Q × ℕ → List α → Option (Q × ℕ)
  | cfg, [] => some cfg
  | cfg, a :: w => (A.stepConfig? cfg a).bind fun cfg' ↦ A.runFrom? cfg' w

/-- Run a VOCA from its initial configuration `(q_0, 0)` on a word `w`. -/
def run? (A : VOCA Q α) (w : List α) : Option (Q × ℕ) :=
  A.runFrom? (A.start, 0) w

/-- Counter-effect of a VOCA on `w`, or `none` if `w` has no valid run. -/
def ce? (A : VOCA Q α) (w : List α) : Option ℕ :=
  (A.run? w).map Prod.snd

/-- If a VOCA run on `w` terminates in `(q, n)`, then `A.ce? w = some n`. -/
theorem ce?_of_run?_eq_some {A : VOCA Q α} {w : List α} {q : Q} {n : ℕ}
    (h : A.run? w = some (q, n)) : A.ce? w = some n := by
  simp [ce?, h]

/-- Acceptance predicate of a VOCA: `w` has a valid run ending in `A.accept`
(words with no valid run are rejected, `main.tex:298`). -/
def Accepts (A : VOCA Q α) (w : List α) : Prop :=
  ∃ q ∈ A.accept, ∃ n, A.run? w = some (q, n)

/-- Characterization of VOCA acceptance. -/
theorem accepts_iff (A : VOCA Q α) (w : List α) :
    A.Accepts w ↔ ∃ q ∈ A.accept, ∃ n, A.run? w = some (q, n) := by rfl

/-- Characterization of `VOCA.stepConfig?` at counter value `0`. -/
theorem stepConfig?_zero (A : VOCA Q α) (q : Q) (a : α) :
    A.stepConfig? (q, 0) a =
      ((A.delta0 q a).2.applyChecked 0).map fun n' ↦ ((A.delta0 q a).1, n') := by
  simp [stepConfig?]

/-- Characterization of `VOCA.stepConfig?` at a positive counter value. -/
theorem stepConfig?_pos (A : VOCA Q α) {q : Q} {n : ℕ} (hn : 0 < n) (a : α) :
    A.stepConfig? (q, n) a =
      ((A.delta1 q a).2.applyChecked n).map fun n' ↦ ((A.delta1 q a).1, n') := by
  simp [stepConfig?, Nat.ne_of_gt hn]

/-- Characterization of `IsVisiblyValid` in terms of `visiblyCounter`. -/
theorem isVisiblyValid_iff (kind : α → VisiblyKind) (w : List α) :
    IsVisiblyValid kind w ↔ ∃ m, visiblyCounter kind w = some m := by
  simp [IsVisiblyValid, Option.isSome_iff_exists]

instance instAcceptorVOCA : Acceptor (VOCA Q α) α where
  Accepts := VOCA.Accepts

@[simp]
theorem runFrom?_nil (A : VOCA Q α) (cfg : Q × ℕ) : A.runFrom? cfg [] = some cfg := by rfl

@[simp]
theorem runFrom?_cons (A : VOCA Q α) (cfg : Q × ℕ) (a : α) (w : List α) :
    A.runFrom? cfg (a :: w) = (A.stepConfig? cfg a).bind fun cfg' ↦ A.runFrom? cfg' w := by rfl

@[simp]
theorem run?_nil (A : VOCA Q α) : A.run? [] = some (A.start, 0) := by rfl

/-- Characterization of `VOCA.run?` in terms of `runFrom?`. -/
theorem run?_eq_runFrom? (A : VOCA Q α) (w : List α) :
    A.run? w = A.runFrom? (A.start, 0) w := by rfl

theorem runFrom?_append (A : VOCA Q α) (cfg : Q × ℕ) (u v : List α) :
    A.runFrom? cfg (u ++ v) = (A.runFrom? cfg u).bind fun cfg' ↦ A.runFrom? cfg' v := by
  induction u generalizing cfg with
  | nil => rfl
  | cons a u ih =>
      simp only [List.cons_append, runFrom?]
      cases h : A.stepConfig? cfg a with
      | none => rfl
      | some cfg' => exact ih cfg'

theorem run?_append_singleton (A : VOCA Q α) (u : List α) (a : α) :
    A.run? (u ++ [a]) = (A.run? u).bind fun cfg' ↦ A.stepConfig? cfg' a := by
  unfold run?
  rw [runFrom?_append]
  cases A.runFrom? (A.start, 0) u with
  | none => rfl
  | some cfg' =>
      simp only [Option.bind_some, runFrom?]
      cases A.stepConfig? cfg' a <;> rfl

theorem runFrom?_map_snd (A : VOCA Q α) (q : Q) (n : ℕ) (w : List α) :
    (A.runFrom? (q, n) w).map Prod.snd = visiblyCounterFrom A.kind n w := by
  induction w generalizing q n with
  | nil => rfl
  | cons a w ih =>
      simp only [runFrom?, stepConfig?, visiblyCounterFrom]
      have hop : (if n = 0 then A.delta0 q a else A.delta1 q a).2 = visiblyDelta A.kind a := by
        split_ifs
        · exact A.delta0_op q a
        · exact A.delta1_op q a
      rw [hop]
      cases h : (visiblyDelta A.kind a).applyChecked n with
      | none => rfl
      | some n' => simpa [Option.map_some] using ih _ n'

/-- The counter-effect (and valid-run domain) of any VOCA depends solely on its visibly alphabet
partition (`main.tex:291-298`). -/
theorem ce?_eq_visiblyCounter (A : VOCA Q α) (w : List α) :
    A.ce? w = visiblyCounter A.kind w :=
  A.runFrom?_map_snd A.start 0 w

theorem not_accepts_of_not_valid (A : VOCA Q α) {w : List α} (h : ¬ IsVisiblyValid A.kind w) :
    ¬ A.Accepts w := by
  rintro ⟨q, _, n, hrun⟩
  apply h
  unfold IsVisiblyValid
  rw [← A.ce?_eq_visiblyCounter]
  simp [ce?, hrun]

end VOCA

end Papers.arxiv_2509_05762
