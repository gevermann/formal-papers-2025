module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Hiroto Fujimaru, Shunsuke
   Inenaga, "Constant sensitivity on the CDAWGs", arXiv:2502.05915,
   https://arxiv.org/abs/2502.05915. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.List.Extract
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Strings, Maximal Substrings, CDAWG Size, and Representations

This module formalizes Section 2 of Rikuya Hamai, Hiroto Fujimaru, and Shunsuke Inenaga,
*Constant sensitivity on the CDAWGs* (`arXiv:2502.05915`, `main.tex`).

## Main definitions

* `occPositions`, `substrFinset`: substring occurrences and the finite set $\mathsf{Substr}(T)$.
* `leftExtFinset`, `rightExtFinset`, `outDeg`: left/right character extensions and CDAWG out-degree
  $\mathsf{d}_T(x)$.
* `IsLeftMaximal`, `IsRightMaximal`, `IsMaximalSubstring`, `leftMaxFinset`, `rightMaxFinset`,
  `maxSubstrFinset`, `cdawgSize`: $\mathsf{LeftM}(T)$, $\mathsf{RightM}(T)$, $\mathsf{M}(T)$, and
  $\mathsf{e}(T) = \sum_{x \in \mathsf{M}(T)} \mathsf{d}_T(x)$.
* `lexp`, `rexp`: left-representation $\mathsf{lexp}_T(w)$ and right-representation
  $\mathsf{rexp}_T(w)$.

## Main results

* `two_le_occPositions_card_of_isMaximalSubstring_ne`, `one_le_outDeg_of_isMaximalSubstring_ne`:
  every maximal repeat $x \in \mathsf{M}(T) \setminus \{T\}$ occurs at least twice and has
  $\mathsf{d}_T(x) \ge 1$.
* `lexp_isSuffix_of_isLeftMaximal`, `rexp_isPrefix_of_isRightMaximal`: minimality of
  $\mathsf{lexp}_T$ and $\mathsf{rexp}_T$.
* `lexp_rexp_eq_rexp_lexp`: commutativity $\mathsf{lexp}_T(\mathsf{rexp}_T(w)) =
  \mathsf{rexp}_T(\mathsf{lexp}_T(w))$.
* `not_two_occ_in_lexp_rexp`: no substring $w$ of $T$ occurs twice inside
  $\mathsf{lexp}_T(\mathsf{rexp}_T(w))$.
-/

public section

namespace Papers.arxiv_2502_05915

variable {α : Type*} [DecidableEq α]

/-! ### Substrings, occurrences, and extensions -/

/-- The finite set of 0-indexed starting positions `l` where `w` occurs in `T`
(i.e. `l + w.length ≤ T.length` and `T.extract l (l + w.length) = w`). -/
def occPositions (T w : List α) : Finset ℕ :=
  (Finset.range (T.length + 1)).filter fun l ↦
    l + w.length ≤ T.length ∧ T.extract l (l + w.length) = w

theorem mem_occPositions {T w : List α} {l : ℕ} :
    l ∈ occPositions T w ↔ l + w.length ≤ T.length ∧ T.extract l (l + w.length) = w := by
  simp only [occPositions, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · rintro ⟨hle, heq⟩
    exact ⟨by omega, hle, heq⟩

theorem occPositions_eq_extract {T w : List α} {l : ℕ} (hl : l ∈ occPositions T w) :
    T.extract l (l + w.length) = w :=
  (mem_occPositions.mp hl).2

theorem occPositions_le {T w : List α} {l : ℕ} (hl : l ∈ occPositions T w) :
    l + w.length ≤ T.length :=
  (mem_occPositions.mp hl).1

theorem getElem_of_mem_occPositions {T w : List α} {l k : ℕ} (hl : l ∈ occPositions T w)
    (hk : k < w.length) :
    T[l + k]'(by have := occPositions_le hl; omega) = w[k] := by
  have hle := occPositions_le hl
  have heq := occPositions_eq_extract hl
  have h1 : (T.extract l (l + w.length))[k]? = T[l + k]? :=
    List.getElem?_extract T (by omega)
  rw [heq] at h1
  have h2 : w[k]? = some (w[k]'hk) := List.getElem?_eq_getElem hk
  have h3 : T[l + k]? = some (T[l + k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  rw [h2, h3] at h1
  exact Option.some.inj h1.symm

theorem mem_occPositions_of_getElem {T w : List α} {l : ℕ} (hle : l + w.length ≤ T.length)
    (hget : ∀ k (hk : k < w.length), T[l + k]'(by omega) = w[k]) :
    l ∈ occPositions T w := by
  rw [mem_occPositions]
  refine ⟨hle, List.ext_getElem ?_ ?_⟩
  · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  · intro k hk1 hk2
    have h1 : (T.extract l (l + w.length))[k]? = T[l + k]? :=
      List.getElem?_extract T (by omega)
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).trans (hget k hk2)

theorem zero_mem_occPositions_iff {T w : List α} :
    0 ∈ occPositions T w ↔ w <+: T := by
  rw [mem_occPositions]
  simp only [Nat.zero_add, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  constructor
  · rintro ⟨_, h⟩
    rw [← h]
    exact List.take_prefix _ _
  · intro h
    refine ⟨h.length_le, ?_⟩
    rcases h with ⟨t, rfl⟩
    simp

theorem suffix_mem_occPositions_iff {T w : List α} :
    (w.length ≤ T.length ∧ T.length - w.length ∈ occPositions T w) ↔ w <:+ T := by
  rw [mem_occPositions]
  constructor
  · rintro ⟨hlen, _, heq⟩
    have h1 : T.extract (T.length - w.length) (T.length - w.length + w.length) =
        T.drop (T.length - w.length) := by
      rw [List.extract_eq_take_drop, show T.length - w.length + w.length -
        (T.length - w.length) = (T.drop (T.length - w.length)).length by
          simp only [List.length_drop]; omega, List.take_length]
    rw [h1] at heq
    rw [← heq]
    exact List.drop_suffix _ _
  · intro h
    have hlen : w.length ≤ T.length := h.length_le
    refine ⟨hlen, by omega, ?_⟩
    rcases h with ⟨s, rfl⟩
    simp only [List.length_append, Nat.add_sub_cancel, List.extract_eq_take_drop,
      List.drop_left, Nat.add_sub_cancel_left]
    exact List.take_length

theorem isInfix_iff_occPositions_nonempty {T w : List α} :
    w <:+: T ↔ (occPositions T w).Nonempty := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, mem_occPositions.mpr ⟨by simp, ?_⟩⟩
    rw [List.extract_eq_take_drop, List.append_assoc, List.drop_left,
      Nat.add_sub_cancel_left, List.take_left]
  · rintro ⟨l, hl⟩
    rw [← occPositions_eq_extract hl]
    exact List.extract_isInfix T l (l + w.length)

theorem occPositions_append {T u v : List α} {l : ℕ} :
    l ∈ occPositions T (u ++ v) ↔
      l ∈ occPositions T u ∧ l + u.length ∈ occPositions T v := by
  constructor
  · intro h
    have hle := occPositions_le h
    have heq := occPositions_eq_extract h
    simp only [List.length_append] at hle heq
    have h1 : T.extract l (l + u.length) = u := by
      have ht := congrArg (List.take u.length) heq
      rw [List.take_left] at ht
      calc
        T.extract l (l + u.length)
          = (T.extract l (l + (u.length + v.length))).take ((l + u.length) - l) :=
            (List.take_extract T (a := l) (b := l + u.length)
              (c := l + (u.length + v.length)) (by omega) (by omega)).symm
        _ = (T.extract l (l + (u.length + v.length))).take u.length := by
            rw [Nat.add_sub_cancel_left]
        _ = u := ht
    have h2 : T.extract (l + u.length) (l + u.length + v.length) = v := by
      have ha := List.extract_append_extract T (a := l) (b := l + u.length)
        (c := l + (u.length + v.length)) (by omega) (by omega)
      rw [h1, heq] at ha
      rw [show l + u.length + v.length = l + (u.length + v.length) by omega]
      exact List.append_cancel_left ha
    exact ⟨mem_occPositions.mpr ⟨by omega, h1⟩, mem_occPositions.mpr ⟨by omega, h2⟩⟩
  · rintro ⟨hu, hv⟩
    have hle_v := occPositions_le hv
    have heq_u := occPositions_eq_extract hu
    have heq_v := occPositions_eq_extract hv
    rw [mem_occPositions]
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rw [List.length_append, ← Nat.add_assoc,
      ← List.extract_append_extract T (a := l) (b := l + u.length)
        (c := l + u.length + v.length) (by omega) (by omega),
      heq_u, heq_v]

theorem occPositions_cons {T w : List α} {a : α} {l : ℕ} :
    l ∈ occPositions T (a :: w) ↔
      l + 1 + w.length ≤ T.length ∧ T[l]? = some a ∧ l + 1 ∈ occPositions T w := by
  have h := occPositions_append (T := T) (u := [a]) (v := w) (l := l)
  simp only [List.singleton_append, List.length_singleton] at h
  rw [h]
  constructor
  · rintro ⟨ha, hw⟩
    have hle := occPositions_le hw
    have ha' := getElem_of_mem_occPositions ha (k := 0) (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at ha'
    exact ⟨hle, by rw [List.getElem?_eq_getElem (by omega), ha'], hw⟩
  · rintro ⟨hle, hget, hw⟩
    refine ⟨mem_occPositions.mpr ⟨by simp only [List.length_singleton]; omega,
      List.extract_eq_singleton hget⟩, hw⟩

theorem occPositions_concat {T w : List α} {a : α} {l : ℕ} :
    l ∈ occPositions T (w ++ [a]) ↔
      l ∈ occPositions T w ∧ T[l + w.length]? = some a := by
  rw [occPositions_append]
  constructor
  · rintro ⟨hw, ha⟩
    have hle := occPositions_le ha
    simp only [List.length_singleton] at hle
    have ha' := getElem_of_mem_occPositions ha (k := 0) (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at ha'
    exact ⟨hw, by rw [List.getElem?_eq_getElem (by omega), ha']⟩
  · rintro ⟨hw, hget⟩
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨hw, mem_occPositions.mpr ⟨by simp only [List.length_singleton]; omega,
      List.extract_eq_singleton hget⟩⟩

theorem occPositions_self (T : List α) : occPositions T T = {0} := by
  ext l
  rw [mem_occPositions, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, _⟩; omega
  · rintro rfl
    simp [List.extract_eq_take_drop]

theorem occPositions_nil (T : List α) : occPositions T [] = Finset.range (T.length + 1) := by
  ext l
  rw [mem_occPositions, Finset.mem_range]
  simp only [List.length_nil, Nat.add_zero, List.extract_eq_take_drop, Nat.sub_self, List.take_zero,
    and_true]
  omega

/-- The finite set of all substrings (factors) of `T`, corresponding to $\mathsf{Substr}(T)$. -/
def substrFinset (T : List α) : Finset (List α) :=
  ((Finset.range (T.length + 1)) ×ˢ (Finset.range (T.length + 1))).image fun p ↦
    T.extract p.1 p.2

theorem mem_substrFinset {T w : List α} : w ∈ substrFinset T ↔ w <:+: T := by
  constructor
  · intro hw
    rcases Finset.mem_image.mp hw with ⟨⟨l, r⟩, _, rfl⟩
    exact List.extract_isInfix T l r
  · intro hw
    obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp hw
    refine Finset.mem_image.mpr ⟨(l, l + w.length), ?_, occPositions_eq_extract hl⟩
    have hle := occPositions_le hl
    simp only [Finset.mem_product, Finset.mem_range]
    omega

/-- The finite set of left-extension characters `a` of `w` in `T` (such that `a :: w <:+: T`). -/
def leftExtFinset (T w : List α) : Finset α :=
  (occPositions T w).biUnion fun l ↦
    if 0 < l then
      match T[l - 1]? with
      | some a => {a}
      | none => ∅
    else ∅

theorem mem_leftExtFinset {T w : List α} {a : α} :
    a ∈ leftExtFinset T w ↔ a :: w <:+: T := by
  rw [leftExtFinset, Finset.mem_biUnion, isInfix_iff_occPositions_nonempty]
  constructor
  · rintro ⟨l, hl, ha⟩
    split_ifs at ha with hpos
    · cases hget : T[l - 1]? with
      | none => simp [hget] at ha
      | some c =>
        simp only [hget, Finset.mem_singleton] at ha
        subst ha
        refine ⟨l - 1, occPositions_cons.mpr ⟨?_, hget, ?_⟩⟩
        · have := occPositions_le hl; omega
        · rwa [Nat.sub_add_cancel hpos]
    · simp at ha
  · rintro ⟨l, hl⟩
    obtain ⟨_, hget, hw⟩ := occPositions_cons.mp hl
    refine ⟨l + 1, hw, ?_⟩
    simp [hget]

/-- The finite set of right-extension characters `a` of `w` in `T` (such that `w ++ [a] <:+: T`). -/
def rightExtFinset (T w : List α) : Finset α :=
  (occPositions T w).biUnion fun l ↦
    match T[l + w.length]? with
    | some a => {a}
    | none => ∅

theorem mem_rightExtFinset {T w : List α} {a : α} :
    a ∈ rightExtFinset T w ↔ w ++ [a] <:+: T := by
  rw [rightExtFinset, Finset.mem_biUnion, isInfix_iff_occPositions_nonempty]
  constructor
  · rintro ⟨l, hl, ha⟩
    cases hget : T[l + w.length]? with
    | none => simp [hget] at ha
    | some c =>
      simp only [hget, Finset.mem_singleton] at ha
      subst ha
      exact ⟨l, occPositions_concat.mpr ⟨hl, hget⟩⟩
  · rintro ⟨l, hl⟩
    obtain ⟨hw, hget⟩ := occPositions_concat.mp hl
    refine ⟨l, hw, ?_⟩
    simp [hget]

theorem leftExtFinset_subset_of_prefix {T u v : List α} (h : u <+: v) :
    leftExtFinset T v ⊆ leftExtFinset T u := by
  intro a ha
  rw [mem_leftExtFinset] at ha ⊢
  rcases h with ⟨t, rfl⟩
  exact (List.prefix_append (a :: u) t).isInfix.trans ha

theorem rightExtFinset_subset_of_suffix {T u v : List α} (h : u <:+ v) :
    rightExtFinset T v ⊆ rightExtFinset T u := by
  intro a ha
  rw [mem_rightExtFinset] at ha ⊢
  rcases h with ⟨s, rfl⟩
  rw [List.append_assoc] at ha
  exact (List.suffix_append s (u ++ [a])).isInfix.trans ha

/-- The out-degree $\mathsf{d}_T(x)$ of a maximal substring $x$ in $\mathsf{CDAWG}(T)$, i.e.
the number of distinct right-extension characters of `x` in `T`. -/
def outDeg (T x : List α) : ℕ :=
  (rightExtFinset T x).card

theorem outDeg_eq_card (T x : List α) : outDeg T x = (rightExtFinset T x).card := by rfl

theorem outDeg_self (T : List α) : outDeg T T = 0 := by
  rw [outDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_rightExtFinset] at ha
  have hlen := ha.length_le
  simp only [List.length_append, List.length_singleton] at hlen
  omega

theorem outDeg_le_of_suffix {T u v : List α} (h : u <:+ v) :
    outDeg T v ≤ outDeg T u :=
  Finset.card_le_card (rightExtFinset_subset_of_suffix h)

/-! ### Left-maximal, right-maximal, and maximal substrings -/

/-- A substring `w` of `T` is left-maximal if `w` is a prefix of `T` or has at least two distinct
left-extensions in `T`. -/
@[expose] def IsLeftMaximal (T w : List α) : Prop :=
  w <:+: T ∧ (w <+: T ∨ 2 ≤ (leftExtFinset T w).card)

/-- A substring `w` of `T` is right-maximal if `w` is a suffix of `T` or has at least two distinct
right-extensions in `T`. -/
@[expose] def IsRightMaximal (T w : List α) : Prop :=
  w <:+: T ∧ (w <:+ T ∨ 2 ≤ (rightExtFinset T w).card)

/-- A substring `w` of `T` is a maximal substring ($w \in \mathsf{M}(T)$) if it is both
left-maximal and right-maximal in `T`. -/
@[expose] def IsMaximalSubstring (T w : List α) : Prop :=
  IsLeftMaximal T w ∧ IsRightMaximal T w

instance instDecidableIsLeftMaximal (T w : List α) : Decidable (IsLeftMaximal T w) := by
  unfold IsLeftMaximal; infer_instance

instance instDecidableIsRightMaximal (T w : List α) : Decidable (IsRightMaximal T w) := by
  unfold IsRightMaximal; infer_instance

instance instDecidableIsMaximalSubstring (T w : List α) : Decidable (IsMaximalSubstring T w) := by
  unfold IsMaximalSubstring; infer_instance

theorem IsLeftMaximal.isInfix {T w : List α} (h : IsLeftMaximal T w) : w <:+: T := h.1

theorem IsRightMaximal.isInfix {T w : List α} (h : IsRightMaximal T w) : w <:+: T := h.1

theorem IsMaximalSubstring.isLeftMaximal {T w : List α} (h : IsMaximalSubstring T w) :
    IsLeftMaximal T w := h.1

theorem IsMaximalSubstring.isRightMaximal {T w : List α} (h : IsMaximalSubstring T w) :
    IsRightMaximal T w := h.2

theorem IsMaximalSubstring.isInfix {T w : List α} (h : IsMaximalSubstring T w) : w <:+: T :=
  h.1.1

theorem isLeftMaximal_of_prefix_of_isLeftMaximal {T u v : List α} (huv : u <+: v)
    (hv : IsLeftMaximal T v) : IsLeftMaximal T u := by
  refine ⟨huv.isInfix.trans hv.1, ?_⟩
  rcases hv.2 with hpref | hcard
  · exact Or.inl (huv.trans hpref)
  · exact Or.inr (hcard.trans (Finset.card_le_card (leftExtFinset_subset_of_prefix huv)))

theorem isRightMaximal_of_suffix_of_isRightMaximal {T u v : List α} (huv : u <:+ v)
    (hv : IsRightMaximal T v) : IsRightMaximal T u := by
  refine ⟨huv.isInfix.trans hv.1, ?_⟩
  rcases hv.2 with hsuf | hcard
  · exact Or.inl (huv.trans hsuf)
  · exact Or.inr (hcard.trans (Finset.card_le_card (rightExtFinset_subset_of_suffix huv)))

theorem isMaximalSubstring_self (T : List α) : IsMaximalSubstring T T :=
  ⟨⟨List.infix_refl T, Or.inl (List.prefix_refl T)⟩,
   ⟨List.infix_refl T, Or.inl (List.suffix_refl T)⟩⟩

theorem isMaximalSubstring_nil (T : List α) : IsMaximalSubstring T [] :=
  ⟨⟨List.nil_infix, Or.inl List.nil_prefix⟩,
   ⟨List.nil_infix, Or.inl List.nil_suffix⟩⟩

theorem two_le_occPositions_card_of_isMaximalSubstring_ne {T x : List α}
    (hx : IsMaximalSubstring T x) (hne : x ≠ T) :
    2 ≤ (occPositions T x).card := by
  obtain ⟨l₀, hl₀⟩ := isInfix_iff_occPositions_nonempty.mp hx.isInfix
  by_contra hlt
  have hcard : (occPositions T x).card = 1 := by
    have hpos : 0 < (occPositions T x).card := Finset.card_pos.mpr ⟨l₀, hl₀⟩
    omega
  have huniq : ∀ l ∈ occPositions T x, l = l₀ := by
    intro l hl
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
    have h1 : l = m := Finset.mem_singleton.mp (hm ▸ hl)
    have h2 : l₀ = m := Finset.mem_singleton.mp (hm ▸ hl₀)
    exact h1.trans h2.symm
  have hl0_zero : l₀ = 0 := by
    rcases hx.1.2 with hpref | h2
    · exact (huniq 0 (zero_mem_occPositions_iff.mpr hpref)).symm
    · obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (leftExtFinset T x).card)
      obtain ⟨la, hla⟩ := isInfix_iff_occPositions_nonempty.mp (mem_leftExtFinset.mp ha)
      obtain ⟨lb, hlb⟩ := isInfix_iff_occPositions_nonempty.mp (mem_leftExtFinset.mp hb)
      obtain ⟨_, hga, hwa⟩ := occPositions_cons.mp hla
      obtain ⟨_, hgb, hwb⟩ := occPositions_cons.mp hlb
      have h1 : la + 1 = l₀ := huniq _ hwa
      have h2 : lb + 1 = l₀ := huniq _ hwb
      have : la = lb := by omega
      subst this
      rw [hga] at hgb
      exact absurd (Option.some.inj hgb) hab
  have hl0_end : l₀ + x.length = T.length := by
    rcases hx.2.2 with hsuf | h2
    · obtain ⟨hlen, hmem⟩ := suffix_mem_occPositions_iff.mpr hsuf
      have := huniq _ hmem
      omega
    · obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (rightExtFinset T x).card)
      obtain ⟨la, hla⟩ := isInfix_iff_occPositions_nonempty.mp (mem_rightExtFinset.mp ha)
      obtain ⟨lb, hlb⟩ := isInfix_iff_occPositions_nonempty.mp (mem_rightExtFinset.mp hb)
      obtain ⟨hwa, hga⟩ := occPositions_concat.mp hla
      obtain ⟨hwb, hgb⟩ := occPositions_concat.mp hlb
      have h1 : la = l₀ := huniq _ hwa
      have h2 : lb = l₀ := huniq _ hwb
      subst h1; rw [h2] at hgb; rw [hga] at hgb
      exact absurd (Option.some.inj hgb) hab
  have heq := occPositions_eq_extract hl₀
  rw [hl0_end, hl0_zero, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
    List.take_length] at heq
  exact hne heq.symm

theorem one_le_outDeg_of_isMaximalSubstring_ne {T x : List α}
    (hx : IsMaximalSubstring T x) (hne : x ≠ T) :
    1 ≤ outDeg T x := by
  have h2 := two_le_occPositions_card_of_isMaximalSubstring_ne hx hne
  obtain ⟨l₁, hl₁, l₂, hl₂, hne_l⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (occPositions T x).card)
  have hle1 := occPositions_le hl₁
  have hle2 := occPositions_le hl₂
  have hlt : l₁ + x.length < T.length ∨ l₂ + x.length < T.length := by omega
  rcases hlt with hlt | hlt
  · exact Finset.card_pos.mpr ⟨T[l₁ + x.length], mem_rightExtFinset.mpr
      (isInfix_iff_occPositions_nonempty.mpr ⟨l₁, occPositions_concat.mpr
        ⟨hl₁, List.getElem?_eq_getElem hlt⟩⟩)⟩
  · exact Finset.card_pos.mpr ⟨T[l₂ + x.length], mem_rightExtFinset.mpr
      (isInfix_iff_occPositions_nonempty.mpr ⟨l₂, occPositions_concat.mpr
        ⟨hl₂, List.getElem?_eq_getElem hlt⟩⟩)⟩

/-- $\mathsf{LeftM}(T)$: the finite set of left-maximal substrings of `T`. -/
def leftMaxFinset (T : List α) : Finset (List α) :=
  (substrFinset T).filter (IsLeftMaximal T)

/-- $\mathsf{RightM}(T)$: the finite set of right-maximal substrings of `T`. -/
def rightMaxFinset (T : List α) : Finset (List α) :=
  (substrFinset T).filter (IsRightMaximal T)

/-- $\mathsf{M}(T) = \mathsf{LeftM}(T) \cap \mathsf{RightM}(T)$: the finite set of maximal
substrings of `T`. -/
def maxSubstrFinset (T : List α) : Finset (List α) :=
  (substrFinset T).filter (IsMaximalSubstring T)

theorem mem_leftMaxFinset {T w : List α} : w ∈ leftMaxFinset T ↔ IsLeftMaximal T w := by
  simp only [leftMaxFinset, Finset.mem_filter, mem_substrFinset]
  exact ⟨And.right, fun h ↦ ⟨h.isInfix, h⟩⟩

theorem mem_rightMaxFinset {T w : List α} : w ∈ rightMaxFinset T ↔ IsRightMaximal T w := by
  simp only [rightMaxFinset, Finset.mem_filter, mem_substrFinset]
  exact ⟨And.right, fun h ↦ ⟨h.isInfix, h⟩⟩

theorem mem_maxSubstrFinset {T w : List α} : w ∈ maxSubstrFinset T ↔ IsMaximalSubstring T w := by
  simp only [maxSubstrFinset, Finset.mem_filter, mem_substrFinset]
  exact ⟨And.right, fun h ↦ ⟨h.isInfix, h⟩⟩

theorem maxSubstrFinset_eq_inter (T : List α) :
    maxSubstrFinset T = leftMaxFinset T ∩ rightMaxFinset T := by
  ext w
  simp [mem_maxSubstrFinset, mem_leftMaxFinset, mem_rightMaxFinset, IsMaximalSubstring]

/-- The size $\mathsf{e}(T) = \sum_{x \in \mathsf{M}(T)} \mathsf{d}_T(x)$ of $\mathsf{CDAWG}(T)$. -/
def cdawgSize (T : List α) : ℕ :=
  ∑ x ∈ maxSubstrFinset T, outDeg T x

theorem cdawgSize_eq_sum (T : List α) :
    cdawgSize T = ∑ x ∈ maxSubstrFinset T, outDeg T x := by rfl

theorem cdawgSize_eq_sum_erase (T : List α) :
    cdawgSize T = ∑ x ∈ (maxSubstrFinset T).erase T, outDeg T x := by
  rw [cdawgSize, ← Finset.add_sum_erase _ _ (mem_maxSubstrFinset.mpr (isMaximalSubstring_self T)),
    outDeg_self, Nat.zero_add]

theorem one_le_cdawgSize_of_ne_nil {T : List α} (hT : T ≠ []) : 1 ≤ cdawgSize T := by
  have hmem : [] ∈ maxSubstrFinset T := mem_maxSubstrFinset.mpr (isMaximalSubstring_nil T)
  have h1 : 1 ≤ outDeg T [] :=
    one_le_outDeg_of_isMaximalSubstring_ne (isMaximalSubstring_nil T) hT.symm
  exact h1.trans (Finset.single_le_sum (f := outDeg T) (fun _ _ ↦ Nat.zero_le _) hmem)

/-! ### Left-representation and right-representation (`lexp`, `rexp`) -/

private theorem card_leftExtFinset_eq_one_of_not_isLeftMaximal {T w : List α}
    (hw : w <:+: T) (hnot : ¬ IsLeftMaximal T w) :
    (leftExtFinset T w).card = 1 := by
  obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp hw
  have hnot_pref : ¬ w <+: T := fun hp ↦ hnot ⟨hw, Or.inl hp⟩
  have hlt2 : (leftExtFinset T w).card < 2 := by
    by_contra hge
    exact hnot ⟨hw, Or.inr (by omega)⟩
  have hl_pos : 0 < l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    subst hl0
    exact hnot_pref (zero_mem_occPositions_iff.mp hl)
  have hle := occPositions_le hl
  have ha : T[l - 1]'(by omega) ∈ leftExtFinset T w := by
    rw [mem_leftExtFinset, isInfix_iff_occPositions_nonempty]
    refine ⟨l - 1, occPositions_cons.mpr ⟨by omega, List.getElem?_eq_getElem (by omega), ?_⟩⟩
    rwa [Nat.sub_add_cancel hl_pos]
  have hpos : 0 < (leftExtFinset T w).card := Finset.card_pos.mpr ⟨_, ha⟩
  omega

private theorem card_rightExtFinset_eq_one_of_not_isRightMaximal {T w : List α}
    (hw : w <:+: T) (hnot : ¬ IsRightMaximal T w) :
    (rightExtFinset T w).card = 1 := by
  obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp hw
  have hnot_suf : ¬ w <:+ T := fun hs ↦ hnot ⟨hw, Or.inl hs⟩
  have hlt2 : (rightExtFinset T w).card < 2 := by
    by_contra hge
    exact hnot ⟨hw, Or.inr (by omega)⟩
  have hle := occPositions_le hl
  have hlt : l + w.length < T.length := by
    by_contra hge
    have heq : l = T.length - w.length := by omega
    rw [heq] at hl
    exact hnot_suf (suffix_mem_occPositions_iff.mp ⟨by omega, hl⟩)
  have ha : T[l + w.length]'hlt ∈ rightExtFinset T w := by
    rw [mem_rightExtFinset, isInfix_iff_occPositions_nonempty]
    exact ⟨l, occPositions_concat.mpr ⟨hl, List.getElem?_eq_getElem hlt⟩⟩
  have hpos : 0 < (rightExtFinset T w).card := Finset.card_pos.mpr ⟨_, ha⟩
  omega

/-- The left-representation $\mathsf{lexp}_T(w) = \alpha w$, where $\alpha$ is the shortest string
such that $\alpha w$ is left-maximal in `T`. Returns `w` if `w` is not a substring of `T`. -/
noncomputable def lexp (T w : List α) : List α :=
  if hw : w <:+: T then
    if hlm : IsLeftMaximal T w then w
    else
      let h1 := card_leftExtFinset_eq_one_of_not_isLeftMaximal hw hlm
      let a := (Finset.card_eq_one.mp h1).choose
      have ha : a :: w <:+: T := by
        rw [← mem_leftExtFinset]
        have hspec := (Finset.card_eq_one.mp h1).choose_spec
        rw [hspec]
        exact Finset.mem_singleton_self a
      have hdec : T.length - (a :: w).length < T.length - w.length := by
        have hlen := ha.length_le
        simp only [List.length_cons] at hlen ⊢
        omega
      lexp T (a :: w)
  else w
termination_by T.length - w.length

/-- The right-representation $\mathsf{rexp}_T(w) = w \beta$, where $\beta$ is the shortest string
such that $w \beta$ is right-maximal in `T`. Returns `w` if `w` is not a substring of `T`. -/
noncomputable def rexp (T w : List α) : List α :=
  if hw : w <:+: T then
    if hrm : IsRightMaximal T w then w
    else
      let h1 := card_rightExtFinset_eq_one_of_not_isRightMaximal hw hrm
      let b := (Finset.card_eq_one.mp h1).choose
      have hb : w ++ [b] <:+: T := by
        rw [← mem_rightExtFinset]
        have hspec := (Finset.card_eq_one.mp h1).choose_spec
        rw [hspec]
        exact Finset.mem_singleton_self b
      have hdec : T.length - (w ++ [b]).length < T.length - w.length := by
        have hlen := hb.length_le
        simp only [List.length_append, List.length_singleton] at hlen ⊢
        omega
      rexp T (w ++ [b])
  else w
termination_by T.length - w.length

theorem lexp_of_isLeftMaximal {T w : List α} (h : IsLeftMaximal T w) : lexp T w = w := by
  rw [lexp]
  simp [h, h.isInfix]

theorem rexp_of_isRightMaximal {T w : List α} (h : IsRightMaximal T w) : rexp T w = w := by
  rw [rexp]
  simp [h, h.isInfix]

private theorem lexp_step {T w : List α} (hw : w <:+: T) (hlm : ¬ IsLeftMaximal T w) :
    ∃ a : α, leftExtFinset T w = {a} ∧ a :: w <:+: T ∧ lexp T w = lexp T (a :: w) := by
  have h1 := card_leftExtFinset_eq_one_of_not_isLeftMaximal hw hlm
  have hspec := (Finset.card_eq_one.mp h1).choose_spec
  refine ⟨(Finset.card_eq_one.mp h1).choose, hspec, ?_, ?_⟩
  · rw [← mem_leftExtFinset]
    exact (Finset.ext_iff.mp hspec _).mpr (Finset.mem_singleton_self _)
  · conv_lhs => rw [lexp]
    simp only [hw, hlm, ↓reduceDIte]

private theorem rexp_step {T w : List α} (hw : w <:+: T) (hrm : ¬ IsRightMaximal T w) :
    ∃ b : α, rightExtFinset T w = {b} ∧ w ++ [b] <:+: T ∧ rexp T w = rexp T (w ++ [b]) := by
  have h1 := card_rightExtFinset_eq_one_of_not_isRightMaximal hw hrm
  have hspec := (Finset.card_eq_one.mp h1).choose_spec
  refine ⟨(Finset.card_eq_one.mp h1).choose, hspec, ?_, ?_⟩
  · rw [← mem_rightExtFinset]
    exact (Finset.ext_iff.mp hspec _).mpr (Finset.mem_singleton_self _)
  · conv_lhs => rw [rexp]
    simp only [hw, hrm, ↓reduceDIte]

theorem lexp_isLeftMaximal {T w : List α} (hw : w <:+: T) : IsLeftMaximal T (lexp T w) := by
  by_cases hlm : IsLeftMaximal T w
  · rwa [lexp_of_isLeftMaximal hlm]
  · obtain ⟨a, _, ha, hstep⟩ := lexp_step hw hlm
    rw [hstep]
    have hdec : T.length - (a :: w).length < T.length - w.length := by
      have := ha.length_le; simp only [List.length_cons] at this ⊢; omega
    exact lexp_isLeftMaximal ha
termination_by T.length - w.length

theorem rexp_isRightMaximal {T w : List α} (hw : w <:+: T) : IsRightMaximal T (rexp T w) := by
  by_cases hrm : IsRightMaximal T w
  · rwa [rexp_of_isRightMaximal hrm]
  · obtain ⟨b, _, hb, hstep⟩ := rexp_step hw hrm
    rw [hstep]
    have hdec : T.length - (w ++ [b]).length < T.length - w.length := by
      have := hb.length_le; simp only [List.length_append, List.length_singleton] at this ⊢; omega
    exact rexp_isRightMaximal hb
termination_by T.length - w.length

theorem isSuffix_lexp {T w : List α} (hw : w <:+: T) : w <:+ lexp T w := by
  by_cases hlm : IsLeftMaximal T w
  · rw [lexp_of_isLeftMaximal hlm]
  · obtain ⟨a, _, ha, hstep⟩ := lexp_step hw hlm
    rw [hstep]
    have hdec : T.length - (a :: w).length < T.length - w.length := by
      have := ha.length_le; simp only [List.length_cons] at this ⊢; omega
    exact (List.suffix_cons a w).trans (isSuffix_lexp ha)
termination_by T.length - w.length

theorem isPrefix_rexp {T w : List α} (hw : w <:+: T) : w <+: rexp T w := by
  by_cases hrm : IsRightMaximal T w
  · rw [rexp_of_isRightMaximal hrm]
  · obtain ⟨b, _, hb, hstep⟩ := rexp_step hw hrm
    rw [hstep]
    have hdec : T.length - (w ++ [b]).length < T.length - w.length := by
      have := hb.length_le; simp only [List.length_append, List.length_singleton] at this ⊢; omega
    exact (List.prefix_append w [b]).trans (isPrefix_rexp hb)
termination_by T.length - w.length

/-- Minimality of `lexp`: `lexp T w` is a suffix of every left-maximal left-extension `u ++ w`. -/
theorem lexp_isSuffix_of_isLeftMaximal {T w u : List α}
    (hu : IsLeftMaximal T (u ++ w)) : lexp T w <:+ u ++ w := by
  have hw : w <:+: T := (List.suffix_append u w).isInfix.trans hu.isInfix
  by_cases hlm : IsLeftMaximal T w
  · rw [lexp_of_isLeftMaximal hlm]; exact List.suffix_append u w
  · obtain ⟨a, hspec, ha, hstep⟩ := lexp_step hw hlm
    rw [hstep]
    have hne : u ≠ [] := by
      rintro rfl
      simp only [List.nil_append] at hu
      exact hlm hu
    have hsplit : u.dropLast ++ [u.getLast hne] = u := List.dropLast_append_getLast hne
    set u' := u.dropLast
    set c := u.getLast hne
    rw [← hsplit] at hu ⊢
    have hcw : c :: w <:+: T := by
      have h1 : (c :: w) <:+ u' ++ [c] ++ w := by
        rw [List.append_assoc, List.singleton_append]
        exact List.suffix_append u' (c :: w)
      exact h1.isInfix.trans hu.isInfix
    have hc_eq : c = a := by
      have hc_mem : c ∈ leftExtFinset T w := mem_leftExtFinset.mpr hcw
      rw [hspec, Finset.mem_singleton] at hc_mem
      exact hc_mem
    rw [← hc_eq]
    have hu' : IsLeftMaximal T (u' ++ (c :: w)) := by
      rwa [List.append_assoc, List.singleton_append] at hu
    have hdec : T.length - (c :: w).length < T.length - w.length := by
      have := hcw.length_le; simp only [List.length_cons] at this ⊢; omega
    have hrec := lexp_isSuffix_of_isLeftMaximal hu'
    rwa [List.append_assoc, List.singleton_append]
termination_by T.length - w.length

/-- Minimality of `rexp`: `rexp T w` is a prefix of every right-maximal right-extension `w ++ v`. -/
theorem rexp_isPrefix_of_isRightMaximal {T w v : List α}
    (hv : IsRightMaximal T (w ++ v)) : rexp T w <+: w ++ v := by
  have hw : w <:+: T := (List.prefix_append w v).isInfix.trans hv.isInfix
  by_cases hrm : IsRightMaximal T w
  · rw [rexp_of_isRightMaximal hrm]; exact List.prefix_append w v
  · obtain ⟨b, hspec, hb, hstep⟩ := rexp_step hw hrm
    rw [hstep]
    cases v with
    | nil =>
      simp only [List.append_nil] at hv
      exact absurd hv hrm
    | cons c v' =>
      have hwc : w ++ [c] <:+: T := by
        have h1 : w ++ [c] <+: w ++ (c :: v') := by
          rw [show w ++ (c :: v') = (w ++ [c]) ++ v' by simp]
          exact List.prefix_append _ _
        exact h1.isInfix.trans hv.isInfix
      have hc_eq : c = b := by
        have hc_mem : c ∈ rightExtFinset T w := mem_rightExtFinset.mpr hwc
        rw [hspec, Finset.mem_singleton] at hc_mem
        exact hc_mem
      subst hc_eq
      have hv' : IsRightMaximal T ((w ++ [c]) ++ v') := by
        simpa [List.append_assoc] using hv
      have hdec : T.length - (w ++ [c]).length < T.length - w.length := by
        have := hb.length_le
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega
      have hrec := rexp_isPrefix_of_isRightMaximal hv'
      simpa [List.append_assoc] using hrec
termination_by T.length - w.length

/-- Every occurrence of `w` in `T` extends uniquely to the left to an occurrence of `lexp T w`
ending at the same position. -/
theorem occPositions_lexp_of_mem {T w : List α} {l : ℕ} (hl : l ∈ occPositions T w) :
    (lexp T w).length - w.length ≤ l ∧
      l - ((lexp T w).length - w.length) ∈ occPositions T (lexp T w) := by
  have hw : w <:+: T := isInfix_iff_occPositions_nonempty.mpr ⟨l, hl⟩
  by_cases hlm : IsLeftMaximal T w
  · rw [lexp_of_isLeftMaximal hlm]
    simp [hl]
  · obtain ⟨a, hspec, ha, hstep⟩ := lexp_step hw hlm
    have hl_pos : 0 < l := by
      by_contra h0
      have hl0 : l = 0 := by omega
      subst hl0
      exact hlm ⟨hw, Or.inl (zero_mem_occPositions_iff.mp hl)⟩
    have hle := occPositions_le hl
    have hget_mem : T[l - 1]'(by omega) ∈ leftExtFinset T w := by
      rw [mem_leftExtFinset, isInfix_iff_occPositions_nonempty]
      refine ⟨l - 1, occPositions_cons.mpr ⟨by omega, List.getElem?_eq_getElem (by omega), ?_⟩⟩
      rwa [Nat.sub_add_cancel hl_pos]
    rw [hspec, Finset.mem_singleton] at hget_mem
    have hl_prev : l - 1 ∈ occPositions T (a :: w) := by
      refine occPositions_cons.mpr ⟨by omega, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem (by omega), hget_mem]
      · rwa [Nat.sub_add_cancel hl_pos]
    have hdec : T.length - (a :: w).length < T.length - w.length := by
      have := ha.length_le; simp only [List.length_cons] at this ⊢; omega
    obtain ⟨hsub, hmem⟩ := occPositions_lexp_of_mem hl_prev
    have hlen_le : (a :: w).length ≤ (lexp T (a :: w)).length := (isSuffix_lexp ha).length_le
    simp only [List.length_cons] at hsub hmem hlen_le
    rw [hstep]
    refine ⟨by omega, ?_⟩
    convert hmem using 1
    omega
termination_by T.length - w.length

/-- Every occurrence of `w` in `T` extends uniquely to the right to an occurrence of `rexp T w`
starting at the same position. -/
theorem occPositions_rexp_of_mem {T w : List α} {l : ℕ} (hl : l ∈ occPositions T w) :
    l ∈ occPositions T (rexp T w) := by
  have hw : w <:+: T := isInfix_iff_occPositions_nonempty.mpr ⟨l, hl⟩
  by_cases hrm : IsRightMaximal T w
  · rwa [rexp_of_isRightMaximal hrm]
  · obtain ⟨b, hspec, hb, hstep⟩ := rexp_step hw hrm
    have hle := occPositions_le hl
    have hlt : l + w.length < T.length := by
      by_contra hge
      have heq : l = T.length - w.length := by omega
      rw [heq] at hl
      exact hrm ⟨hw, Or.inl (suffix_mem_occPositions_iff.mp ⟨by omega, hl⟩)⟩
    have hget_mem : T[l + w.length]'hlt ∈ rightExtFinset T w := by
      rw [mem_rightExtFinset, isInfix_iff_occPositions_nonempty]
      exact ⟨l, occPositions_concat.mpr ⟨hl, List.getElem?_eq_getElem hlt⟩⟩
    rw [hspec, Finset.mem_singleton] at hget_mem
    have hl_ext : l ∈ occPositions T (w ++ [b]) :=
      occPositions_concat.mpr ⟨hl, by rw [List.getElem?_eq_getElem hlt, hget_mem]⟩
    have hdec : T.length - (w ++ [b]).length < T.length - w.length := by
      have := hb.length_le
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    rw [hstep]
    exact occPositions_rexp_of_mem hl_ext
termination_by T.length - w.length

theorem rightExtFinset_lexp {T w : List α} (hw : w <:+: T) :
    rightExtFinset T (lexp T w) = rightExtFinset T w := by
  apply Finset.Subset.antisymm
  · exact rightExtFinset_subset_of_suffix (isSuffix_lexp hw)
  · intro a ha
    rw [mem_rightExtFinset, isInfix_iff_occPositions_nonempty] at ha ⊢
    obtain ⟨l, hl⟩ := ha
    obtain ⟨hwl, hget⟩ := occPositions_concat.mp hl
    obtain ⟨hsub, hlexp⟩ := occPositions_lexp_of_mem hwl
    have hlen : w.length ≤ (lexp T w).length := (isSuffix_lexp hw).length_le
    refine ⟨l - ((lexp T w).length - w.length), occPositions_concat.mpr ⟨hlexp, ?_⟩⟩
    rwa [show l - ((lexp T w).length - w.length) + (lexp T w).length = l + w.length by omega]

theorem outDeg_lexp {T w : List α} (hw : w <:+: T) : outDeg T (lexp T w) = outDeg T w := by
  simp only [outDeg, rightExtFinset_lexp hw]

theorem leftExtFinset_rexp {T w : List α} (hw : w <:+: T) :
    leftExtFinset T (rexp T w) = leftExtFinset T w := by
  apply Finset.Subset.antisymm
  · exact leftExtFinset_subset_of_prefix (isPrefix_rexp hw)
  · intro a ha
    rw [mem_leftExtFinset, isInfix_iff_occPositions_nonempty] at ha ⊢
    obtain ⟨l, hl⟩ := ha
    obtain ⟨_, hget, hwl⟩ := occPositions_cons.mp hl
    have hrexp := occPositions_rexp_of_mem hwl
    exact ⟨l, occPositions_cons.mpr ⟨occPositions_le hrexp, hget, hrexp⟩⟩

theorem isRightMaximal_lexp {T w : List α} (hw : IsRightMaximal T w) :
    IsRightMaximal T (lexp T w) := by
  refine ⟨(lexp_isLeftMaximal hw.isInfix).isInfix, ?_⟩
  rcases hw.2 with hsuf | hcard
  · left
    obtain ⟨hlen, hl⟩ := suffix_mem_occPositions_iff.mpr hsuf
    obtain ⟨hsub, hmem⟩ := occPositions_lexp_of_mem hl
    have hlen_le : w.length ≤ (lexp T w).length := (isSuffix_lexp hw.isInfix).length_le
    have hlen_T : (lexp T w).length ≤ T.length :=
      (lexp_isLeftMaximal hw.isInfix).isInfix.length_le
    apply suffix_mem_occPositions_iff.mp
    refine ⟨hlen_T, ?_⟩
    convert hmem using 1
    omega
  · right
    rwa [rightExtFinset_lexp hw.isInfix]

theorem isMaximalSubstring_lexp {T w : List α} (hw : IsRightMaximal T w) :
    IsMaximalSubstring T (lexp T w) :=
  ⟨lexp_isLeftMaximal hw.isInfix, isRightMaximal_lexp hw⟩

theorem isLeftMaximal_rexp {T w : List α} (hw : IsLeftMaximal T w) :
    IsLeftMaximal T (rexp T w) := by
  refine ⟨(rexp_isRightMaximal hw.isInfix).isInfix, ?_⟩
  rcases hw.2 with hpref | hcard
  · left
    exact zero_mem_occPositions_iff.mp
      (occPositions_rexp_of_mem (zero_mem_occPositions_iff.mpr hpref))
  · right
    rwa [leftExtFinset_rexp hw.isInfix]

theorem isMaximalSubstring_rexp {T w : List α} (hw : IsLeftMaximal T w) :
    IsMaximalSubstring T (rexp T w) :=
  ⟨isLeftMaximal_rexp hw, rexp_isRightMaximal hw.isInfix⟩

/-- Commutativity of left- and right-representation:
$\mathsf{lexp}_T(\mathsf{rexp}_T(w)) = \mathsf{rexp}_T(\mathsf{lexp}_T(w))$ for any substring $w$
of $T$ (used in Definition~\ref{def:K_x}). -/
theorem lexp_rexp_eq_rexp_lexp {T w : List α} (hw : w <:+: T) :
    lexp T (rexp T w) = rexp T (lexp T w) := by
  obtain ⟨α', hα⟩ := isSuffix_lexp hw
  obtain ⟨β', hβ⟩ := isPrefix_rexp hw
  have hαβ_inf : α' ++ w ++ β' <:+: T := by
    obtain ⟨l, hl⟩ := isInfix_iff_occPositions_nonempty.mp hw
    obtain ⟨hsub, hlexp⟩ := occPositions_lexp_of_mem hl
    have hrexp := occPositions_rexp_of_mem hl
    rw [← hα] at hlexp hsub
    rw [← hβ] at hrexp
    simp only [List.length_append, Nat.add_sub_cancel] at hsub hlexp
    have h2 := occPositions_append.mp hrexp
    refine isInfix_iff_occPositions_nonempty.mpr ⟨l - α'.length, ?_⟩
    rw [occPositions_append]
    refine ⟨hlexp, ?_⟩
    rw [List.length_append, ← Nat.add_assoc, Nat.sub_add_cancel hsub]
    exact h2.2
  have h1 : IsLeftMaximal T (α' ++ rexp T w) := by
    rw [← hβ, ← List.append_assoc]
    have hlm := lexp_isLeftMaximal hw
    rw [← hα] at hlm
    refine ⟨hαβ_inf, ?_⟩
    rcases hlm.2 with hpref | hcard
    · left
      have h0 := zero_mem_occPositions_iff.mpr hpref
      have h0w := (occPositions_append.mp h0).2
      have h0r := occPositions_rexp_of_mem h0w
      rw [← hβ] at h0r
      have h0b := (occPositions_append.mp h0r).2
      refine zero_mem_occPositions_iff.mp (occPositions_append.mpr ⟨h0, ?_⟩)
      simpa [List.length_append] using h0b
    · right
      have hsub : leftExtFinset T (α' ++ w) ⊆ leftExtFinset T (α' ++ w ++ β') := by
        intro c hc
        rw [mem_leftExtFinset, isInfix_iff_occPositions_nonempty] at hc ⊢
        obtain ⟨l, hl⟩ := hc
        obtain ⟨_, hget, hαw⟩ := occPositions_cons.mp hl
        have hwl := (occPositions_append.mp hαw).2
        have hrl := occPositions_rexp_of_mem hwl
        rw [← hβ] at hrl
        have hbl := (occPositions_append.mp hrl).2
        have hαwβ : l + 1 ∈ occPositions T (α' ++ w ++ β') := by
          rw [occPositions_append]
          refine ⟨hαw, ?_⟩
          simpa [List.length_append, Nat.add_assoc] using hbl
        exact ⟨l, occPositions_cons.mpr ⟨occPositions_le hαwβ, hget, hαwβ⟩⟩
      exact hcard.trans (Finset.card_le_card hsub)
  have h2 : lexp T (rexp T w) <:+ α' ++ rexp T w :=
    lexp_isSuffix_of_isLeftMaximal h1
  obtain ⟨γ, hγ⟩ := isSuffix_lexp (rexp_isRightMaximal hw).isInfix
  have hγw_lm : IsLeftMaximal T (γ ++ w) := by
    have hlm := lexp_isLeftMaximal (rexp_isRightMaximal hw).isInfix
    rw [← hγ, ← hβ, ← List.append_assoc] at hlm
    exact isLeftMaximal_of_prefix_of_isLeftMaximal (List.prefix_append (γ ++ w) β') hlm
  have hle_γ : (lexp T w).length ≤ (γ ++ w).length :=
    (lexp_isSuffix_of_isLeftMaximal hγw_lm).length_le
  have hle_α : (lexp T (rexp T w)).length ≤ (α' ++ rexp T w).length := h2.length_le
  rw [← hα] at hle_γ
  rw [← hγ] at hle_α
  simp only [List.length_append] at hle_γ hle_α
  have hlhs : lexp T (rexp T w) = α' ++ w ++ β' := by
    rcases h2 with ⟨t, ht⟩
    have ht0 : t = [] := by
      have hlen := congrArg List.length ht
      rw [← hγ] at hlen
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst ht0
    simpa [hβ, List.append_assoc] using ht
  -- Dual direction: rexp T (lexp T w) = α' ++ w ++ β'
  have h3 : IsRightMaximal T (lexp T w ++ β') := by
    rw [← hα]
    have hrm := rexp_isRightMaximal hw
    rw [← hβ] at hrm
    refine ⟨hαβ_inf, ?_⟩
    rcases hrm.2 with hsuf | hcard
    · left
      obtain ⟨hlen, hl⟩ := suffix_mem_occPositions_iff.mpr hsuf
      have hwl := (occPositions_append.mp hl).1
      obtain ⟨hsub, hαw⟩ := occPositions_lexp_of_mem hwl
      rw [← hα] at hαw hsub
      simp only [List.length_append, Nat.add_sub_cancel] at hsub hαw
      have hαwβ : T.length - (w.length + β'.length) - α'.length ∈
          occPositions T (α' ++ w ++ β') := by
        rw [occPositions_append]
        refine ⟨hαw, ?_⟩
        have h2' := (occPositions_append.mp hl).2
        simp only [List.length_append] at h2' ⊢
        rwa [← Nat.add_assoc, Nat.sub_add_cancel hsub]
      apply suffix_mem_occPositions_iff.mp
      refine ⟨hαβ_inf.length_le, ?_⟩
      convert hαwβ using 1
      simp only [List.length_append]; omega
    · right
      have hsub : rightExtFinset T (w ++ β') ⊆ rightExtFinset T (α' ++ w ++ β') := by
        intro c hc
        rw [mem_rightExtFinset, isInfix_iff_occPositions_nonempty] at hc ⊢
        obtain ⟨l, hl⟩ := hc
        obtain ⟨hwβ, hget⟩ := occPositions_concat.mp hl
        have hwl := (occPositions_append.mp hwβ).1
        obtain ⟨hsub', hαw⟩ := occPositions_lexp_of_mem hwl
        rw [← hα] at hαw hsub'
        simp only [List.length_append, Nat.add_sub_cancel] at hsub' hαw
        have hαwβ : l - α'.length ∈ occPositions T (α' ++ w ++ β') := by
          rw [occPositions_append]
          refine ⟨hαw, ?_⟩
          rw [List.length_append, ← Nat.add_assoc, Nat.sub_add_cancel hsub']
          exact (occPositions_append.mp hwβ).2
        refine ⟨l - α'.length, occPositions_concat.mpr ⟨hαwβ, ?_⟩⟩
        rw [show l - α'.length + (α' ++ w ++ β').length = l + (w ++ β').length by
          simp only [List.length_append]; omega]
        exact hget
      exact hcard.trans (Finset.card_le_card hsub)
  have h4 : rexp T (lexp T w) <+: lexp T w ++ β' :=
    rexp_isPrefix_of_isRightMaximal h3
  obtain ⟨δ, hδ⟩ := isPrefix_rexp (lexp_isLeftMaximal hw).isInfix
  have hwδ_rm : IsRightMaximal T (w ++ δ) := by
    have hrm := rexp_isRightMaximal (lexp_isLeftMaximal hw).isInfix
    rw [← hδ, ← hα, List.append_assoc] at hrm
    exact isRightMaximal_of_suffix_of_isRightMaximal (List.suffix_append α' (w ++ δ)) hrm
  have hle_δ : (rexp T w).length ≤ (w ++ δ).length :=
    (rexp_isPrefix_of_isRightMaximal hwδ_rm).length_le
  have hle_β : (rexp T (lexp T w)).length ≤ (lexp T w ++ β').length := h4.length_le
  rw [← hβ] at hle_δ
  rw [← hδ] at hle_β
  simp only [List.length_append] at hle_δ hle_β
  have hrhs : rexp T (lexp T w) = α' ++ w ++ β' := by
    rcases h4 with ⟨t, ht⟩
    have ht0 : t = [] := by
      have hlen := congrArg List.length ht
      rw [← hδ] at hlen
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst ht0
    simpa [hα] using ht
  exact hlhs.trans hrhs.symm

/-- A substring `w` of `T` cannot occur at two distinct positions inside its own bidirectional
expansion `lexp T (rexp T w)`. -/
theorem not_two_occ_in_lexp_rexp {T w : List α} (hw : w <:+: T) {p₁ p₂ : ℕ}
    (h1 : p₁ ∈ occPositions (lexp T (rexp T w)) w)
    (h2 : p₂ ∈ occPositions (lexp T (rexp T w)) w) (hlt : p₁ < p₂) : False := by
  set K := lexp T (rexp T w)
  have hK_inf : K <:+: T := (lexp_isLeftMaximal (rexp_isRightMaximal hw).isInfix).isInfix
  have hK_ne : (occPositions T K).Nonempty := isInfix_iff_occPositions_nonempty.mp hK_inf
  obtain ⟨α', hα⟩ := isSuffix_lexp (rexp_isRightMaximal hw).isInfix
  have hK_extend : ∀ l ∈ occPositions T w, α'.length ≤ l ∧ l - α'.length ∈ occPositions T K := by
    intro l hl
    have hrexp := occPositions_rexp_of_mem hl
    obtain ⟨hsub, hlexp⟩ := occPositions_lexp_of_mem hrexp
    have hlen : (lexp T (rexp T w)).length - (rexp T w).length = α'.length := by
      rw [← hα]; simp
    rw [hlen] at hsub hlexp
    exact ⟨hsub, hlexp⟩
  have hocc_sub : ∀ {t p : ℕ}, t ∈ occPositions T K → p ∈ occPositions K w →
      t + p ∈ occPositions T w := by
    intro t p ht hp
    have hle_t := occPositions_le ht
    have hle_p := occPositions_le hp
    rw [mem_occPositions]
    refine ⟨by omega, ?_⟩
    have h1' : (T.extract t (t + K.length)).extract p (p + w.length) =
        T.extract (t + p) (t + (p + w.length)) :=
      List.extract_extract T (by omega)
    rw [occPositions_eq_extract ht, occPositions_eq_extract hp] at h1'
    simpa [Nat.add_assoc] using h1'.symm
  by_cases hcmp : p₁ < α'.length
  · set tmin := (occPositions T K).min' hK_ne
    have htmin : tmin ∈ occPositions T K := Finset.min'_mem _ hK_ne
    obtain ⟨hsub, hmem⟩ := hK_extend (tmin + p₁) (hocc_sub htmin h1)
    have hle := Finset.min'_le _ _ hmem
    omega
  · have hgt : α'.length < p₂ := by omega
    set tmax := (occPositions T K).max' hK_ne
    have htmax : tmax ∈ occPositions T K := Finset.max'_mem _ hK_ne
    obtain ⟨hsub, hmem⟩ := hK_extend (tmax + p₂) (hocc_sub htmax h2)
    have hle := Finset.le_max' _ _ hmem
    omega

end Papers.arxiv_2502_05915
