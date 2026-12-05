module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaisei Kishi, Kazuki Kai, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Nyldon Factorization of Thue-Morse Words and Fibonacci
   Words", arXiv:2507.23659, https://arxiv.org/abs/2507.23659. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Lex

/-!
# Nyldon Words, Nyldon Factorizations, and Longest Nyldon Proper Suffixes

This module formalizes the foundational definitions and properties of Lyndon and Nyldon words
over any linearly ordered alphabet from Section 2 (Preliminaries) and Section 3 (Lemmas 1 and 2,
recalled from Charlier, Philbert, and Stipulanti 2019) of `arXiv:2507.23659`:
* `IsLyndon`, `IsLyndonFactorization` (Section 2, `main.tex:162-174`).
* `IsNyldon`, `IsNyldonFactorization`, `nyldonFactorization` (Section 2, `main.tex:175-188`).
* `IsLongestNyldonProperSuffix`, `lnps` (Section 2, `main.tex:189-197`).
* `exists_isNyldonFactorization`, `isNyldonFactorization_unique` (existence and uniqueness of
  the Nyldon factorization, proved unconditionally under standard Lean axioms).
* `lt_of_isNyldon_of_proper_suffix` (Lemma `\ref{Nyldon-suffix}`, Theorem 13 of Charlier et al.,
  `main.tex:224-227`).
* `isNyldon_iff_of_isLongestNyldonProperSuffix` and `isNyldon_iff_lnps`
  (Lemma `\ref{lNps}`, Theorem 20 of Charlier et al., `main.tex:219-222`).
* `isNyldon_and_lnps_of_split` (reusable inductive step used for both Fibonacci and Thue-Morse
  Nyldon words).
-/

public section

namespace Papers.arxiv_2507_23659

universe u

section LexAndSuffix

variable {α : Type u}

/-- Two suffixes of the same word with equal lengths are equal. -/
theorem eq_of_isSuffix_of_length_eq {s t w : List α} (hs : s <:+ w) (ht : t <:+ w)
    (hlen : s.length = t.length) : s = t := by
  obtain ⟨p, rfl⟩ := hs
  obtain ⟨q, hq⟩ := ht
  have hpq : p.length = q.length := by
    have := congrArg List.length hq
    simp only [List.length_append] at this
    omega
  exact (List.append_inj hq hpq.symm).2.symm

/-- If `s` and `t` are suffixes of `w` with `s.length ≤ t.length`, then `s` is a suffix of `t`. -/
theorem isSuffix_of_isSuffix_of_length_le {s t w : List α} (hs : s <:+ w) (ht : t <:+ w)
    (hlen : s.length ≤ t.length) : s <:+ t := by
  obtain ⟨p, rfl⟩ := hs
  obtain ⟨q, hq⟩ := ht
  have hlenw : q.length + t.length = p.length + s.length := by
    simpa [List.length_append] using congrArg List.length hq
  have hqp : q.length ≤ p.length := by omega
  have hdrop : (q ++ t).drop q.length = (p ++ s).drop q.length := congrArg (List.drop q.length) hq
  rw [List.drop_left, List.drop_append_of_le_length hqp] at hdrop
  exact ⟨p.drop q.length, hdrop.symm⟩

/-- If `p` and `q` are prefixes of `w` with `p.length ≤ q.length`, then `p` is a prefix of `q`. -/
theorem isPrefix_of_isPrefix_of_length_le {p q w : List α} (hp : p <+: w) (hq : q <+: w)
    (hlen : p.length ≤ q.length) : p <+: q := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨s, hs⟩ := hq
  have htake : (q ++ s).take q.length = (p ++ r).take q.length := congrArg (List.take q.length) hs
  rw [List.take_left, List.take_append, List.take_of_length_le hlen] at htake
  exact ⟨r.take (q.length - p.length), htake.symm⟩

/-- For any proper suffix `s` of `w`, `s.length < w.length`. -/
theorem length_lt_of_proper_suffix {s w : List α} (hsuf : s <:+ w) (hne : s ≠ w) :
    s.length < w.length := by
  have hle := hsuf.length_le
  by_contra hge
  exact hne (eq_of_isSuffix_of_length_eq hsuf (List.suffix_refl w) (by omega))

variable [LinearOrder α]

/-- Any proper prefix of a word is strictly smaller lexicographically. -/
theorem lex_lt_append_right (u : List α) {v : List α} (hv : v ≠ []) : u < u ++ v := by
  induction u with
  | nil =>
    cases v with
    | nil => exact absurd rfl hv
    | cons b bs => exact List.Lex.nil
  | cons a as ih => exact List.Lex.cons ih

/-- Prepending a common prefix preserves strict lexicographic order. -/
theorem lex_append_left_lt_iff (p u v : List α) : p ++ u < p ++ v ↔ u < v := by
  induction p with
  | nil => simp only [List.nil_append]
  | cons a as ih =>
    constructor
    · intro h
      have h' : List.Lex (· < ·) (a :: (as ++ u)) (a :: (as ++ v)) := h
      exact ih.mp (List.lex_cons_iff.mp h')
    · intro h
      exact List.Lex.cons (ih.mpr h)

/-- If `u < v` and `u` is not a prefix of `v`, then `u ++ x < v ++ y` for all `x, y`. -/
theorem lex_append_lt_append_of_lt_of_not_prefix {u v : List α} (h : u < v)
    (hnp : ¬ u <+: v) (x y : List α) : u ++ x < v ++ y := by
  change List.Lex (· < ·) u v at h
  induction h with
  | nil => exact absurd List.nil_prefix hnp
  | rel hlt => exact List.Lex.rel hlt
  | @cons a l₁ l₂ _ ih =>
    have hnp' : ¬ l₁ <+: l₂ := fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
    exact List.Lex.cons (ih hnp')

end LexAndSuffix

section LyndonDefs

variable {α : Type u} [LinearOrder α]

/-- A nonempty word is a *Lyndon word* if it is strictly lexicographically smaller than all of
its nonempty proper suffixes (`main.tex:163-165`). -/
def IsLyndon (w : List α) : Prop :=
  w ≠ [] ∧ ∀ s, s ≠ [] → s <:+ w → s ≠ w → w < s

/-- A *Lyndon factorization* of `w` is a factorization into Lyndon words in lexicographically
non-increasing order (`main.tex:166-169`). -/
def IsLyndonFactorization (w : List α) (fs : List (List α)) : Prop :=
  fs.flatten = w ∧ (∀ u ∈ fs, IsLyndon u) ∧ fs.IsChain (· ≥ ·)

end LyndonDefs

section ListFactorHelpers

variable {α : Type u}

private theorem length_le_flatten_of_mem {fs : List (List α)} {u : List α} (hu : u ∈ fs) :
    u.length ≤ fs.flatten.length := by
  induction fs with
  | nil => simp at hu
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hu with rfl | hm
    · omega
    · have := ih hm; omega

private theorem length_lt_flatten_of_two_le {fs : List (List α)} {u : List α}
    (hlen : 2 ≤ fs.length) (hne : ∀ v ∈ fs, v ≠ []) (hu : u ∈ fs) :
    u.length < fs.flatten.length := by
  cases fs with
  | nil => simp at hlen
  | cons x xs =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hu with rfl | hmem
    · cases xs with
      | nil => simp at hlen
      | cons y ys =>
        have hypos : 0 < y.length := List.length_pos_of_ne_nil (hne y (by simp))
        simp only [List.flatten_cons, List.length_append]
        omega
    · have hxpos : 0 < x.length := List.length_pos_of_ne_nil (hne x (by simp))
      have hle : u.length ≤ xs.flatten.length := length_le_flatten_of_mem hmem
      omega

private theorem length_le_flatten_of_ne_nil {fs : List (List α)} (hne : ∀ v ∈ fs, v ≠ []) :
    fs.length ≤ fs.flatten.length := by
  induction fs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    have hx : 0 < x.length := List.length_pos_of_ne_nil (hne x (by simp))
    have hxs := ih (fun v hv => hne v (by simp [hv]))
    omega

private theorem dropLast_flatten_append_getLast {fs : List (List α)} (hne : fs ≠ []) :
    fs.dropLast.flatten ++ fs.getLast hne = fs.flatten := by
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  simp only [List.flatten_append, List.flatten_singleton]

private theorem getLast_suffix_flatten {fs : List (List α)} (hne : fs ≠ []) :
    fs.getLast hne <:+ fs.flatten :=
  ⟨fs.dropLast.flatten, dropLast_flatten_append_getLast hne⟩

private theorem isChain_dropLast {R : α → α → Prop} {l : List α} (h : l.IsChain R) :
    l.dropLast.IsChain R := by
  induction h with
  | nil => exact .nil
  | singleton _ => exact .nil
  | @cons_cons a b t hab ht ih =>
    cases t with
    | nil => exact .singleton a
    | cons c cs => exact List.IsChain.cons_cons hab ih

private theorem isChain_append_of_getLast_rel_head {R : α → α → Prop}
    {xs ys : List α} (hxs : xs.IsChain R) (hys : ys.IsChain R)
    (hx : xs ≠ []) (hy : ys ≠ []) (hlink : R (xs.getLast hx) (ys.head hy)) :
    (xs ++ ys).IsChain R := by
  rw [← List.dropLast_append_getLast hx, ← List.cons_head_tail hy, List.append_assoc,
    List.singleton_append, List.isChain_append_cons_cons]
  refine ⟨?_, hlink, ?_⟩
  · simpa only [List.dropLast_append_getLast hx] using hxs
  · simpa only [List.cons_head_tail hy] using hys

private theorem suffix_flatten_split {fs : List (List α)} {s : List α}
    (hne : ∀ u ∈ fs, u ≠ []) (hs : s ≠ []) (hsuf : s <:+ fs.flatten) :
    ∃ pre cur suf r,
      fs = pre ++ cur :: suf ∧ r ≠ [] ∧ r <:+ cur ∧ s = r ++ suf.flatten := by
  induction fs with
  | nil =>
    simp only [List.flatten_nil] at hsuf
    exact absurd (List.suffix_nil.mp hsuf) hs
  | cons x xs ih =>
    simp only [List.flatten_cons] at hsuf
    by_cases hle : s.length ≤ xs.flatten.length
    · have hsuf' : s <:+ xs.flatten :=
        isSuffix_of_isSuffix_of_length_le hsuf (List.suffix_append x xs.flatten) hle
      obtain ⟨pre, cur, suf, r, hfs, hrne, hrsuf, hseq⟩ :=
        ih (fun u hu => hne u (by simp [hu])) hsuf'
      exact ⟨x :: pre, cur, suf, r, by simp [hfs], hrne, hrsuf, hseq⟩
    · obtain ⟨p, hp⟩ := hsuf
      have hplen : p.length < x.length := by
        have := congrArg List.length hp
        simp only [List.length_append] at this
        omega
      let r := x.drop p.length
      have hrne : r ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [r, List.length_drop, List.length_nil] at this
        omega
      have hrsuf : r <:+ x := List.drop_suffix p.length x
      have hdrop : (p ++ s).drop p.length = (x ++ xs.flatten).drop p.length :=
        congrArg (List.drop p.length) hp
      rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hplen)] at hdrop
      exact ⟨[], x, xs, r, rfl, hrne, hrsuf, hdrop⟩

end ListFactorHelpers

section NyldonDefs

variable {α : Type u} [LinearOrder α]

/-- A nonempty word `w` is a *Nyldon word* if it cannot be factorized into two or more nonempty
Nyldon words in lexicographically non-decreasing order (`main.tex:176-184`). -/
def IsNyldon (w : List α) : Prop :=
  w ≠ [] ∧
    ∀ fs : List (List α), 2 ≤ fs.length → fs.flatten = w → (∀ v ∈ fs, v ≠ []) →
      fs.IsChain (· ≤ ·) → ¬ ∀ v ∈ fs, IsNyldon v
termination_by w.length
decreasing_by
  subst ‹fs.flatten = w›
  exact length_lt_flatten_of_two_le ‹2 ≤ fs.length› ‹∀ v ∈ fs, v ≠ []› ‹v ∈ fs›

/-- A Nyldon word is nonempty. -/
theorem IsNyldon.ne_nil {w : List α} (hw : IsNyldon w) : w ≠ [] := by
  rw [IsNyldon] at hw
  exact hw.1

/-- The empty word is not a Nyldon word. -/
@[simp]
theorem not_isNyldon_nil : ¬ IsNyldon ([] : List α) := fun h => h.ne_nil rfl

/-- Every word of length 1 is a Nyldon word (`main.tex:177`). -/
@[simp]
theorem isNyldon_singleton (c : α) : IsNyldon [c] := by
  rw [IsNyldon]
  refine ⟨List.cons_ne_nil c [], fun fs hlen hflat hne _ _ => ?_⟩
  have hge := length_le_flatten_of_ne_nil hne
  rw [hflat] at hge
  simp only [List.length_singleton] at hge
  omega

/-- Semantic characterization of `IsNyldon`: `w` is Nyldon iff `w ≠ []` and there is no
non-decreasing factorization of `w` into `≥ 2` Nyldon words. -/
theorem isNyldon_iff {w : List α} :
    IsNyldon w ↔
      w ≠ [] ∧ ¬ ∃ fs : List (List α),
        2 ≤ fs.length ∧ fs.flatten = w ∧ (∀ u ∈ fs, IsNyldon u) ∧ fs.IsChain (· ≤ ·) := by
  conv_lhs => rw [IsNyldon]
  constructor
  · rintro ⟨hne, hno⟩
    refine ⟨hne, ?_⟩
    rintro ⟨fs, hlen, hflat, hall, hch⟩
    exact hno fs hlen hflat (fun v hv => (hall v hv).ne_nil) hch (fun v hv => hall v hv)
  · rintro ⟨hne, hno⟩
    refine ⟨hne, fun fs hlen hflat _ hch hall => ?_⟩
    exact hno ⟨fs, hlen, hflat, fun u hu => hall u hu, hch⟩

/-- A *Nyldon factorization* of `w` is a list `fs` of Nyldon words whose concatenation is `w`
and which is lexicographically non-decreasing (`main.tex:179-187`). -/
def IsNyldonFactorization (w : List α) (fs : List (List α)) : Prop :=
  fs.flatten = w ∧ (∀ u ∈ fs, IsNyldon u) ∧ fs.IsChain (· ≤ ·)

/-- Semantic characterization of `IsNyldonFactorization`. -/
theorem isNyldonFactorization_iff {w : List α} {fs : List (List α)} :
    IsNyldonFactorization w fs ↔
      fs.flatten = w ∧ (∀ u ∈ fs, IsNyldon u) ∧ fs.IsChain (· ≤ ·) := Iff.rfl

/-- Constructor for `IsNyldonFactorization`. -/
theorem IsNyldonFactorization.mk {w : List α} {fs : List (List α)}
    (hflat : fs.flatten = w) (hny : ∀ u ∈ fs, IsNyldon u) (hch : fs.IsChain (· ≤ ·)) :
    IsNyldonFactorization w fs := ⟨hflat, hny, hch⟩

/-- The factors of a Nyldon factorization concatenate to `w`. -/
theorem IsNyldonFactorization.flatten_eq {w : List α} {fs : List (List α)}
    (h : IsNyldonFactorization w fs) : fs.flatten = w := h.1

/-- Every factor of a Nyldon factorization is a Nyldon word. -/
theorem IsNyldonFactorization.isNyldon_of_mem {w : List α} {fs : List (List α)}
    (h : IsNyldonFactorization w fs) {u : List α} (hu : u ∈ fs) : IsNyldon u := h.2.1 u hu

/-- The factors of a Nyldon factorization are lexicographically non-decreasing. -/
theorem IsNyldonFactorization.isChain {w : List α} {fs : List (List α)}
    (h : IsNyldonFactorization w fs) : fs.IsChain (· ≤ ·) := h.2.2

/-- The empty list is the Nyldon factorization of the empty word. -/
theorem isNyldonFactorization_nil : IsNyldonFactorization ([] : List α) [] :=
  ⟨rfl, fun _ h => absurd h (List.not_mem_nil), .nil⟩

/-- A Nyldon word is its own 1-factor Nyldon factorization. -/
theorem IsNyldon.isNyldonFactorization_singleton {w : List α} (hw : IsNyldon w) :
    IsNyldonFactorization w [w] :=
  ⟨by simp, fun u hu => by simpa [List.mem_singleton.mp hu] using hw, .singleton w⟩

/-- Every word `w` admits at least one Nyldon factorization (`main.tex:186`). -/
theorem exists_isNyldonFactorization (w : List α) : ∃ fs, IsNyldonFactorization w fs := by
  by_cases hw : w = []
  · exact ⟨[], hw ▸ isNyldonFactorization_nil⟩
  · by_cases hny : IsNyldon w
    · exact ⟨[w], hny.isNyldonFactorization_singleton⟩
    · rw [isNyldon_iff] at hny
      push Not at hny
      obtain ⟨fs, _, hflat, hall, hch⟩ := hny hw
      exact ⟨fs, hflat, hall, hch⟩

/-- `s` is the *longest Nyldon proper suffix* of `w` (`main.tex:189-192`). -/
def IsLongestNyldonProperSuffix (w s : List α) : Prop :=
  IsNyldon s ∧ s <:+ w ∧ s ≠ w ∧ ∀ t, IsNyldon t → t <:+ w → t ≠ w → t.length ≤ s.length

/-- Semantic characterization of `IsLongestNyldonProperSuffix`. -/
theorem isLongestNyldonProperSuffix_iff {w s : List α} :
    IsLongestNyldonProperSuffix w s ↔
      IsNyldon s ∧ s <:+ w ∧ s ≠ w ∧ ∀ t, IsNyldon t → t <:+ w → t ≠ w → t.length ≤ s.length :=
  Iff.rfl

/-- Constructor for `IsLongestNyldonProperSuffix`. -/
theorem IsLongestNyldonProperSuffix.mk {w s : List α} (hny : IsNyldon s) (hsuf : s <:+ w)
    (hne : s ≠ w) (hmax : ∀ t, IsNyldon t → t <:+ w → t ≠ w → t.length ≤ s.length) :
    IsLongestNyldonProperSuffix w s := ⟨hny, hsuf, hne, hmax⟩

/-- A longest Nyldon proper suffix is Nyldon. -/
theorem IsLongestNyldonProperSuffix.isNyldon {w s : List α}
    (h : IsLongestNyldonProperSuffix w s) : IsNyldon s := h.1

/-- A longest Nyldon proper suffix is a suffix of `w`. -/
theorem IsLongestNyldonProperSuffix.isSuffix {w s : List α}
    (h : IsLongestNyldonProperSuffix w s) : s <:+ w := h.2.1

/-- A longest Nyldon proper suffix is proper (`s ≠ w`). -/
theorem IsLongestNyldonProperSuffix.ne {w s : List α}
    (h : IsLongestNyldonProperSuffix w s) : s ≠ w := h.2.2.1

/-- Maximality of the longest Nyldon proper suffix. -/
theorem IsLongestNyldonProperSuffix.le_length {w s t : List α}
    (h : IsLongestNyldonProperSuffix w s) (ht : IsNyldon t) (hsuf : t <:+ w) (hne : t ≠ w) :
    t.length ≤ s.length := h.2.2.2 t ht hsuf hne

/-- Any word admitting a longest Nyldon proper suffix has length at least 2. -/
theorem IsLongestNyldonProperSuffix.two_le_length {w s : List α}
    (h : IsLongestNyldonProperSuffix w s) : 2 ≤ w.length := by
  have hlt := length_lt_of_proper_suffix h.isSuffix h.ne
  have hpos : 1 ≤ s.length := List.length_pos_of_ne_nil h.isNyldon.ne_nil
  omega

/-- The longest Nyldon proper suffix of `w` is unique when it exists. -/
theorem isLongestNyldonProperSuffix_unique {w s₁ s₂ : List α}
    (h₁ : IsLongestNyldonProperSuffix w s₁) (h₂ : IsLongestNyldonProperSuffix w s₂) :
    s₁ = s₂ := by
  have hle₁ : s₁.length ≤ s₂.length := h₂.2.2.2 s₁ h₁.1 h₁.2.1 h₁.2.2.1
  have hle₂ : s₂.length ≤ s₁.length := h₁.2.2.2 s₂ h₂.1 h₂.2.1 h₂.2.2.1
  exact eq_of_isSuffix_of_length_eq h₁.2.1 h₂.2.1 (le_antisymm hle₁ hle₂)

/-- Every word of length at least 2 has a longest Nyldon proper suffix. -/
theorem exists_isLongestNyldonProperSuffix {w : List α} (hw : 2 ≤ w.length) :
    ∃ s, IsLongestNyldonProperSuffix w s := by
  classical
  have hne : w ≠ [] := fun h => by simp [h] at hw
  have hlast_suf : [w.getLast hne] <:+ w := ⟨w.dropLast, List.dropLast_append_getLast hne⟩
  have hlast_ne : [w.getLast hne] ≠ w := by
    intro heq
    have := congrArg List.length heq
    simp only [List.length_singleton] at this
    omega
  suffices ∀ m, ∀ s₀, IsNyldon s₀ → s₀ <:+ w → s₀ ≠ w → w.length - s₀.length ≤ m →
      ∃ s, IsLongestNyldonProperSuffix w s by
    exact this w.length [w.getLast hne] (isNyldon_singleton _) hlast_suf hlast_ne (by omega)
  intro m
  induction m with
  | zero =>
    intro s₀ _ hsuf hne' hle
    have := length_lt_of_proper_suffix hsuf hne'
    omega
  | succ m ih =>
    intro s₀ hny₀ hsuf₀ hne₀ hle
    by_cases hmax : ∀ t, IsNyldon t → t <:+ w → t ≠ w → t.length ≤ s₀.length
    · exact ⟨s₀, hny₀, hsuf₀, hne₀, hmax⟩
    · push Not at hmax
      obtain ⟨t, hnyt, hsuft, hnet, hlt⟩ := hmax
      exact ih t hnyt hsuft hnet (by omega)

/-- The longest Nyldon proper suffix `lnps w` of a word `w` (returning `[]` if `w.length < 2`). -/
noncomputable def lnps (w : List α) : List α := by
  classical
  exact if h : 2 ≤ w.length then (exists_isLongestNyldonProperSuffix h).choose else []

/-- Specification of `lnps w` for words of length at least 2. -/
theorem lnps_spec {w : List α} (hw : 2 ≤ w.length) : IsLongestNyldonProperSuffix w (lnps w) := by
  classical
  simp only [lnps, hw, ↓reduceDIte]
  exact (exists_isLongestNyldonProperSuffix hw).choose_spec

/-- `lnps w = s` iff `s` is the longest Nyldon proper suffix of `w` (when `2 ≤ w.length`). -/
theorem lnps_eq_iff {w s : List α} (hw : 2 ≤ w.length) :
    lnps w = s ↔ IsLongestNyldonProperSuffix w s :=
  ⟨fun h => h ▸ lnps_spec hw, fun h => isLongestNyldonProperSuffix_unique (lnps_spec hw) h⟩

end NyldonDefs

section CharlierTheorems

variable {α : Type u} [LinearOrder α]

/-- Step (P2) of the simultaneous induction: assuming Theorem 13 holds for Nyldon words of
length `< n`, the last factor of any Nyldon factorization of a word of length `≤ n` is its
longest Nyldon suffix. -/
private theorem last_factor_longest_of_ih {n : ℕ}
    (ih1 : ∀ u : List α, u.length < n → IsNyldon u →
      ∀ t, IsNyldon t → t <:+ u → t ≠ u → t < u)
    {w : List α} (hwlen : w.length ≤ n) {fs : List (List α)}
    (hf : IsNyldonFactorization w fs) (hfs_ne : fs ≠ [])
    {s : List α} (hs : IsNyldon s) (hsuf : s <:+ w) :
    s.length ≤ (fs.getLast hfs_ne).length := by
  obtain ⟨hflat, hall, hch⟩ := hf
  by_cases hlen1 : fs.length = 1
  · rcases fs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact absurd rfl hfs_ne
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
      simp only [List.getLast_singleton]
      rw [← hflat] at hsuf
      exact hsuf.length_le
    · simp at hlen1
  · have hlen2 : 2 ≤ fs.length := by
      have : 0 < fs.length := List.length_pos_of_ne_nil hfs_ne
      omega
    have hw_not_ny : ¬ IsNyldon w := by
      intro hny
      rw [isNyldon_iff] at hny
      exact hny.2 ⟨fs, hlen2, hflat, hall, hch⟩
    have hsne : s ≠ w := fun h => hw_not_ny (h ▸ hs)
    by_contra hgt
    have hgt' : (fs.getLast hfs_ne).length < s.length := Nat.lt_of_not_ge hgt
    rw [← hflat] at hsuf
    obtain ⟨pre, cur, suf, r, hfs_eq, hrne, hrsuf, hseq⟩ :=
      suffix_flatten_split (fun u hu => (hall u hu).ne_nil) hs.ne_nil hsuf
    have hsuf_ne : suf ≠ [] := by
      intro hsuf_nil
      subst hsuf_nil
      have hlast : fs.getLast hfs_ne = cur := by simp [hfs_eq]
      rw [List.flatten_nil, List.append_nil] at hseq
      have hle : s.length ≤ cur.length := hseq ▸ hrsuf.length_le
      rw [hlast] at hgt'
      omega
    have hcur_ny : IsNyldon cur := hall cur (by simp [hfs_eq])
    have hcs_chain : (cur :: suf).IsChain (· ≤ ·) := by
      rw [hfs_eq, List.isChain_split] at hch
      exact hch.2
    have hcur_le_head : cur ≤ suf.head hsuf_ne := by
      rw [← List.cons_head_tail hsuf_ne] at hcs_chain
      exact (List.isChain_cons_cons.mp hcs_chain).1
    have hsuf_chain : suf.IsChain (· ≤ ·) := by
      rw [← List.cons_head_tail hsuf_ne] at hcs_chain
      simpa only [List.cons_head_tail hsuf_ne] using (List.isChain_cons_cons.mp hcs_chain).2
    have hsuf_ny : ∀ u ∈ suf, IsNyldon u := fun u hu => hall u (by simp [hfs_eq, hu])
    by_cases hrcur : r = cur
    · have hs_not : ¬ IsNyldon s := by
        rw [isNyldon_iff]
        intro ⟨_, hno⟩
        refine hno ⟨cur :: suf, ?_, ?_, ?_, hcs_chain⟩
        · have : 1 ≤ suf.length := List.length_pos_of_ne_nil hsuf_ne
          simp only [List.length_cons]; omega
        · simp only [List.flatten_cons, hseq, hrcur]
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hm
          · exact hcur_ny
          · exact hsuf_ny u hm
      exact hs_not hs
    · obtain ⟨ds, hdflat, hdny, hdch⟩ := exists_isNyldonFactorization r
      have hds_ne : ds ≠ [] := fun h => hrne (by simpa [h] using hdflat.symm)
      have hdlast_ny : IsNyldon (ds.getLast hds_ne) := hdny _ (List.getLast_mem hds_ne)
      have hdlast_suf_r : ds.getLast hds_ne <:+ r := hdflat ▸ getLast_suffix_flatten hds_ne
      have hdlast_suf_cur : ds.getLast hds_ne <:+ cur := hdlast_suf_r.trans hrsuf
      have hdlast_ne_cur : ds.getLast hds_ne ≠ cur := by
        intro heq
        have hlen_le : cur.length ≤ r.length := heq ▸ hdlast_suf_r.length_le
        have hlen_lt : r.length < cur.length := length_lt_of_proper_suffix hrsuf hrcur
        omega
      have hcur_lt_n : cur.length < n := by
        have hcur_lt_w : cur.length < w.length := by
          rw [← hflat]
          exact length_lt_flatten_of_two_le hlen2 (fun u hu => (hall u hu).ne_nil)
            (by simp [hfs_eq])
        omega
      have hdlast_lt_cur : ds.getLast hds_ne < cur :=
        ih1 cur hcur_lt_n hcur_ny (ds.getLast hds_ne) hdlast_ny hdlast_suf_cur hdlast_ne_cur
      have hlink : ds.getLast hds_ne ≤ suf.head hsuf_ne :=
        le_trans (le_of_lt hdlast_lt_cur) hcur_le_head
      have hds_suf_chain : (ds ++ suf).IsChain (· ≤ ·) :=
        isChain_append_of_getLast_rel_head hdch hsuf_chain hds_ne hsuf_ne hlink
      have hs_not : ¬ IsNyldon s := by
        rw [isNyldon_iff]
        intro ⟨_, hno⟩
        refine hno ⟨ds ++ suf, ?_, ?_, ?_, hds_suf_chain⟩
        · have h1 : 1 ≤ ds.length := List.length_pos_of_ne_nil hds_ne
          have h2 : 1 ≤ suf.length := List.length_pos_of_ne_nil hsuf_ne
          simp only [List.length_append]; omega
        · simp only [List.flatten_append, hdflat, hseq]
        · intro u hu
          rcases List.mem_append.mp hu with h | h
          · exact hdny u h
          · exact hsuf_ny u h
      exact hs_not hs

/-- Shared helper for eliminating a non-Nyldon split `p ++ s`: if `w = p ++ s` is Nyldon with
`s = lnps w` and the longest-last-factor property holds for all proper suffixes of `w`, then
`p` is Nyldon and `s < p`. -/
private theorem prefix_isNyldon_and_gt_of_lnps {w p s : List α}
    (ih_last : ∀ u : List α, u.length < w.length →
      ∀ fs, IsNyldonFactorization u fs → ∀ hne : fs ≠ [],
      ∀ t, IsNyldon t → t <:+ u → t.length ≤ (fs.getLast hne).length)
    (hwny : IsNyldon w) (hsplit : w = p ++ s) (hs : IsLongestNyldonProperSuffix w s) :
    IsNyldon p ∧ s < p := by
  obtain ⟨hsny, hssuf, hsne, hsmax⟩ := hs
  have hpne : p ≠ [] := fun h => by
    rw [h, List.nil_append] at hsplit
    exact hsne hsplit.symm
  obtain ⟨gs, hgflat, hgny, hgch⟩ := exists_isNyldonFactorization p
  have hgs_ne : gs ≠ [] := fun h => hpne (by simpa [h] using hgflat.symm)
  have hlast_gt : s < gs.getLast hgs_ne := by
    by_contra hle
    have hle' : gs.getLast hgs_ne ≤ s := not_lt.mp hle
    have hch' : (gs ++ [s]).IsChain (· ≤ ·) :=
      isChain_append_of_getLast_rel_head hgch (.singleton s) hgs_ne (List.cons_ne_nil _ _)
        (by simpa using hle')
    rw [isNyldon_iff] at hwny
    refine hwny.2 ⟨gs ++ [s], ?_, ?_, ?_, hch'⟩
    · have : 1 ≤ gs.length := List.length_pos_of_ne_nil hgs_ne
      simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.flatten_append, List.flatten_singleton, hgflat, hsplit]
    · intro u hu
      rcases List.mem_append.mp hu with hm | hm
      · exact hgny u hm
      · exact (List.mem_singleton.mp hm) ▸ hsny
  have hgs_len1 : gs.length = 1 := by
    by_contra hne1
    have hgs_ge2 : 2 ≤ gs.length := by
      have : 1 ≤ gs.length := List.length_pos_of_ne_nil hgs_ne
      omega
    let g := gs.getLast hgs_ne
    have hg_ny : IsNyldon g := hgny g (List.getLast_mem hgs_ne)
    have hg_suf_p : g <:+ p := hgflat ▸ getLast_suffix_flatten hgs_ne
    have hg_ne_p : g ≠ p := by
      intro heq
      have hlt := length_lt_flatten_of_two_le hgs_ge2 (fun v hv => (hgny v hv).ne_nil)
        (List.getLast_mem hgs_ne)
      change g.length < gs.flatten.length at hlt
      rw [hgflat, heq] at hlt
      exact lt_irrefl _ hlt
    have hgs_suf : g ++ s <:+ w := by
      obtain ⟨q, hq⟩ := hg_suf_p
      exact ⟨q, by rw [← List.append_assoc, hq, ← hsplit]⟩
    have hgs_ne_w : g ++ s ≠ w := fun heq =>
      hg_ne_p (List.append_cancel_right (heq.trans hsplit))
    have hgs_lt_w : (g ++ s).length < w.length := length_lt_of_proper_suffix hgs_suf hgs_ne_w
    have hgs_not_ny : ¬ IsNyldon (g ++ s) := by
      intro hny'
      have hle := hsmax (g ++ s) hny' hgs_suf hgs_ne_w
      have hgpos : 0 < g.length := List.length_pos_of_ne_nil hg_ny.ne_nil
      simp only [List.length_append] at hle
      omega
    rw [isNyldon_iff] at hgs_not_ny
    push Not at hgs_not_ny
    obtain ⟨ds, hds_len, hds_flat, hds_ny, hds_ch⟩ :=
      hgs_not_ny (List.append_ne_nil_of_right_ne_nil g hsny.ne_nil)
    have hds_ne : ds ≠ [] := fun h => by simp [h] at hds_len
    have hlast_ge : s.length ≤ (ds.getLast hds_ne).length :=
      ih_last (g ++ s) hgs_lt_w ds ⟨hds_flat, hds_ny, hds_ch⟩ hds_ne s hsny
        (List.suffix_append g s)
    have hdlast_suf_gs : ds.getLast hds_ne <:+ g ++ s := hds_flat ▸ getLast_suffix_flatten hds_ne
    have hdlast_suf_w : ds.getLast hds_ne <:+ w := hdlast_suf_gs.trans hgs_suf
    have hdlast_ne_w : ds.getLast hds_ne ≠ w := by
      intro heq
      have hle := hdlast_suf_gs.length_le
      rw [heq] at hle
      omega
    have hlast_le : (ds.getLast hds_ne).length ≤ s.length :=
      hsmax _ (hds_ny _ (List.getLast_mem hds_ne)) hdlast_suf_w hdlast_ne_w
    have hdlast_eq_s : ds.getLast hds_ne = s :=
      eq_of_isSuffix_of_length_eq hdlast_suf_w hssuf (le_antisymm hlast_le hlast_ge)
    have hdrop_flat : ds.dropLast.flatten = g := by
      have h1 : ds.dropLast.flatten ++ ds.getLast hds_ne = g ++ s :=
        (dropLast_flatten_append_getLast hds_ne).trans hds_flat
      rw [hdlast_eq_s] at h1
      exact List.append_cancel_right h1
    have hdrop_ne : ds.dropLast ≠ [] := fun h => by
      have := congrArg List.length h
      simp only [List.length_dropLast, List.length_nil] at this
      omega
    have hdrop_ch : ds.dropLast.IsChain (· ≤ ·) := isChain_dropLast hds_ch
    have hdrop_ny : ∀ u ∈ ds.dropLast, IsNyldon u :=
      fun u hu => hds_ny u ((List.dropLast_sublist _).subset hu)
    by_cases hdl1 : ds.dropLast.length = 1
    · rcases hdeq : ds.dropLast with _ | ⟨d, _ | ⟨d2, drest⟩⟩
      · exact absurd hdeq hdrop_ne
      · have hdg : d = g := by
          rw [hdeq, List.flatten_singleton] at hdrop_flat
          exact hdrop_flat
        have hds_pair : ds = [g, s] := by
          rw [← List.dropLast_append_getLast hds_ne, hdeq, hdg, hdlast_eq_s]
          rfl
        rw [hds_pair, List.isChain_pair] at hds_ch
        exact not_lt_of_ge hds_ch hlast_gt
      · rw [hdeq] at hdl1; simp at hdl1
    · have hdl2 : 2 ≤ ds.dropLast.length := by
        have : 1 ≤ ds.dropLast.length := List.length_pos_of_ne_nil hdrop_ne
        omega
      rw [isNyldon_iff] at hg_ny
      exact hg_ny.2 ⟨ds.dropLast, hdl2, hdrop_flat, hdrop_ny, hdrop_ch⟩
  rcases gs with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · exact absurd rfl hgs_ne
  · simp only [List.flatten_singleton] at hgflat
    refine ⟨hgflat ▸ hgny x (by simp), ?_⟩
    simpa [hgflat] using hlast_gt
  · simp at hgs_len1

/-- Core simultaneous strong induction proving Theorem 13 of Charlier et al. (`Nyldon-suffix`). -/
private theorem charlier_core :
    ∀ n : ℕ, ∀ w : List α, w.length ≤ n →
      IsNyldon w → ∀ s, IsNyldon s → s <:+ w → s ≠ w → s < w := by
  intro n
  induction n with
  | zero =>
    intro w hlen hny
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact absurd (hw ▸ hny) not_isNyldon_nil
  | succ n ih =>
    have ih1 : ∀ u : List α, u.length < n + 1 → IsNyldon u →
        ∀ t, IsNyldon t → t <:+ u → t ≠ u → t < u :=
      fun u hu => ih u (Nat.lt_succ_iff.mp hu)
    intro w hwlen hny s hs hsuf hsne
    have hlen2 : 2 ≤ w.length := by
      have h1 : 1 ≤ s.length := List.length_pos_of_ne_nil hs.ne_nil
      have hlt : s.length < w.length := length_lt_of_proper_suffix hsuf hsne
      omega
    obtain ⟨s₀, hs₀⟩ := exists_isLongestNyldonProperSuffix hlen2
    obtain ⟨p₀, hp₀eq⟩ := hs₀.2.1
    have ⟨_, hs₀_lt_p₀⟩ := prefix_isNyldon_and_gt_of_lnps
      (fun u hu fs hfs hne t ht htsuf =>
        last_factor_longest_of_ih ih1 (by omega) hfs hne ht htsuf)
      hny hp₀eq.symm hs₀
    have hs₀_lt_w : s₀ < w :=
      lt_trans hs₀_lt_p₀ (hp₀eq ▸ lex_lt_append_right p₀ hs₀.1.ne_nil)
    by_cases hseq : s = s₀
    · exact hseq ▸ hs₀_lt_w
    · have hle : s.length ≤ s₀.length := hs₀.2.2.2 s hs hsuf hsne
      have hs_suf_s₀ : s <:+ s₀ := isSuffix_of_isSuffix_of_length_le hsuf hs₀.2.1 hle
      have hs₀_lt_n : s₀.length < n + 1 := by
        have := length_lt_of_proper_suffix hs₀.2.1 hs₀.2.2.1
        omega
      have hs_lt_s₀ : s < s₀ := ih1 s₀ hs₀_lt_n hs₀.1 s hs hs_suf_s₀ hseq
      exact lt_trans hs_lt_s₀ hs₀_lt_w

/-- **Lemma 2** (`\ref{Nyldon-suffix}`, Theorem 13 of Charlier et al., `main.tex:224-227`):
Every Nyldon proper suffix of a Nyldon word is strictly lexicographically smaller than it. -/
theorem lt_of_isNyldon_of_proper_suffix {w s : List α} (hw : IsNyldon w) (hs : IsNyldon s)
    (hsuf : s <:+ w) (hne : s ≠ w) : s < w :=
  charlier_core w.length w le_rfl hw s hs hsuf hne

/-- The last factor of any Nyldon factorization of `w` is the longest Nyldon suffix of `w`. -/
theorem getLast_isLongestNyldonSuffix {w : List α} {fs : List (List α)}
    (hf : IsNyldonFactorization w fs) (hfs_ne : fs ≠ [])
    {s : List α} (hs : IsNyldon s) (hsuf : s <:+ w) :
    s.length ≤ (fs.getLast hfs_ne).length :=
  last_factor_longest_of_ih (fun _ _ hu _ ht => lt_of_isNyldon_of_proper_suffix hu ht)
    le_rfl hf hfs_ne hs hsuf

/-- **Uniqueness of Nyldon factorization** (`main.tex:186-187`, Charlier et al. 2019):
every word has a unique Nyldon factorization. -/
theorem isNyldonFactorization_unique :
    ∀ {w : List α} {fs₁ fs₂ : List (List α)},
      IsNyldonFactorization w fs₁ → IsNyldonFactorization w fs₂ → fs₁ = fs₂ := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro fs₁ fs₂ hf₁ hf₂
    by_cases hw : w = []
    · have h1 : fs₁ = [] := by
        cases fs₁ with
        | nil => rfl
        | cons x xs =>
          have hx := (hf₁.2.1 x (by simp)).ne_nil
          have := hf₁.1
          simp only [List.flatten_cons, hw] at this
          exact absurd (List.append_eq_nil_iff.mp this).1 hx
      have h2 : fs₂ = [] := by
        cases fs₂ with
        | nil => rfl
        | cons x xs =>
          have hx := (hf₂.2.1 x (by simp)).ne_nil
          have := hf₂.1
          simp only [List.flatten_cons, hw] at this
          exact absurd (List.append_eq_nil_iff.mp this).1 hx
      rw [h1, h2]
    · have hne₁ : fs₁ ≠ [] := fun h => hw (by simpa [h] using hf₁.1.symm)
      have hne₂ : fs₂ ≠ [] := fun h => hw (by simpa [h] using hf₂.1.symm)
      have hsuf₁ : fs₁.getLast hne₁ <:+ w := hf₁.1 ▸ getLast_suffix_flatten hne₁
      have hsuf₂ : fs₂.getLast hne₂ <:+ w := hf₂.1 ▸ getLast_suffix_flatten hne₂
      have hle₁ : (fs₁.getLast hne₁).length ≤ (fs₂.getLast hne₂).length :=
        getLast_isLongestNyldonSuffix hf₂ hne₂ (hf₁.2.1 _ (List.getLast_mem hne₁)) hsuf₁
      have hle₂ : (fs₂.getLast hne₂).length ≤ (fs₁.getLast hne₁).length :=
        getLast_isLongestNyldonSuffix hf₁ hne₁ (hf₂.2.1 _ (List.getLast_mem hne₂)) hsuf₂
      have hlast_eq : fs₁.getLast hne₁ = fs₂.getLast hne₂ :=
        eq_of_isSuffix_of_length_eq hsuf₁ hsuf₂ (le_antisymm hle₁ hle₂)
      have h1 : fs₁.dropLast.flatten ++ fs₁.getLast hne₁ = w :=
        (dropLast_flatten_append_getLast hne₁).trans hf₁.1
      have h2 : fs₂.dropLast.flatten ++ fs₂.getLast hne₂ = w :=
        (dropLast_flatten_append_getLast hne₂).trans hf₂.1
      have hpre_eq : fs₁.dropLast.flatten = fs₂.dropLast.flatten := by
        rw [hlast_eq] at h1
        exact List.append_cancel_right (h1.trans h2.symm)
      have hpre_lt : fs₁.dropLast.flatten.length < n := by
        have hpos : 0 < (fs₁.getLast hne₁).length :=
          List.length_pos_of_ne_nil (hf₁.2.1 _ (List.getLast_mem hne₁)).ne_nil
        have := congrArg List.length h1
        simp only [List.length_append, hlen] at this
        omega
      have hf₁' : IsNyldonFactorization fs₁.dropLast.flatten fs₁.dropLast :=
        ⟨rfl, fun u hu => hf₁.2.1 u ((List.dropLast_sublist _).subset hu), isChain_dropLast hf₁.2.2⟩
      have hf₂' : IsNyldonFactorization fs₁.dropLast.flatten fs₂.dropLast :=
        ⟨hpre_eq.symm, fun u hu => hf₂.2.1 u ((List.dropLast_sublist _).subset hu),
          isChain_dropLast hf₂.2.2⟩
      have hdrop_eq : fs₁.dropLast = fs₂.dropLast := ih _ hpre_lt rfl hf₁' hf₂'
      rw [← List.dropLast_append_getLast hne₁, ← List.dropLast_append_getLast hne₂,
        hdrop_eq, hlast_eq]

/-- The unique Nyldon factorization `NF(w)` of a word `w` (`main.tex:186-187`). -/
noncomputable def nyldonFactorization (w : List α) : List (List α) :=
  (exists_isNyldonFactorization w).choose

/-- `nyldonFactorization w` is indeed a Nyldon factorization of `w`. -/
theorem nyldonFactorization_spec (w : List α) :
    IsNyldonFactorization w (nyldonFactorization w) :=
  (exists_isNyldonFactorization w).choose_spec

/-- `nyldonFactorization w = fs` iff `fs` is a Nyldon factorization of `w`. -/
theorem nyldonFactorization_eq_iff {w : List α} {fs : List (List α)} :
    nyldonFactorization w = fs ↔ IsNyldonFactorization w fs :=
  ⟨fun h => h ▸ nyldonFactorization_spec w,
    fun h => isNyldonFactorization_unique (nyldonFactorization_spec w) h⟩

/-- The Nyldon factorization of a Nyldon word is the singleton list `[w]`. -/
theorem nyldonFactorization_of_isNyldon {w : List α} (hw : IsNyldon w) :
    nyldonFactorization w = [w] :=
  nyldonFactorization_eq_iff.mpr hw.isNyldonFactorization_singleton

/-- **Lemma 1** (`\ref{lNps}`, Theorem 20 of Charlier et al., `main.tex:219-222`):
For `w = p ++ s` where `s` is the longest Nyldon proper suffix of `w`, `w` is a Nyldon word iff
`p` is a Nyldon word and `s < p`. -/
theorem isNyldon_iff_of_isLongestNyldonProperSuffix {w p s : List α}
    (hsplit : w = p ++ s) (hs : IsLongestNyldonProperSuffix w s) :
    IsNyldon w ↔ IsNyldon p ∧ s < p := by
  have ⟨hsny, hssuf, _, hsmax⟩ := hs
  constructor
  · intro hwny
    exact prefix_isNyldon_and_gt_of_lnps
      (fun _ _ _ hfs hne _ ht htsuf => getLast_isLongestNyldonSuffix hfs hne ht htsuf)
      hwny hsplit hs
  · rintro ⟨hpny, hsp⟩
    rw [isNyldon_iff]
    refine ⟨hsplit ▸ List.append_ne_nil_of_right_ne_nil p hsny.ne_nil, ?_⟩
    rintro ⟨fs, hflen, hfflat, hfny, hfch⟩
    have hfs_ne : fs ≠ [] := fun h => by simp [h] at hflen
    have hlast_ge : s.length ≤ (fs.getLast hfs_ne).length :=
      getLast_isLongestNyldonSuffix ⟨hfflat, hfny, hfch⟩ hfs_ne hsny hssuf
    have hflast_suf : fs.getLast hfs_ne <:+ w := hfflat ▸ getLast_suffix_flatten hfs_ne
    have hflast_ne_w : fs.getLast hfs_ne ≠ w := by
      intro heq
      have hlt := length_lt_flatten_of_two_le hflen (fun v hv => (hfny v hv).ne_nil)
        (List.getLast_mem hfs_ne)
      rw [hfflat, heq] at hlt
      omega
    have hlast_le : (fs.getLast hfs_ne).length ≤ s.length :=
      hsmax _ (hfny _ (List.getLast_mem hfs_ne)) hflast_suf hflast_ne_w
    have hflast_eq_s : fs.getLast hfs_ne = s :=
      eq_of_isSuffix_of_length_eq hflast_suf hssuf (le_antisymm hlast_le hlast_ge)
    have hdrop_flat : fs.dropLast.flatten = p := by
      have h1 : fs.dropLast.flatten ++ fs.getLast hfs_ne = p ++ s :=
        (dropLast_flatten_append_getLast hfs_ne).trans (hfflat.trans hsplit)
      rw [hflast_eq_s] at h1
      exact List.append_cancel_right h1
    have hdrop_ne : fs.dropLast ≠ [] := fun h => by
      have := congrArg List.length h
      simp only [List.length_dropLast, List.length_nil] at this
      omega
    have hdrop_ch : fs.dropLast.IsChain (· ≤ ·) := isChain_dropLast hfch
    have hdrop_ny : ∀ u ∈ fs.dropLast, IsNyldon u :=
      fun u hu => hfny u ((List.dropLast_sublist _).subset hu)
    by_cases hdl1 : fs.dropLast.length = 1
    · rcases hdeq : fs.dropLast with _ | ⟨d, _ | ⟨d2, drest⟩⟩
      · exact absurd hdeq hdrop_ne
      · have hdp : d = p := by
          rw [hdeq, List.flatten_singleton] at hdrop_flat
          exact hdrop_flat
        have hfs_pair : fs = [p, s] := by
          rw [← List.dropLast_append_getLast hfs_ne, hdeq, hdp, hflast_eq_s]
          rfl
        rw [hfs_pair, List.isChain_pair] at hfch
        exact not_lt_of_ge hfch hsp
      · rw [hdeq] at hdl1; simp at hdl1
    · have hdl2 : 2 ≤ fs.dropLast.length := by
        have : 1 ≤ fs.dropLast.length := List.length_pos_of_ne_nil hdrop_ne
        omega
      rw [isNyldon_iff] at hpny
      exact hpny.2 ⟨fs.dropLast, hdl2, hdrop_flat, hdrop_ny, hdrop_ch⟩

/-- **Lemma 1** (`\ref{lNps}`, Theorem 20 of Charlier et al., `main.tex:219-222`), stated directly
in terms of `lnps w`. -/
theorem isNyldon_iff_lnps {w p : List α} (hw : 2 ≤ w.length) (hsplit : w = p ++ lnps w) :
    IsNyldon w ↔ IsNyldon p ∧ lnps w < p :=
  isNyldon_iff_of_isLongestNyldonProperSuffix hsplit (lnps_spec hw)

/-- Master inductive step unifying Lemma `\ref{finbonaccisuffix_nyldon}`, all 12 cases of
Lemma `\ref{lem:many-Nyldon}`, and finite base cases: if `p` and `s` are Nyldon words with
`s < p` and every Nyldon proper suffix of `p` is `≤ s`, then `s` is the longest Nyldon proper
suffix of `p ++ s` and `p ++ s` is Nyldon. -/
theorem isNyldon_and_lnps_of_split {p s : List α} (hp : IsNyldon p) (hs : IsNyldon s)
    (hsp : s < p) (hbound : ∀ x, IsNyldon x → x <:+ p → x ≠ p → x ≤ s) :
    IsNyldon (p ++ s) ∧ IsLongestNyldonProperSuffix (p ++ s) s := by
  have hs_suf : s <:+ p ++ s := List.suffix_append p s
  have hs_ne : s ≠ p ++ s := fun h => by
    have := congrArg List.length h
    have h1 : 0 < p.length := List.length_pos_of_ne_nil hp.ne_nil
    simp only [List.length_append] at this
    omega
  have hlnps : IsLongestNyldonProperSuffix (p ++ s) s := by
    refine ⟨hs, hs_suf, hs_ne, ?_⟩
    -- Prove by strong induction on `t.length` that no Nyldon proper suffix exceeds `s.length`
    intro t
    induction hlen : t.length using Nat.strong_induction_on generalizing t with
    | _ k ih =>
      intro htny htsuf htne
      by_contra hgt
      have hslt : s.length < t.length := by omega
      have hs_suf_t : s <:+ t := isSuffix_of_isSuffix_of_length_le hs_suf htsuf (Nat.le_of_lt hslt)
      obtain ⟨x, hx_eq⟩ := hs_suf_t
      have hx_suf_p : x <:+ p := by
        obtain ⟨q, hq⟩ := htsuf
        rw [← hx_eq, ← List.append_assoc] at hq
        exact ⟨q, List.append_cancel_right hq⟩
      have hx_ne_p : x ≠ p := fun h => htne (by rw [← hx_eq, h])
      have hs_lnps_t : IsLongestNyldonProperSuffix t s := by
        refine ⟨hs, ⟨x, hx_eq⟩, fun h => by rw [h] at hslt; exact lt_irrefl _ hslt, ?_⟩
        intro u huny husuf hune
        have hult : u.length < k := hlen ▸ length_lt_of_proper_suffix husuf hune
        have husuf_w : u <:+ p ++ s := husuf.trans htsuf
        have hune_w : u ≠ p ++ s := by
          intro heq
          have hle := htsuf.length_le
          rw [← heq] at hle
          have := length_lt_of_proper_suffix husuf hune
          omega
        exact ih u.length hult u rfl huny husuf_w hune_w
      obtain ⟨hxny, hsx⟩ :=
        (isNyldon_iff_of_isLongestNyldonProperSuffix hx_eq.symm hs_lnps_t).mp htny
      exact not_lt_of_ge (hbound x hxny hx_suf_p hx_ne_p) hsx
  exact ⟨(isNyldon_iff_of_isLongestNyldonProperSuffix rfl hlnps).mpr ⟨hp, hsp⟩, hlnps⟩

/-- Specialization of `isNyldon_and_lnps_of_split` when the prefix is a single letter `[c]`. -/
theorem isNyldon_and_lnps_of_split_singleton {c : α} {s : List α} (hs : IsNyldon s)
    (hsp : s < [c]) : IsNyldon (c :: s) ∧ IsLongestNyldonProperSuffix (c :: s) s := by
  have h := isNyldon_and_lnps_of_split (isNyldon_singleton c) hs hsp fun x hx hxsuf hxne => by
    have hle : x.length ≤ 1 := hxsuf.length_le
    have hpos : 1 ≤ x.length := List.length_pos_of_ne_nil hx.ne_nil
    exact absurd (eq_of_isSuffix_of_length_eq hxsuf (List.suffix_refl [c]) (by simp; omega)) hxne
  simpa only [List.singleton_append] using h

/-- Specialization of `isNyldon_and_lnps_of_split` using `IsLongestNyldonProperSuffix p s₁`
with `s₁ ≤ s` and `s < p`. -/
theorem isNyldon_and_lnps_of_split_of_lnps {p s s₁ : List α} (hp : IsNyldon p) (hs : IsNyldon s)
    (hs₁ : IsLongestNyldonProperSuffix p s₁) (hsp : s < p) (hs₁s : s₁ ≤ s) :
    IsNyldon (p ++ s) ∧ IsLongestNyldonProperSuffix (p ++ s) s := by
  refine isNyldon_and_lnps_of_split hp hs hsp fun x hx hxsuf hxne => ?_
  have hle : x.length ≤ s₁.length := hs₁.2.2.2 x hx hxsuf hxne
  have hx_suf_s₁ : x <:+ s₁ := isSuffix_of_isSuffix_of_length_le hxsuf hs₁.2.1 hle
  by_cases hxeq : x = s₁
  · exact hxeq ▸ hs₁s
  · exact le_trans (le_of_lt (lt_of_isNyldon_of_proper_suffix hs₁.1 hx hx_suf_s₁ hxeq)) hs₁s

/-- Concrete example from Preliminaries (`main.tex:193-196`): for `w = aabba`,
`NF(aabba) = [a, a, b, ba]` and `lnps(aabba) = ba`. -/
theorem example_aabba :
    nyldonFactorization [false, false, true, true, false] =
      [[false], [false], [true], [true, false]] ∧
    lnps [false, false, true, true, false] = [true, false] := by
  have hba : IsNyldon [true, false] :=
    (isNyldon_and_lnps_of_split_singleton (isNyldon_singleton false) (by decide)).1
  have hnf : nyldonFactorization [false, false, true, true, false] =
      [[false], [false], [true], [true, false]] := by
    rw [nyldonFactorization_eq_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact isNyldon_singleton false
      · exact isNyldon_singleton false
      · exact isNyldon_singleton true
      · exact hba
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨le_rfl, by decide, by decide⟩
  have hlnps : lnps [false, false, true, true, false] = [true, false] := by
    rw [lnps_eq_iff (by decide)]
    refine ⟨hba, ⟨[false, false, true], rfl⟩, by decide, fun t ht htsuf _ => ?_⟩
    have hle := getLast_isLongestNyldonSuffix (nyldonFactorization_eq_iff.mp hnf)
      (by decide) ht htsuf
    simpa using hle
  exact ⟨hnf, hlnps⟩

end CharlierTheorems

end Papers.arxiv_2507_23659
