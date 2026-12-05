module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Francisco Olivares, Nicola
   Prezza, "Testing Suffixient Sets", arXiv:2506.08225, https://arxiv.org/abs/2506.08225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08225.SuffixientTheory
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# The `SLPR` Array: Lemma 1, Observations 2–3, and Corollary 1 (`arXiv:2506.08225`, §4.1)

This module defines `IsABelow`, `IsBAbove`, `sbpr`, `sapr`, and `slpr`, and proves:

* **Lemma 1** (`lem_rm_from_left_aBelow`, `lem_rm_from_left_bAbove`,
  `main.tex:207–211`).
* **Observations 2 & 3** (`obs_right_max_from_left`, `obs_right_max_from_right`,
  `main.tex:221–232`).
* **Corollary 1** (`corollary_slpr`, `main.tex:246–248`), plus the
  maximality theorem `length_le_of_isRightExtension_isSuffix` and interval property
  `slpr_interval_lcp_ge`.
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean.SuffixArray

variable {α : Type*}

/-! ## `maxArgmin` and `maxArgmaxPair` -/

/-- Rightmost index in `[lo, hi]` minimizing `l.getD k 0`. Returns `lo` when `hi < lo`. -/
def maxArgmin (l : List ℕ) (lo hi : ℕ) : ℕ :=
  (List.range' lo (hi + 1 - lo)).foldl
    (fun best k ↦ if l.getD k 0 ≤ l.getD best 0 then k else best) lo

/-- Rightmost index in `{p, q}` maximizing `l.getD · 0` (`max argmax l[{p, q}]`). -/
def maxArgmaxPair (l : List ℕ) (p q : ℕ) : ℕ :=
  if l.getD p 0 < l.getD q 0 then q
  else if l.getD q 0 < l.getD p 0 then p
  else max p q

private theorem foldl_maxArgmin_spec (l : List ℕ) (xs : List ℕ) (init : ℕ)
    (hxs : xs.Pairwise (· < ·)) (hinit : ∀ k ∈ xs, init < k) :
    let res := xs.foldl (fun best k ↦ if l.getD k 0 ≤ l.getD best 0 then k else best) init
    (res = init ∨ res ∈ xs) ∧
    (l.getD res 0 ≤ l.getD init 0 ∧ ∀ k ∈ xs, l.getD res 0 ≤ l.getD k 0) ∧
    ((l.getD init 0 = l.getD res 0 → init ≤ res) ∧
      ∀ k ∈ xs, l.getD k 0 = l.getD res 0 → k ≤ res) := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at hxs
    have hainit : init < a := hinit a List.mem_cons_self
    have hxs_gt : ∀ k ∈ xs, a < k := fun k hk ↦ hxs.1 k hk
    have hxs_init : ∀ k ∈ xs, init < k := fun k hk ↦ hinit k (List.mem_cons_of_mem _ hk)
    dsimp only [List.foldl_cons]
    split_ifs with hle
    · obtain ⟨hmem, ⟨hle1, hle2⟩, ⟨hmax1, hmax2⟩⟩ := ih a hxs.2 hxs_gt
      refine ⟨?_, ⟨le_trans hle1 hle, fun k hk ↦ ?_⟩, ⟨fun heq ↦ ?_, fun k hk heq ↦ ?_⟩⟩
      · rcases hmem with heq | h
        · rw [heq]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hk with rfl | hk'
        · exact hle1
        · exact hle2 k hk'
      · have hares : a ≤ xs.foldl
            (fun best k ↦ if l.getD k 0 ≤ l.getD best 0 then k else best) a := by
          rcases hmem with h1 | h2
          · exact le_of_eq h1.symm
          · exact le_of_lt (hxs_gt _ h2)
        omega
      · rcases List.mem_cons.mp hk with rfl | hk'
        · exact hmax1 heq
        · exact hmax2 k hk' heq
    · obtain ⟨hmem, ⟨hle1, hle2⟩, ⟨hmax1, hmax2⟩⟩ := ih init hxs.2 hxs_init
      refine ⟨?_, ⟨hle1, fun k hk ↦ ?_⟩, ⟨hmax1, fun k hk heq ↦ ?_⟩⟩
      · rcases hmem with heq | h
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hk with rfl | hk'
        · omega
        · exact hle2 k hk'
      · rcases List.mem_cons.mp hk with rfl | hk'
        · omega
        · exact hmax2 k hk' heq

private theorem range'_pairwise_lt (s n : ℕ) : (List.range' s n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp [hab]

theorem maxArgmin_spec (l : List ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    lo ≤ maxArgmin l lo hi ∧ maxArgmin l lo hi ≤ hi ∧
      (∀ k, lo ≤ k → k ≤ hi → l.getD (maxArgmin l lo hi) 0 ≤ l.getD k 0) ∧
      (∀ k, lo ≤ k → k ≤ hi → l.getD k 0 = l.getD (maxArgmin l lo hi) 0 →
        k ≤ maxArgmin l lo hi) := by
  have hlen : hi + 1 - lo = (hi - lo) + 1 := by omega
  have hcons : List.range' lo (hi + 1 - lo) = lo :: List.range' (lo + 1) (hi - lo) := by
    rw [hlen, List.range'_succ]
  have hfold : maxArgmin l lo hi =
      (List.range' (lo + 1) (hi - lo)).foldl
        (fun best k ↦ if l.getD k 0 ≤ l.getD best 0 then k else best) lo := by
    rw [maxArgmin, hcons, List.foldl_cons, ite_eq_left (le_refl _)]
  rw [hfold]
  obtain ⟨hmem, ⟨hle1, hle2⟩, ⟨hmax1, hmax2⟩⟩ :=
    foldl_maxArgmin_spec l (List.range' (lo + 1) (hi - lo)) lo
      (range'_pairwise_lt _ _) (fun k hk ↦ by rw [List.mem_range'_1] at hk; omega)
  refine ⟨?_, ?_, fun k hk1 hk2 ↦ ?_, fun k hk1 hk2 heq ↦ ?_⟩
  · rcases hmem with heq | hmem
    · omega
    · rw [List.mem_range'_1] at hmem; omega
  · rcases hmem with heq | hmem
    · omega
    · rw [List.mem_range'_1] at hmem; omega
  · rcases lt_or_eq_of_le hk1 with hlt | rfl
    · exact hle2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact hle1
  · rcases lt_or_eq_of_le hk1 with hlt | rfl
    · exact hmax2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩) heq
    · exact hmax1 heq

theorem maxArgmin_unique (l : List ℕ) {lo hi m : ℕ} (h : lo ≤ hi)
    (hm1 : lo ≤ m) (hm2 : m ≤ hi)
    (hmin : ∀ k, lo ≤ k → k ≤ hi → l.getD m 0 ≤ l.getD k 0)
    (hmax : ∀ k, lo ≤ k → k ≤ hi → l.getD k 0 = l.getD m 0 → k ≤ m) :
    maxArgmin l lo hi = m := by
  obtain ⟨h1, h2, h3, h4⟩ := maxArgmin_spec l h
  have heq : l.getD (maxArgmin l lo hi) 0 = l.getD m 0 :=
    le_antisymm (h3 m hm1 hm2) (hmin _ h1 h2)
  exact le_antisymm (hmax _ h1 h2 heq) (h4 m hm1 hm2 heq.symm)

theorem maxArgmaxPair_mem (l : List ℕ) (p q : ℕ) :
    maxArgmaxPair l p q = p ∨ maxArgmaxPair l p q = q := by
  dsimp only [maxArgmaxPair]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
  · rcases le_total p q with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)

theorem le_getD_maxArgmaxPair_left (l : List ℕ) (p q : ℕ) :
    l.getD p 0 ≤ l.getD (maxArgmaxPair l p q) 0 := by
  dsimp only [maxArgmaxPair]
  split_ifs with h1 h2
  · exact le_of_lt h1
  · exact le_refl _
  · rcases le_total p q with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]

theorem le_getD_maxArgmaxPair_right (l : List ℕ) (p q : ℕ) :
    l.getD q 0 ≤ l.getD (maxArgmaxPair l p q) 0 := by
  dsimp only [maxArgmaxPair]
  split_ifs with h1 h2
  · exact le_refl _
  · exact le_of_lt h2
  · rcases le_total p q with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]; omega

theorem maxArgmaxPair_eq_left_of_gt (l : List ℕ) {p q : ℕ} (h : l.getD q 0 < l.getD p 0) :
    maxArgmaxPair l p q = p := by
  dsimp only [maxArgmaxPair]
  rw [ite_eq_right (not_lt.mpr (le_of_lt h)), ite_eq_left h]

theorem maxArgmaxPair_eq_right_of_ge (l : List ℕ) {p q : ℕ}
    (hle : l.getD p 0 ≤ l.getD q 0) (hpq : p ≤ q) :
    maxArgmaxPair l p q = q := by
  dsimp only [maxArgmaxPair]
  split_ifs with h1 h2
  · rfl
  · omega
  · exact max_eq_right hpq

theorem maxArgmaxPair_eq_max_of_eq (l : List ℕ) {p q : ℕ}
    (heq : l.getD p 0 = l.getD q 0) :
    maxArgmaxPair l p q = max p q := by
  dsimp only [maxArgmaxPair]
  split_ifs with h1 h2 <;> omega

/-! ## `IsABelow`, `IsBAbove`, `sbpr`, `sapr`, and `slpr` -/

section SlprDefs

variable [LinearOrder α]

/-- **Definition (`\label{def:a-below}`, `main.tex:195–197`)**: position `x` (with rank
`i = bwtPos T x`) is `a`-*below* if `a + 1 ≤ i`, `(bwtRev T)[i - a - 1] ≠ (bwtRev T)[i]`, and
`(bwtRev T)[k] = (bwtRev T)[i]` for all `k ∈ [i - a, i]`. -/
structure IsABelow (T : List α) (x : Fin T.length) (a : ℕ) : Prop where
  /-- `i - a ≥ 1`, so `i - a - 1` is a valid index preceding the run. -/
  a_add_one_le : a + 1 ≤ (bwtPos T x).val
  /-- A run break occurs at `i - a`. -/
  break_ne :
    (bwtRev T)[(bwtPos T x).val - a - 1]'(by
      rw [length_bwtRev]; have := (bwtPos T x).isLt; omega) ≠
      (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt)
  /-- All positions in `[i - a, i]` share the character `(bwtRev T)[i]`. -/
  run_eq : ∀ k (hk : k < T.length), (bwtPos T x).val - a ≤ k → k ≤ (bwtPos T x).val →
    (bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) =
      (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt)

/-- **Definition (`\label{def:b-above}`, `main.tex:200–202`)**: position `x` (with rank
`i = bwtPos T x`) is `b`-*above* if `i + b + 1 < T.length`, `(bwtRev T)[i + b + 1] ≠ (bwtRev T)[i]`,
and `(bwtRev T)[k] = (bwtRev T)[i]` for all `k ∈ [i, i + b]`. -/
structure IsBAbove (T : List α) (x : Fin T.length) (b : ℕ) : Prop where
  /-- `i + b + 1 < n`, so `i + b + 1` is a valid index following the run. -/
  add_one_lt : (bwtPos T x).val + b + 1 < T.length
  /-- A run break occurs at `i + b + 1`. -/
  break_ne :
    (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) ≠
      (bwtRev T)[(bwtPos T x).val + b + 1]'(by rw [length_bwtRev]; exact add_one_lt)
  /-- All positions in `[i, i + b]` share the character `(bwtRev T)[i]`. -/
  run_eq : ∀ k (hk : k < T.length), (bwtPos T x).val ≤ k → k ≤ (bwtPos T x).val + b →
    (bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) =
      (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt)

theorem IsABelow.unique {T : List α} {x : Fin T.length} {a₁ a₂ : ℕ}
    (h1 : IsABelow T x a₁) (h2 : IsABelow T x a₂) : a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have hmem := h2.run_eq ((bwtPos T x).val - a₁ - 1)
      (by have := (bwtPos T x).isLt; omega) (by have := h1.a_add_one_le; omega)
      (by have := h1.a_add_one_le; omega)
    exact absurd hmem h1.break_ne
  · rfl
  · have hmem := h1.run_eq ((bwtPos T x).val - a₂ - 1)
      (by have := (bwtPos T x).isLt; omega) (by have := h2.a_add_one_le; omega)
      (by have := h2.a_add_one_le; omega)
    exact absurd hmem h2.break_ne

theorem IsBAbove.unique {T : List α} {x : Fin T.length} {b₁ b₂ : ℕ}
    (h1 : IsBAbove T x b₁) (h2 : IsBAbove T x b₂) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have hmem := h2.run_eq ((bwtPos T x).val + b₁ + 1)
      (by have := h1.add_one_lt; omega) (by omega) (by omega)
    exact absurd hmem.symm h1.break_ne
  · rfl
  · have hmem := h1.run_eq ((bwtPos T x).val + b₂ + 1)
      (by have := h2.add_one_lt; omega) (by omega) (by omega)
    exact absurd hmem.symm h2.break_ne

theorem IsABelow.isRunBreak {T : List α} {x : Fin T.length} {a : ℕ} (h : IsABelow T x a) :
    IsRunBreak T ((bwtPos T x).val - a) := by
  have hi := (bwtPos T x).isLt
  have h1 := h.a_add_one_le
  refine ⟨by omega, by omega, ?_⟩
  rw [h.run_eq ((bwtPos T x).val - a) (by omega) (le_refl _) (by omega)]
  exact h.break_ne

theorem IsBAbove.isRunBreak {T : List α} {x : Fin T.length} {b : ℕ} (h : IsBAbove T x b) :
    IsRunBreak T ((bwtPos T x).val + b + 1) := by
  refine ⟨by omega, h.add_one_lt, ?_⟩
  have hsub : (bwtPos T x).val + b + 1 - 1 = (bwtPos T x).val + b := by omega
  simp only [hsub]
  rw [h.run_eq ((bwtPos T x).val + b) (by have := h.add_one_lt; omega) (by omega) (le_refl _)]
  exact h.break_ne

/-- Closest preceding index `k < i` with `(bwtRev T)[k] ≠ (bwtRev T)[i]`. -/
def prevBreakOpt (T : List α) (i : ℕ) : Option ℕ :=
  if hi : i < T.length then
    ((List.range i).filter fun k ↦
      if hk : k < T.length then
        decide ((bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi))
      else false).getLast?
  else none

/-- Closest following index `k > i` with `(bwtRev T)[k] ≠ (bwtRev T)[i]`. -/
def nextBreakOpt (T : List α) (i : ℕ) : Option ℕ :=
  if hi : i < T.length then
    ((List.range' (i + 1) (T.length - (i + 1))).filter fun k ↦
      if hk : k < T.length then
        decide ((bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi))
      else false).head?
  else none

/-- **Definition (`\SBPR` array, `main.tex:240–242`)**: if rank `i` is `a`-below for some `a`, then
`sbpr T i = maxArgmin (lcpRev T) (i - a) i`; otherwise `sbpr T i = 0` (`1` in `1`-based). -/
def sbpr (T : List α) (i : ℕ) : ℕ :=
  match prevBreakOpt T i with
  | some k => maxArgmin (lcpRev T) (k + 1) i
  | none => 0

/-- **Definition (`\SAPR` array, `main.tex:240–242`)**: if rank `i` is `b`-above for some `b`, then
`sapr T i = maxArgmin (lcpRev T) (i + 1) (i + b + 1)`; otherwise `sapr T i = 0` (`1` in `1`-based).
-/
def sapr (T : List α) (i : ℕ) : ℕ :=
  match nextBreakOpt T i with
  | some k => maxArgmin (lcpRev T) (i + 1) k
  | none => 0

/-- **Definition (`\SLPR` array, `main.tex:252–254`)**:
`slpr T i = maxArgmaxPair (lcpRev T) (sbpr T i) (sapr T i)`. -/
def slpr (T : List α) (i : ℕ) : ℕ :=
  maxArgmaxPair (lcpRev T) (sbpr T i) (sapr T i)

theorem slpr_eq_maxArgmaxPair (T : List α) (i : ℕ) :
    slpr T i = maxArgmaxPair (lcpRev T) (sbpr T i) (sapr T i) := by
  rfl

theorem prevBreakOpt_eq_some_of_isABelow {T : List α} {x : Fin T.length} {a : ℕ}
    (h : IsABelow T x a) :
    prevBreakOpt T (bwtPos T x).val = some ((bwtPos T x).val - a - 1) := by
  set i := (bwtPos T x).val
  have hi : i < T.length := (bwtPos T x).isLt
  have ha := h.a_add_one_le
  rw [prevBreakOpt, dite_eq_left hi]
  set L := (List.range i).filter fun k ↦
    if hk : k < T.length then
      decide ((bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) ≠
        (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi))
    else false with hL
  have hmem : i - a - 1 ∈ L := by
    rw [hL, List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    rw [dite_eq_left (by omega : i - a - 1 < T.length), decide_eq_true_eq]
    exact h.break_ne
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  have hLpos : 0 < L.length := List.length_pos_iff.mpr hne
  obtain ⟨m, hm⟩ : ∃ m, L.getLast? = some m :=
    Option.isSome_iff_exists.mp (by rw [List.getLast?_eq_some_getLast hne]; rfl)
  rw [hm]
  congr 1
  have hmmem := List.mem_of_getLast? hm
  rw [hL, List.mem_filter, List.mem_range] at hmmem
  have hm_lt : m < T.length := by omega
  have hm_ne : (bwtRev T)[m]'(by rw [length_bwtRev]; exact hm_lt) ≠
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by
    simpa [dite_eq_left hm_lt] using hmmem.2
  have hm_le : m ≤ i - a - 1 := by
    by_contra hgt
    push Not at hgt
    exact hm_ne (h.run_eq m hm_lt (by omega) (by omega))
  have hpw : L.Pairwise (· < ·) := by
    have h1 : (List.range i).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro p q _ _ hpq; simp [hpq]
    exact h1.filter _
  have hge : i - a - 1 ≤ m := by
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hml : m = L[L.length - 1]'(by omega) := by
      rw [List.getLast?_eq_some_getLast hne] at hm
      exact (Option.some.inj hm).symm.trans (List.getLast_eq_getElem hne)
    rw [← hget, hml]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx) with hlt | heq
    · exact le_of_lt (List.pairwise_iff_getElem.mp hpw idx (L.length - 1) hidx (by omega) hlt)
    · simp [heq]
  omega

theorem prevBreakOpt_eq_none_iff {T : List α} (x : Fin T.length) :
    prevBreakOpt T (bwtPos T x).val = none ↔ ¬ ∃ a, IsABelow T x a := by
  set i := (bwtPos T x).val
  have hi : i < T.length := (bwtPos T x).isLt
  constructor
  · rintro hnone ⟨a, ha⟩
    rw [prevBreakOpt_eq_some_of_isABelow ha] at hnone
    cases hnone
  · intro hno
    rw [prevBreakOpt, dite_eq_left hi]
    set L := (List.range i).filter fun k ↦
      if hk : k < T.length then
        decide ((bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi))
      else false with hL
    cases hq : L.getLast? with
    | none => rfl
    | some m =>
      exfalso
      have hmmem := List.mem_of_getLast? hq
      have hne : L ≠ [] := List.ne_nil_of_mem hmmem
      rw [hL, List.mem_filter, List.mem_range] at hmmem
      have hm_lt : m < T.length := by omega
      have hm_ne : (bwtRev T)[m]'(by rw [length_bwtRev]; exact hm_lt) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by
        simpa [dite_eq_left hm_lt] using hmmem.2
      have hpw : L.Pairwise (· < ·) := by
        have h1 : (List.range i).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]; intro p q _ _ hpq; simp [hpq]
        exact h1.filter _
      have hLpos : 0 < L.length := List.length_pos_iff.mpr hne
      have hml : m = L[L.length - 1]'(by omega) := by
        rw [List.getLast?_eq_some_getLast hne] at hq
        exact (Option.some.inj hq).symm.trans (List.getLast_eq_getElem hne)
      apply hno
      refine ⟨i - m - 1, ⟨by omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩⟩
      · have hidx : i - (i - m - 1) - 1 = m := by omega
        simpa only [i, hidx] using hm_ne
      · by_contra hkne
        rcases lt_or_eq_of_le hk2 with hlt | rfl
        · have hkmem : k ∈ L := by
            rw [hL, List.mem_filter, List.mem_range]
            exact ⟨hlt, by simpa [dite_eq_left hk] using hkne⟩
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hkmem
          have hkm : k ≤ m := by
            rw [← hget, hml]
            rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx) with hlt' | heq
            · exact le_of_lt
                (List.pairwise_iff_getElem.mp hpw idx (L.length - 1) hidx (by omega) hlt')
            · simp [heq]
          omega
        · exact hkne rfl

theorem nextBreakOpt_eq_some_of_isBAbove {T : List α} {x : Fin T.length} {b : ℕ}
    (h : IsBAbove T x b) :
    nextBreakOpt T (bwtPos T x).val = some ((bwtPos T x).val + b + 1) := by
  set i := (bwtPos T x).val
  have hi : i < T.length := (bwtPos T x).isLt
  have hb := h.add_one_lt
  rw [nextBreakOpt, dite_eq_left hi]
  set L := (List.range' (i + 1) (T.length - (i + 1))).filter fun k ↦
    if hk : k < T.length then
      decide ((bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) ≠
        (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi))
    else false with hL
  have hmem : i + b + 1 ∈ L := by
    rw [hL, List.mem_filter, List.mem_range'_1]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [dite_eq_left hb, decide_eq_true_eq]
    exact h.break_ne.symm
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  have hLpos : 0 < L.length := List.length_pos_iff.mpr hne
  obtain ⟨m, hm⟩ : ∃ m, L.head? = some m :=
    Option.isSome_iff_exists.mp (by rw [List.head?_eq_some_head hne]; rfl)
  rw [hm]
  congr 1
  have hmmem := List.mem_of_head? hm
  rw [hL, List.mem_filter, List.mem_range'_1] at hmmem
  have hm_lt : m < T.length := by omega
  have hm_ne : (bwtRev T)[m]'(by rw [length_bwtRev]; exact hm_lt) ≠
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by
    simpa [dite_eq_left hm_lt] using hmmem.2
  have hm_ge : i + b + 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    exact hm_ne (h.run_eq m hm_lt (by omega) (by omega))
  have hpw : L.Pairwise (· < ·) := (range'_pairwise_lt _ _).filter _
  have hle : m ≤ i + b + 1 := by
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hm0 : m = L[0]'hLpos := by
      rw [List.head?_eq_some_head hne] at hm
      exact (Option.some.inj hm).symm.trans (List.head_eq_getElem_zero hne)
    rw [← hget, hm0]
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_refl _
    · exact le_of_lt (List.pairwise_iff_getElem.mp hpw 0 idx hLpos hidx hpos)
  omega

theorem nextBreakOpt_eq_none_iff {T : List α} (x : Fin T.length) :
    nextBreakOpt T (bwtPos T x).val = none ↔ ¬ ∃ b, IsBAbove T x b := by
  set i := (bwtPos T x).val
  have hi : i < T.length := (bwtPos T x).isLt
  constructor
  · rintro hnone ⟨b, hb⟩
    rw [nextBreakOpt_eq_some_of_isBAbove hb] at hnone
    cases hnone
  · intro hno
    rw [nextBreakOpt, dite_eq_left hi]
    set L := (List.range' (i + 1) (T.length - (i + 1))).filter fun k ↦
      if hk : k < T.length then
        decide ((bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi))
      else false with hL
    cases hq : L.head? with
    | none => rfl
    | some m =>
      exfalso
      have hmmem := List.mem_of_head? hq
      have hne : L ≠ [] := List.ne_nil_of_mem hmmem
      rw [hL, List.mem_filter, List.mem_range'_1] at hmmem
      have hm_lt : m < T.length := by omega
      have hm_ne : (bwtRev T)[m]'(by rw [length_bwtRev]; exact hm_lt) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by
        simpa [dite_eq_left hm_lt] using hmmem.2
      have hpw : L.Pairwise (· < ·) := (range'_pairwise_lt _ _).filter _
      have hLpos : 0 < L.length := List.length_pos_iff.mpr hne
      have hm0 : m = L[0]'hLpos := by
        rw [List.head?_eq_some_head hne] at hq
        exact (Option.some.inj hq).symm.trans (List.head_eq_getElem_zero hne)
      apply hno
      refine ⟨m - i - 1, ⟨by omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩⟩
      · have hidx : i + (m - i - 1) + 1 = m := by omega
        simpa only [i, hidx] using hm_ne.symm
      · by_contra hkne
        rcases lt_or_eq_of_le hk1 with hlt | rfl
        · have hkmem : k ∈ L := by
            rw [hL, List.mem_filter, List.mem_range'_1]
            exact ⟨⟨by omega, by omega⟩, by simpa [dite_eq_left hk] using hkne⟩
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hkmem
          have hmk : m ≤ k := by
            rw [← hget, hm0]
            rcases Nat.eq_zero_or_pos idx with rfl | hpos
            · exact le_refl _
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw 0 idx hLpos hidx hpos)
          omega
        · exact hkne rfl

theorem sbpr_eq_of_isABelow {T : List α} {x : Fin T.length} {a : ℕ} (h : IsABelow T x a) :
    sbpr T (bwtPos T x).val = maxArgmin (lcpRev T) ((bwtPos T x).val - a) (bwtPos T x).val := by
  rw [sbpr, prevBreakOpt_eq_some_of_isABelow h]
  have ha := h.a_add_one_le
  have hsub : (bwtPos T x).val - a - 1 + 1 = (bwtPos T x).val - a := by omega
  dsimp only
  rw [hsub]

theorem sbpr_eq_zero_of_not_aBelow {T : List α} {x : Fin T.length} (h : ¬ ∃ a, IsABelow T x a) :
    sbpr T (bwtPos T x).val = 0 := by
  rw [sbpr, (prevBreakOpt_eq_none_iff x).mpr h]

theorem sapr_eq_of_isBAbove {T : List α} {x : Fin T.length} {b : ℕ} (h : IsBAbove T x b) :
    sapr T (bwtPos T x).val =
      maxArgmin (lcpRev T) ((bwtPos T x).val + 1) ((bwtPos T x).val + b + 1) := by
  rw [sapr, nextBreakOpt_eq_some_of_isBAbove h]

theorem sapr_eq_zero_of_not_bAbove {T : List α} {x : Fin T.length} (h : ¬ ∃ b, IsBAbove T x b) :
    sapr T (bwtPos T x).val = 0 := by
  rw [sapr, (nextBreakOpt_eq_none_iff x).mpr h]

/-- Existence of a left run break implies `x` is `a`-below for some `a`. -/
theorem exists_isABelow_of_lt_ne {T : List α} {x : Fin T.length} {k : ℕ}
    (hk : k < (bwtPos T x).val)
    (hne : (bwtRev T)[k]'(by rw [length_bwtRev]; have := (bwtPos T x).isLt; omega) ≠
      (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt)) :
    ∃ a, IsABelow T x a := by
  by_contra hno
  have hnone := (prevBreakOpt_eq_none_iff x).mpr hno
  rw [prevBreakOpt, dite_eq_left (bwtPos T x).isLt] at hnone
  have hklt : k < T.length := by have := (bwtPos T x).isLt; omega
  have hkmem : k ∈ (List.range (bwtPos T x).val).filter fun t ↦
      if ht : t < T.length then
        decide ((bwtRev T)[t]'(by rw [length_bwtRev]; exact ht) ≠
          (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt))
      else false := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨hk, by simpa [dite_eq_left hklt] using hne⟩
  have hneL := List.ne_nil_of_mem hkmem
  rw [List.getLast?_eq_some_getLast hneL] at hnone
  cases hnone

/-- Existence of a right run break implies `x` is `b`-above for some `b`. -/
theorem exists_isBAbove_of_gt_ne {T : List α} {x : Fin T.length} {k : ℕ}
    (hk1 : (bwtPos T x).val < k) (hk2 : k < T.length)
    (hne : (bwtRev T)[k]'(by rw [length_bwtRev]; exact hk2) ≠
      (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt)) :
    ∃ b, IsBAbove T x b := by
  by_contra hno
  have hnone := (nextBreakOpt_eq_none_iff x).mpr hno
  rw [nextBreakOpt, dite_eq_left (bwtPos T x).isLt] at hnone
  have hkmem : k ∈ (List.range' ((bwtPos T x).val + 1)
      (T.length - ((bwtPos T x).val + 1))).filter fun t ↦
      if ht : t < T.length then
        decide ((bwtRev T)[t]'(by rw [length_bwtRev]; exact ht) ≠
          (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt))
      else false := by
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨by omega, by omega⟩, by simpa [dite_eq_left hk2] using hne⟩
  have hneL := List.ne_nil_of_mem hkmem
  rw [List.head?_eq_some_head hneL] at hnone
  cases hnone

/-- In a valid text `T`, every position `x` is either `a`-below for some `a` or `b`-above for some
`b` (or both). -/
theorem IsValidText.isABelow_or_isBAbove {T : List α} (hT : IsValidText T) (x : Fin T.length) :
    (∃ a, IsABelow T x a) ∨ (∃ b, IsBAbove T x b) := by
  obtain ⟨j, hjne⟩ := hT.exists_bwtRev_ne (bwtPos T x)
  rcases lt_trichotomy j.val (bwtPos T x).val with hlt | heq | hgt
  · exact Or.inl (exists_isABelow_of_lt_ne hlt hjne)
  · exact absurd (by simp [heq]) hjne
  · exact Or.inr (exists_isBAbove_of_gt_ne hgt j.isLt hjne)

theorem sbpr_lt_length {T : List α} (hT : IsValidText T) {i : ℕ} (hi : i < T.length) :
    sbpr T i < T.length := by
  let x := textPos T ⟨i, hi⟩
  have hbi : (bwtPos T x).val = i := by simp [x, bwtPos_textPos]
  by_cases ha : ∃ a, IsABelow T x a
  · obtain ⟨a, ha⟩ := ha
    rw [← hbi, sbpr_eq_of_isABelow ha]
    have h1 := (maxArgmin_spec (lcpRev T) (Nat.sub_le (bwtPos T x).val a)).2.1
    omega
  · rw [← hbi, sbpr_eq_zero_of_not_aBelow ha]
    exact hT.length_pos

theorem sapr_lt_length {T : List α} (hT : IsValidText T) {i : ℕ} (hi : i < T.length) :
    sapr T i < T.length := by
  let x := textPos T ⟨i, hi⟩
  have hbi : (bwtPos T x).val = i := by simp [x, bwtPos_textPos]
  by_cases hb : ∃ b, IsBAbove T x b
  · obtain ⟨b, hb⟩ := hb
    rw [← hbi, sapr_eq_of_isBAbove hb]
    have h1 := (maxArgmin_spec (lcpRev T)
      (show (bwtPos T x).val + 1 ≤ (bwtPos T x).val + b + 1 by omega)).2.1
    have h2 := hb.add_one_lt
    omega
  · rw [← hbi, sapr_eq_zero_of_not_bAbove hb]
    exact hT.length_pos

theorem slpr_lt_length {T : List α} (hT : IsValidText T) {i : ℕ} (hi : i < T.length) :
    slpr T i < T.length := by
  rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i) (sapr T i) with h | h
  · rw [slpr_eq_maxArgmaxPair, h]; exact sbpr_lt_length hT hi
  · rw [slpr_eq_maxArgmaxPair, h]; exact sapr_lt_length hT hi

/-- For every valid text `T` and rank `i < T.length`, `1 ≤ slpr T i` (`slpr T i` never equals
the dummy sentinel `0`). -/
theorem one_le_slpr {T : List α} (hT : IsValidText T) {i : ℕ} (hi : i < T.length) :
    1 ≤ slpr T i := by
  let x := textPos T ⟨i, hi⟩
  have hbi : (bwtPos T x).val = i := by simp [x, bwtPos_textPos]
  have hlcp0 : (lcpRev T).getD 0 0 = 0 := by
    rw [getD_lcpRev_eq_getElem T hT.length_pos, getElem_lcpRev_zero T hT.length_pos]
  rcases hT.isABelow_or_isBAbove x with ⟨a, ha⟩ | ⟨b, hb⟩
  · have hsb : 1 ≤ sbpr T i := by
      rw [← hbi, sbpr_eq_of_isABelow ha]
      have h1 := (maxArgmin_spec (lcpRev T) (Nat.sub_le (bwtPos T x).val a)).1
      have h2 := ha.a_add_one_le
      omega
    rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i) (sapr T i) with h | h
    · rw [slpr_eq_maxArgmaxPair, h]; exact hsb
    · by_cases hsa : sapr T i = 0
      · have hle : (lcpRev T).getD (sapr T i) 0 ≤ (lcpRev T).getD (sbpr T i) 0 := by
          rw [hsa, hlcp0]; exact Nat.zero_le _
        have hpick : maxArgmaxPair (lcpRev T) (sbpr T i) (sapr T i) = sbpr T i := by
          dsimp only [maxArgmaxPair]
          split_ifs with h1 h2
          · omega
          · rfl
          · rw [hsa]; exact max_eq_left (by omega)
        rw [slpr_eq_maxArgmaxPair, hpick]; exact hsb
      · rw [slpr_eq_maxArgmaxPair, h]; omega
  · have hsa : 1 ≤ sapr T i := by
      rw [← hbi, sapr_eq_of_isBAbove hb]
      have h1 := (maxArgmin_spec (lcpRev T)
        (show (bwtPos T x).val + 1 ≤ (bwtPos T x).val + b + 1 by omega)).1
      omega
    rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i) (sapr T i) with h | h
    · by_cases hsb : sbpr T i = 0
      · have hle : (lcpRev T).getD (sbpr T i) 0 ≤ (lcpRev T).getD (sapr T i) 0 := by
          rw [hsb, hlcp0]; exact Nat.zero_le _
        have hpick := maxArgmaxPair_eq_right_of_ge (lcpRev T) hle (by omega)
        rw [slpr_eq_maxArgmaxPair, hpick]; exact hsa
      · rw [slpr_eq_maxArgmaxPair, h]; omega
    · rw [slpr_eq_maxArgmaxPair, h]; exact hsa

/-! ## Lemma 1, Observations 2–3, and Corollary 1 -/

private theorem lcsLen_take_slice {T : List α} {x y l : ℕ}
    (hy : y < T.length) (hl : l ≤ y) :
    lcsLen (T.take (x + 1)) (slice T (y - l) (y + 1)) =
      min (l + 1) (lcsLen (T.take (x + 1)) (T.take (y + 1))) := by
  have hlen : (slice T (y - l) (y + 1)).length = l + 1 := by
    rw [length_slice T (by omega)]; omega
  have hsuf : slice T (y - l) (y + 1) <:+ T.take (y + 1) := slice_isSuffix_take T _ _
  have hrev_pref : (slice T (y - l) (y + 1)).reverse <+: (T.take (y + 1)).reverse :=
    List.reverse_prefix.mpr hsuf
  have htake : (T.take (y + 1)).reverse.take (l + 1) = (slice T (y - l) (y + 1)).reverse := by
    rw [List.prefix_iff_eq_take, List.length_reverse, hlen] at hrev_pref
    exact hrev_pref.symm
  rw [lcsLen_eq_lcpLen_reverse, lcsLen_eq_lcpLen_reverse]
  have hmin := List.min_lcpLen_eq_of_take_eq (T.take (x + 1)).reverse (m := l + 1)
    (u := (T.take (y + 1)).reverse) (v := (slice T (y - l) (y + 1)).reverse)
    (by rw [htake, List.take_of_length_le (by rw [List.length_reverse, hlen])])
  have hle_right :
      List.lcpLen (T.take (x + 1)).reverse (slice T (y - l) (y + 1)).reverse ≤ l + 1 := by
    simpa only [List.length_reverse, hlen] using
      List.lcpLen_le_length_right (T.take (x + 1)).reverse (slice T (y - l) (y + 1)).reverse
  rw [Nat.min_eq_left hle_right] at hmin
  rw [← hmin, Nat.min_comm]

private theorem lcs_eq_slice_of_len {T : List α} {x : ℕ} (hx : x < T.length) {Q : List α} {m : ℕ}
    (hlen : lcsLen (T.take (x + 1)) Q = m) :
    lcs (T.take (x + 1)) Q = slice T (x + 1 - m) (x + 1) := by
  have hsuf := lcs_isSuffix_left (T.take (x + 1)) Q
  obtain ⟨-, heq⟩ := (isSuffix_take_iff_eq_slice (by omega)).mp hsuf
  rw [length_lcs, hlen] at heq
  exact heq.symm

/-- **Lemma 1 (`a`-below part, `main.tex:207–209`)**:
for a valid text `T`, a non-sentinel position `x` (`x.val ≠ 0`) that is `a`-below with
`i = bwtPos T x`, and any minimizer `k ∈ [i - a, i]` of `lcpRev` on `[i - a, i]`, the longest
common suffix of `T[0..x]` and the run-break string at `i - a` equals the slice of length
`lcpRev[k] + 1` ending at `textPos T k` (and also ending at `x`). -/
theorem lem_rm_from_left_aBelow {T : List α} (hT : IsValidText T)
    {x : Fin T.length} (hx : x.val ≠ 0) {a : ℕ} (ha : IsABelow T x a)
    {k : ℕ} (hk1 : (bwtPos T x).val - a ≤ k) (hk2 : k ≤ (bwtPos T x).val)
    (hmin : ∀ r (hr : r < T.length), (bwtPos T x).val - a ≤ r → r ≤ (bwtPos T x).val →
      (lcpRev T)[k]'(by rw [length_lcpRev]; have := (bwtPos T x).isLt; omega) ≤
        (lcpRev T)[r]'(by rw [length_lcpRev]; exact hr)) :
    let i := (bwtPos T x).val
    let ia : Fin T.length := ⟨i - a, by have := (bwtPos T x).isLt; omega⟩
    let kf : Fin T.length := ⟨k, by have := (bwtPos T x).isLt; omega⟩
    let l_ia := (lcpRev T)[i - a]'(by rw [length_lcpRev]; exact ia.isLt)
    let l_k := (lcpRev T)[k]'(by rw [length_lcpRev]; exact kf.isLt)
    l_ia ≤ (textPos T ia).val ∧ l_k ≤ (textPos T kf).val ∧ l_k ≤ x.val ∧
      lcs (T.take (x.val + 1)) (slice T ((textPos T ia).val - l_ia) ((textPos T ia).val + 1)) =
        slice T ((textPos T kf).val - l_k) ((textPos T kf).val + 1) ∧
      slice T ((textPos T kf).val - l_k) ((textPos T kf).val + 1) =
        slice T (x.val - l_k) (x.val + 1) := by
  set i := (bwtPos T x).val
  have hi : i < T.length := (bwtPos T x).isLt
  let ia : Fin T.length := ⟨i - a, by omega⟩
  let kf : Fin T.length := ⟨k, by omega⟩
  set l_ia := (lcpRev T)[i - a]'(by rw [length_lcpRev]; exact ia.isLt)
  set l_k := (lcpRev T)[k]'(by rw [length_lcpRev]; exact kf.isLt)
  have hchar_ia : T[(textPos T ia).val] = T[x.val] := by
    rw [getElem_textPos_eq_bwtRev, ha.run_eq (i - a) ia.isLt (le_refl _) (Nat.sub_le _ _),
      getElem_bwtRev_bwtPos]
  have hchar_k : T[(textPos T kf).val] = T[x.val] := by
    rw [getElem_textPos_eq_bwtRev, ha.run_eq k kf.isLt hk1 hk2, getElem_bwtRev_bwtPos]
  have htne_ia : (textPos T ia).val ≠ 0 := by
    intro h0
    have h0' : T[x.val] = T[0]'hT.length_pos := by simpa only [h0] using hchar_ia.symm
    exact hx ((hT.getElem_eq_head_iff x.isLt).mp h0')
  have htne_k : (textPos T kf).val ≠ 0 := by
    intro h0
    have h0' : T[x.val] = T[0]'hT.length_pos := by simpa only [h0] using hchar_k.symm
    exact hx ((hT.getElem_eq_head_iff x.isLt).mp h0')
  have hle_ia : l_ia ≤ (textPos T ia).val := lcpRev_le_textPos T htne_ia
  have hle_k : l_k ≤ (textPos T kf).val := lcpRev_le_textPos T htne_k
  have hle_x : l_k ≤ x.val := by
    have h1 := hmin i hi (Nat.sub_le _ _) (le_refl _)
    have h2 : (lcpRev T)[i]'(by rw [length_lcpRev]; exact hi) ≤ x.val := by
      simpa only [textPos_bwtPos] using
        lcpRev_le_textPos T (k := bwtPos T x) (by simpa only [textPos_bwtPos] using hx)
    exact le_trans h1 h2
  have hlcs_len : lcsLen (T.take (x.val + 1))
      (slice T ((textPos T ia).val - l_ia) ((textPos T ia).val + 1)) = l_k + 1 := by
    rw [lcsLen_take_slice (textPos T ia).isLt hle_ia]
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · have hkeq : k = i := by omega
      have hiaeq : textPos T ia = x := by
        have : ia = bwtPos T x := Fin.ext (by simp [ia, i])
        rw [this, textPos_bwtPos]
      have hlk_eq : l_k = l_ia := by simp [l_k, l_ia, hkeq]
      rw [hiaeq, lcsLen_self, List.length_take_of_le (by omega), hlk_eq]
      exact Nat.min_eq_left (by omega)
    · have hia_lt_i : ia.val < i := by dsimp only [ia]; have := ha.a_add_one_le; omega
      have hlcs_xy := lcsLen_take_succ_eq_succ_lcpLen T hx htne_ia hchar_ia.symm
      simp only [bwtPos_textPos] at hlcs_xy
      rw [hlcs_xy, List.lcpLen_comm]
      have hlcp_ge : l_k ≤ List.lcpLen
          (T.reverse.drop ((saRev T)[ia.val]'(by rw [length_saRev]; exact ia.isLt)))
          (T.reverse.drop ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact hi))) := by
        rw [le_lcpLen_drop_saRev_iff T hia_lt_i hi]
        intro r hr hr1 hr2
        exact hmin r hr (by dsimp only [ia] at hr1; omega) hr2
      have hl_ia_ge : l_k ≤ l_ia := hmin (i - a) ia.isLt (le_refl _) (Nat.sub_le _ _)
      have hmin_le : min (l_ia + 1) (List.lcpLen
          (T.reverse.drop ((saRev T)[ia.val]'(by rw [length_saRev]; exact ia.isLt)))
          (T.reverse.drop ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact hi))) + 1) ≤
          l_k + 1 := by
        rcases lt_or_eq_of_le hk1 with hlt | heq
        · have hle := (le_lcpLen_drop_saRev_iff T hia_lt_i hi _).mp (le_refl _) k kf.isLt
            (by dsimp only [ia]; omega) hk2
          dsimp only [i] at hle
          omega
        · have : l_k = l_ia := by simp [l_k, l_ia, heq]
          omega
      omega
  have heq_slices : slice T ((textPos T kf).val - l_k) ((textPos T kf).val + 1) =
      slice T (x.val - l_k) (x.val + 1) := by
    rcases lt_or_eq_of_le hk2 with hlt | heq
    · have hge : l_k + 1 ≤ lcsLen (T.take (x.val + 1)) (T.take ((textPos T kf).val + 1)) := by
        have hlcs_xk := lcsLen_take_succ_eq_succ_lcpLen T hx htne_k hchar_k.symm
        simp only [bwtPos_textPos] at hlcs_xk
        rw [hlcs_xk, List.lcpLen_comm]
        have h1 : l_k ≤ List.lcpLen
            (T.reverse.drop ((saRev T)[kf.val]'(by rw [length_saRev]; exact kf.isLt)))
            (T.reverse.drop ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact hi))) := by
          rw [le_lcpLen_drop_saRev_iff T hlt hi]
          intro r hr hr1 hr2
          exact hmin r hr (by omega) hr2
        omega
      have hEq := slice_eq_of_le_lcsLen T x.isLt (textPos T kf).isLt hge
      have h1 : x.val + 1 - (l_k + 1) = x.val - l_k := by omega
      have h2 : (textPos T kf).val + 1 - (l_k + 1) = (textPos T kf).val - l_k := by omega
      rw [h1, h2] at hEq
      exact hEq.symm
    · have hkf : kf = bwtPos T x := Fin.ext heq
      have htx : textPos T kf = x := by rw [hkf, textPos_bwtPos]
      simp [htx]
  refine ⟨hle_ia, hle_k, hle_x, ?_, heq_slices⟩
  have h1 := lcs_eq_slice_of_len x.isLt hlcs_len
  have hsub : x.val + 1 - (l_k + 1) = x.val - l_k := by omega
  rw [hsub] at h1
  exact h1.trans heq_slices.symm

/-- **Lemma 1 (`b`-above part, `main.tex:209–211`)**:
for a valid text `T`, a non-sentinel position `y` (`y.val ≠ 0`) that is `b`-above with
`j = bwtPos T y`, and any minimizer `l ∈ [j + 1, j + b + 1]` of `lcpRev` on `[j + 1, j + b + 1]`,
the longest common suffix of `T[0..y]` and the run-break string at `j + b` equals the slice of
length `lcpRev[l] + 1` ending at `textPos T (l - 1)` (and also ending at `y`). -/
theorem lem_rm_from_left_bAbove {T : List α} (hT : IsValidText T)
    {y : Fin T.length} (hy : y.val ≠ 0) {b : ℕ} (hb : IsBAbove T y b)
    {l : ℕ} (hl1 : (bwtPos T y).val + 1 ≤ l) (hl2 : l ≤ (bwtPos T y).val + b + 1)
    (hmin : ∀ r (hr : r < T.length), (bwtPos T y).val + 1 ≤ r → r ≤ (bwtPos T y).val + b + 1 →
      (lcpRev T)[l]'(by rw [length_lcpRev]; have := hb.add_one_lt; omega) ≤
        (lcpRev T)[r]'(by rw [length_lcpRev]; exact hr)) :
    let j := (bwtPos T y).val
    let jb : Fin T.length := ⟨j + b, by have := hb.add_one_lt; omega⟩
    let lm1 : Fin T.length := ⟨l - 1, by have := hb.add_one_lt; omega⟩
    let l_jb1 := (lcpRev T)[j + b + 1]'(by rw [length_lcpRev]; exact hb.add_one_lt)
    let l_l := (lcpRev T)[l]'(by rw [length_lcpRev]; have := hb.add_one_lt; omega)
    l_jb1 ≤ (textPos T jb).val ∧ l_l ≤ (textPos T lm1).val ∧ l_l ≤ y.val ∧
      lcs (T.take (y.val + 1)) (slice T ((textPos T jb).val - l_jb1) ((textPos T jb).val + 1)) =
        slice T ((textPos T lm1).val - l_l) ((textPos T lm1).val + 1) ∧
      slice T ((textPos T lm1).val - l_l) ((textPos T lm1).val + 1) =
        slice T (y.val - l_l) (y.val + 1) := by
  set j := (bwtPos T y).val
  have hj : j < T.length := (bwtPos T y).isLt
  have hjb1_lt : j + b + 1 < T.length := hb.add_one_lt
  let jb : Fin T.length := ⟨j + b, by omega⟩
  let lm1 : Fin T.length := ⟨l - 1, by omega⟩
  set l_jb1 := (lcpRev T)[j + b + 1]'(by rw [length_lcpRev]; exact hjb1_lt)
  set l_l := (lcpRev T)[l]'(by rw [length_lcpRev]; omega)
  have hchar_jb : T[(textPos T jb).val] = T[y.val] := by
    rw [getElem_textPos_eq_bwtRev, hb.run_eq (j + b) jb.isLt (by omega) (le_refl _),
      getElem_bwtRev_bwtPos]
  have hchar_lm1 : T[(textPos T lm1).val] = T[y.val] := by
    rw [getElem_textPos_eq_bwtRev, hb.run_eq (l - 1) lm1.isLt (by omega) (by omega),
      getElem_bwtRev_bwtPos]
  have htne_jb : (textPos T jb).val ≠ 0 := by
    intro h0
    have h0' : T[y.val] = T[0]'hT.length_pos := by simpa only [h0] using hchar_jb.symm
    exact hy ((hT.getElem_eq_head_iff y.isLt).mp h0')
  have htne_lm1 : (textPos T lm1).val ≠ 0 := by
    intro h0
    have h0' : T[y.val] = T[0]'hT.length_pos := by simpa only [h0] using hchar_lm1.symm
    exact hy ((hT.getElem_eq_head_iff y.isLt).mp h0')
  have hle_jb : l_jb1 ≤ (textPos T jb).val := by
    have h := lcpRev_le_textPos_pred T (k := ⟨j + b + 1, hjb1_lt⟩) (show 0 < j + b + 1 by omega)
      (by simpa [jb] using htne_jb)
    simpa [jb, l_jb1] using h
  have hle_lm1 : l_l ≤ (textPos T lm1).val := by
    have h := lcpRev_le_textPos_pred T (k := ⟨l, by omega⟩) (show 0 < l by omega) htne_lm1
    simpa [l_l] using h
  have hle_y : l_l ≤ y.val := by
    have h1 := hmin (j + 1) (by omega) (le_refl _) (by omega)
    have h2 : (lcpRev T)[j + 1]'(by rw [length_lcpRev]; omega) ≤ y.val := by
      have hfin : (⟨j + 1 - 1, by omega⟩ : Fin T.length) = bwtPos T y := Fin.ext (by simp [j])
      have h := lcpRev_le_textPos_pred T (k := ⟨j + 1, by omega⟩) (show 0 < j + 1 by omega)
        (by rw [hfin, textPos_bwtPos]; exact hy)
      rw [hfin, textPos_bwtPos] at h
      exact h
    exact le_trans h1 h2
  have hlcs_len : lcsLen (T.take (y.val + 1))
      (slice T ((textPos T jb).val - l_jb1) ((textPos T jb).val + 1)) = l_l + 1 := by
    rw [lcsLen_take_slice (textPos T jb).isLt hle_jb]
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · have hleq : l = j + 1 := by omega
      have hjbeq : textPos T jb = y := by
        have : jb = bwtPos T y := Fin.ext (by simp [jb, j])
        rw [this, textPos_bwtPos]
      have hll_eq : l_l = l_jb1 := by simp [l_l, l_jb1, hleq]
      rw [hjbeq, lcsLen_self, List.length_take_of_le (by omega), hll_eq]
      exact Nat.min_eq_left (by omega)
    · have hj_lt_jb : j < jb.val := by dsimp only [jb]; omega
      have hlcs_yjb := lcsLen_take_succ_eq_succ_lcpLen T hy htne_jb hchar_jb.symm
      simp only [bwtPos_textPos] at hlcs_yjb
      rw [hlcs_yjb]
      have hlcp_ge : l_l ≤ List.lcpLen
          (T.reverse.drop ((saRev T)[(bwtPos T y).val]'(by rw [length_saRev]; exact hj)))
          (T.reverse.drop ((saRev T)[jb.val]'(by rw [length_saRev]; exact jb.isLt))) := by
        rw [le_lcpLen_drop_saRev_iff T hj_lt_jb jb.isLt]
        intro r hr hr1 hr2
        exact hmin r hr (by omega) (by dsimp only [jb] at hr2; omega)
      have hl_jb1_ge : l_l ≤ l_jb1 := hmin (j + b + 1) hjb1_lt (by omega) (le_refl _)
      have hmin_le : min (l_jb1 + 1) (List.lcpLen
          (T.reverse.drop ((saRev T)[(bwtPos T y).val]'(by rw [length_saRev]; exact hj)))
          (T.reverse.drop ((saRev T)[jb.val]'(by rw [length_saRev]; exact jb.isLt))) + 1) ≤
            l_l + 1 := by
        rcases lt_or_eq_of_le hl2 with hlt | heq
        · have hle := (le_lcpLen_drop_saRev_iff T hj_lt_jb jb.isLt _).mp (le_refl _) l
            (by omega) (by omega) (by dsimp only [jb]; omega)
          dsimp only [j] at hle
          omega
        · have : l_l = l_jb1 := by simp [l_l, l_jb1, heq]
          omega
      omega
  have heq_slices : slice T ((textPos T lm1).val - l_l) ((textPos T lm1).val + 1) =
      slice T (y.val - l_l) (y.val + 1) := by
    rcases lt_or_eq_of_le (show j ≤ l - 1 by omega) with hlt | heq
    · have hge : l_l + 1 ≤ lcsLen (T.take (y.val + 1)) (T.take ((textPos T lm1).val + 1)) := by
        have hlcs_yl := lcsLen_take_succ_eq_succ_lcpLen T hy htne_lm1 hchar_lm1.symm
        simp only [bwtPos_textPos] at hlcs_yl
        rw [hlcs_yl]
        have h1 : l_l ≤ List.lcpLen
            (T.reverse.drop ((saRev T)[(bwtPos T y).val]'(by rw [length_saRev]; exact hj)))
            (T.reverse.drop ((saRev T)[lm1.val]'(by rw [length_saRev]; exact lm1.isLt))) := by
          rw [le_lcpLen_drop_saRev_iff T hlt lm1.isLt]
          intro r hr hr1 hr2
          exact hmin r hr (by omega) (by omega)
        omega
      have hEq := slice_eq_of_le_lcsLen T y.isLt (textPos T lm1).isLt hge
      have h1 : y.val + 1 - (l_l + 1) = y.val - l_l := by omega
      have h2 : (textPos T lm1).val + 1 - (l_l + 1) = (textPos T lm1).val - l_l := by omega
      rw [h1, h2] at hEq
      exact hEq.symm
    · have hlm : lm1 = bwtPos T y := Fin.ext heq.symm
      have hty : textPos T lm1 = y := by rw [hlm, textPos_bwtPos]
      simp [hty]
  refine ⟨hle_jb, hle_lm1, hle_y, ?_, heq_slices⟩
  have h1 := lcs_eq_slice_of_len y.isLt hlcs_len
  have hsub : y.val + 1 - (l_l + 1) = y.val - l_l := by omega
  rw [hsub] at h1
  exact h1.trans heq_slices.symm

/-- **Observation 2** (`\label{obs:right-max-from-left}`, `main.tex:221–223`):
for `x` (`x.val ≠ 0`) that is `a`-below with `i = bwtPos T x` and `c = T[x]`, no `c`-run break
`j < i - a` induces a run-break string sharing a longer common suffix with `T[0..x]` than the
closest left run-break `i - a` does. -/
theorem obs_right_max_from_left {T : List α} (hT : IsValidText T)
    {x : Fin T.length} (hx : x.val ≠ 0) {a : ℕ} (ha : IsABelow T x a)
    {j : ℕ} (hjbr : IsCRunBreak T T[x.val] j) (hjlt : j < (bwtPos T x).val - a)
    {j' : Fin T.length} (hside : j'.val = j - 1 ∨ j'.val = j)
    (hj'c : (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt) = T[x.val]) :
    let i := (bwtPos T x).val
    let ia : Fin T.length := ⟨i - a, by have := (bwtPos T x).isLt; omega⟩
    let l_j := (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjbr.isRunBreak.lt_length)
    let l_ia := (lcpRev T)[i - a]'(by rw [length_lcpRev]; exact ia.isLt)
    lcsLen (slice T ((textPos T j').val - l_j) ((textPos T j').val + 1)) (T.take (x.val + 1)) ≤
      lcsLen (T.take (x.val + 1))
        (slice T ((textPos T ia).val - l_ia) ((textPos T ia).val + 1)) := by
  dsimp only
  have hi : (bwtPos T x).val < T.length := (bwtPos T x).isLt
  let ia : Fin T.length := ⟨(bwtPos T x).val - a, by omega⟩
  set l_j := (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjbr.isRunBreak.lt_length)
  set l_ia := (lcpRev T)[(bwtPos T x).val - a]'(by rw [length_lcpRev]; exact ia.isLt)
  have hcne : T[x.val] ≠ T[0]'hT.length_pos := fun h ↦ hx ((hT.getElem_eq_head_iff x.isLt).mp h)
  have hle_j : l_j ≤ (textPos T j').val :=
    (run_break_slice_isCRightExtension hT hjbr.isRunBreak hside (by rw [hj'c]; exact hcne)).1
  have htne_j' : (textPos T j').val ≠ 0 := by
    intro h0; exact hcne (hj'c.symm.trans ((hT.bwtRev_eq_head_iff j').mpr h0))
  have hchar_j' : T[(textPos T j').val] = T[x.val] := by
    rw [getElem_textPos_eq_bwtRev, hj'c]
  set k := maxArgmin (lcpRev T) ((bwtPos T x).val - a) (bwtPos T x).val
  obtain ⟨hk1, hk2, hmin_d, -⟩ := maxArgmin_spec (lcpRev T) (Nat.sub_le (bwtPos T x).val a)
  have hmin : ∀ r (hr : r < T.length), (bwtPos T x).val - a ≤ r → r ≤ (bwtPos T x).val →
      (lcpRev T)[k]'(by rw [length_lcpRev]; omega) ≤
        (lcpRev T)[r]'(by rw [length_lcpRev]; exact hr) := by
    intro r hr hr1 hr2
    have := hmin_d r hr1 hr2
    rwa [getD_lcpRev_eq_getElem T (by omega), getD_lcpRev_eq_getElem T hr] at this
  have hlem := lem_rm_from_left_aBelow hT hx ha hk1 hk2 hmin
  have hrhs_len : lcsLen (T.take (x.val + 1))
      (slice T ((textPos T ia).val - l_ia) ((textPos T ia).val + 1)) =
      (lcpRev T)[k]'(by rw [length_lcpRev]; omega) + 1 := by
    rw [← length_lcs, hlem.2.2.2.1, hlem.2.2.2.2, length_slice T (by omega)]
    have := hlem.2.2.1
    dsimp only [k] at this ⊢; omega
  have hlcs_xj' := lcsLen_take_succ_eq_succ_lcpLen T hx htne_j' hchar_j'.symm
  simp only [bwtPos_textPos] at hlcs_xj'
  rw [hrhs_len, lcsLen_comm, lcsLen_take_slice (textPos T j').isLt hle_j, hlcs_xj',
    List.lcpLen_comm]
  have hj'_lt : j'.val < (bwtPos T x).val := by omega
  have hle_k : List.lcpLen
      (T.reverse.drop ((saRev T)[j'.val]'(by rw [length_saRev]; exact j'.isLt)))
      (T.reverse.drop ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact hi))) ≤
      (lcpRev T)[k]'(by rw [length_lcpRev]; omega) :=
    (le_lcpLen_drop_saRev_iff T hj'_lt hi _).mp (le_refl _) k (by omega) (by omega) hk2
  omega

/-- **Observation 3** (`\label{obs:right-max-from-right}`, `main.tex:230–232`):
for `x` (`x.val ≠ 0`) that is `b`-above with `i = bwtPos T x` and `c = T[x]`, no `c`-run break
`j > i + b + 1` induces a run-break string sharing a longer common suffix with `T[0..x]` than the
closest right run-break `i + b + 1` does. -/
theorem obs_right_max_from_right {T : List α} (hT : IsValidText T)
    {x : Fin T.length} (hx : x.val ≠ 0) {b : ℕ} (hb : IsBAbove T x b)
    {j : ℕ} (hjbr : IsCRunBreak T T[x.val] j) (hjgt : (bwtPos T x).val + b + 1 < j)
    {j' : Fin T.length} (hside : j'.val = j - 1 ∨ j'.val = j)
    (hj'c : (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt) = T[x.val]) :
    let i := (bwtPos T x).val
    let ib : Fin T.length := ⟨i + b, by have := hb.add_one_lt; omega⟩
    let l_j := (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjbr.isRunBreak.lt_length)
    let l_ib1 := (lcpRev T)[i + b + 1]'(by rw [length_lcpRev]; exact hb.add_one_lt)
    lcsLen (slice T ((textPos T j').val - l_j) ((textPos T j').val + 1)) (T.take (x.val + 1)) ≤
      lcsLen (T.take (x.val + 1))
        (slice T ((textPos T ib).val - l_ib1) ((textPos T ib).val + 1)) := by
  dsimp only
  have hi : (bwtPos T x).val < T.length := (bwtPos T x).isLt
  let ib : Fin T.length := ⟨(bwtPos T x).val + b, by have := hb.add_one_lt; omega⟩
  set l_j := (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjbr.isRunBreak.lt_length)
  set l_ib1 := (lcpRev T)[(bwtPos T x).val + b + 1]'(by rw [length_lcpRev]; exact hb.add_one_lt)
  have hcne : T[x.val] ≠ T[0]'hT.length_pos := fun h ↦ hx ((hT.getElem_eq_head_iff x.isLt).mp h)
  have hle_j : l_j ≤ (textPos T j').val :=
    (run_break_slice_isCRightExtension hT hjbr.isRunBreak hside (by rw [hj'c]; exact hcne)).1
  have htne_j' : (textPos T j').val ≠ 0 := by
    intro h0; exact hcne (hj'c.symm.trans ((hT.bwtRev_eq_head_iff j').mpr h0))
  have hchar_j' : T[(textPos T j').val] = T[x.val] := by
    rw [getElem_textPos_eq_bwtRev, hj'c]
  set l := maxArgmin (lcpRev T) ((bwtPos T x).val + 1) ((bwtPos T x).val + b + 1)
  obtain ⟨hl1, hl2, hmin_d, -⟩ := maxArgmin_spec (lcpRev T)
    (by omega : (bwtPos T x).val + 1 ≤ (bwtPos T x).val + b + 1)
  have hmin : ∀ r (hr : r < T.length), (bwtPos T x).val + 1 ≤ r → r ≤ (bwtPos T x).val + b + 1 →
      (lcpRev T)[l]'(by rw [length_lcpRev]; have := hb.add_one_lt; omega) ≤
        (lcpRev T)[r]'(by rw [length_lcpRev]; exact hr) := by
    intro r hr hr1 hr2
    have := hmin_d r hr1 hr2
    rwa [getD_lcpRev_eq_getElem T (by have := hb.add_one_lt; omega),
      getD_lcpRev_eq_getElem T hr] at this
  have hlem := lem_rm_from_left_bAbove hT hx hb hl1 hl2 hmin
  have hrhs_len : lcsLen (T.take (x.val + 1))
      (slice T ((textPos T ib).val - l_ib1) ((textPos T ib).val + 1)) =
      (lcpRev T)[l]'(by rw [length_lcpRev]; have := hb.add_one_lt; omega) + 1 := by
    rw [← length_lcs, hlem.2.2.2.1, hlem.2.2.2.2, length_slice T (by omega)]
    have := hlem.2.2.1
    dsimp only [l] at this ⊢; omega
  have hlcs_xj' := lcsLen_take_succ_eq_succ_lcpLen T hx htne_j' hchar_j'.symm
  simp only [bwtPos_textPos] at hlcs_xj'
  rw [hrhs_len, lcsLen_comm, lcsLen_take_slice (textPos T j').isLt hle_j, hlcs_xj']
  have hi_lt_j' : (bwtPos T x).val < j'.val := by omega
  have hle_l : List.lcpLen
      (T.reverse.drop ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact hi)))
      (T.reverse.drop ((saRev T)[j'.val]'(by rw [length_saRev]; exact j'.isLt))) ≤
      (lcpRev T)[l]'(by rw [length_lcpRev]; have := hb.add_one_lt; omega) :=
    (le_lcpLen_drop_saRev_iff T hi_lt_j' j'.isLt _).mp (le_refl _) l
      (by have := hb.add_one_lt; omega) (by omega) (by omega)
  omega

/-- Key structural property of `slpr T i`: `slpr T i` comes from either `sbpr` (`≤ i`, with
`lcpRev[slpr i] ≤ lcpRev[k]` on `[i - a, i]`) or `sapr` (`> i`, with `lcpRev[slpr i] ≤ lcpRev[k]`
on `[i + 1, i + b + 1]`). -/
theorem slpr_interval_lcp_ge {T : List α} (hT : IsValidText T) (x : Fin T.length) :
    let i := (bwtPos T x).val
    let j := slpr T i
    (j ≤ i ∧ ∃ a, IsABelow T x a ∧ i - a ≤ j ∧
      ∀ k (hk : k < T.length), i - a ≤ k → k ≤ i →
        (lcpRev T)[j]'(by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T x).isLt) ≤
          (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk)) ∨
    (i < j ∧ ∃ b, IsBAbove T x b ∧ j ≤ i + b + 1 ∧
      ∀ k (hk : k < T.length), i + 1 ≤ k → k ≤ i + b + 1 →
        (lcpRev T)[j]'(by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T x).isLt) ≤
          (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk)) := by
  dsimp only
  have hi : (bwtPos T x).val < T.length := (bwtPos T x).isLt
  have hj1 : 1 ≤ slpr T (bwtPos T x).val := one_le_slpr hT hi
  have hjlt : slpr T (bwtPos T x).val < T.length := slpr_lt_length hT hi
  rcases maxArgmaxPair_mem (lcpRev T) (sbpr T (bwtPos T x).val) (sapr T (bwtPos T x).val) with
    hsb | hsa
  · have hjsb : slpr T (bwtPos T x).val = sbpr T (bwtPos T x).val := by rw [← hsb]; rfl
    have ha : ∃ a, IsABelow T x a := by
      by_contra hno
      have h0 := sbpr_eq_zero_of_not_aBelow hno
      omega
    obtain ⟨a, ha⟩ := ha
    have hsb_eq : slpr T (bwtPos T x).val =
        maxArgmin (lcpRev T) ((bwtPos T x).val - a) (bwtPos T x).val :=
      hjsb.trans (sbpr_eq_of_isABelow ha)
    obtain ⟨h1, h2, hmin_d, -⟩ := maxArgmin_spec (lcpRev T) (Nat.sub_le (bwtPos T x).val a)
    left
    refine ⟨by omega, a, ha, by omega, fun k hk hk1 hk2 ↦ ?_⟩
    have := hmin_d k hk1 hk2
    rwa [← hsb_eq, getD_lcpRev_eq_getElem T hjlt, getD_lcpRev_eq_getElem T hk] at this
  · have hjsa : slpr T (bwtPos T x).val = sapr T (bwtPos T x).val := by rw [← hsa]; rfl
    have hb : ∃ b, IsBAbove T x b := by
      by_contra hno
      have h0 := sapr_eq_zero_of_not_bAbove hno
      omega
    obtain ⟨b, hb⟩ := hb
    have hsa_eq : slpr T (bwtPos T x).val =
        maxArgmin (lcpRev T) ((bwtPos T x).val + 1) ((bwtPos T x).val + b + 1) :=
      hjsa.trans (sapr_eq_of_isBAbove hb)
    obtain ⟨h1, h2, hmin_d, -⟩ := maxArgmin_spec (lcpRev T)
      (by omega : (bwtPos T x).val + 1 ≤ (bwtPos T x).val + b + 1)
    right
    refine ⟨by omega, b, hb, by omega, fun k hk hk1 hk2 ↦ ?_⟩
    have := hmin_d k hk1 hk2
    rwa [← hsa_eq, getD_lcpRev_eq_getElem T hjlt, getD_lcpRev_eq_getElem T hk] at this

/-- Every right-extension suffixing `T[0..x]` (`x > 0`) has length at most
`lcpRev[slpr (bwt x)] + 1` (and hence suffixes `slice T (x - lcpRev[slpr (bwt x)]) (x + 1)`). -/
theorem length_le_of_isRightExtension_isSuffix {T : List α} (hT : IsValidText T)
    {x : Fin T.length} (hx : x.val ≠ 0) {w : List α}
    (hre : IsRightExtension T w) (hsuf : w <:+ T.take (x.val + 1)) :
    w.length ≤
      (lcpRev T)[slpr T (bwtPos T x).val]'(by
        rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T x).isLt) + 1 := by
  set i := (bwtPos T x).val
  have hi : i < T.length := (bwtPos T x).isLt
  set j := slpr T i
  have hjlt : j < T.length := slpr_lt_length hT hi
  obtain ⟨c, hcre⟩ := (isRightExtension_iff T w).mp hre
  obtain ⟨u, -, rfl, -⟩ := (isCRightExtension_iff T w c).mp hcre
  have hcx : c = T[x.val] := by
    obtain ⟨p, hp⟩ := hsuf
    have hlast := congrArg List.getLast? hp
    rw [← List.append_assoc, List.getLast?_concat, List.take_add_one,
      List.getElem?_eq_getElem x.isLt, Option.toList_some, List.getLast?_concat] at hlast
    exact Option.some.inj hlast
  subst hcx
  have hcne : T[x.val] ≠ T[0]'hT.length_pos := fun h ↦ hx ((hT.getElem_eq_head_iff x.isLt).mp h)
  obtain ⟨r, hrbr, r', hrside, hr'c, -, hwsuf⟩ := obs_run_break_right_ext hT hcne hcre
  set lr := (lcpRev T)[r]'(by rw [length_lcpRev]; exact hrbr.isRunBreak.lt_length)
  set Q := slice T ((textPos T r').val - lr) ((textPos T r').val + 1)
  have hlen_le_lcs : (u ++ [T[x.val]]).length ≤ lcsLen Q (T.take (x.val + 1)) := by
    rw [le_lcsLen_iff]
    refine ⟨hwsuf.length_le, hsuf.length_le, ?_⟩
    obtain ⟨p1, hp1⟩ := hsuf
    have hp1len : p1.length = (T.take (x.val + 1)).length - (u ++ [T[x.val]]).length := by
      have := congrArg List.length hp1; rw [List.length_append] at this; omega
    obtain ⟨p2, hp2⟩ := hwsuf
    have hp2len : p2.length = Q.length - (u ++ [T[x.val]]).length := by
      have := congrArg List.length hp2; rw [List.length_append] at this; omega
    rw [← hp1len, ← hp1, List.drop_left, ← hp2len, ← hp2, List.drop_left]
  have hge_sb : (lcpRev T).getD (sbpr T i) 0 ≤
      (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjlt) := by
    have := le_getD_maxArgmaxPair_left (lcpRev T) (sbpr T i) (sapr T i)
    rwa [← slpr_eq_maxArgmaxPair, getD_lcpRev_eq_getElem T hjlt] at this
  have hge_sa : (lcpRev T).getD (sapr T i) 0 ≤
      (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjlt) := by
    have := le_getD_maxArgmaxPair_right (lcpRev T) (sbpr T i) (sapr T i)
    rwa [← slpr_eq_maxArgmaxPair, getD_lcpRev_eq_getElem T hjlt] at this
  rcases le_or_gt r i with hri | hir
  · have ha_ex : ∃ a, IsABelow T x a := by
      have hr1 := hrbr.isRunBreak.one_le
      have hne := hrbr.isRunBreak.ne
      by_cases h1 : (bwtRev T)[r - 1]'(by rw [length_bwtRev]; omega) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi)
      · exact exists_isABelow_of_lt_ne (by omega) h1
      · push Not at h1
        rcases lt_or_eq_of_le hri with hlt | rfl
        · exact exists_isABelow_of_lt_ne hlt (fun heq ↦ hne (h1.trans heq.symm))
        · exact absurd h1 hne
    obtain ⟨a, ha⟩ := ha_ex
    have hr_le_ia : r ≤ i - a := by
      by_contra hgt
      push Not at hgt
      have h1 := ha.run_eq (r - 1) (by have := hrbr.isRunBreak.lt_length; omega)
        (by omega) (by omega)
      have h2 := ha.run_eq r hrbr.isRunBreak.lt_length (by omega) hri
      exact hrbr.isRunBreak.ne (h1.trans h2.symm)
    have hsb_eq := sbpr_eq_of_isABelow ha
    set ks := maxArgmin (lcpRev T) (i - a) i
    obtain ⟨hks1, hks2, hks_min_d, -⟩ := maxArgmin_spec (lcpRev T) (Nat.sub_le i a)
    have hks_min : ∀ t (ht : t < T.length), i - a ≤ t → t ≤ i →
        (lcpRev T)[ks]'(by rw [length_lcpRev]; omega) ≤
          (lcpRev T)[t]'(by rw [length_lcpRev]; exact ht) := by
      intro t ht ht1 ht2
      have := hks_min_d t ht1 ht2
      rwa [getD_lcpRev_eq_getElem T (by omega), getD_lcpRev_eq_getElem T ht] at this
    have hlem := lem_rm_from_left_aBelow hT hx ha hks1 hks2 hks_min
    have hks_le_j : (lcpRev T)[ks]'(by rw [length_lcpRev]; omega) ≤
        (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjlt) := by
      rw [hsb_eq, getD_lcpRev_eq_getElem T (by omega)] at hge_sb
      exact hge_sb
    have hia_lcs : lcsLen (T.take (x.val + 1))
        (slice T ((textPos T ⟨(bwtPos T x).val - a, by omega⟩).val -
            (lcpRev T)[(bwtPos T x).val - a]'(by rw [length_lcpRev]; omega))
          ((textPos T ⟨(bwtPos T x).val - a, by omega⟩).val + 1)) =
        (lcpRev T)[ks]'(by rw [length_lcpRev]; omega) + 1 := by
      rw [← length_lcs, hlem.2.2.2.1, hlem.2.2.2.2, length_slice T (by omega)]
      have := hlem.2.2.1
      dsimp only [ks, i] at this ⊢; omega
    rcases lt_or_eq_of_le hr_le_ia with hrlt | hreq
    · have hobs := obs_right_max_from_left hT hx ha hrbr hrlt hrside hr'c
      dsimp only [Q, lr, j, i] at hlen_le_lcs hks_le_j hia_lcs hobs ⊢
      omega
    · subst hreq
      have hr'eq : r' = ⟨(bwtPos T x).val - a, by omega⟩ := by
        rcases hrside with h1 | h2
        · exfalso
          have hne := ha.break_ne
          rw [getElem_bwtRev_bwtPos] at hne
          exact hne (by simpa only [h1] using hr'c)
        · exact Fin.ext h2
      have hQeq : Q = slice T ((textPos T ⟨(bwtPos T x).val - a, by omega⟩).val -
          (lcpRev T)[(bwtPos T x).val - a]'(by rw [length_lcpRev]; omega))
          ((textPos T ⟨(bwtPos T x).val - a, by omega⟩).val + 1) := by
        simp [Q, lr, hr'eq, i]
      rw [hQeq, lcsLen_comm] at hlen_le_lcs
      dsimp only [j, i] at hlen_le_lcs hks_le_j hia_lcs ⊢
      omega
  · have hb_ex : ∃ b, IsBAbove T x b := by
      have hr2 := hrbr.isRunBreak.lt_length
      have hne := hrbr.isRunBreak.ne
      by_cases h1 : (bwtRev T)[r]'(by rw [length_bwtRev]; exact hr2) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi)
      · exact exists_isBAbove_of_gt_ne hir hr2 h1
      · push Not at h1
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hir) with hlt | heq
        · exact exists_isBAbove_of_gt_ne (by omega) (by omega) (fun heq2 ↦ hne (heq2.trans h1.symm))
        · have hsub : r - 1 = i := by omega
          exact absurd (by simpa only [hsub] using h1.symm) hne
    obtain ⟨b, hb⟩ := hb_ex
    have hib_le_r : i + b + 1 ≤ r := by
      by_contra hlt
      push Not at hlt
      have h1 := hb.run_eq (r - 1) (by have := hrbr.isRunBreak.lt_length; omega)
        (by omega) (by omega)
      have h2 := hb.run_eq r hrbr.isRunBreak.lt_length (by omega) (by omega)
      exact hrbr.isRunBreak.ne (h1.trans h2.symm)
    have hsa_eq := sapr_eq_of_isBAbove hb
    set ls := maxArgmin (lcpRev T) (i + 1) (i + b + 1)
    obtain ⟨hls1, hls2, hls_min_d, -⟩ := maxArgmin_spec (lcpRev T) (by omega : i + 1 ≤ i + b + 1)
    have hls_min : ∀ t (ht : t < T.length), i + 1 ≤ t → t ≤ i + b + 1 →
        (lcpRev T)[ls]'(by rw [length_lcpRev]; have := hb.add_one_lt; omega) ≤
          (lcpRev T)[t]'(by rw [length_lcpRev]; exact ht) := by
      intro t ht ht1 ht2
      have := hls_min_d t ht1 ht2
      rwa [getD_lcpRev_eq_getElem T (by have := hb.add_one_lt; omega),
        getD_lcpRev_eq_getElem T ht] at this
    have hlem := lem_rm_from_left_bAbove hT hx hb hls1 hls2 hls_min
    have hls_le_j : (lcpRev T)[ls]'(by rw [length_lcpRev]; have := hb.add_one_lt; omega) ≤
        (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjlt) := by
      rw [hsa_eq, getD_lcpRev_eq_getElem T (by have := hb.add_one_lt; omega)] at hge_sa
      exact hge_sa
    have hib_lcs : lcsLen (T.take (x.val + 1))
        (slice T ((textPos T ⟨(bwtPos T x).val + b, by have := hb.add_one_lt; omega⟩).val -
            (lcpRev T)[(bwtPos T x).val + b + 1]'(by rw [length_lcpRev]; exact hb.add_one_lt))
          ((textPos T ⟨(bwtPos T x).val + b, by have := hb.add_one_lt; omega⟩).val + 1)) =
        (lcpRev T)[ls]'(by rw [length_lcpRev]; have := hb.add_one_lt; omega) + 1 := by
      rw [← length_lcs, hlem.2.2.2.1, hlem.2.2.2.2, length_slice T (by omega)]
      have := hlem.2.2.1
      dsimp only [ls, i] at this ⊢; omega
    rcases lt_or_eq_of_le hib_le_r with hrgt | hreq
    · have hobs := obs_right_max_from_right hT hx hb hrbr hrgt hrside hr'c
      dsimp only [Q, lr, j, i] at hlen_le_lcs hls_le_j hib_lcs hobs ⊢
      omega
    · subst hreq
      have hr'eq : r' = ⟨(bwtPos T x).val + b, by have := hb.add_one_lt; omega⟩ := by
        rcases hrside with h1 | h2
        · exact Fin.ext (by dsimp only [i] at h1 ⊢; omega)
        · exfalso
          have hne := hb.break_ne
          rw [getElem_bwtRev_bwtPos] at hne
          exact hne (by simpa only [h2] using hr'c.symm)
      have hQeq : Q = slice T
          ((textPos T ⟨(bwtPos T x).val + b, by have := hb.add_one_lt; omega⟩).val -
            (lcpRev T)[(bwtPos T x).val + b + 1]'(by rw [length_lcpRev]; exact hb.add_one_lt))
          ((textPos T ⟨(bwtPos T x).val + b, by have := hb.add_one_lt; omega⟩).val + 1) := by
        simp [Q, lr, hr'eq, i]
      rw [hQeq, lcsLen_comm] at hlen_le_lcs
      dsimp only [j, i] at hlen_le_lcs hls_le_j hib_lcs ⊢
      omega

/-- Helper for Corollary 1: a slice `slice T (x - l) (x + 1)` (`x ≠ 0`) that suffixes the
run-break string of a run break `r` with `l ≤ lcpRev[r]` is itself a right-extension. -/
private theorem isRightExtension_of_suffix_runBreak {T : List α} (hT : IsValidText T)
    {x : Fin T.length} (hx : x.val ≠ 0) {l : ℕ} (hl : l ≤ x.val)
    {r : ℕ} (hbr : IsRunBreak T r) {side other : Fin T.length}
    (hso : (side.val = r ∧ other.val = r - 1) ∨ (side.val = r - 1 ∧ other.val = r))
    (hchar_side : (bwtRev T)[side.val]'(by rw [length_bwtRev]; exact side.isLt) = T[x.val])
    (hl_le : l ≤ (lcpRev T)[r]'(by rw [length_lcpRev]; exact hbr.lt_length))
    (hsuf : slice T (x.val - l) (x.val + 1) <:+ T.take ((textPos T side).val + 1)) :
    IsRightExtension T (slice T (x.val - l) (x.val + 1)) := by
  set u := slice T (x.val - l) x.val
  have hulen : u.length = l := by rw [length_slice T (le_of_lt x.isLt)]; omega
  have hw_eq : slice T (x.val - l) (x.val + 1) = u ++ [T[x.val]] :=
    (slice_append_singleton T (by omega) x.isLt).symm
  rw [isRightExtension_iff]
  refine ⟨T[x.val], (isCRightExtension_iff _ _ _).mpr ⟨u, ?_, hw_eq, slice_isInfix T _ _⟩⟩
  rw [isRightMaximal_iff]
  refine ⟨slice_isInfix T _ _, ?_⟩
  have hchar_ts : T[(textPos T side).val] = T[x.val] := by
    rw [getElem_textPos_eq_bwtRev, hchar_side]
  have htne_s : (textPos T side).val ≠ 0 := by
    intro h0
    have h0' : T[x.val] = T[0]'hT.length_pos := by simpa only [h0] using hchar_ts.symm
    exact hx ((hT.getElem_eq_head_iff x.isLt).mp h0')
  have hu_suf : u <:+ T.take (textPos T side).val := by
    rw [hw_eq, List.take_add_one, List.getElem?_eq_getElem (textPos T side).isLt,
      Option.toList_some, hchar_ts] at hsuf
    obtain ⟨p, hp⟩ := hsuf
    rw [← List.append_assoc] at hp
    exact ⟨p, List.append_inj_left' hp rfl⟩
  have hpref_side : u.reverse <+:
      T.reverse.drop ((saRev T)[side.val]'(by rw [length_saRev]; exact side.isLt)) := by
    rw [reverse_prefix_drop_saRev_iff]
    exact Or.inr ⟨htne_s, hu_suf⟩
  have hlcp := getElem_lcpRev_of_pos T hbr.lt_length (by have := hbr.one_le; omega)
  have htake := (List.le_lcpLen_iff.mp (hlcp ▸ hl_le)).2.2
  have hpref_other : u.reverse <+:
      T.reverse.drop ((saRev T)[other.val]'(by rw [length_saRev]; exact other.isLt)) := by
    rw [List.prefix_iff_eq_take, List.length_reverse, hulen] at hpref_side ⊢
    rcases hso with ⟨hs, ho⟩ | ⟨hs, ho⟩
    · simp only [hs] at hpref_side
      simp only [ho]
      exact hpref_side.trans htake.symm
    · simp only [hs] at hpref_side
      simp only [ho]
      exact hpref_side.trans htake
  have hne_other : (bwtRev T)[other.val]'(by rw [length_bwtRev]; exact other.isLt) ≠ T[x.val] := by
    rw [← hchar_side]
    rcases hso with ⟨hs, ho⟩ | ⟨hs, ho⟩
    · simpa only [hs, ho] using hbr.ne
    · simpa only [hs, ho] using hbr.ne.symm
  by_cases ho0 :
      (bwtRev T)[other.val]'(by rw [length_bwtRev]; exact other.isLt) = T[0]'hT.length_pos
  · left
    have ht0 := (hT.bwtRev_eq_head_iff other).mp ho0
    rcases (reverse_prefix_drop_saRev_iff T u other).mp hpref_other with ⟨_, hs⟩ | ⟨h', _⟩
    · exact hs
    · exact absurd ht0 h'
  · right
    refine ⟨T[x.val], (bwtRev T)[other.val]'(by rw [length_bwtRev]; exact other.isLt),
      hne_other.symm, ?_, ?_⟩
    · rw [← hw_eq]; exact slice_isInfix T _ _
    · exact (append_singleton_isInfix_iff_exists_rank hT u ho0).mpr ⟨other, rfl, hpref_other⟩

/-- **Corollary 1** (`\label{corollary:slpr}`, `main.tex:246–248`):
for a valid text `T`, a non-sentinel position `x` (`x.val ≠ 0`), `i = bwtPos T x`, and
`j = slpr T i`:
1. `lcpRev[j] ≤ x.val` (no index underflow),
2. `slice T (x - lcpRev[j]) (x + 1)` is a right-extension,
3. either `x - lcpRev[j] = 0` or `slice T (x - lcpRev[j] - 1) (x + 1)` is not a right-extension,
4. letting `d = if j ≤ i then 0 else 1`, `slice T (x - lcpRev[j]) (x + 1)` equals
   `slice T (textPos (j - d) - lcpRev[j]) (textPos (j - d) + 1)`. -/
theorem corollary_slpr {T : List α} (hT : IsValidText T)
    {x : Fin T.length} (hx : x.val ≠ 0) :
    let i := (bwtPos T x).val
    let j := slpr T i
    let lj := (lcpRev T)[j]'(by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T x).isLt)
    let d := if j ≤ i then 0 else 1
    let jd : Fin T.length :=
      ⟨j - d, lt_of_le_of_lt (Nat.sub_le _ _) (slpr_lt_length hT (bwtPos T x).isLt)⟩
    lj ≤ x.val ∧
      IsRightExtension T (slice T (x.val - lj) (x.val + 1)) ∧
      (x.val - lj = 0 ∨ ¬ IsRightExtension T (slice T (x.val - lj - 1) (x.val + 1))) ∧
      lj ≤ (textPos T jd).val ∧
      slice T (x.val - lj) (x.val + 1) =
        slice T ((textPos T jd).val - lj) ((textPos T jd).val + 1) := by
  dsimp only
  have hi : (bwtPos T x).val < T.length := (bwtPos T x).isLt
  have hjlt : slpr T (bwtPos T x).val < T.length := slpr_lt_length hT hi
  set lj := (lcpRev T)[slpr T (bwtPos T x).val]'(by rw [length_lcpRev]; exact hjlt)
  set d := if slpr T (bwtPos T x).val ≤ (bwtPos T x).val then 0 else 1
  let jd : Fin T.length := ⟨slpr T (bwtPos T x).val - d, by omega⟩
  have hpart : lj ≤ x.val ∧ lj ≤ (textPos T jd).val ∧
      IsRightExtension T (slice T (x.val - lj) (x.val + 1)) ∧
      slice T (x.val - lj) (x.val + 1) =
        slice T ((textPos T jd).val - lj) ((textPos T jd).val + 1) := by
    rcases slpr_interval_lcp_ge hT x with ⟨hji, a, ha, hia_j, hmin⟩ | ⟨hij, b, hb, hj_ib, hmin⟩
    · have hd0 : d = 0 := ite_eq_left hji
      have hlem := lem_rm_from_left_aBelow hT hx ha hia_j hji hmin
      have hjd_eq : jd = ⟨slpr T (bwtPos T x).val, hjlt⟩ := Fin.ext (by simp [jd, hd0])
      have hsuf_ia : slice T (x.val - lj) (x.val + 1) <:+
          T.take ((textPos T ⟨(bwtPos T x).val - a, by omega⟩).val + 1) := by
        rw [← hlem.2.2.2.2, ← hlem.2.2.2.1]
        exact (lcs_isSuffix_right _ _).trans (slice_isSuffix_take T _ _)
      have hre_self := isRightExtension_of_suffix_runBreak hT hx hlem.2.2.1 ha.isRunBreak
        (side := ⟨(bwtPos T x).val - a, by omega⟩)
        (other := ⟨(bwtPos T x).val - a - 1, by have := ha.a_add_one_le; omega⟩)
        (Or.inl ⟨rfl, rfl⟩)
        (by
          rw [ha.run_eq ((bwtPos T x).val - a) (by omega) (le_refl _) (Nat.sub_le _ _),
            getElem_bwtRev_bwtPos])
        (hmin ((bwtPos T x).val - a) (by omega) (le_refl _) (Nat.sub_le _ _)) hsuf_ia
      exact ⟨hlem.2.2.1, by simpa only [hjd_eq] using hlem.2.1, hre_self,
        by simpa only [hjd_eq] using hlem.2.2.2.2.symm⟩
    · have hd1 : d = 1 := ite_eq_right (not_le.mpr hij)
      have hlem := lem_rm_from_left_bAbove hT hx hb (by omega) hj_ib hmin
      have hjd_eq : jd = ⟨slpr T (bwtPos T x).val - 1, by omega⟩ := Fin.ext (by simp [jd, hd1])
      have hsuf_ib : slice T (x.val - lj) (x.val + 1) <:+
          T.take ((textPos T ⟨(bwtPos T x).val + b, by have := hb.add_one_lt; omega⟩).val + 1) := by
        rw [← hlem.2.2.2.2, ← hlem.2.2.2.1]
        exact (lcs_isSuffix_right _ _).trans (slice_isSuffix_take T _ _)
      have hre_self := isRightExtension_of_suffix_runBreak hT hx hlem.2.2.1 hb.isRunBreak
        (side := ⟨(bwtPos T x).val + b, by have := hb.add_one_lt; omega⟩)
        (other := ⟨(bwtPos T x).val + b + 1, hb.add_one_lt⟩)
        (Or.inr ⟨rfl, rfl⟩)
        (by
          rw [hb.run_eq ((bwtPos T x).val + b) (by have := hb.add_one_lt; omega)
            (by omega) (le_refl _), getElem_bwtRev_bwtPos])
        (hmin ((bwtPos T x).val + b + 1) hb.add_one_lt (by omega) (le_refl _)) hsuf_ib
      exact ⟨hlem.2.2.1, by simpa only [hjd_eq] using hlem.2.1, hre_self,
        by simpa only [hjd_eq] using hlem.2.2.2.2.symm⟩
  refine ⟨hpart.1, hpart.2.2.1, ?_, hpart.2.1, hpart.2.2.2⟩
  by_cases h0 : x.val - lj = 0
  · exact Or.inl h0
  · right
    intro hre_ext
    have hlen := length_le_of_isRightExtension_isSuffix hT hx hre_ext (slice_isSuffix_take T _ _)
    rw [length_slice T (by omega)] at hlen
    dsimp only [lj] at h0 hlen hpart
    omega

end SlprDefs

end Papers.arxiv_2506_08225
