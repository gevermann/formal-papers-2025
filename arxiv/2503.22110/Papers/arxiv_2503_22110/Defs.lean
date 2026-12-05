module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Lacina, Grace Stadnyk,
   "Equivalences and Distinctions in Lexicographic Shellability of Posets", arXiv:2503.22110
   (v1), https://arxiv.org/abs/2503.22110v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.NonpureShellability
public import PaperLib.Order.Extension.LinearExtension
public import PaperLib.Order.SpecialMatching.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

import Mathlib.Data.List.Lex
import Mathlib.Order.Interval.Finset.Basic

/-!
# Definitions for Lexicographic Shellability and Recursive First Atom Sets

Core definitions and foundational chain/labeling/RFAS API for formalizing Lacina and Stadnyk,
*Equivalences and Distinctions in Lexicographic Shellability of Posets* (`arXiv:2503.22110v1`):

- Saturated chain splicing (`chainSplice`), restriction below/above an element (`chainDown`,
  `chainUp`), and the bridge between maximal chains and maximal faces of
  `TauCeti.AbstractSimplicialComplex.orderComplex`.
- Edge labelings (`EdgeLabeling`), chain-edge labelings (`CELabeling`), label sequences
  (`labelSeq`), topological ascents/descents, EL/CL/CC/EC/TCL/self-consistent TCL labelings,
  and recursive atom orderings (`IsGradedRAO`, `IsRAO`, `IsGRAO`, `SatisfiesAtomOrderCond2`).
- Recursive first atom sets (`IsRFAS`, with the `r ∪ {a_{i+1}}` subscript correction in
  condition (ii)(c)), first atom chains (`firstAtomChain`), pseudo descents (`IsPseudoDescent`),
  maximal chain relations (`RFASStep`, `RFASPreorder`), compatibility (`IsCompatibleRFAS`), and
  labeling-compatible recursive first atom sets (`IsLCRFAS`).

## Source correspondence

- `ct-hershstadnyk.tex`:
  - Section 2 (`sec:background`, L196–332): chain conventions, `IsELLabeling`, `IsCLLabeling`,
    `IsGradedRAO`, `IsRAO`, `IsTopologicalAscent`, `IsTopologicalDescent`, `IsCCLabeling`,
    `IsECLabeling`, `IsTCLLabeling`, `IsGRAO`, `IsSelfConsistentTCL`.
  - Section 5 (`sec:RFAS`, L830–1089): `IsRFAS` (`def:RFAS`), `firstAtomChain`
    (`def: first atom chain from RFAS`), `IsPseudoDescent` (`def:pseudo descent`), `RFASStep` /
    `RFASPreorder` (`def:max chain order from RFAS`).
  - Section 6 (`sec:lcrfas`, L1152–1193): `IsLCRFAS` (`def:LCRFAS`), `IsCompatibleRFAS`
    (`def:compatible RFAS`).

## Formalization Notes

- In `def:RFAS` (ii)(c) (`ct-hershstadnyk.tex:839`), the compiled source writes `r ∪ a_i` for
  the root of `[a_{i+1}, y]`; `IsRFAS` uses the intended root `r ++ [a_{i+1}]`.
- In `def:CC` and `def:TCL` (`ct-hershstadnyk.tex:224,230`), the informal definitions omit the
  requirement that the unique topologically ascending chain lexicographically precede all other
  maximal chains when the label poset `Λ` is not totally ordered; `IsTCLLabeling` includes this
  condition (per `rmk:lin ext of label set preserves tcl`, L241, and `thm: tcl iff RFAS`, L1327).
-/

public section

namespace Papers.arxiv_2503_22110

open Order TauCeti.AbstractSimplicialComplex

/-! ### 1. Saturated chains, roots, splicing, and order complex facets -/

section SaturatedChains

variable {P : Type*}

/-- Splices two saturated chains `c₁` (ending at `b`) and `c₂` (starting at `b`) by
concatenating `c₁` with `c₂.tail`. -/
def chainSplice (c₁ c₂ : List P) : List P := c₁ ++ c₂.tail

/-- Definitional formula for `chainSplice`. -/
theorem chainSplice_def (c₁ c₂ : List P) : chainSplice c₁ c₂ = c₁ ++ c₂.tail := by rfl

@[simp]
theorem chainSplice_singleton_right (c₁ : List P) (b : P) : chainSplice c₁ [b] = c₁ := by
  simp [chainSplice]

@[simp]
theorem chainSplice_singleton_left (a : P) {b : P} {c₂ : List P} (hb : c₂.head? = some b)
    (heq : a = b) : chainSplice [a] c₂ = c₂ := by
  cases c₂ with
  | nil => simp at hb
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst heq hb
    simp [chainSplice]

variable [PartialOrder P]

/-- In a covering chain `c`, any element at index `i` is strictly less than any element at
index `j > i`. -/
theorem covBy_chain_get_lt {c : List P} (hc : c.IsChain (· ⋖ ·)) {i j : Fin c.length}
    (hij : i < j) : c[i] < c[j] := by
  have hlt_chain : c.IsChain (· < ·) := hc.imp fun _ _ h ↦ h.lt
  have hpairwise : c.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hlt_chain
  exact List.pairwise_iff_get.mp hpairwise i j hij

/-- Any saturated chain is duplicate-free. -/
theorem isSaturatedChain_nodup {a b : P} {c : List P} (hc : IsSaturatedChain a b c) :
    c.Nodup := by
  have hlt : c.Pairwise (· < ·) := List.isChain_iff_pairwise.mp (hc.1.imp fun _ _ h ↦ h.lt)
  exact hlt.imp ne_of_lt

/-- Every element in a saturated chain from `a` to `b` lies in `[a, b]`. -/
theorem mem_Icc_of_isSaturatedChain {a b x : P} {c : List P} (hc : IsSaturatedChain a b c)
    (hx : x ∈ c) : a ≤ x ∧ x ≤ b :=
  hc.mem_Icc x hx

/-- The first element of a saturated chain from `a` to `b` is `a`. -/
theorem head_mem_isSaturatedChain {a b : P} {c : List P} (hc : IsSaturatedChain a b c) :
    a ∈ c := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons x xs =>
    have h := hc.2.1
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self

/-- The last element of a saturated chain from `a` to `b` is `b`. -/
theorem last_mem_isSaturatedChain {a b : P} {c : List P} (hc : IsSaturatedChain a b c) :
    b ∈ c := by
  have h := hc.2.2
  exact List.mem_of_getLast? h

/-- Extending a saturated chain `r` from `a` to `x` by a cover `x ⋖ y` yields a saturated chain
from `a` to `y`. -/
theorem isSaturatedChain_append_covBy {a x y : P} {r : List P}
    (hr : IsSaturatedChain a x r) (hxy : x ⋖ y) : IsSaturatedChain a y (r ++ [y]) := by
  refine ⟨List.isChain_append.mpr ⟨hr.1, List.isChain_singleton y, fun u hu v hv ↦ ?_⟩, ?_, ?_⟩
  · simp only [hr.2.2, Option.mem_def, Option.some.injEq] at hu
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hv
    subst hu hv; exact hxy
  · cases r with
    | nil => exact absurd rfl hr.ne_nil
    | cons _ _ => simpa using hr.2.1
  · simp

/-- Splicing a saturated chain `c₁` from `a` to `b` with `c₂` from `b` to `c` produces a
saturated chain from `a` to `c`. -/
theorem isSaturatedChain_splice {a b c : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b c c₂) :
    IsSaturatedChain a c (chainSplice c₁ c₂) := by
  cases c₂ with
  | nil => exact absurd rfl h₂.ne_nil
  | cons x xs =>
    have hx := h₂.2.1
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    cases xs with
    | nil =>
      have hbc := h₂.2.2
      simp only [List.getLast?_singleton, Option.some.injEq] at hbc
      subst hbc
      simpa [chainSplice] using h₁
    | cons y ys =>
      have h₁₂ := isSaturatedChain_cons_cons.mp h₂
      refine ⟨List.isChain_append.mpr ⟨h₁.1, h₁₂.2.1, fun u hu v hv ↦ ?_⟩, ?_, ?_⟩
      · simp only [h₁.2.2, Option.mem_def, Option.some.injEq] at hu
        simp only [List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        subst hu hv; exact h₁₂.1
      · cases c₁ with
        | nil => exact absurd rfl h₁.ne_nil
        | cons _ _ => simpa [chainSplice] using h₁.2.1
      · simpa [chainSplice] using h₁₂.2.2

/-- Splitting a saturated chain `c` from `a` to `b` at an interior element `x ∈ c` yields
saturated chains `c₁` from `a` to `x` and `c₂` from `x` to `b` with `chainSplice c₁ c₂ = c`. -/
theorem exists_split_of_mem_isSaturatedChain {a b x : P} {c : List P}
    (hc : IsSaturatedChain a b c) (hx : x ∈ c) :
    ∃ c₁ c₂ : List P, IsSaturatedChain a x c₁ ∧ IsSaturatedChain x b c₂ ∧
      chainSplice c₁ c₂ = c := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hx
  refine ⟨pre ++ [x], x :: suf, ?_, ?_, ?_⟩
  · have hch : (pre ++ [x]).IsChain (· ⋖ ·) := hc.1.prefix ⟨suf, by simp⟩
    refine ⟨hch, ?_, by simp⟩
    cases pre with
    | nil => simpa using hc.2.1
    | cons p ps => simpa using hc.2.1
  · have hch : (x :: suf).IsChain (· ⋖ ·) := (List.isChain_append.mp hc.1).2.1
    refine ⟨hch, rfl, ?_⟩
    simpa using hc.2.2
  · simp [chainSplice]

/-- Subchain of `c` consisting of elements `≤ x`. -/
def chainDown [DecidableRel ((· ≤ ·) : P → P → Prop)] (c : List P) (x : P) : List P :=
  c.filter (fun y ↦ decide (y ≤ x))

/-- Definitional formula for `chainDown`. -/
theorem chainDown_def [DecidableRel ((· ≤ ·) : P → P → Prop)] (c : List P) (x : P) :
    chainDown c x = c.filter (fun y ↦ decide (y ≤ x)) := by rfl

/-- Subchain of `c` consisting of elements `≥ x`. -/
def chainUp [DecidableRel ((· ≤ ·) : P → P → Prop)] (c : List P) (x : P) : List P :=
  c.filter (fun y ↦ decide (x ≤ y))

/-- Definitional formula for `chainUp`. -/
theorem chainUp_def [DecidableRel ((· ≤ ·) : P → P → Prop)] (c : List P) (x : P) :
    chainUp c x = c.filter (fun y ↦ decide (x ≤ y)) := by rfl

@[simp]
theorem mem_chainDown_iff [DecidableRel ((· ≤ ·) : P → P → Prop)] {c : List P} {x y : P} :
    y ∈ chainDown c x ↔ y ∈ c ∧ y ≤ x := by
  simp [chainDown]

@[simp]
theorem mem_chainUp_iff [DecidableRel ((· ≤ ·) : P → P → Prop)] {c : List P} {x y : P} :
    y ∈ chainUp c x ↔ y ∈ c ∧ x ≤ y := by
  simp [chainUp]

/-- Splitting a saturated chain `c` from `a` to `b` at `x ∈ c` agrees with `chainDown` and
`chainUp`. -/
theorem chainDown_and_chainUp_of_mem [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b x : P}
    {c : List P} (hc : IsSaturatedChain a b c) (hx : x ∈ c) :
    IsSaturatedChain a x (chainDown c x) ∧ IsSaturatedChain x b (chainUp c x) ∧
      chainSplice (chainDown c x) (chainUp c x) = c := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hx
  have hp : ∀ u ∈ pre, u < x := fun u hu ↦ by
    have hlt := hc.1.imp fun _ _ h ↦ h.lt
    have hpw := List.isChain_iff_pairwise.mp hlt
    rw [List.pairwise_append] at hpw
    exact hpw.2.2 u hu x List.mem_cons_self
  have hs : ∀ v ∈ suf, x < v := fun v hv ↦ by
    have hlt := hc.1.imp fun _ _ h ↦ h.lt
    have hpw := List.isChain_iff_pairwise.mp hlt
    rw [List.pairwise_append] at hpw
    have hx_pw := (List.pairwise_cons.mp hpw.2.1).1
    exact hx_pw v hv
  have hdown : chainDown (pre ++ x :: suf) x = pre ++ [x] := by
    simp only [chainDown, List.filter_append, List.filter_cons]
    have h1 : pre.filter (fun y ↦ decide (y ≤ x)) = pre :=
      List.filter_eq_self.mpr fun u hu ↦ decide_eq_true (hp u hu).le
    have h2 : suf.filter (fun y ↦ decide (y ≤ x)) = [] :=
      List.filter_eq_nil_iff.mpr fun v hv ↦ by
        simp only [decide_eq_true_eq]; exact (hs v hv).not_ge
    simp [h1, h2]
  have hup : chainUp (pre ++ x :: suf) x = x :: suf := by
    simp only [chainUp, List.filter_append, List.filter_cons]
    have h1 : pre.filter (fun y ↦ decide (x ≤ y)) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu ↦ by
        simp only [decide_eq_true_eq]; exact (hp u hu).not_ge
    have h2 : suf.filter (fun y ↦ decide (x ≤ y)) = suf :=
      List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (hs v hv).le
    simp [h1, h2]
  rw [hdown, hup]
  obtain ⟨c₁, c₂, h₁, h₂, hsp⟩ := exists_split_of_mem_isSaturatedChain hc hx
  have h1' : (pre ++ [x]).IsChain (· ⋖ ·) :=
    hc.1.prefix ⟨suf, by simp⟩
  have h2' : (x :: suf).IsChain (· ⋖ ·) := (List.isChain_append.mp hc.1).2.1
  refine ⟨⟨h1', ?_, by simp⟩, ⟨h2', rfl, ?_⟩, by simp [chainSplice]⟩
  · cases pre with | nil => simpa using hc.2.1 | cons _ _ => simpa using hc.2.1
  · simpa using hc.2.2

/-- In a finite bounded poset `P`, every maximal face `σ` of `orderComplex P` is the underlying
finset of a unique saturated chain from `⊥` to `⊤`. -/
theorem maximal_mem_orderComplex_iff_exists_isMaximalChain [BoundedOrder P] [Finite P]
    [DecidableEq P] {σ : Finset P} :
    Maximal (· ∈ orderComplex P) σ ↔ ∃ c : List P, IsMaximalChain c ∧ σ = c.toFinset := by
  classical
  constructor
  · intro hmax
    obtain ⟨hσmem, htop_max⟩ := hmax
    obtain ⟨_, hch⟩ := mem_orderComplex_iff.mp hσmem
    have hchain_ins : ∀ {e : P}, (∀ x ∈ σ, e ≤ x ∨ x ≤ e) → e ∈ σ := fun {e} he ↦ by
      have hins : insert e σ ∈ orderComplex P := by
        refine mem_orderComplex_iff'.mpr ⟨Finset.insert_nonempty e σ, fun u hu v hv ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huσ <;>
          rcases Finset.mem_insert.mp hv with rfl | hvσ
        · exact Or.inl le_rfl
        · exact he v hvσ
        · exact (he u huσ).symm
        · exact hch.total (Finset.mem_coe.mpr huσ) (Finset.mem_coe.mpr hvσ)
      exact htop_max hins (Finset.subset_insert e σ) (Finset.mem_insert_self e σ)
    have hbot : (⊥ : P) ∈ σ := hchain_ins fun x _ ↦ Or.inl bot_le
    have htop : (⊤ : P) ∈ σ := hchain_ins fun x _ ↦ Or.inr le_top
    obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard P
    let l : List P := ((List.finRange (Nat.card P)).map e).filter (fun x ↦ decide (x ∈ σ))
    have hl_mem : ∀ x, x ∈ l ↔ x ∈ σ := fun x ↦ by
      simp only [l, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨e.symm x, e.apply_symm_apply x⟩, hx⟩⟩
    have hl_sorted : l.Pairwise (· < ·) := by
      have hfin : (List.finRange (Nat.card P)).Pairwise (· < ·) :=
        List.pairwise_iff_get.mpr fun i j hij ↦ by simpa using hij
      have hmap : ((List.finRange (Nat.card P)).map e).Pairwise
          (fun u v ↦ e.symm u < e.symm v) := by
        rw [List.pairwise_map]
        exact hfin.imp fun {i j} hij ↦ by simpa using hij
      have hfilt : l.Pairwise (fun u v ↦ e.symm u < e.symm v) := hmap.filter _
      exact hfilt.imp_of_mem fun {u v} hu hv huv ↦ by
        rcases hch.total (Finset.mem_coe.mpr ((hl_mem u).mp hu))
            (Finset.mem_coe.mpr ((hl_mem v).mp hv)) with hle | hle
        · exact lt_of_le_of_ne hle fun heq ↦ huv.ne (congrArg e.symm heq)
        · exact absurd (he.symm_le_of_le hle) huv.not_ge
    have hl_cov : l.IsChain (· ⋖ ·) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      refine ⟨List.pairwise_iff_getElem.mp hl_sorted i (i + 1) (by omega) hi (Nat.lt_succ_self i),
        fun w h₁ h₂ ↦ ?_⟩
      have hwσ : w ∈ σ := hchain_ins fun x hx ↦ by
        obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp ((hl_mem x).mpr hx)
        rcases le_or_gt k i with hki | hik
        · have hle_wi : l[k] ≤ l[i] := by
            rcases eq_or_lt_of_le hki with rfl | hlt
            · exact le_rfl
            · exact (List.pairwise_iff_getElem.mp hl_sorted k i (by omega) (by omega) hlt).le
          exact Or.inr (hle_wi.trans h₁.le)
        · have hsucc_le : i + 1 ≤ k := hik
          have hle_iw : l[i + 1] ≤ l[k] := by
            rcases eq_or_lt_of_le hsucc_le with heq | hlt
            · subst heq; exact le_rfl
            · exact (List.pairwise_iff_getElem.mp hl_sorted (i + 1) k hi hk_lt hlt).le
          exact Or.inl (h₂.le.trans hle_iw)
      obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp ((hl_mem w).mpr hwσ)
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · have : w < l[i] :=
          hk_eq ▸ List.pairwise_iff_getElem.mp hl_sorted k i (by omega) (by omega) hlt
        exact h₁.asymm this
      · exact h₁.ne hk_eq
      · have hsucc : i + 1 ≤ k := hgt
        rcases eq_or_lt_of_le hsucc with rfl | hgt1
        · exact h₂.ne' hk_eq
        · have : l[i + 1] < w :=
            hk_eq ▸ List.pairwise_iff_getElem.mp hl_sorted (i + 1) k hi hk_lt hgt1
          exact h₂.asymm this
    have hne : l ≠ [] := fun heq ↦ absurd (heq ▸ (hl_mem ⊥).mpr hbot) List.not_mem_nil
    have hhead : l.head? = some (⊥ : P) := by
      obtain ⟨x, xs, hleq⟩ := List.exists_cons_of_ne_nil hne
      rw [hleq, List.head?_cons, Option.some.injEq]
      refine le_antisymm ?_ bot_le
      have hbot' : (⊥ : P) ∈ x :: xs := hleq ▸ (hl_mem ⊥).mpr hbot
      have hl' : (x :: xs).Pairwise (· < ·) := hleq ▸ hl_sorted
      rcases List.mem_cons.mp hbot' with rfl | hmem
      · exact le_rfl
      · exact absurd ((List.pairwise_cons.mp hl').1 ⊥ hmem) (not_lt_of_ge bot_le)
    have hlast : l.getLast? = some (⊤ : P) := by
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
      refine le_antisymm le_top ?_
      obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp ((hl_mem ⊤).mpr htop)
      have hlpos : 0 < l.length := List.length_pos_of_ne_nil hne
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk_lt) with hlt | heq
      · have hlt' := List.pairwise_iff_getElem.mp hl_sorted k (l.length - 1)
          hk_lt (Nat.sub_lt hlpos zero_lt_one) hlt
        rw [hk_eq] at hlt'
        exact absurd hlt' (not_lt_of_ge le_top)
      · subst heq; simp [hk_eq]
    refine ⟨l, ⟨hl_cov, hhead, hlast⟩, ?_⟩
    ext x; simp [hl_mem]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨mem_orderComplex_iff'.mpr ⟨⟨⊥, List.mem_toFinset.mpr (head_mem_isSaturatedChain hc)⟩,
      fun p hp q hq ↦ ?_⟩, fun τ hτ hsub ↦ ?_⟩
    · rcases List.mem_iff_get.mp (List.mem_toFinset.mp hp) with ⟨i, rfl⟩
      rcases List.mem_iff_get.mp (List.mem_toFinset.mp hq) with ⟨j, rfl⟩
      have hpw := List.isChain_iff_pairwise.mp (hc.1.imp fun _ _ h ↦ h.lt)
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl (List.pairwise_iff_get.mp hpw i j hij).le
      · exact Or.inl le_rfl
      · exact Or.inr (List.pairwise_iff_get.mp hpw j i hji).le
    · intro x hxτ
      by_contra hxc
      have hx_mem : x ∉ c := fun hm ↦ hxc (List.mem_toFinset.mpr hm)
      have hcmp : ∀ y ∈ c, x < y ∨ y < x := fun y hy ↦ by
        rcases le_or_le_of_mem_orderComplex hτ hxτ (hsub (List.mem_toFinset.mpr hy)) with h | h
        · exact Or.inl (h.lt_of_ne fun heq ↦ hx_mem (heq ▸ hy))
        · exact Or.inr (h.lt_of_ne fun heq ↦ hx_mem (heq ▸ hy))
      have hbot_lt : (⊥ : P) < x :=
        (hcmp ⊥ (head_mem_isSaturatedChain hc)).elim (fun h ↦ absurd h (not_lt_of_ge bot_le)) id
      have hlt_top : x < (⊤ : P) :=
        (hcmp ⊤ (last_mem_isSaturatedChain hc)).elim id (fun h ↦ absurd h (not_lt_of_ge le_top))
      have hrec : ∀ (l : List P), l.IsChain (· ⋖ ·) → (∀ y ∈ l, x < y ∨ y < x) →
          ∀ a ∈ l.head?, a < x → ∀ b ∈ l.getLast?, x < b → False := by
        intro l hlch hlcmp a ha hax b hb hxb
        induction l generalizing a with
        | nil => simp at ha
        | cons u us ih =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
          subst ha
          cases us with
          | nil =>
            simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hb
            subst hb
            exact hax.asymm hxb
          | cons v vs =>
            rw [List.isChain_cons_cons] at hlch
            rcases hlcmp v (List.mem_cons_of_mem u List.mem_cons_self) with hxv | hvx
            · exact hlch.1.2 hax hxv
            · exact ih hlch.2 (fun y hy ↦ hlcmp y (List.mem_cons_of_mem u hy)) v rfl hvx
                (by simpa using hb)
      exact hrec c hc.1 hcmp ⊥ hc.2.1 hbot_lt ⊤ hc.2.2 hlt_top

end SaturatedChains

/-! ### 2. Labelings, lexicographic orders, topological ascents/descents, and RAOs -/

section Labelings

/-- An edge labeling of `P` with labels in `Λ`. -/
abbrev EdgeLabeling (P Λ : Type*) := P → P → Λ

/-- A chain-edge (CE) labeling of `P` with labels in `Λ`. -/
abbrev CELabeling (P Λ : Type*) := List P → P → P → Λ

/-- Views an edge labeling as a root-independent CE-labeling. -/
def edgeToCE {P Λ : Type*} (lam : EdgeLabeling P Λ) : CELabeling P Λ :=
  fun _ x y ↦ lam x y

@[simp]
theorem edgeToCE_apply {P Λ : Type*} (lam : EdgeLabeling P Λ) (r : List P) (x y : P) :
    edgeToCE lam r x y = lam x y := by rfl

/-- Label sequence associated to a chain `c` rooted at `r` under CE-labeling `lam`. -/
def labelSeq {P Λ : Type*} (lam : CELabeling P Λ) (r : List P) : List P → List Λ
  | [] => []
  | [_] => []
  | x :: y :: rest => lam r x y :: labelSeq lam (r ++ [y]) (y :: rest)

@[simp]
theorem labelSeq_nil {P Λ : Type*} (lam : CELabeling P Λ) (r : List P) :
    labelSeq lam r [] = [] := by rfl

@[simp]
theorem labelSeq_singleton {P Λ : Type*} (lam : CELabeling P Λ) (r : List P) (x : P) :
    labelSeq lam r [x] = [] := by rfl

@[simp]
theorem labelSeq_cons_cons {P Λ : Type*} (lam : CELabeling P Λ) (r : List P) (x y : P)
    (rest : List P) :
    labelSeq lam r (x :: y :: rest) = lam r x y :: labelSeq lam (r ++ [y]) (y :: rest) := by rfl

/-- Length of `labelSeq lam r c` is `c.length - 1`. -/
theorem labelSeq_length {P Λ : Type*} (lam : CELabeling P Λ) (r c : List P) :
    (labelSeq lam r c).length = c.length - 1 := by
  induction c generalizing r with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simp [ih]

/-- Label sequence of a spliced chain `chainSplice c₁ c₂` splits as concatenation of the two
label sequences. -/
theorem labelSeq_splice {P Λ : Type*} [PartialOrder P] (lam : CELabeling P Λ) (r : List P)
    {a b c : P} {c₁ c₂ : List P} (h₁ : IsSaturatedChain a b c₁)
    (h₂ : IsSaturatedChain b c c₂) :
    labelSeq lam r (chainSplice c₁ c₂) =
      labelSeq lam r c₁ ++ labelSeq lam (r ++ c₁.tail) c₂ := by
  induction c₁ generalizing r a with
  | nil => exact absurd rfl h₁.ne_nil
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hxa : x = a := by simpa using h₁.2.1
      have hxb : x = b := by simpa using h₁.2.2
      subst hxa
      rw [chainSplice_singleton_left x h₂.2.1 hxb]
      simp
    | cons y ys =>
      have hxa : x = a := by simpa using h₁.2.1
      subst hxa
      have h₁' := isSaturatedChain_cons_cons.mp h₁
      simp only [chainSplice, List.cons_append, labelSeq_cons_cons, List.tail_cons,
        List.cons_inj_right]
      have ih' := ih (r ++ [y]) h₁'.2
      simpa [chainSplice, List.append_assoc] using ih'

/-- A rooted 2-step chain `[x, y, z]` with root `r` is a topological ascent if its label pair
strictly lexicographically precedes all other maximal chains of `[x, z]_r`. -/
def IsTopologicalAscent {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) (r : List P) (x y z : P) : Prop :=
  IsSaturatedChain ⊥ x r ∧ x ⋖ y ∧ y ⋖ z ∧
    ∀ c : List P, IsSaturatedChain x z c → c ≠ [x, y, z] →
      List.Lex (· < ·) [lam r x y, lam (r ++ [y]) y z] (labelSeq lam r c)

/-- Definitional characterization of `IsTopologicalAscent`. -/
theorem isTopologicalAscent_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) (r : List P) (x y z : P) :
    IsTopologicalAscent lam r x y z ↔
      IsSaturatedChain ⊥ x r ∧ x ⋖ y ∧ y ⋖ z ∧
        ∀ c : List P, IsSaturatedChain x z c → c ≠ [x, y, z] →
          List.Lex (· < ·) [lam r x y, lam (r ++ [y]) y z] (labelSeq lam r c) := Iff.rfl

/-- A rooted 2-step chain `x ⋖ y ⋖ z` with root `r` is a topological descent if it is a valid
rooted 2-step chain that is not a topological ascent. -/
def IsTopologicalDescent {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) (r : List P) (x y z : P) : Prop :=
  IsSaturatedChain ⊥ x r ∧ x ⋖ y ∧ y ⋖ z ∧ ¬ IsTopologicalAscent lam r x y z

/-- Definitional characterization of `IsTopologicalDescent`. -/
theorem isTopologicalDescent_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) (r : List P) (x y z : P) :
    IsTopologicalDescent lam r x y z ↔
      IsSaturatedChain ⊥ x r ∧ x ⋖ y ∧ y ⋖ z ∧ ¬ IsTopologicalAscent lam r x y z := Iff.rfl

/-- A saturated chain `c` rooted at `r` is topologically ascending if every consecutive pair of
cover relations in `c` is a topological ascent. -/
def IsTopologicallyAscending {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) (r : List P) : List P → Prop
  | [] => False
  | [_] => True
  | [x, y] => x ⋖ y
  | x :: y :: z :: rest =>
    IsTopologicalAscent lam r x y z ∧ IsTopologicallyAscending lam (r ++ [y]) (y :: z :: rest)

@[simp]
theorem isTopologicallyAscending_singleton {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) (r : List P) (x : P) :
    IsTopologicallyAscending lam r [x] := trivial

@[simp]
theorem isTopologicallyAscending_pair {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) (r : List P) (x y : P) :
    IsTopologicallyAscending lam r [x, y] ↔ x ⋖ y := Iff.rfl

@[simp]
theorem isTopologicallyAscending_cons_cons_cons {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [LT Λ] (lam : CELabeling P Λ) (r : List P) (x y z : P) (rest : List P) :
    IsTopologicallyAscending lam r (x :: y :: z :: rest) ↔
      IsTopologicalAscent lam r x y z ∧ IsTopologicallyAscending lam (r ++ [y]) (y :: z :: rest) :=
  Iff.rfl

/-- `lam` is a TCL-labeling of `P` if every rooted interval `[x, y]_r` (`x < y`) has a unique
topologically ascending maximal chain, whose label sequence strictly lexicographically precedes
every other maximal chain of `[x, y]_r`. -/
def IsTCLLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) : Prop :=
  ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
    ∃ c : List P, IsSaturatedChain x y c ∧ IsTopologicallyAscending lam r c ∧
      (∀ c', IsSaturatedChain x y c' → IsTopologicallyAscending lam r c' → c' = c) ∧
      (∀ c', IsSaturatedChain x y c' → c' ≠ c →
        List.Lex (· < ·) (labelSeq lam r c) (labelSeq lam r c'))

/-- Definitional characterization of `IsTCLLabeling`. -/
theorem isTCLLabeling_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) :
    IsTCLLabeling lam ↔
      ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
        ∃ c : List P, IsSaturatedChain x y c ∧ IsTopologicallyAscending lam r c ∧
          (∀ c', IsSaturatedChain x y c' → IsTopologicallyAscending lam r c' → c' = c) ∧
          (∀ c', IsSaturatedChain x y c' → c' ≠ c →
            List.Lex (· < ·) (labelSeq lam r c) (labelSeq lam r c')) := Iff.rfl

/-- `lam` is a CC-labeling of `P` if it is a TCL-labeling such that in every rooted interval
`[x, y]_r`, distinct maximal chains have distinct label sequences and no label sequence is a prefix
of any other. -/
def IsCCLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) : Prop :=
  IsTCLLabeling lam ∧
    ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
      ∀ c₁ c₂ : List P, IsSaturatedChain x y c₁ → IsSaturatedChain x y c₂ → c₁ ≠ c₂ →
        labelSeq lam r c₁ ≠ labelSeq lam r c₂ ∧ ¬ (labelSeq lam r c₁ <+: labelSeq lam r c₂)

/-- Definitional characterization of `IsCCLabeling`. -/
theorem isCCLabeling_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) :
    IsCCLabeling lam ↔
      IsTCLLabeling lam ∧
        ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
          ∀ c₁ c₂ : List P, IsSaturatedChain x y c₁ → IsSaturatedChain x y c₂ → c₁ ≠ c₂ →
            labelSeq lam r c₁ ≠ labelSeq lam r c₂ ∧
              ¬ (labelSeq lam r c₁ <+: labelSeq lam r c₂) := Iff.rfl

/-- An EC-labeling is an edge labeling whose induced CE-labeling is a CC-labeling. -/
def IsECLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : EdgeLabeling P Λ) : Prop :=
  IsCCLabeling (edgeToCE lam)

/-- Definitional characterization of `IsECLabeling`. -/
theorem isECLabeling_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : EdgeLabeling P Λ) :
    IsECLabeling lam ↔ IsCCLabeling (edgeToCE lam) := Iff.rfl

/-- `lam` is a CL-labeling of `P` if every rooted interval `[x, y]_r` (`x < y`) has a unique
strictly increasing maximal chain, whose label sequence strictly lexicographically precedes every
other maximal chain of `[x, y]_r`. -/
def IsCLLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) : Prop :=
  ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
    ∃ c : List P, IsSaturatedChain x y c ∧ (labelSeq lam r c).IsChain (· < ·) ∧
      (∀ c', IsSaturatedChain x y c' → (labelSeq lam r c').IsChain (· < ·) → c' = c) ∧
      (∀ c', IsSaturatedChain x y c' → c' ≠ c →
        List.Lex (· < ·) (labelSeq lam r c) (labelSeq lam r c'))

/-- Definitional characterization of `IsCLLabeling`. -/
theorem isCLLabeling_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) :
    IsCLLabeling lam ↔
      ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
        ∃ c : List P, IsSaturatedChain x y c ∧ (labelSeq lam r c).IsChain (· < ·) ∧
          (∀ c', IsSaturatedChain x y c' → (labelSeq lam r c').IsChain (· < ·) → c' = c) ∧
          (∀ c', IsSaturatedChain x y c' → c' ≠ c →
            List.Lex (· < ·) (labelSeq lam r c) (labelSeq lam r c')) := Iff.rfl

/-- An EL-labeling is an edge labeling whose induced CE-labeling is a CL-labeling. -/
def IsELLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : EdgeLabeling P Λ) : Prop :=
  IsCLLabeling (edgeToCE lam)

/-- Definitional characterization of `IsELLabeling`. -/
theorem isELLabeling_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : EdgeLabeling P Λ) :
    IsELLabeling lam ↔ IsCLLabeling (edgeToCE lam) := Iff.rfl

/-- Self-consistent TCL-labeling (Hersh–Stadnyk): a TCL-labeling where whenever atom `a` lies in
the lexicographically first saturated chain of `[x, y]_r`, every chain through `a` in any
`[x, y']_r` precedes every chain through any other atom `b` of `[x, y]_r` in `[x, y']_r`. -/
def IsSelfConsistentTCL {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) : Prop :=
  IsTCLLabeling lam ∧
    ∀ ⦃x y y' a b : P⦄ ⦃r : List P⦄, x < y → x < y' → IsSaturatedChain ⊥ x r →
      x ⋖ a → a ≤ y → x ⋖ b → b ≤ y → a ≠ b →
      (∃ c : List P, IsSaturatedChain x y c ∧ IsTopologicallyAscending lam r c ∧ a ∈ c) →
      ∀ c₁ c₂ : List P, IsSaturatedChain x y' c₁ → a ∈ c₁ →
        IsSaturatedChain x y' c₂ → b ∈ c₂ →
        List.Lex (· < ·) (labelSeq lam r c₁) (labelSeq lam r c₂)

/-- Definitional characterization of `IsSelfConsistentTCL lam`. -/
theorem isSelfConsistentTCL_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) :
    IsSelfConsistentTCL lam ↔
      IsTCLLabeling lam ∧
        ∀ ⦃x y y' a b : P⦄ ⦃r : List P⦄, x < y → x < y' → IsSaturatedChain ⊥ x r →
          x ⋖ a → a ≤ y → x ⋖ b → b ≤ y → a ≠ b →
          (∃ c : List P, IsSaturatedChain x y c ∧ IsTopologicallyAscending lam r c ∧ a ∈ c) →
          ∀ c₁ c₂ : List P, IsSaturatedChain x y' c₁ → a ∈ c₁ →
            IsSaturatedChain x y' c₂ → b ∈ c₂ →
            List.Lex (· < ·) (labelSeq lam r c₁) (labelSeq lam r c₂) := Iff.rfl

/-- A bounded poset `P` is TCL-shellable if it admits a TCL-labeling. -/
def IsTCLShellable (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : CELabeling P Λ), IsTCLLabeling lam

/-- A bounded poset `P` is CC-shellable if it admits a CC-labeling. -/
def IsCCShellable (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : CELabeling P Λ), IsCCLabeling lam

/-- A bounded poset `P` is EC-shellable if it admits an EC-labeling. -/
def IsECShellable (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : EdgeLabeling P Λ), IsECLabeling lam

/-- A bounded poset `P` is CL-shellable if it admits a CL-labeling. -/
def IsCLShellable (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : CELabeling P Λ), IsCLLabeling lam

/-- A bounded poset `P` is EL-shellable if it admits an EL-labeling. -/
def IsELShellable (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : EdgeLabeling P Λ), IsELLabeling lam

/-- Definitional characterization of `IsTCLShellable`. -/
theorem isTCLShellable_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    IsTCLShellable P ↔
      ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : CELabeling P Λ), IsTCLLabeling lam := Iff.rfl

/-- Definitional characterization of `IsCCShellable`. -/
theorem isCCShellable_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    IsCCShellable P ↔
      ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : CELabeling P Λ), IsCCLabeling lam := Iff.rfl

/-- Definitional characterization of `IsECShellable`. -/
theorem isECShellable_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    IsECShellable P ↔
      ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : EdgeLabeling P Λ), IsECLabeling lam := Iff.rfl

/-- Definitional characterization of `IsCLShellable`. -/
theorem isCLShellable_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    IsCLShellable P ↔
      ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : CELabeling P Λ), IsCLLabeling lam := Iff.rfl

/-- Definitional characterization of `IsELShellable`. -/
theorem isELShellable_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    IsELShellable P ↔
      ∃ (Λ : Type) (_ : PartialOrder Λ) (lam : EdgeLabeling P Λ), IsELLabeling lam := Iff.rfl

/-- Atom-ordering condition (2) above base vertex `x`: `ord` is a duplicate-free list of atoms
of `[x, ⊤]` such that for `i < j` and `ord[i], ord[j] < y`, there exist `k < j` and `z` with
`ord[j] ⋖ z ≤ y` and `ord[k] < z`. -/
def SatisfiesAtomOrderCond2At (P : Type*) [PartialOrder P] (x : P) (ord : List P) : Prop :=
  ord.Nodup ∧ (∀ a : P, a ∈ ord ↔ x ⋖ a) ∧
    ∀ ⦃i j : Fin ord.length⦄, i < j → ∀ y : P, ord[i] < y → ord[j] < y →
      ∃ (k : Fin ord.length) (z : P), k < j ∧ ord[j] ⋖ z ∧ z ≤ y ∧ ord[k] < z

/-- Definitional characterization of `SatisfiesAtomOrderCond2At P x ord`. -/
theorem satisfiesAtomOrderCond2At_def (P : Type*) [PartialOrder P] (x : P) (ord : List P) :
    SatisfiesAtomOrderCond2At P x ord ↔
      ord.Nodup ∧ (∀ a : P, a ∈ ord ↔ x ⋖ a) ∧
        ∀ ⦃i j : Fin ord.length⦄, i < j → ∀ y : P, ord[i] < y → ord[j] < y →
          ∃ (k : Fin ord.length) (z : P), k < j ∧ ord[j] ⋖ z ∧ z ≤ y ∧ ord[k] < z := Iff.rfl

/-- Atom-ordering condition (2) of RAO/GRAO (`ct-hershstadnyk.tex:217,326`). -/
def SatisfiesAtomOrderCond2 (P : Type*) [PartialOrder P] [BoundedOrder P] (ord : List P) : Prop :=
  SatisfiesAtomOrderCond2At P ⊥ ord

/-- Definitional characterization of `SatisfiesAtomOrderCond2 P ord`. -/
theorem satisfiesAtomOrderCond2_def (P : Type*) [PartialOrder P] [BoundedOrder P] (ord : List P) :
    SatisfiesAtomOrderCond2 P ord ↔
      ord.Nodup ∧ (∀ a : P, a ∈ ord ↔ (⊥ : P) ⋖ a) ∧
        ∀ ⦃i j : Fin ord.length⦄, i < j → ∀ y : P, ord[i] < y → ord[j] < y →
          ∃ (k : Fin ord.length) (z : P), k < j ∧ ord[j] ⋖ z ∧ z ≤ y ∧ ord[k] < z := Iff.rfl

/-- Recursive atom ordering predicate on `[x, ⊤]` requiring atoms satisfying `pref` to come
first (Björner–Wachs non-pure RAO with `ord[i] < z`). -/
inductive IsRAOFrom (P : Type*) [PartialOrder P] [BoundedOrder P] : (P → Prop) → P → Prop where
  | base {pref : P → Prop} {x : P} :
      (∀ z : P, x ≤ z → z = x ∨ z = ⊤) → IsRAOFrom P pref x
  | step {pref : P → Prop} {x : P} (ord : List P) :
      (∃ z : P, x < z ∧ z < ⊤) →
      (∀ ⦃u v : Fin ord.length⦄, u < v → pref ord[v] → pref ord[u]) →
      SatisfiesAtomOrderCond2At P x ord →
      (∀ j : Fin ord.length,
        IsRAOFrom P (fun z ↦ ∃ i : Fin ord.length, i < j ∧ ord[i] < z) ord[j]) →
      IsRAOFrom P pref x

/-- Recursive atom ordering (Björner–Wachs): `P` admits an RAO from `⊥`. -/
def IsRAO (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  IsRAOFrom P (fun _ ↦ False) ⊥

/-- Definitional characterization of `IsRAO P`. -/
theorem isRAO_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    IsRAO P ↔ IsRAOFrom P (fun _ ↦ False) ⊥ := Iff.rfl

/-- Literal `ct-hershstadnyk.tex:216` recursive atom ordering predicate on `[x, ⊤]` requiring
atoms covering `ord[i]` (`i < j`) to come first. -/
inductive IsGradedRAOFrom (P : Type*) [PartialOrder P] [BoundedOrder P] :
    (P → Prop) → P → Prop where
  | base {pref : P → Prop} {x : P} :
      (∀ z : P, x ≤ z → z = x ∨ z = ⊤) → IsGradedRAOFrom P pref x
  | step {pref : P → Prop} {x : P} (ord : List P) :
      (∃ z : P, x < z ∧ z < ⊤) →
      (∀ ⦃u v : Fin ord.length⦄, u < v → pref ord[v] → pref ord[u]) →
      SatisfiesAtomOrderCond2At P x ord →
      (∀ j : Fin ord.length,
        IsGradedRAOFrom P (fun z ↦ ∃ i : Fin ord.length, i < j ∧ ord[i] ⋖ z) ord[j]) →
      IsGradedRAOFrom P pref x

/-- Graded recursive atom ordering (`ct-hershstadnyk.tex:213-219`). -/
def IsGradedRAO (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  IsGradedRAOFrom P (fun _ ↦ False) ⊥

/-- Definitional characterization of `IsGradedRAO P`. -/
theorem isGradedRAO_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    IsGradedRAO P ↔ IsGradedRAOFrom P (fun _ ↦ False) ⊥ := Iff.rfl

/-- Witness-carrying recursive predicate for generalized recursive atom orderings on `[x, ⊤]`
(`ct-hershstadnyk.tex:319-328`). -/
inductive IsGRAOOn (P : Type*) [PartialOrder P] [BoundedOrder P] : P → List P → Prop where
  | base {x : P} {ord : List P} :
      (∀ z : P, x ≤ z → z = x ∨ z = ⊤) →
      ord.Nodup → (∀ a : P, a ∈ ord ↔ x ⋖ a) →
      IsGRAOOn P x ord
  | step {x : P} (ord : List P) (ubOrd : Fin ord.length → List P) :
      (∃ z : P, x < z ∧ z < ⊤) →
      SatisfiesAtomOrderCond2At P x ord →
      (∀ j : Fin ord.length, IsGRAOOn P ord[j] (ubOrd j)) →
      (∀ (j : Fin ord.length) ⦃u w : P⦄, ord[j] ⋖ u → u ⋖ w →
        ∃ k₀ : Fin (ubOrd j).length, (ubOrd j)[k₀] ≤ w ∧ (∀ k < k₀, ¬ (ubOrd j)[k] ≤ w) ∧
          ((∃ i < j, ord[i] < (ubOrd j)[k₀]) ∨
            ∀ k : Fin (ubOrd j).length, (ubOrd j)[k] ≤ w →
              ¬ ∃ i < j, ord[i] < (ubOrd j)[k])) →
      IsGRAOOn P x ord

/-- Generalized recursive atom ordering (Hersh–Stadnyk, `ct-hershstadnyk.tex:319-328`). -/
def IsGRAO (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  (∀ x : P, x = ⊥ ∨ x = ⊤) ∨ ∃ ord : List P, IsGRAOOn P ⊥ ord

/-- Definitional characterization of `IsGRAO P`. -/
theorem isGRAO_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    IsGRAO P ↔ (∀ x : P, x = ⊥ ∨ x = ⊤) ∨ ∃ ord : List P, IsGRAOOn P ⊥ ord := Iff.rfl

end Labelings

/-! ### 3. Recursive First Atom Sets (RFAS) and Labeling-Compatible RFAS (LCRFAS) -/

section RFASDefs

/-- A choice of first atom for rooted intervals: `Omega r x y` selects an atom of `[x, y]_r`. -/
abbrev FirstAtomChoice (P : Type*) := List P → P → P → P

/-- `Omega` is a recursive first atom set (RFAS) for `P` (`def:RFAS`, `ct-hershstadnyk.tex:830`,
with the subscript repair `r ++ [as k.succ]` in condition (ii)(c)). -/
def IsRFAS {P : Type*} [PartialOrder P] [BoundedOrder P] (Omega : FirstAtomChoice P) : Prop :=
  (∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
    x ⋖ Omega r x y ∧ Omega r x y ≤ y) ∧
  (∀ ⦃x y : P⦄ ⦃r : List P⦄ ⦃a : P⦄, x < y → IsSaturatedChain ⊥ x r → x ⋖ a → a < y →
    let b := Omega (r ++ [a]) a y
    (a = Omega r x y ↔ a = Omega r x b) ∧
    (a ≠ Omega r x y →
      ∃ (n : ℕ) (as : Fin (n + 1) → P) (bs : Fin n → P),
        as 0 = Omega r x y ∧ as (Fin.last n) = Omega r x b ∧
        (∀ i : Fin (n + 1), x ⋖ as i ∧ as i ≤ y) ∧
        ∀ k : Fin n,
          bs k = Omega (r ++ [as k.succ]) (as k.succ) y ∧
          as k.castSucc = Omega r x (bs k)))

/-- Definitional characterization of `IsRFAS Omega`. -/
theorem isRFAS_def {P : Type*} [PartialOrder P] [BoundedOrder P] (Omega : FirstAtomChoice P) :
    IsRFAS Omega ↔
      (∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
        x ⋖ Omega r x y ∧ Omega r x y ≤ y) ∧
      (∀ ⦃x y : P⦄ ⦃r : List P⦄ ⦃a : P⦄, x < y → IsSaturatedChain ⊥ x r → x ⋖ a → a < y →
        let b := Omega (r ++ [a]) a y
        (a = Omega r x y ↔ a = Omega r x b) ∧
        (a ≠ Omega r x y →
          ∃ (n : ℕ) (as : Fin (n + 1) → P) (bs : Fin n → P),
            as 0 = Omega r x y ∧ as (Fin.last n) = Omega r x b ∧
            (∀ i : Fin (n + 1), x ⋖ as i ∧ as i ≤ y) ∧
            ∀ k : Fin n,
              bs k = Omega (r ++ [as k.succ]) (as k.succ) y ∧
              as k.castSucc = Omega r x (bs k))) := Iff.rfl

/-- A poset admits an RFAS if it admits some `FirstAtomChoice` satisfying `IsRFAS`. -/
def AdmitsRFAS (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∃ Omega : FirstAtomChoice P, IsRFAS Omega

/-- Definitional characterization of `AdmitsRFAS P`. -/
theorem admitsRFAS_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    AdmitsRFAS P ↔ ∃ Omega : FirstAtomChoice P, IsRFAS Omega := Iff.rfl

private def firstAtomChainAux {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) : ℕ → List P → P → P → List P
  | 0, _, x, _ => [x]
  | n + 1, r, x, y =>
    let a := Omega r x y
    if (x ≤ a ∧ ¬ a ≤ x) ∧ a ≤ y then
      x :: firstAtomChainAux Omega n (r ++ [a]) a y
    else [x]

private lemma firstAtomChainAux_eq_of_card_le {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (Omega : FirstAtomChoice P) (y : P) :
    ∀ (c : ℕ) (x : P) (r : List P) (n m : ℕ),
      (Finset.Icc x y).card = c → c ≤ n → c ≤ m →
      firstAtomChainAux Omega n r x y = firstAtomChainAux Omega m r x y := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro x r n m hc hcn hcm
    cases n with
    | zero =>
      obtain rfl : c = 0 := by omega
      have hemp : Finset.Icc x y = ∅ := Finset.card_eq_zero.mp hc
      have hnotle : ¬ x ≤ y := fun hxy ↦
        Finset.notMem_empty x (hemp ▸ Finset.left_mem_Icc.mpr hxy)
      cases m with
      | zero => rfl
      | succ m' =>
        dsimp only [firstAtomChainAux]
        split_ifs with h
        · exact absurd (h.1.1.trans h.2) hnotle
        · rfl
    | succ n' =>
      cases m with
      | zero =>
        obtain rfl : c = 0 := by omega
        have hemp : Finset.Icc x y = ∅ := Finset.card_eq_zero.mp hc
        have hnotle : ¬ x ≤ y := fun hxy ↦
          Finset.notMem_empty x (hemp ▸ Finset.left_mem_Icc.mpr hxy)
        dsimp only [firstAtomChainAux]
        split_ifs with h
        · exact absurd (h.1.1.trans h.2) hnotle
        · rfl
      | succ m' =>
        dsimp only [firstAtomChainAux]
        split_ifs with h
        · have hax : x < Omega r x y := lt_of_le_not_ge h.1.1 h.1.2
          have hay : Omega r x y ≤ y := h.2
          have hsub : Finset.Icc (Omega r x y) y ⊂ Finset.Icc x y := by
            rw [Finset.ssubset_iff_of_subset fun z hz ↦
              Finset.mem_Icc.mpr ⟨hax.le.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩]
            exact ⟨x, Finset.left_mem_Icc.mpr (hax.le.trans hay),
              fun hx ↦ hax.not_ge (Finset.mem_Icc.mp hx).1⟩
          have hlt : (Finset.Icc (Omega r x y) y).card < c := hc ▸ Finset.card_lt_card hsub
          exact congrArg (x :: ·) (ih _ hlt (Omega r x y) (r ++ [Omega r x y]) n' m' rfl
            (by omega) (by omega))
        · rfl

/-- The first atom chain `c(r, x, y)` of `[x, y]_r` induced by `Omega` (`def: first atom chain
from RFAS`). Uses finite interval fuel `(Finset.Icc x y).card`. -/
def firstAtomChain {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (r : List P) (x y : P) : List P :=
  firstAtomChainAux Omega (Finset.Icc x y).card r x y

/-- Recursive step equation for `firstAtomChain` when `x < Omega r x y ≤ y`. -/
theorem firstAtomChain_eq_cons {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (r : List P) {x y : P}
    (ha_lt : x < Omega r x y) (ha_le : Omega r x y ≤ y) :
    firstAtomChain Omega r x y =
      x :: firstAtomChain Omega (r ++ [Omega r x y]) (Omega r x y) y := by
  classical
  have hxy : x ≤ y := ha_lt.le.trans ha_le
  have hpos : 0 < (Finset.Icc x y).card :=
    Finset.card_pos.mpr ⟨x, Finset.left_mem_Icc.mpr hxy⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hsub : Finset.Icc (Omega r x y) y ⊂ Finset.Icc x y := by
    rw [Finset.ssubset_iff_of_subset fun z hz ↦
      Finset.mem_Icc.mpr ⟨ha_lt.le.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩]
    exact ⟨x, Finset.left_mem_Icc.mpr hxy, fun hx ↦ ha_lt.not_ge (Finset.mem_Icc.mp hx).1⟩
  have hlt : (Finset.Icc (Omega r x y) y).card < k + 1 := by
    rw [Nat.succ_eq_add_one] at hk
    rw [← hk]
    exact Finset.card_lt_card hsub
  simp only [firstAtomChain, hk, firstAtomChainAux]
  split_ifs with h
  · exact congrArg (x :: ·) (firstAtomChainAux_eq_of_card_le Omega y _ (Omega r x y)
      (r ++ [Omega r x y]) k (Finset.Icc (Omega r x y) y).card rfl (by omega) le_rfl)
  · exact absurd ⟨⟨ha_lt.le, ha_lt.not_ge⟩, ha_le⟩ h

/-- Degenerate step equation `firstAtomChain Omega r x y = [x]` when `Omega r x y` fails to lie
strictly above `x` and `≤ y`. -/
theorem firstAtomChain_of_not {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (r : List P) {x y : P}
    (hnot : ¬ (x < Omega r x y ∧ Omega r x y ≤ y)) :
    firstAtomChain Omega r x y = [x] := by
  cases hcard : (Finset.Icc x y).card with
  | zero => simp [firstAtomChain, hcard, firstAtomChainAux]
  | succ k =>
    simp only [firstAtomChain, hcard, firstAtomChainAux]
    split_ifs with h
    · exact absurd ⟨lt_of_le_not_ge h.1.1 h.1.2, h.2⟩ hnot
    · rfl

/-- Base equation `firstAtomChain Omega r x x = [x]`. -/
@[simp]
theorem firstAtomChain_self {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (r : List P) (x : P) :
    firstAtomChain Omega r x x = [x] :=
  firstAtomChain_of_not Omega r fun ⟨h1, h2⟩ ↦ (h1.trans_le h2).false

/-- A triple `x ⋖ y ⋖ z` in maximal chain `m` is a pseudo descent (`def:pseudo descent`) if
`y ≠ Omega (chainDown m x) x z`. -/
def IsPseudoDescent {P : Type*} [PartialOrder P] [BoundedOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (m : List P) (x y z : P) : Prop :=
  IsMaximalChain m ∧ (∃ pre suf : List P, m = pre ++ x :: y :: z :: suf) ∧
    x ⋖ y ∧ y ⋖ z ∧ y ≠ Omega (chainDown m x) x z

/-- Definitional characterization of `IsPseudoDescent`. -/
theorem isPseudoDescent_def {P : Type*} [PartialOrder P] [BoundedOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (m : List P) (x y z : P) :
    IsPseudoDescent Omega m x y z ↔
      IsMaximalChain m ∧ (∃ pre suf : List P, m = pre ++ x :: y :: z :: suf) ∧
        x ⋖ y ∧ y ⋖ z ∧ y ≠ Omega (chainDown m x) x z := Iff.rfl

/-- Elementary covering step `m → m'` of `def:max chain order from RFAS`: `m'` has a pseudo
descent `x ⋖ y ⋖ z` and `m` agrees with `m'` below `x` and above `z`, replacing `[x, z]` with
`firstAtomChain Omega (chainDown m' x) x z`. -/
def RFASStep {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (m m' : List P) : Prop :=
  IsMaximalChain m ∧ IsMaximalChain m' ∧
    ∃ x y z : P, IsPseudoDescent Omega m' x y z ∧
      m = chainSplice (chainSplice (chainDown m' x) (firstAtomChain Omega (chainDown m' x) x z))
        (chainUp m' z)

/-- Definitional characterization of `RFASStep`. -/
theorem rfasStep_def {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (m m' : List P) :
    RFASStep Omega m m' ↔
      IsMaximalChain m ∧ IsMaximalChain m' ∧
        ∃ x y z : P, IsPseudoDescent Omega m' x y z ∧
          m = chainSplice (chainSplice (chainDown m' x) (firstAtomChain Omega (chainDown m' x) x z))
            (chainUp m' z) := Iff.rfl

/-- The reflexive-transitive relation `ℳ_Ω` (`def:max chain order from RFAS`). -/
def RFASPreorder {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (m m' : List P) : Prop :=
  Relation.ReflTransGen (RFASStep Omega) m m'

/-- Definitional characterization of `RFASPreorder`. -/
theorem rfasPreorder_def {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) (m m' : List P) :
    RFASPreorder Omega m m' ↔ Relation.ReflTransGen (RFASStep Omega) m m' := Iff.rfl

/-- A total enumeration `Gamma : Fin t ≃ {m : List P // IsMaximalChain m}` is a linear extension of
`RFASPreorder Omega` if `RFASPreorder Omega m₁ m₂` implies `Gamma.symm m₁ ≤ Gamma.symm m₂`. -/
def IsRFASLinearExtension {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) : Prop :=
  ∀ ⦃i j : Fin t⦄, RFASPreorder Omega (Gamma i).1 (Gamma j).1 → i ≤ j

/-- Definitional characterization of `IsRFASLinearExtension`. -/
theorem isRFASLinearExtension_def {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) :
    IsRFASLinearExtension Omega Gamma ↔
      ∀ ⦃i j : Fin t⦄, RFASPreorder Omega (Gamma i).1 (Gamma j).1 → i ≤ j := Iff.rfl

/-- Condition (LC) and labeling-compatible RFAS (`def:LCRFAS`, `ct-hershstadnyk.tex:1152`):
`Omega` is an RFAS admitting a linear extension `Gamma` of `ℳ_Ω` satisfying condition (LC). -/
def IsLCRFAS {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) : Prop :=
  IsRFAS Omega ∧
    ∃ (t : ℕ) (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}),
      IsRFASLinearExtension Omega Gamma ∧
      ∀ ⦃i j k : Fin t⦄ ⦃r : List P⦄ ⦃x y y' z : P⦄,
        i < j → j < k → IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z → x ⋖ y' →
        (∃ s₁, chainSplice r (x :: y :: z :: s₁) = (Gamma i).1) →
        (∃ s₂, chainSplice r (x :: y' :: s₂) = (Gamma j).1) →
        (∃ s₃, chainSplice r (x :: y :: z :: s₃) = (Gamma k).1) →
        y' = y

/-- Definitional characterization of `IsLCRFAS`. -/
theorem isLCRFAS_def {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (Omega : FirstAtomChoice P) :
    IsLCRFAS Omega ↔
      IsRFAS Omega ∧
        ∃ (t : ℕ) (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}),
          IsRFASLinearExtension Omega Gamma ∧
          ∀ ⦃i j k : Fin t⦄ ⦃r : List P⦄ ⦃x y y' z : P⦄,
            i < j → j < k → IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z → x ⋖ y' →
            (∃ s₁, chainSplice r (x :: y :: z :: s₁) = (Gamma i).1) →
            (∃ s₂, chainSplice r (x :: y' :: s₂) = (Gamma j).1) →
            (∃ s₃, chainSplice r (x :: y :: z :: s₃) = (Gamma k).1) →
            y' = y := Iff.rfl

/-- A poset admits an LCRFAS if some `FirstAtomChoice` satisfies `IsLCRFAS`. -/
def AdmitsLCRFAS (P : Type*) [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] : Prop :=
  ∃ Omega : FirstAtomChoice P, IsLCRFAS Omega

/-- Definitional characterization of `AdmitsLCRFAS`. -/
theorem admitsLCRFAS_def (P : Type*) [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] :
    AdmitsLCRFAS P ↔ ∃ Omega : FirstAtomChoice P, IsLCRFAS Omega := Iff.rfl

/-- Compatibility between a CE-labeling `lam` and an RFAS `Omega` (`def:compatible RFAS`):
in every rooted interval `[x, y]_r`, `Omega r x y` lies in a maximal chain of `[x, y]_r` having
the strictly lexicographically smallest `lam`-label sequence among all maximal chains. -/
def IsCompatibleRFAS {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) (Omega : FirstAtomChoice P) : Prop :=
  ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
    ∃ c : List P, IsSaturatedChain x y c ∧ Omega r x y ∈ c ∧
      ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
        List.Lex (· < ·) (labelSeq lam r c) (labelSeq lam r c')

/-- Definitional characterization of `IsCompatibleRFAS`. -/
theorem isCompatibleRFAS_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : CELabeling P Λ) (Omega : FirstAtomChoice P) :
    IsCompatibleRFAS lam Omega ↔
      ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
        ∃ c : List P, IsSaturatedChain x y c ∧ Omega r x y ∈ c ∧
          ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
            List.Lex (· < ·) (labelSeq lam r c) (labelSeq lam r c') := Iff.rfl

end RFASDefs

end Papers.arxiv_2503_22110
