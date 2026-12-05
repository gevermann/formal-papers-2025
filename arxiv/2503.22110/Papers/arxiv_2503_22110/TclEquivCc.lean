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

public import Papers.arxiv_2503_22110.LabelingTheory

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Basic

/-!
# Equivalence of TCL-Shellability and CC-Shellability

Formalization of Section 4 (`sec:TCL equiv CC`, `ct-hershstadnyk.tex:687-821`) of Lacina and
Stadnyk, *Equivalences and Distinctions in Lexicographic Shellability of Posets*
(`arXiv:2503.22110v1`), proved under standard Lean axioms (`def:cc label from tcl`,
`rmk:first chain label`, `rmk:not labeled by your first chain`, `prop:same cc relable label seqs`,
`prop:labels of out and back roots`, `prop:cc relabel of descent`,
`prop: different lambda lable different lambda prime label`, `lem:lex cc from tcl gives shelling`,
`rmk:cc and tcl are the same`, and `thm: tcl iff cc`).

## Source correspondence

- `ct-hershstadnyk.tex`, Section 4 (`L687-821`).

## Formalization Notes

None (the typographical swap `k < l` vs. `l < k` in the prose proof of
`lem:lex cc from tcl gives shelling` at `L802` does not affect the lemma statement).
-/

public section

namespace Papers.arxiv_2503_22110

open Order

/-! ### 1. Prefix helpers and `Gamma`-compatibility with `lam`-lex -/

section HelpersAndCompatibility

private lemma cl_ite_pos {α : Sort*} {c : Prop} (h : c) (a b : α) :
    @ite α c (Classical.propDecidable c) a b = a := by split_ifs; rfl

private lemma cl_ite_neg {α : Sort*} {c : Prop} (h : ¬ c) (a b : α) :
    @ite α c (Classical.propDecidable c) a b = b := by split_ifs; rfl

private lemma head_eq_of_isSaturatedChain {P : Type*} [PartialOrder P] {a b u : P} {l : List P}
    (hc : IsSaturatedChain a b (u :: l)) : u = a := by simpa using hc.2.1

private lemma eq_of_isSaturatedChain_singleton {P : Type*} [PartialOrder P] {a b u : P}
    (hc : IsSaturatedChain a b [u]) : a = b :=
  (head_eq_of_isSaturatedChain hc).symm.trans (by simpa using hc.2.2)

private lemma tail_nil_of_isSaturatedChain_eq {P : Type*} [PartialOrder P] {a : P}
    {rest : List P} (hc : IsSaturatedChain a a (a :: rest)) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons w _ =>
      have h := isSaturatedChain_cons_cons.mp hc
      exact absurd (h.1.lt.trans_le h.2.le) (lt_irrefl _)

private lemma isSaturatedChain_triple {P : Type*} [PartialOrder P] {x y z : P}
    (hxy : x ⋖ y) (hyz : y ⋖ z) : IsSaturatedChain x z [x, y, z] :=
  isSaturatedChain_cons_cons.mpr
    ⟨hxy, isSaturatedChain_cons_cons.mpr ⟨hyz, isSaturatedChain_singleton.mpr rfl⟩⟩

private lemma isSaturatedChain_split3 {P : Type*} [PartialOrder P] {x y z : P} {c : List P}
    (hxy : x ⋖ y) (hyz : y ⋖ z) (hc : IsSaturatedChain x z c) :
    ∃ u w rest, c = x :: u :: w :: rest ∧ x ⋖ u ∧ u ⋖ w := by
  rcases c with _ | ⟨a, _ | ⟨u, _ | ⟨w, rest⟩⟩⟩
  · exact absurd rfl hc.ne_nil
  · exact absurd (eq_of_isSaturatedChain_singleton hc) (hxy.lt.trans hyz.lt).ne
  · have ha := head_eq_of_isSaturatedChain hc; subst a; have h1 := isSaturatedChain_cons_cons.mp hc
    exact absurd (eq_of_isSaturatedChain_singleton h1.2) fun h ↦ h1.1.2 hxy.lt (h ▸ hyz.lt)
  · have ha := head_eq_of_isSaturatedChain hc; subst a; have h1 := isSaturatedChain_cons_cons.mp hc
    exact ⟨u, w, rest, rfl, h1.1, (isSaturatedChain_cons_cons.mp h1.2).1⟩

private lemma first_step_ne_of_covBy_covBy {P : Type*} [PartialOrder P] {x y z u w : P}
    {rest : List P} (hyz : y ⋖ z) (hc : IsSaturatedChain x z (x :: u :: w :: rest))
    (hne : x :: u :: w :: rest ≠ [x, y, z]) : u ≠ y := by
  rintro rfl; have h2 := isSaturatedChain_cons_cons.mp (isSaturatedChain_cons_cons.mp hc).2
  rcases h2.2.le.eq_or_lt with rfl | hwz
  · exact hne (congrArg ([x, u, w] ++ ·) (tail_nil_of_isSaturatedChain_eq h2.2))
  · exact hyz.2 h2.1.lt hwz

private lemma isTopologicalAscent_of_tcl_eq_triple {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [LT Λ] {lam : CELabeling P Λ} {r : List P} {x y z : P} (hr : IsSaturatedChain ⊥ x r)
    (hxy : x ⋖ y) (hyz : y ⋖ z)
    (hlex : ∀ c', IsSaturatedChain x z c' → c' ≠ [x, y, z] →
      List.Lex (· < ·) (labelSeq lam r [x, y, z]) (labelSeq lam r c')) :
    IsTopologicalAscent lam r x y z :=
  (isTopologicalAscent_def lam r x y z).mpr ⟨hr, hxy, hyz, fun c' hc' hne' ↦ by
    simpa only [labelSeq_cons_cons, labelSeq_singleton] using hlex c' hc' hne'⟩

private lemma bot_tail_eq {P : Type*} [PartialOrder P] [BoundedOrder P] {x : P} {r : List P}
    (hr : IsSaturatedChain ⊥ x r) : [⊥] ++ r.tail = r := by
  rcases r with _ | ⟨a, _⟩
  · exact absurd rfl hr.ne_nil
  · rw [head_eq_of_isSaturatedChain hr]; rfl

private lemma labelSeq_bot_append_covBy {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    (lam : CELabeling P Λ) {x a : P} {r : List P} (hr : IsSaturatedChain ⊥ x r)
    (hxa : x ⋖ a) : labelSeq lam [⊥] (r ++ [a]) = labelSeq lam [⊥] r ++ [lam r x a] := by
  have hsp : chainSplice r [x, a] = r ++ [a] := by rw [chainSplice_def]; rfl
  rw [← hsp, labelSeq_splice lam [⊥] hr
    (isSaturatedChain_cons_cons.mpr ⟨hxa, isSaturatedChain_singleton.mpr rfl⟩),
    bot_tail_eq hr, labelSeq_cons_cons, labelSeq_singleton]

private lemma labelSeq_prefix_of_prefix {P Λ : Type*} (lam : CELabeling P Λ) :
    ∀ {r₀ r m : List P}, r ≠ [] → r <+: m → labelSeq lam r₀ r <+: labelSeq lam r₀ m
  | _, [], _, hne, _ => absurd rfl hne
  | _, [_], _, _, _ => by rw [labelSeq_singleton]; exact List.nil_prefix
  | r₀, _ :: y :: rs, _, _, ⟨t, ht⟩ => by
    rw [← ht]; simp only [List.cons_append, labelSeq_cons_cons]
    exact List.cons_prefix_cons.mpr
      ⟨rfl, labelSeq_prefix_of_prefix lam (List.cons_ne_nil y rs) ⟨t, rfl⟩⟩

private lemma exists_isSaturatedChain_top {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    (a : P) : ∃ s : List P, IsSaturatedChain a ⊤ s := by
  classical
  let instFP := Fintype.ofFinite P
  exact @exists_isSaturatedChain_of_le_of_locallyFinite P _
    (@Fintype.toLocallyFiniteOrder P _ instFP (Classical.decRel _) (Classical.decRel _)) a ⊤ le_top

private lemma exists_chain_extending_append_covBy {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] {t : ℕ} (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})
    {x a : P} {r : List P} (hr : IsSaturatedChain ⊥ x r) (hxa : x ⋖ a) :
    ∃ i : Fin t, r ++ [a] <+: (Gamma i).1 := by
  obtain ⟨s, hs⟩ := exists_isSaturatedChain_top a
  let m : {m : List P // IsMaximalChain m} := ⟨chainSplice (r ++ [a]) s,
    isMaximalChain_def.mpr (isSaturatedChain_splice (isSaturatedChain_append_covBy hr hxa) hs)⟩
  exact ⟨Gamma.symm m, by
    rw [Gamma.apply_symm_apply]; dsimp only [m]; rw [chainSplice_def]; exact ⟨s.tail, rfl⟩⟩

private lemma eq_of_prefix_append_both {P : Type*} {r m : List P} {a b : P}
    (ha : r ++ [a] <+: m) (hb : r ++ [b] <+: m) : a = b := by
  obtain ⟨_, hs₁⟩ := ha; obtain ⟨_, hs₂⟩ := hb; have h := hs₁.trans hs₂.symm
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.cons.injEq] at h
  exact h.1

/-- Total enumeration `Gamma` of maximal chains is compatible with the lexicographic order on
`labelSeq lam [⊥]` when earlier indices precede or tie later indices. -/
def IsLexCompatible {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) {t : ℕ} (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) : Prop :=
  ∀ ⦃i j : Fin t⦄, i < j →
    List.Lex (· < ·) (labelSeq lam [⊥] (Gamma i).1) (labelSeq lam [⊥] (Gamma j).1) ∨
      labelSeq lam [⊥] (Gamma i).1 = labelSeq lam [⊥] (Gamma j).1

/-- Definitional characterization of `IsLexCompatible`. -/
theorem isLexCompatible_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) {t : ℕ} (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) :
    IsLexCompatible lam Gamma ↔
      ∀ ⦃i j : Fin t⦄, i < j →
        List.Lex (· < ·) (labelSeq lam [⊥] (Gamma i).1) (labelSeq lam [⊥] (Gamma j).1) ∨
          labelSeq lam [⊥] (Gamma i).1 = labelSeq lam [⊥] (Gamma j).1 := Iff.rfl

/-- Strict lexicographic precedence of label sequences forces index precedence under
`IsLexCompatible`. -/
theorem IsLexCompatible.lt_of_lex {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    {lam : CELabeling P Λ} {t : ℕ} {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}}
    (hcompat : IsLexCompatible lam Gamma) {i j : Fin t}
    (hlex : List.Lex (· < ·) (labelSeq lam [⊥] (Gamma i).1) (labelSeq lam [⊥] (Gamma j).1)) :
    i < j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact absurd hlex (list_lex_irrefl _)
  · exact ((isLexCompatible_def lam Gamma).mp hcompat hji).elim
      (fun h ↦ absurd hlex (list_lex_asymm h)) (fun heq ↦ absurd (heq ▸ hlex) (list_lex_irrefl _))

/-- Any `LinearOrder`-valued CE-labeling on a finite bounded poset admits a compatible total
order `Gamma` on its maximal chains. -/
theorem exists_lexCompatible_of_celabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [LinearOrder Λ] (lam : CELabeling P Λ) :
    ∃ (t : ℕ) (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}),
      IsLexCompatible lam Gamma := by
  classical
  let M := {m : List P // IsMaximalChain m}; have : Finite M := finite_isSaturatedChain (⊥ : P) ⊤
  let poM : PartialOrder M :=
    { le := fun m₁ m₂ ↦ m₁ = m₂ ∨ List.Lex (· < ·) (labelSeq lam [⊥] m₁.1) (labelSeq lam [⊥] m₂.1)
      lt := fun m₁ m₂ ↦ List.Lex (· < ·) (labelSeq lam [⊥] m₁.1) (labelSeq lam [⊥] m₂.1)
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun _ _ _ h12 h23 ↦ h12.elim (· ▸ h23) fun h1 ↦
        h23.elim (· ▸ Or.inr h1) fun h2 ↦ Or.inr (list_lex_trans h1 h2)
      lt_iff_le_not_ge := fun _ _ ↦ ⟨fun h ↦ ⟨Or.inr h, fun hge ↦
        hge.elim (fun heq ↦ list_lex_irrefl _ (heq ▸ h)) (list_lex_asymm h)⟩,
        fun ⟨hle, hnot⟩ ↦ hle.elim (fun heq ↦ absurd (Or.inl heq.symm) hnot) id⟩
      le_antisymm := fun _ _ h12 h21 ↦
        h12.elim id fun h1 ↦ h21.elim Eq.symm fun h2 ↦ absurd h1 (list_lex_asymm h2) }
  obtain ⟨Gamma, hlin⟩ := @Equiv.exists_isLinearExtension_natCard M poM _
  refine ⟨Nat.card M, Gamma, (isLexCompatible_def lam Gamma).mpr fun i j hij ↦ ?_⟩
  rcases list_lex_trichotomy (labelSeq lam [⊥] (Gamma i).1) (labelSeq lam [⊥] (Gamma j).1) with
    h | heq | hrev
  · exact Or.inl h
  · exact Or.inr heq
  · exact absurd (Fin.lt_def.mpr (hlin.lt_of_lt (show poM.lt (Gamma j) (Gamma i) from hrev)))
      hij.asymm

end HelpersAndCompatibility

/-! ### 2. `def:cc label from tcl` and foundational sandwiching properties -/

section CCRelabelDefs

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [DecidableEq P]
variable {t : ℕ} (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})

/-- Earliest index in `Gamma` of a maximal chain extending `r ++ [a]` (or `t` if none exists). -/
def firstChainIdxWith (r : List P) (a : P) : ℕ :=
  let s : Finset (Fin t) := Finset.univ.filter fun i ↦ (r ++ [a]).isPrefixOf (Gamma i).1 = true
  if h : s.Nonempty then (s.min' h).1 else t

/-- Definitional formula for `firstChainIdxWith`. -/
theorem firstChainIdxWith_def (r : List P) (a : P) :
    firstChainIdxWith Gamma r a =
      let s : Finset (Fin t) := Finset.univ.filter fun i ↦ (r ++ [a]).isPrefixOf (Gamma i).1 = true
      if h : s.Nonempty then (s.min' h).1 else t := by rfl

private lemma firstChainIdxWith_spec [Finite P] {x a : P} {r : List P}
    (hr : IsSaturatedChain ⊥ x r) (hxa : x ⋖ a) :
    ∃ h : firstChainIdxWith Gamma r a < t,
      r ++ [a] <+: (Gamma ⟨firstChainIdxWith Gamma r a, h⟩).1 := by
  obtain ⟨i, hi⟩ := exists_chain_extending_append_covBy Gamma hr hxa
  let s : Finset (Fin t) := Finset.univ.filter fun j ↦ (r ++ [a]).isPrefixOf (Gamma j).1 = true
  have hne : s.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, List.isPrefixOf_iff_prefix.mpr hi⟩⟩
  have hlt : firstChainIdxWith Gamma r a < t := by
    rw [firstChainIdxWith_def]; simp only [s, hne, ↓reduceDIte]; exact (s.min' hne).2
  have hfin : (⟨firstChainIdxWith Gamma r a, hlt⟩ : Fin t) = s.min' hne :=
    Fin.ext (by dsimp only; rw [firstChainIdxWith_def]; simp only [s, hne, ↓reduceDIte])
  exact ⟨hlt, hfin.symm ▸ List.isPrefixOf_iff_prefix.mp
    (Finset.mem_filter.mp (Finset.min'_mem s hne)).2⟩

/-- `firstChainIdxWith Gamma r a < t` whenever `r` saturates to `x` and `x ⋖ a`. -/
theorem firstChainIdxWith_lt [Finite P] {x a : P} {r : List P} (hr : IsSaturatedChain ⊥ x r)
    (hxa : x ⋖ a) : firstChainIdxWith Gamma r a < t := (firstChainIdxWith_spec Gamma hr hxa).1

/-- The chain at `firstChainIdxWith Gamma r a` extends `r ++ [a]`. -/
theorem firstChainIdxWith_prefix [Finite P] {x a : P} {r : List P} (hr : IsSaturatedChain ⊥ x r)
    (hxa : x ⋖ a) : r ++ [a] <+:
      (Gamma ⟨firstChainIdxWith Gamma r a, firstChainIdxWith_lt Gamma hr hxa⟩).1 :=
  (firstChainIdxWith_spec Gamma hr hxa).2

/-- `firstChainIdxWith Gamma r a` is at most the index of any chain extending `r ++ [a]`. -/
theorem firstChainIdxWith_le_of_prefix {r : List P} {a : P} {i : Fin t}
    (hpre : r ++ [a] <+: (Gamma i).1) : firstChainIdxWith Gamma r a ≤ i.1 := by
  let s : Finset (Fin t) := Finset.univ.filter fun j ↦ (r ++ [a]).isPrefixOf (Gamma j).1 = true
  have hmem : i ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, List.isPrefixOf_iff_prefix.mpr hpre⟩
  have hne : s.Nonempty := ⟨i, hmem⟩
  rw [firstChainIdxWith_def]; simp only [s, hne, ↓reduceDIte]; exact Finset.min'_le s i hmem

/-- List of atoms covering `x` ordered strictly by `firstChainIdxWith Gamma r`. -/
noncomputable def atomsByGamma (r : List P) (x : P) : List P :=
  @ite _ (IsSaturatedChain ⊥ x r) (Classical.propDecidable _)
    ((List.finRange t).filterMap fun i ↦ match (Gamma i).1[r.length]? with
      | some a => @ite _ (x ⋖ a ∧ r ++ [a] <+: (Gamma i).1 ∧ firstChainIdxWith Gamma r a = i.1)
          (Classical.propDecidable _) (some a) none
      | none => none) []

/-- Definitional formula for `atomsByGamma`. -/
theorem atomsByGamma_def (r : List P) (x : P) :
    atomsByGamma Gamma r x =
      @ite _ (IsSaturatedChain ⊥ x r) (Classical.propDecidable _)
        ((List.finRange t).filterMap fun i ↦ match (Gamma i).1[r.length]? with
          | some a =>
              @ite _ (x ⋖ a ∧ r ++ [a] <+: (Gamma i).1 ∧ firstChainIdxWith Gamma r a = i.1)
                (Classical.propDecidable _) (some a) none
          | none => none) [] := by rfl

/-- Membership in `atomsByGamma Gamma r x` characterizes elements covering `x`. -/
@[simp]
theorem mem_atomsByGamma_iff [Finite P] {x a : P} {r : List P} (hr : IsSaturatedChain ⊥ x r) :
    a ∈ atomsByGamma Gamma r x ↔ x ⋖ a := by
  rw [atomsByGamma_def, cl_ite_pos hr]; simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩; rcases hm : (Gamma i).1[r.length]? with _ | b
    · simp only [hm] at hi; cases hi
    · simp only [hm] at hi; split_ifs at hi with hb; cases hi; exact hb.1
  · intro hxa; let i : Fin t := ⟨firstChainIdxWith Gamma r a, firstChainIdxWith_lt Gamma hr hxa⟩
    obtain ⟨suf, hsuf⟩ := firstChainIdxWith_prefix Gamma hr hxa
    have hget : (Gamma i).1[r.length]? = some a := by
      rw [← hsuf, List.append_assoc, List.getElem?_append_right le_rfl]; simp
    refine ⟨i, ?_⟩; simp only [hget]
    exact cl_ite_pos ⟨hxa, firstChainIdxWith_prefix Gamma hr hxa, rfl⟩ _ _

/-- `atomsByGamma Gamma r x` is strictly increasing with respect to `firstChainIdxWith Gamma r`. -/
theorem atomsByGamma_pairwise_lt (r : List P) (x : P) :
    (atomsByGamma Gamma r x).Pairwise
      (fun a b ↦ firstChainIdxWith Gamma r a < firstChainIdxWith Gamma r b) := by
  rw [atomsByGamma_def]; split_ifs
  · have hpw : (List.finRange t).Pairwise (fun i j : Fin t ↦ i.1 < j.1) :=
      List.pairwise_iff_getElem.mpr fun i j _ hj hij ↦ by
        simp only [List.length_finRange] at hj
        simp only [List.getElem_finRange]
        exact hij
    refine hpw.filterMap _ fun i j hij a ha b hb ↦ ?_
    rcases hmi : (Gamma i).1[r.length]? with _ | u
    · simp only [hmi] at ha; cases ha
    · simp only [hmi] at ha; split_ifs at ha with hu; cases ha
      rcases hmj : (Gamma j).1[r.length]? with _ | v
      · simp only [hmj] at hb; cases hb
      · simp only [hmj] at hb; split_ifs at hb with hv; cases hb; rw [hu.2.2, hv.2.2]; exact hij
  · exact List.Pairwise.nil

/-- `atomsByGamma Gamma r x` has no duplicate elements. -/
theorem atomsByGamma_nodup (r : List P) (x : P) : (atomsByGamma Gamma r x).Nodup :=
  (atomsByGamma_pairwise_lt Gamma r x).imp fun hlt heq ↦ absurd (heq ▸ hlt) (Nat.lt_irrefl _)

/-- Index order in `atomsByGamma Gamma r x` implies strict order of `firstChainIdxWith`. -/
theorem firstChainIdxWith_getElem_lt {r : List P} {x : P} {i j : ℕ} (hij : i < j)
    (hj : j < (atomsByGamma Gamma r x).length) :
    firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[i] <
      firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] :=
  List.pairwise_iff_getElem.mp (atomsByGamma_pairwise_lt Gamma r x) i j (hij.trans hj) hj hij

private lemma nodup_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup)
    {j : ℕ} (hj : j < l.length) : l.idxOf l[j] = j := by
  have hlt : l.idxOf l[j] < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hj)
  exact Fin.mk.inj (List.nodup_iff_injective_getElem.mp hl
    (a₁ := ⟨l.idxOf l[j], hlt⟩) (a₂ := ⟨j, hj⟩) (List.getElem_idxOf hlt))

private noncomputable def ccRelabelAux (r as : List P) (j : ℕ) : ℕ :=
  if hj : j < as.length then
    @dite _ (∃ (h : ℕ) (hh : h < j), ∃ k l : Fin t,
        k.1 < firstChainIdxWith Gamma r as[j] ∧ firstChainIdxWith Gamma r as[j] < l.1 ∧
        r ++ [(as[h]'(hh.trans hj))] <+: (Gamma k).1 ∧
        r ++ [(as[h]'(hh.trans hj))] <+: (Gamma l).1) (Classical.propDecidable _)
      (fun hex ↦ ccRelabelAux r as (Nat.find hex)) (fun _ ↦ firstChainIdxWith Gamma r as[j])
  else 0
termination_by j
decreasing_by exact (Nat.find_spec hex).1

private lemma ccRelabelAux_eq (r as : List P) {j : ℕ} (hj : j < as.length) :
    ccRelabelAux Gamma r as j =
      @dite _ (∃ (h : ℕ) (hh : h < j), ∃ k l : Fin t,
          k.1 < firstChainIdxWith Gamma r as[j] ∧ firstChainIdxWith Gamma r as[j] < l.1 ∧
          r ++ [(as[h]'(hh.trans hj))] <+: (Gamma k).1 ∧
          r ++ [(as[h]'(hh.trans hj))] <+: (Gamma l).1) (Classical.propDecidable _)
        (fun hex ↦ ccRelabelAux Gamma r as (Nat.find hex))
        (fun _ ↦ firstChainIdxWith Gamma r as[j]) := by rw [ccRelabelAux.eq_1, dite_eq_left hj]

/-- CE-labeling `ccRelabel Gamma` defined from total chain enumeration `Gamma` as in
`def:cc label from tcl` (`ct-hershstadnyk.tex:694-697`). Defaults to `0` on invalid roots. -/
noncomputable def ccRelabel : CELabeling P ℕ :=
  fun r x y ↦ @ite _ (IsSaturatedChain ⊥ x r ∧ x ⋖ y) (Classical.propDecidable _)
    (let as := atomsByGamma Gamma r x; ccRelabelAux Gamma r as (as.idxOf y)) 0

/-- Default value of `ccRelabel` off valid saturated roots and covering steps. -/
@[simp]
theorem ccRelabel_of_not {r : List P} {x y : P} (h : ¬ (IsSaturatedChain ⊥ x r ∧ x ⋖ y)) :
    ccRelabel Gamma r x y = 0 := by dsimp only [ccRelabel]; exact cl_ite_neg h _ _

private lemma ccRelabel_getElem [Finite P] {r : List P} {x : P} (hr : IsSaturatedChain ⊥ x r)
    {j : ℕ} (hj : j < (atomsByGamma Gamma r x).length) :
    ccRelabel Gamma r x (atomsByGamma Gamma r x)[j] =
      ccRelabelAux Gamma r (atomsByGamma Gamma r x) j := by
  have hcov := (mem_atomsByGamma_iff Gamma hr).mp (List.getElem_mem hj)
  dsimp only [ccRelabel]
  rw [cl_ite_pos ⟨hr, hcov⟩, nodup_idxOf_getElem (atomsByGamma_nodup Gamma r x) hj]

/-- Recursive equation for `ccRelabel` on `atomsByGamma` (`def:cc label from tcl`). -/
theorem ccRelabel_eq_rec [Finite P] {r : List P} {x : P} (hr : IsSaturatedChain ⊥ x r)
    {j : ℕ} (hj : j < (atomsByGamma Gamma r x).length) :
    ccRelabel Gamma r x (atomsByGamma Gamma r x)[j] =
      @dite _ (∃ (h : ℕ) (hh : h < j), ∃ k l : Fin t,
          k.1 < firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] ∧
          firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] < l.1 ∧
          r ++ [((atomsByGamma Gamma r x)[h]'(hh.trans hj))] <+: (Gamma k).1 ∧
          r ++ [((atomsByGamma Gamma r x)[h]'(hh.trans hj))] <+: (Gamma l).1)
        (Classical.propDecidable _)
        (fun hex ↦ ccRelabel Gamma r x
          ((atomsByGamma Gamma r x)[Nat.find hex]'((Nat.find_spec hex).1.trans hj)))
        (fun _ ↦ firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j]) := by
  rw [ccRelabel_getElem Gamma hr hj, ccRelabelAux_eq Gamma r _ hj]; split_ifs with hex
  · rw [ccRelabel_getElem Gamma hr ((Nat.find_spec hex).1.trans hj)]
  · rfl

/-- Sandwiching invariance (`def:cc label from tcl`): if `h < j` and `as[h]` appears in chains
`Gamma k` and `Gamma l` with `k.1 < firstChainIdxWith Gamma r as[j] < l.1`, then `as[j]` receives
the same `ccRelabel` value as `as[h]`. -/
theorem ccRelabel_sandwich_eq [Finite P] {r : List P} {x : P} (hr : IsSaturatedChain ⊥ x r) :
    ∀ {h j : ℕ} (hj : j < (atomsByGamma Gamma r x).length) (hhj : h < j) {k l : Fin t},
      k.1 < firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] →
      firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] < l.1 →
      r ++ [((atomsByGamma Gamma r x)[h]'(hhj.trans hj))] <+: (Gamma k).1 →
      r ++ [((atomsByGamma Gamma r x)[h]'(hhj.trans hj))] <+: (Gamma l).1 →
      ccRelabel Gamma r x (atomsByGamma Gamma r x)[j] =
        ccRelabel Gamma r x ((atomsByGamma Gamma r x)[h]'(hhj.trans hj)) := by
  let as := atomsByGamma Gamma r x; intro h j
  induction j using Nat.strong_induction_on generalizing h with
  | ind j ih =>
    intro hj hhj k l hkj hjl hpre_k hpre_l
    have hex : ∃ (h' : ℕ) (hh' : h' < j), ∃ k' l' : Fin t,
        k'.1 < firstChainIdxWith Gamma r as[j] ∧ firstChainIdxWith Gamma r as[j] < l'.1 ∧
        r ++ [(as[h']'(hh'.trans hj))] <+: (Gamma k').1 ∧
        r ++ [(as[h']'(hh'.trans hj))] <+: (Gamma l').1 :=
      ⟨h, hhj, k, l, hkj, hjl, hpre_k, hpre_l⟩
    rw [ccRelabel_eq_rec Gamma hr hj, dite_eq_left hex]; let h₀ := Nat.find hex
    obtain ⟨hh₀_lt, _, l₀, _, hl₀, _, hpre_l₀⟩ := Nat.find_spec hex
    rcases eq_or_lt_of_le (Nat.find_min' hex ⟨hhj, k, l, hkj, hjl, hpre_k, hpre_l⟩) with
      rfl | hh₀_lt_h
    · rfl
    · have hh₀_cov := (mem_atomsByGamma_iff Gamma hr).mp (List.getElem_mem (hh₀_lt.trans hj))
      exact (ih h hhj (hhj.trans hj) hh₀_lt_h (firstChainIdxWith_getElem_lt Gamma hh₀_lt_h
        (hhj.trans hj)) ((firstChainIdxWith_getElem_lt Gamma hhj hj).trans hl₀)
        (firstChainIdxWith_prefix Gamma hr hh₀_cov) hpre_l₀).symm

/-- If no earlier atom `as[h]` (`h < j`) sandwiches `firstChainIdxWith Gamma r as[j]`, then
`ccRelabel Gamma r x as[j] = firstChainIdxWith Gamma r as[j]`. -/
theorem ccRelabel_eq_firstChainIdx_of_not_sandwiched [Finite P] {r : List P} {x : P}
    (hr : IsSaturatedChain ⊥ x r) {j : ℕ} (hj : j < (atomsByGamma Gamma r x).length)
    (hns : ¬ ∃ (h : ℕ) (hh : h < j), ∃ k l : Fin t,
      k.1 < firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] ∧
      firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] < l.1 ∧
      r ++ [((atomsByGamma Gamma r x)[h]'(hh.trans hj))] <+: (Gamma k).1 ∧
      r ++ [((atomsByGamma Gamma r x)[h]'(hh.trans hj))] <+: (Gamma l).1) :
    ccRelabel Gamma r x (atomsByGamma Gamma r x)[j] =
      firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] := by
  rw [ccRelabel_eq_rec Gamma hr hj]; split_ifs with hex
  · exact absurd hex hns
  · rfl

/-- Remark (`rmk:first chain label`, `ct-hershstadnyk.tex:702-704`): the `ccRelabel` value of
`x ⋖ y` with root `r` never exceeds `firstChainIdxWith Gamma r y`. -/
theorem ccRelabel_le_firstChainIdx [Finite P] (r : List P) (x y : P) :
    ccRelabel Gamma r x y ≤ firstChainIdxWith Gamma r y := by
  classical
  by_cases hvalid : IsSaturatedChain ⊥ x r ∧ x ⋖ y
  · obtain ⟨hr, hxy⟩ := hvalid; let as := atomsByGamma Gamma r x
    have hidx_lt : as.idxOf y < as.length :=
      List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr hxy)
    suffices haux : ∀ j (hj : j < as.length),
        ccRelabel Gamma r x as[j] ≤ firstChainIdxWith Gamma r as[j] from
      (List.getElem_idxOf hidx_lt) ▸ haux (as.idxOf y) hidx_lt
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj; rw [ccRelabel_eq_rec Gamma hr hj]; split_ifs with hex
      · exact (ih _ (Nat.find_spec hex).1 ((Nat.find_spec hex).1.trans hj)).trans
          (firstChainIdxWith_getElem_lt Gamma (Nat.find_spec hex).1 hj).le
      · exact le_rfl
  · rw [ccRelabel_of_not Gamma hvalid]; exact Nat.zero_le _

private lemma exists_idx_sandwich_of_ccRelabel_lt [Finite P] {r : List P} {x : P}
    (hr : IsSaturatedChain ⊥ x r) {j : ℕ} (hj : j < (atomsByGamma Gamma r x).length)
    (hlt : ccRelabel Gamma r x (atomsByGamma Gamma r x)[j] <
      firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j]) :
    ∃ (h : ℕ) (hh : h < j), ∃ k l : Fin t,
      k.1 < firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] ∧
      firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j] < l.1 ∧
      r ++ [((atomsByGamma Gamma r x)[h]'(hh.trans hj))] <+: (Gamma k).1 ∧
      r ++ [((atomsByGamma Gamma r x)[h]'(hh.trans hj))] <+: (Gamma l).1 := by
  by_contra hns; exact hlt.ne (ccRelabel_eq_firstChainIdx_of_not_sandwiched Gamma hr hj hns)

/-- Remark (`rmk:not labeled by your first chain`, `ct-hershstadnyk.tex:706-708`): if `ccRelabel`
is strictly less than `firstChainIdxWith`, then some earlier atom covering `x` sandwiches it. -/
theorem exists_sandwich_of_ccRelabel_lt [Finite P] {r : List P} {x y : P}
    (hr : IsSaturatedChain ⊥ x r) (hxy : x ⋖ y)
    (hlt : ccRelabel Gamma r x y < firstChainIdxWith Gamma r y) :
    ∃ (y' : P) (k l : Fin t), x ⋖ y' ∧ r ++ [y'] <+: (Gamma k).1 ∧ r ++ [y'] <+: (Gamma l).1 ∧
      k.1 = firstChainIdxWith Gamma r y' ∧
      k.1 < firstChainIdxWith Gamma r y ∧ firstChainIdxWith Gamma r y < l.1 ∧
      ccRelabel Gamma r x y' = ccRelabel Gamma r x y := by
  let as := atomsByGamma Gamma r x
  have hj : as.idxOf y < as.length :=
    List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr hxy)
  have hget := List.getElem_idxOf hj
  obtain ⟨h, hhj, k, l, hkj, hjl, hk_pre, hl_pre⟩ :=
    exists_idx_sandwich_of_ccRelabel_lt Gamma hr hj (hget.symm ▸ hlt)
  have hh_cov := (mem_atomsByGamma_iff Gamma hr).mp (List.getElem_mem (hhj.trans hj))
  have hsame := ccRelabel_sandwich_eq Gamma hr hj hhj hkj hjl hk_pre hl_pre; rw [hget] at hsame
  exact ⟨as[h], ⟨firstChainIdxWith Gamma r as[h], firstChainIdxWith_lt Gamma hr hh_cov⟩, l, hh_cov,
    firstChainIdxWith_prefix Gamma hr hh_cov, hl_pre, rfl,
    hget ▸ firstChainIdxWith_getElem_lt Gamma hhj hj, hget ▸ hjl, hsame.symm⟩

private lemma exists_earliest_atom_eq_ccRelabel [Finite P] {r : List P} {x y : P}
    (hr : IsSaturatedChain ⊥ x r) (hxy : x ⋖ y) :
    ∃ j' : ℕ, ∃ (hj' : j' < (atomsByGamma Gamma r x).length),
      j' ≤ (atomsByGamma Gamma r x).idxOf y ∧
      ccRelabel Gamma r x (atomsByGamma Gamma r x)[j'] = ccRelabel Gamma r x y ∧
      ccRelabel Gamma r x (atomsByGamma Gamma r x)[j'] =
        firstChainIdxWith Gamma r (atomsByGamma Gamma r x)[j'] ∧
      ∀ h (hh : h < j'), ccRelabel Gamma r x ((atomsByGamma Gamma r x)[h]'(hh.trans hj')) ≠
        ccRelabel Gamma r x y := by
  classical
  let as := atomsByGamma Gamma r x
  have hy_lt : as.idxOf y < as.length :=
    List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr hxy)
  have hex : ∃ j', ∃ (hj' : j' < as.length), ccRelabel Gamma r x (as[j']'hj') =
      ccRelabel Gamma r x y := ⟨as.idxOf y, hy_lt, by rw [List.getElem_idxOf hy_lt]⟩
  let j' := Nat.find hex; obtain ⟨hj', heq_y⟩ := Nat.find_spec hex
  have hj'_min : ∀ h (hh : h < j'), ccRelabel Gamma r x (as[h]'(hh.trans hj')) ≠
      ccRelabel Gamma r x y := fun h hh heq ↦ Nat.find_min hex hh ⟨hh.trans hj', heq⟩
  refine ⟨j', hj', Nat.find_min' hex ⟨hy_lt, by rw [List.getElem_idxOf hy_lt]⟩, heq_y, ?_, hj'_min⟩
  refine ccRelabel_eq_firstChainIdx_of_not_sandwiched Gamma hr hj' ?_
  rintro ⟨h, hh, k, l, hkj, hjl, hk, hl⟩
  exact hj'_min h hh ((ccRelabel_sandwich_eq Gamma hr hj' hh hkj hjl hk hl).symm.trans heq_y)

/-- Every `ccRelabel Gamma r x y` (with `IsSaturatedChain ⊥ x r` and `x ⋖ y`) equals the index
`h < t` of a maximal chain `Gamma ⟨h, _⟩` containing `r` and extending `r ++ [next]` for the
earliest atom `next` receiving label `h`. -/
theorem exists_chain_containing_root_with_label [Finite P] {r : List P} {x y : P}
    (hr : IsSaturatedChain ⊥ x r) (hxy : x ⋖ y) :
    ∃ (hlt : ccRelabel Gamma r x y < t) (next : P),
      x ⋖ next ∧ r ++ [next] <+: (Gamma ⟨ccRelabel Gamma r x y, hlt⟩).1 ∧
      ccRelabel Gamma r x next = ccRelabel Gamma r x y := by
  obtain ⟨j', hj', _, heq_y, heq_idx, _⟩ := exists_earliest_atom_eq_ccRelabel Gamma hr hxy
  let next := (atomsByGamma Gamma r x)[j']
  have hcov := (mem_atomsByGamma_iff Gamma hr).mp (List.getElem_mem hj')
  have hidx_eq : ccRelabel Gamma r x y = firstChainIdxWith Gamma r next := heq_y.symm.trans heq_idx
  have hlt : ccRelabel Gamma r x y < t := hidx_eq ▸ firstChainIdxWith_lt Gamma hr hcov
  exact ⟨hlt, next, hcov, (Fin.ext hidx_eq.symm :
    (⟨firstChainIdxWith Gamma r next, _⟩ : Fin t) = ⟨ccRelabel Gamma r x y, hlt⟩) ▸
      firstChainIdxWith_prefix Gamma hr hcov, heq_y⟩

/-- Every `ccRelabel Gamma r x y` equals the index of some maximal chain containing `r`. -/
theorem ccRelabel_exists_chain_eq [Finite P] {r : List P} {x y : P} (hr : IsSaturatedChain ⊥ x r)
    (hxy : x ⋖ y) : ∃ i : Fin t, r <+: (Gamma i).1 ∧ ccRelabel Gamma r x y = i.1 := by
  obtain ⟨hlt, next, _, hpre, _⟩ := exists_chain_containing_root_with_label Gamma hr hxy
  exact ⟨⟨ccRelabel Gamma r x y, hlt⟩, List.IsPrefix.trans ⟨[next], rfl⟩ hpre, rfl⟩

end CCRelabelDefs

/-! ### 3. Proposition `prop:same cc relable label seqs` (`L712-721`) -/

section SameLabelSeqs

/-- Part `(i)` of `prop:same cc relable label seqs`: equal `ccRelabel` labels on `as[k]` and
`as[l]` (`k ≤ l`) force all intermediate atoms `as[j]` (`k ≤ j ≤ l`) to have the same label. -/
theorem ccRelabel_eq_interval_of_eq {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [DecidableEq P] {t : ℕ} (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})
    {r : List P} {x : P} (hr : IsSaturatedChain ⊥ x r) {k j l : ℕ}
    (hkj : k ≤ j) (hjl : j ≤ l) (hl : l < (atomsByGamma Gamma r x).length)
    (heq : ccRelabel Gamma r x
        ((atomsByGamma Gamma r x)[k]'(hkj.trans_lt (hjl.trans_lt hl))) =
      ccRelabel Gamma r x (atomsByGamma Gamma r x)[l]) :
    ccRelabel Gamma r x ((atomsByGamma Gamma r x)[k]'(hkj.trans_lt (hjl.trans_lt hl))) =
      ccRelabel Gamma r x ((atomsByGamma Gamma r x)[j]'(hjl.trans_lt hl)) := by
  classical
  let as := atomsByGamma Gamma r x
  suffices hmain : ∀ n k j l (hkj : k ≤ j) (hjl : j ≤ l) (hl : l < as.length), l - k ≤ n →
      ccRelabel Gamma r x (as[k]'(hkj.trans_lt (hjl.trans_lt hl))) = ccRelabel Gamma r x as[l] →
      ccRelabel Gamma r x (as[k]'(hkj.trans_lt (hjl.trans_lt hl))) =
        ccRelabel Gamma r x (as[j]'(hjl.trans_lt hl)) from
    hmain (l - k) k j l hkj hjl hl le_rfl heq
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k j l hkj hjl hl _ heq_kl
    rcases eq_or_lt_of_le hkj with rfl | hkj_lt; · rfl
    rcases eq_or_lt_of_le hjl with rfl | hjl_lt; · exact heq_kl
    have hlt_lbl : ccRelabel Gamma r x as[l] < firstChainIdxWith Gamma r as[l] := by
      rw [← heq_kl]; exact (ccRelabel_le_firstChainIdx Gamma r x as[k]).trans_lt
        (firstChainIdxWith_getElem_lt Gamma (hkj_lt.trans hjl_lt) hl)
    obtain ⟨j', hj'_lt_l, _, q, hp, hq, hp_pre, hq_pre⟩ :=
      exists_idx_sandwich_of_ccRelabel_lt Gamma hr hl hlt_lbl
    have hsame_j'l := ccRelabel_sandwich_eq Gamma hr hl hj'_lt_l hp hq hp_pre hq_pre
    have hsame_kj' := heq_kl.trans hsame_j'l
    rcases le_or_gt j' k with hj'_le_k | hk_lt_j'
    · have hj'_cov := (mem_atomsByGamma_iff Gamma hr).mp (List.getElem_mem (hj'_lt_l.trans hl))
      exact hsame_kj'.trans (ccRelabel_sandwich_eq Gamma hr (hjl_lt.trans hl)
        (hj'_le_k.trans_lt hkj_lt)
        (firstChainIdxWith_getElem_lt Gamma (hj'_le_k.trans_lt hkj_lt) (hjl_lt.trans hl))
        ((firstChainIdxWith_getElem_lt Gamma hjl_lt hl).trans hq)
        (firstChainIdxWith_prefix Gamma hr hj'_cov) hq_pre).symm
    · rcases le_or_gt j j' with hj_le_j' | hj'_lt_j
      · exact ih (j' - k) (by omega) k j j' hkj_lt.le hj_le_j' (hj'_lt_l.trans hl) le_rfl hsame_kj'
      · exact hsame_kj'.trans
          (ih (l - j') (by omega) j' j l hj'_lt_j.le hjl_lt.le hl le_rfl hsame_j'l.symm)

/-- Part `(ii)` of `prop:same cc relable label seqs`: in every rooted interval `[x, y]_r`,
distinct maximal chains have distinct, mutually non-prefix label sequences under `ccRelabel Gamma`.
-/
theorem ccRelabel_labelSeq_ne_and_not_prefix {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [DecidableEq P] {t : ℕ} (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) :
    ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
      ∀ c₁ c₂ : List P, IsSaturatedChain x y c₁ → IsSaturatedChain x y c₂ → c₁ ≠ c₂ →
        labelSeq (ccRelabel Gamma) r c₁ ≠ labelSeq (ccRelabel Gamma) r c₂ ∧
          ¬ (labelSeq (ccRelabel Gamma) r c₁ <+: labelSeq (ccRelabel Gamma) r c₂) := by
  intro x y r hxy hr c₁ c₂ hc₁ hc₂ hne; induction c₁ generalizing x r c₂ with
  | nil => exact absurd rfl hc₁.ne_nil
  | cons u₁ l₁ ih =>
    have hu₁ := head_eq_of_isSaturatedChain hc₁; subst u₁
    rcases l₁ with _ | ⟨a₁, rest₁⟩; · exact absurd (eq_of_isSaturatedChain_singleton hc₁) hxy.ne
    have h1 := isSaturatedChain_cons_cons.mp hc₁
    rcases c₂ with _ | ⟨u₂, _ | ⟨a₂, rest₂⟩⟩
    · exact absurd rfl hc₂.ne_nil
    · exact absurd (eq_of_isSaturatedChain_singleton hc₂) hxy.ne
    · have hu₂ := head_eq_of_isSaturatedChain hc₂; subst u₂
      have h2 := isSaturatedChain_cons_cons.mp hc₂
      by_cases ha : a₁ = a₂
      · subst ha; have hne' : a₁ :: rest₁ ≠ a₁ :: rest₂ := fun h ↦ hne (congrArg (x :: ·) h)
        have ha₁_lt : a₁ < y := h1.2.le.lt_of_ne fun h ↦ hne' (congrArg (a₁ :: ·)
          ((tail_nil_of_isSaturatedChain_eq (h ▸ h1.2)).trans
            (tail_nil_of_isSaturatedChain_eq (h ▸ h2.2)).symm))
        obtain ⟨hneq, hnp⟩ := ih ha₁_lt (isSaturatedChain_append_covBy hr h1.1)
          (a₁ :: rest₂) h1.2 h2.2 hne'
        rw [labelSeq_cons_cons, labelSeq_cons_cons]
        exact ⟨fun h ↦ hneq (List.cons.inj h).2, fun h ↦ hnp (List.cons_prefix_cons.mp h).2⟩
      · have ha₁_lt : a₁ < y := lt_of_le_of_ne h1.2.le fun heq ↦
          h1.1.2 h2.1.lt (lt_of_le_of_ne (heq ▸ h2.2.le) (Ne.symm ha))
        have ha₂_lt : a₂ < y := lt_of_le_of_ne h2.2.le fun heq ↦
          h2.1.2 h1.1.lt (lt_of_le_of_ne (heq ▸ h1.2.le) ha)
        rcases rest₁ with _ | ⟨b₁, bs₁⟩
        · exact absurd (eq_of_isSaturatedChain_singleton h1.2) ha₁_lt.ne
        rcases rest₂ with _ | ⟨b₂, bs₂⟩
        · exact absurd (eq_of_isSaturatedChain_singleton h2.2) ha₂_lt.ne
        obtain ⟨i₁, hi₁_pre, hi₁_eq⟩ := ccRelabel_exists_chain_eq Gamma
          (isSaturatedChain_append_covBy hr h1.1) (isSaturatedChain_cons_cons.mp h1.2).1
        obtain ⟨i₂, hi₂_pre, hi₂_eq⟩ := ccRelabel_exists_chain_eq Gamma
          (isSaturatedChain_append_covBy hr h2.1) (isSaturatedChain_cons_cons.mp h2.2).1
        have hne_snd : ccRelabel Gamma (r ++ [a₁]) a₁ b₁ ≠ ccRelabel Gamma (r ++ [a₂]) a₂ b₂ :=
          fun heq ↦ ha (eq_of_prefix_append_both
            ((Fin.ext (hi₁_eq.symm.trans (heq.trans hi₂_eq))) ▸ hi₁_pre) hi₂_pre)
        simp only [labelSeq_cons_cons]
        exact ⟨fun heq ↦ hne_snd (List.cons.inj (List.cons.inj heq).2).1,
          fun hpre ↦ hne_snd (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hpre).2).1⟩

end SameLabelSeqs

/-! ### 4. Out-and-back roots, descents, and preservation of strict label inequalities -/

section TCLToCCProps

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

private lemma cons_lex_or_eq {a b : Λ} {as bs : List Λ}
    (h : List.Lex (· < ·) (a :: as) (b :: bs) ∨ a :: as = b :: bs) :
    a < b ∨ a = b ∧ (List.Lex (· < ·) as bs ∨ as = bs) :=
  h.elim (fun h ↦ (list_lex_cons_iff.mp h).imp id fun ⟨rfl, h'⟩ ↦ ⟨rfl, Or.inl h'⟩) fun h ↦
    by simp only [List.cons.injEq] at h; exact Or.inr ⟨h.1, Or.inr h.2⟩

private lemma list_prefix_of_lex_sandwich :
    ∀ {p s₁ s₃ l₂ : List Λ}, (List.Lex (· < ·) (p ++ s₁) l₂ ∨ p ++ s₁ = l₂) →
      (List.Lex (· < ·) l₂ (p ++ s₃) ∨ l₂ = p ++ s₃) → p <+: l₂
  | [], _, _, _, _, _ => List.nil_prefix
  | _ :: _, _, _, [], h₁, _ => by exfalso; rcases h₁ with h | h <;> cases h
  | _ :: _, _, _, _ :: _, h₁, h₂ => by
    simp only [List.cons_append] at h₁ h₂
    rcases cons_lex_or_eq h₁ with hlt₁ | ⟨rfl, ht₁⟩ <;>
      rcases cons_lex_or_eq h₂ with hlt₂ | ⟨heq, ht₂⟩
    · exact absurd hlt₁ (lt_asymm hlt₂)
    · exact absurd hlt₁ (heq ▸ lt_irrefl _)
    · exact absurd hlt₂ (lt_irrefl _)
    · exact List.cons_prefix_cons.mpr ⟨rfl, list_prefix_of_lex_sandwich ht₁ ht₂⟩

/-- Remark (`prop:labels of out and back roots`, `ct-hershstadnyk.tex:748-751`): if a root `r`
appears in `Gamma i` and `Gamma k` with `i ≤ j ≤ k`, then `labelSeq lam [⊥] r` is a prefix of
`labelSeq lam [⊥] (Gamma j).1`. -/
theorem labelSeq_prefix_of_between_of_tcl {lam : CELabeling P Λ} {t : ℕ}
    {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}} (hcompat : IsLexCompatible lam Gamma)
    {x : P} {r : List P} (hr : IsSaturatedChain ⊥ x r) {i j k : Fin t}
    (hij : i ≤ j) (hjk : j ≤ k) (hi : r <+: (Gamma i).1) (hk : r <+: (Gamma k).1) :
    labelSeq lam [⊥] r <+: labelSeq lam [⊥] (Gamma j).1 := by
  rcases eq_or_lt_of_le hij with rfl | hij_lt; · exact labelSeq_prefix_of_prefix lam hr.ne_nil hi
  rcases eq_or_lt_of_le hjk with rfl | hjk_lt; · exact labelSeq_prefix_of_prefix lam hr.ne_nil hk
  obtain ⟨s₁, hs₁⟩ := labelSeq_prefix_of_prefix lam (r₀ := [⊥]) hr.ne_nil hi
  obtain ⟨s₃, hs₃⟩ := labelSeq_prefix_of_prefix lam (r₀ := [⊥]) hr.ne_nil hk
  have h1 := (isLexCompatible_def lam Gamma).mp hcompat hij_lt
  have h2 := (isLexCompatible_def lam Gamma).mp hcompat hjk_lt
  rw [← hs₁] at h1; rw [← hs₃] at h2; exact list_prefix_of_lex_sandwich h1 h2

private lemma list_lex_pair_right_of_cons_cons {a b c d : Λ} {tail : List Λ}
    (hlex : List.Lex (· < ·) (a :: b :: tail) [c, d]) : a < c ∨ (a = c ∧ b < d) := by
  rw [list_lex_cons_iff] at hlex; rcases hlex with hac | ⟨rfl, htail⟩; · exact Or.inl hac
  rw [list_lex_cons_iff] at htail; rcases htail with hbd | ⟨_, hnil⟩
  · exact Or.inr ⟨rfl, hbd⟩
  · cases hnil

/-- Proposition (`prop:cc relabel of descent`, `ct-hershstadnyk.tex:754-755`): at a topological
descent `x ⋖ y ⋖ z` with root `r`, the unique topologically ascending chain `x :: x₁ :: x₂ :: rest`
of `[x, z]_r` has `x₁ ≠ y` and satisfies either `lam r x x₁ < lam r x y` or
`lam r x x₁ = lam r x y ∧ lam (r ++ [x₁]) x₁ x₂ < lam (r ++ [y]) y z`. -/
theorem tcl_descent_first_two_labels {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam)
    {r : List P} {x y z : P} (hdesc : IsTopologicalDescent lam r x y z)
    {x₁ x₂ : P} {rest : List P} (hc : IsSaturatedChain x z (x :: x₁ :: x₂ :: rest))
    (hc_asc : IsTopologicallyAscending lam r (x :: x₁ :: x₂ :: rest)) :
    x₁ ≠ y ∧ (lam r x x₁ < lam r x y ∨
      lam r x x₁ = lam r x y ∧ lam (r ++ [x₁]) x₁ x₂ < lam (r ++ [y]) y z) := by
  obtain ⟨hr, hxy, hyz, hnot⟩ := (isTopologicalDescent_def lam r x y z).mp hdesc
  obtain ⟨c₀, _, _, hc₀_uniq, hc₀_lex⟩ := (isTCLLabeling_def lam).mp hTCL (hxy.lt.trans hyz.lt) hr
  have hc_eq : x :: x₁ :: x₂ :: rest = c₀ := hc₀_uniq _ hc hc_asc; subst hc_eq
  have hne : [x, y, z] ≠ x :: x₁ :: x₂ :: rest := fun heq ↦ hnot <|
    isTopologicalAscent_of_tcl_eq_triple hr hxy hyz fun c' hc' hne' ↦
      heq ▸ hc₀_lex c' hc' (fun h ↦ hne' (h.trans heq.symm))
  have hlex := hc₀_lex [x, y, z] (isSaturatedChain_triple hxy hyz) hne
  simp only [labelSeq_cons_cons, labelSeq_singleton] at hlex
  exact ⟨first_step_ne_of_covBy_covBy hyz hc (Ne.symm hne), list_lex_pair_right_of_cons_cons hlex⟩

/-- Existence form of `tcl_descent_first_two_labels`: extracts the unique topologically ascending
chain `x :: x₁ :: x₂ :: rest` of `[x, z]_r` from a topological descent. -/
theorem exists_tcl_descent_first_two_labels {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam)
    {r : List P} {x y z : P} (hdesc : IsTopologicalDescent lam r x y z) :
    ∃ x₁ x₂ rest, IsSaturatedChain x z (x :: x₁ :: x₂ :: rest) ∧
      IsTopologicallyAscending lam r (x :: x₁ :: x₂ :: rest) ∧ x₁ ≠ y ∧
      (lam r x x₁ < lam r x y ∨
        lam r x x₁ = lam r x y ∧ lam (r ++ [x₁]) x₁ x₂ < lam (r ++ [y]) y z) := by
  obtain ⟨hr, hxy, hyz, _⟩ := (isTopologicalDescent_def lam r x y z).mp hdesc
  obtain ⟨c, hc, hc_asc, _, _⟩ := (isTCLLabeling_def lam).mp hTCL (hxy.lt.trans hyz.lt) hr
  obtain ⟨x₁, x₂, rest, rfl, _, _⟩ := isSaturatedChain_split3 hxy hyz hc
  obtain ⟨hne, hcmp⟩ := tcl_descent_first_two_labels hTCL hdesc hc hc_asc
  exact ⟨x₁, x₂, rest, hc, hc_asc, hne, hcmp⟩

private lemma lam_eq_of_earliest_ccRelabel [Finite P] [DecidableEq P] {lam : CELabeling P Λ}
    {t : ℕ} {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}} (hcompat : IsLexCompatible lam Gamma)
    {r : List P} {x a : P} (hr : IsSaturatedChain ⊥ x r) (hxa : x ⋖ a) :
    ∃ a' : P, x ⋖ a' ∧ ccRelabel Gamma r x a' = ccRelabel Gamma r x a ∧
      ccRelabel Gamma r x a = firstChainIdxWith Gamma r a' ∧ lam r x a' = lam r x a := by
  classical
  let as := atomsByGamma Gamma r x
  have hj_lt : as.idxOf a < as.length :=
    List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr hxa)
  have hj_get : as[as.idxOf a] = a := List.getElem_idxOf hj_lt
  obtain ⟨j', hj', hj'_le, heq_y, heq_idx, hj'_min⟩ :=
    exists_earliest_atom_eq_ccRelabel Gamma hr hxa
  have hlam_eq : ∀ m (hm : m < as.length),
      ccRelabel Gamma r x as[m] = ccRelabel Gamma r x as[j'] →
      j' ≤ m → lam r x as[j'] = lam r x as[m] := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hsame hjm; rcases eq_or_lt_of_le hjm with rfl | hjm_lt; · rfl
      have hlt_m : ccRelabel Gamma r x as[m] < firstChainIdxWith Gamma r as[m] := by
        rw [hsame, heq_idx]; exact firstChainIdxWith_getElem_lt Gamma hjm_lt hm
      have hm_cov := (mem_atomsByGamma_iff Gamma hr).mp (List.getElem_mem hm)
      obtain ⟨h, hhm, k, l, hkm, hml, hk_pre, hl_pre⟩ :=
        exists_idx_sandwich_of_ccRelabel_lt Gamma hr hm hlt_m
      have hsame_h := (ccRelabel_sandwich_eq Gamma hr hm hhm hkm hml hk_pre hl_pre).symm.trans hsame
      have hlam_h := ih h hhm (hhm.trans hm) hsame_h
        (le_of_not_gt fun hh_lt ↦ hj'_min h hh_lt (hsame_h.trans heq_y))
      have hh_cov := (mem_atomsByGamma_iff Gamma hr).mp (List.getElem_mem (hhm.trans hm))
      have hbet := labelSeq_prefix_of_between_of_tcl hcompat
        (isSaturatedChain_append_covBy hr hh_cov)
        (j := ⟨firstChainIdxWith Gamma r as[m], firstChainIdxWith_lt Gamma hr hm_cov⟩)
        (Fin.le_def.mpr hkm.le) (Fin.le_def.mpr hml.le) hk_pre hl_pre
      have him_pre := labelSeq_prefix_of_prefix lam (r₀ := [⊥])
        (isSaturatedChain_append_covBy hr hm_cov).ne_nil (firstChainIdxWith_prefix Gamma hr hm_cov)
      rw [labelSeq_bot_append_covBy lam hr hh_cov] at hbet
      rw [labelSeq_bot_append_covBy lam hr hm_cov] at him_pre
      obtain ⟨_, ht₁⟩ := hbet; obtain ⟨_, ht₂⟩ := him_pre; have heq_lists := ht₁.trans ht₂.symm
      simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
        List.cons.injEq] at heq_lists; exact hlam_h.trans heq_lists.1
  have hlam_final := hlam_eq (as.idxOf a) hj_lt (by rw [hj_get, heq_y]) hj'_le
  rw [hj_get] at hlam_final
  exact ⟨as[j'], (mem_atomsByGamma_iff Gamma hr).mp (List.getElem_mem hj'), heq_y,
    heq_y.symm.trans heq_idx, hlam_final⟩

omit [PartialOrder Λ] in
private lemma labelSeq_firstChain_prefix [Finite P] [DecidableEq P] {lam : CELabeling P Λ} {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m}) {r : List P} {x a : P}
    (hr : IsSaturatedChain ⊥ x r) (ha : x ⋖ a) :
    ∃ s, labelSeq lam [⊥] r ++ [lam r x a] ++ s = labelSeq lam [⊥]
      (Gamma ⟨firstChainIdxWith Gamma r a, firstChainIdxWith_lt Gamma hr ha⟩).1 := by
  obtain ⟨s, hs⟩ := labelSeq_prefix_of_prefix lam (r₀ := [⊥])
    (isSaturatedChain_append_covBy hr ha).ne_nil (firstChainIdxWith_prefix Gamma hr ha)
  rw [labelSeq_bot_append_covBy lam hr ha] at hs; exact ⟨s, by simpa [List.append_assoc] using hs⟩

/-- Part 1 of `prop: different lambda lable different lambda prime label`
(`ct-hershstadnyk.tex:763-767`): `lam r x u < lam r x y` implies
`ccRelabel Gamma r x u < ccRelabel Gamma r x y`. -/
theorem ccRelabel_lt_of_tcl_lt [Finite P] [DecidableEq P] {lam : CELabeling P Λ} {t : ℕ}
    {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}} (hcompat : IsLexCompatible lam Gamma)
    {r : List P} {x u y : P} (hr : IsSaturatedChain ⊥ x r) (hxu : x ⋖ u) (hxy : x ⋖ y)
    (hlt : lam r x u < lam r x y) : ccRelabel Gamma r x u < ccRelabel Gamma r x y := by
  obtain ⟨u', hu', _, hu_idx, hu_lam⟩ := lam_eq_of_earliest_ccRelabel hcompat hr hxu
  obtain ⟨y', hy', _, hy_idx, hy_lam⟩ := lam_eq_of_earliest_ccRelabel hcompat hr hxy
  obtain ⟨s₁, hs₁⟩ := labelSeq_firstChain_prefix (lam := lam) Gamma hr hu'
  obtain ⟨s₂, hs₂⟩ := labelSeq_firstChain_prefix (lam := lam) Gamma hr hy'
  rw [hu_idx, hy_idx]
  refine Fin.lt_def.mp (hcompat.lt_of_lex
    (i := ⟨firstChainIdxWith Gamma r u', firstChainIdxWith_lt Gamma hr hu'⟩)
    (j := ⟨firstChainIdxWith Gamma r y', firstChainIdxWith_lt Gamma hr hy'⟩) ?_)
  rw [← hs₁, ← hs₂, List.append_assoc, List.append_assoc]
  exact list_lex_append_left _ (List.Lex.rel (by rw [hu_lam, hy_lam]; exact hlt))

/-- Part 2 of `prop: different lambda lable different lambda prime label`
(`ct-hershstadnyk.tex:763-767`): `lam r x u = lam r x y` and
`lam (r ++ [u]) u b < lam (r ++ [y]) y d` imply
`ccRelabel Gamma (r ++ [u]) u b < ccRelabel Gamma (r ++ [y]) y d`. -/
theorem ccRelabel_second_lt_of_tcl_eq_lt [Finite P] [DecidableEq P] {lam : CELabeling P Λ}
    {t : ℕ} {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}}
    (hcompat : IsLexCompatible lam Gamma) {r : List P} {x u b y d : P}
    (hr : IsSaturatedChain ⊥ x r) (hxu : x ⋖ u) (hub : u ⋖ b) (hxy : x ⋖ y) (hyd : y ⋖ d)
    (heq : lam r x u = lam r x y) (hlt : lam (r ++ [u]) u b < lam (r ++ [y]) y d) :
    ccRelabel Gamma (r ++ [u]) u b < ccRelabel Gamma (r ++ [y]) y d := by
  have hru := isSaturatedChain_append_covBy hr hxu
  have hry := isSaturatedChain_append_covBy hr hxy
  obtain ⟨b', hb', _, hb_idx, hb_lam⟩ := lam_eq_of_earliest_ccRelabel hcompat hru hub
  obtain ⟨d', hd', _, hd_idx, hd_lam⟩ := lam_eq_of_earliest_ccRelabel hcompat hry hyd
  obtain ⟨s₁, hs₁⟩ := labelSeq_firstChain_prefix (lam := lam) Gamma hru hb'
  obtain ⟨s₂, hs₂⟩ := labelSeq_firstChain_prefix (lam := lam) Gamma hry hd'
  rw [labelSeq_bot_append_covBy lam hr hxu] at hs₁
  rw [labelSeq_bot_append_covBy lam hr hxy] at hs₂; rw [hb_idx, hd_idx]
  refine Fin.lt_def.mp (hcompat.lt_of_lex
    (i := ⟨firstChainIdxWith Gamma (r ++ [u]) b', firstChainIdxWith_lt Gamma hru hb'⟩)
    (j := ⟨firstChainIdxWith Gamma (r ++ [y]) d', firstChainIdxWith_lt Gamma hry hd'⟩) ?_)
  rw [← hs₁, ← hs₂]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact list_lex_append_left _
    (heq ▸ List.Lex.cons (List.Lex.rel (by rw [hb_lam, hd_lam]; exact hlt)))

end TCLToCCProps

/-! ### 5. Equivalence of `IsTopologicalAscent`, `ccRelabel_isCCLabeling`, and `thm: tcl iff cc` -/

section MainEquivalence

private lemma ccRelabel_pair_lex_of_lam_pair_lex {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [DecidableEq P] [PartialOrder Λ] {lam : CELabeling P Λ} {t : ℕ}
    {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}} (hcompat : IsLexCompatible lam Gamma)
    {r : List P} {x z u₁ w₁ u₂ w₂ : P} {rs₁ rs₂ : List P} (hr : IsSaturatedChain ⊥ x r)
    (hc₁ : IsSaturatedChain x z (x :: u₁ :: w₁ :: rs₁))
    (hc₂ : IsSaturatedChain x z (x :: u₂ :: w₂ :: rs₂)) (hne_u : u₁ ≠ u₂)
    (hcmp : lam r x u₁ < lam r x u₂ ∨
      lam r x u₁ = lam r x u₂ ∧ lam (r ++ [u₁]) u₁ w₁ < lam (r ++ [u₂]) u₂ w₂) :
    List.Lex (· < ·) (labelSeq (ccRelabel Gamma) r (x :: u₁ :: w₁ :: rs₁))
      (labelSeq (ccRelabel Gamma) r (x :: u₂ :: w₂ :: rs₂)) := by
  have h1 := isSaturatedChain_cons_cons.mp hc₁; have h1' := isSaturatedChain_cons_cons.mp h1.2
  have h2 := isSaturatedChain_cons_cons.mp hc₂; have h2' := isSaturatedChain_cons_cons.mp h2.2
  rcases hcmp with hlt1 | ⟨heq1, hlt2⟩
  · rw [labelSeq_cons_cons]; conv_rhs => rw [labelSeq_cons_cons]
    exact List.Lex.rel (ccRelabel_lt_of_tcl_lt hcompat hr h1.1 h2.1 hlt1)
  · have hle' : ccRelabel Gamma r x u₁ ≤ ccRelabel Gamma r x u₂ := by
      let as := atomsByGamma Gamma r x
      have hj1_lt : as.idxOf u₁ < as.length :=
        List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr h1.1)
      have hj2_lt : as.idxOf u₂ < as.length :=
        List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr h2.1)
      have hj1_get := List.getElem_idxOf hj1_lt; have hj2_get := List.getElem_idxOf hj2_lt
      by_contra hgt
      have hne_idx : as.idxOf u₁ ≠ as.idxOf u₂ := fun h ↦ hne_u <| Option.some.inj <| by
        rw [← hj1_get, ← List.getElem?_eq_getElem hj1_lt, h,
          List.getElem?_eq_getElem hj2_lt, hj2_get]
      rcases lt_or_gt_of_ne hne_idx with hlt_12 | hlt_21
      · obtain ⟨j₁', _, hj₁'_le, heq_1, hidx_1, _⟩ :=
          exists_earliest_atom_eq_ccRelabel Gamma hr h1.1
        obtain ⟨j₂', hj₂', _, heq_2, hidx_2, _⟩ :=
          exists_earliest_atom_eq_ccRelabel Gamma hr h2.1
        have hlt_21' : j₂' < j₁' := by
          by_contra hle_12
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle_12) with rfl | hj'_lt
          · exact hgt (by rw [← heq_1, ← heq_2])
          · have hidx_lt := firstChainIdxWith_getElem_lt Gamma hj'_lt hj₂'
            rw [← hidx_1, ← hidx_2, heq_1, heq_2] at hidx_lt; exact hgt hidx_lt.le
        have heq_21 := ccRelabel_eq_interval_of_eq Gamma hr (hlt_21'.le.trans hj₁'_le) hlt_12.le
          hj2_lt (by rw [hj2_get, heq_2])
        rw [heq_2, hj1_get] at heq_21; exact hgt heq_21.ge
      · obtain ⟨s, hs⟩ := exists_isSaturatedChain_top z
        let i₁ : Fin t := Gamma.symm ⟨chainSplice (chainSplice r (x :: u₁ :: w₁ :: rs₁)) s,
          isMaximalChain_def.mpr (isSaturatedChain_splice (isSaturatedChain_splice hr hc₁) hs)⟩
        let i₂ : Fin t := Gamma.symm ⟨chainSplice (chainSplice r (x :: u₂ :: w₂ :: rs₂)) s,
          isMaximalChain_def.mpr (isSaturatedChain_splice (isSaturatedChain_splice hr hc₂) hs)⟩
        have hlex_m : List.Lex (· < ·) (labelSeq lam [⊥] (Gamma i₁).1)
            (labelSeq lam [⊥] (Gamma i₂).1) := by
          rw [Gamma.apply_symm_apply, Gamma.apply_symm_apply]
          refine labelSeq_splice_lt_of_lt lam [⊥] hr hc₁ hc₂ hs ?_ ?_ <;> rw [bot_tail_eq hr]
          · simp only [labelSeq_cons_cons, heq1]; exact List.Lex.cons (List.Lex.rel hlt2)
          · intro hpre; simp only [labelSeq_cons_cons] at hpre
            exact hlt2.ne (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hpre).2).1
        have hm₁_pre : r ++ [u₁] <+: (Gamma i₁).1 := Gamma.apply_symm_apply _ ▸
          ⟨w₁ :: rs₁ ++ s.tail, by simp [chainSplice_def, List.append_assoc]⟩
        have hm₂_pre : r ++ [u₂] <+: (Gamma i₂).1 := Gamma.apply_symm_apply _ ▸
          ⟨w₂ :: rs₂ ++ s.tail, by simp [chainSplice_def, List.append_assoc]⟩
        dsimp only [as] at hj1_get hj2_get
        have hsame := ccRelabel_sandwich_eq Gamma hr hj1_lt hlt_21
          (k := ⟨firstChainIdxWith Gamma r u₂, firstChainIdxWith_lt Gamma hr h2.1⟩) (l := i₂)
          (by convert firstChainIdxWith_getElem_lt Gamma hlt_21 hj1_lt; exact hj2_get.symm)
          (by convert (firstChainIdxWith_le_of_prefix Gamma hm₁_pre).trans_lt
                (Fin.lt_def.mp (hcompat.lt_of_lex hlex_m)))
          (by convert firstChainIdxWith_prefix Gamma hr h2.1)
          (by convert hm₂_pre)
        rw [hj1_get, hj2_get] at hsame; exact hgt hsame.le
    rw [labelSeq_cons_cons, labelSeq_cons_cons]
    conv_rhs => rw [labelSeq_cons_cons, labelSeq_cons_cons]
    rcases eq_or_lt_of_le hle' with heq' | hlt'
    · rw [heq']; exact List.Lex.cons (List.Lex.rel
        (ccRelabel_second_lt_of_tcl_eq_lt hcompat hr h1.1 h1'.1 h2.1 h2'.1 heq1 hlt2))
    · exact List.Lex.rel hlt'

private lemma tcl_ascent_first_two_labels {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam)
    {r : List P} {x y z u w : P} {rest : List P} (hasc : IsTopologicalAscent lam r x y z)
    (hc : IsSaturatedChain x z (x :: u :: w :: rest))
    (hne : x :: u :: w :: rest ≠ [x, y, z]) :
    u ≠ y ∧ (lam r x y < lam r x u ∨
      lam r x y = lam r x u ∧ lam (r ++ [y]) y z < lam (r ++ [u]) u w) := by
  obtain ⟨hr, hxy, hyz, hlex_all⟩ := (isTopologicalAscent_def lam r x y z).mp hasc
  have h1 := isSaturatedChain_cons_cons.mp hc; have h2 := isSaturatedChain_cons_cons.mp h1.2
  have hu_ne : u ≠ y := first_step_ne_of_covBy_covBy hyz hc hne; refine ⟨hu_ne, ?_⟩
  have hlex := hlex_all (x :: u :: w :: rest) hc hne
  rw [labelSeq_cons_cons, labelSeq_cons_cons, list_lex_cons_iff] at hlex
  rcases hlex with hlt1 | ⟨heq1, htail1⟩; · exact Or.inl hlt1
  rw [list_lex_cons_iff] at htail1
  rcases htail1 with hlt2 | ⟨heq2, hnil⟩; · exact Or.inr ⟨heq1, hlt2⟩
  exfalso
  have hwz : w < z := by
    rcases rest with _ | ⟨q, _⟩
    · rw [labelSeq_singleton] at hnil; cases hnil
    · have hq := isSaturatedChain_cons_cons.mp h2.2; exact hq.1.lt.trans_le hq.2.le
  have huz : u < z := h2.1.lt.trans hwz
  obtain ⟨c_asc, hc_asc, hc_asc_ta, _, hc_asc_lex⟩ :=
    (isTCLLabeling_def lam).mp hTCL huz (isSaturatedChain_append_covBy hr h1.1)
  rcases c_asc with _ | ⟨u0, _ | ⟨w₁, rest₁⟩⟩
  · exact absurd rfl hc_asc.ne_nil
  · exact absurd (eq_of_isSaturatedChain_singleton hc_asc) huz.ne
  · have hu0 := head_eq_of_isSaturatedChain hc_asc; subst u0
    have hc1 := isSaturatedChain_cons_cons.mp hc_asc
    have hw₁_lt_z : w₁ < z := by
      rcases rest₁ with _ | ⟨v, _⟩
      · exact absurd ((eq_of_isSaturatedChain_singleton hc1.2) ▸ hwz) (hc1.1.2 h2.1.lt)
      · have hv := isSaturatedChain_cons_cons.mp hc1.2; exact hv.1.lt.trans_le hv.2.le
    have hx_c_asc : IsSaturatedChain x z (x :: u :: w₁ :: rest₁) :=
      isSaturatedChain_cons_cons.mpr ⟨h1.1, hc_asc⟩
    have hne_xyz : x :: u :: w₁ :: rest₁ ≠ [x, y, z] := fun h ↦
      hu_ne (List.cons.inj (List.cons.inj h).2).1
    have hlex_up := hlex_all _ hx_c_asc hne_xyz
    rw [labelSeq_cons_cons, labelSeq_cons_cons, list_lex_cons_iff] at hlex_up
    have hle_right : lam (r ++ [y]) y z < lam (r ++ [u]) u w₁ ∨
        lam (r ++ [y]) y z = lam (r ++ [u]) u w₁ := by
      rcases hlex_up with h | ⟨_, htail⟩; · exact absurd (heq1 ▸ h) (lt_irrefl _)
      rw [list_lex_cons_iff] at htail; exact htail.elim Or.inl fun ⟨h, _⟩ ↦ Or.inr h
    have hle_left : lam (r ++ [u]) u w₁ ≤ lam (r ++ [u]) u w := by
      by_cases hceq : u :: w₁ :: rest₁ = u :: w :: rest
      · have hw_eq := (List.cons.inj (List.cons.inj hceq).2).1; subst w₁; exact le_rfl
      · have hlex_u := hc_asc_lex (u :: w :: rest) h1.2 (Ne.symm hceq)
        rw [labelSeq_cons_cons, labelSeq_cons_cons, list_lex_cons_iff] at hlex_u
        exact hlex_u.elim le_of_lt fun ⟨h, _⟩ ↦ h.le
    have hw₁_eq_y : lam (r ++ [u]) u w₁ = lam (r ++ [y]) y z := hle_right.elim
      (fun hlt ↦ absurd (hlt.trans_le (hle_left.trans heq2.symm.le)) (lt_irrefl _)) Eq.symm
    by_cases hasc_xuw : IsTopologicalAscent lam r x u w₁
    · obtain ⟨_, _, _, hc_top_uniq, _⟩ := (isTCLLabeling_def lam).mp hTCL (hxy.lt.trans hyz.lt) hr
      exact hne_xyz ((hc_top_uniq _ hx_c_asc ((isTopologicallyAscending_cons_cons_cons
        lam r x u w₁ rest₁).mpr ⟨hasc_xuw, hc_asc_ta⟩)).trans (hc_top_uniq _
          (isSaturatedChain_triple hxy hyz) ((isTopologicallyAscending_cons_cons_cons lam
            r x y z []).mpr ⟨hasc, (isTopologicallyAscending_pair lam (r ++ [y]) y z).mpr
              hyz⟩)).symm)
    · have hxw₁ : x < w₁ := h1.1.lt.trans hc1.1.lt
      obtain ⟨c₁', hc₁', _, _, hc₁'_lex⟩ := (isTCLLabeling_def lam).mp hTCL hxw₁ hr
      have hc₁'_ne : c₁' ≠ [x, u, w₁] := fun heq ↦ hasc_xuw <|
        isTopologicalAscent_of_tcl_eq_triple hr h1.1 hc1.1 fun c' hc' hne' ↦
          heq ▸ hc₁'_lex c' hc' (fun h ↦ hne' (h.trans heq))
      have hlex_c₁' := hc₁'_lex [x, u, w₁] (isSaturatedChain_triple h1.1 hc1.1) (Ne.symm hc₁'_ne)
      have hnp_c₁' : ¬ (labelSeq lam r c₁' <+: labelSeq lam r [x, u, w₁]) := fun hpre ↦ by
        obtain ⟨_, _, _, hsplit, _, _⟩ := isSaturatedChain_split3 h1.1 hc1.1 hc₁'
        have hl := hpre.length_le; rw [labelSeq_length, labelSeq_length, hsplit] at hl
        exact list_lex_irrefl _ ((hpre.eq_of_length (by
          rw [labelSeq_length, labelSeq_length, hsplit]
          simp only [List.length_cons, List.length_nil] at hl ⊢; omega)) ▸ hlex_c₁')
      let c' := chainSplice c₁' (w₁ :: rest₁)
      have hc'_ne : c' ≠ [x, y, z] := fun heq ↦ by
        have hw₁_mem : w₁ ∈ [x, y, z] := heq ▸ (by
          dsimp only [c']; rw [chainSplice_def]
          exact List.mem_append.mpr (Or.inl (last_mem_isSaturatedChain hc₁')))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁_mem
        rcases hw₁_mem with rfl | rfl | rfl
        · exact hxw₁.ne rfl
        · exact hxy.2 h1.1.lt hc1.1.lt
        · exact hw₁_lt_z.ne rfl
      have hlex_c' :
          List.Lex (· < ·) (labelSeq lam r c') [lam r x y, lam (r ++ [y]) y z] := by
        rw [labelSeq_splice lam r hc₁' hc1.2, heq1, ← hw₁_eq_y,
          ← labelSeq_singleton lam (r ++ [u] ++ [w₁]) w₁,
          ← labelSeq_cons_cons lam (r ++ [u]), ← labelSeq_cons_cons lam r]
        simpa using list_lex_append_right_of_not_prefix hlex_c₁' hnp_c₁'
          (labelSeq lam (r ++ c₁'.tail) (w₁ :: rest₁)) []
      exact list_lex_asymm hlex_c' (hlex_all c' (isSaturatedChain_splice hc₁' hc1.2) hc'_ne)

/-- Remark (`rmk:cc and tcl are the same`, `ct-hershstadnyk.tex:810-812`): `ccRelabel Gamma`
has the exact same topological ascents (and hence topological descents) as `lam`. -/
theorem isTopologicalAscent_ccRelabel_iff {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [DecidableEq P] [PartialOrder Λ] {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam)
    {t : ℕ} {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}} (hcompat : IsLexCompatible lam Gamma)
    {r : List P} {x y z : P} :
    IsTopologicalAscent (ccRelabel Gamma) r x y z ↔ IsTopologicalAscent lam r x y z := by
  constructor
  · intro hasc'; by_contra hnot
    obtain ⟨hr, hxy, hyz, hlex'⟩ := (isTopologicalAscent_def (ccRelabel Gamma) r x y z).mp hasc'
    have hdesc := (isTopologicalDescent_def lam r x y z).mpr ⟨hr, hxy, hyz, hnot⟩
    obtain ⟨x₁, x₂, rest, hc, _, hx₁_ne, hcmp⟩ := exists_tcl_descent_first_two_labels hTCL hdesc
    have hlex_opp := ccRelabel_pair_lex_of_lam_pair_lex hcompat hr hc
      (isSaturatedChain_triple hxy hyz) hx₁_ne hcmp
    have hlex_c := hlex' _ hc (fun h ↦ hx₁_ne (List.cons.inj (List.cons.inj h).2).1)
    rw [← labelSeq_singleton (ccRelabel Gamma) (r ++ [y] ++ [z]) z,
      ← labelSeq_cons_cons (ccRelabel Gamma) (r ++ [y]),
      ← labelSeq_cons_cons (ccRelabel Gamma) r] at hlex_c
    exact list_lex_asymm hlex_c hlex_opp
  · intro hasc; obtain ⟨hr, hxy, hyz, _⟩ := (isTopologicalAscent_def lam r x y z).mp hasc
    refine (isTopologicalAscent_def (ccRelabel Gamma) r x y z).mpr ⟨hr, hxy, hyz, fun c hc hne ↦ ?_⟩
    obtain ⟨u, w, rest, rfl, _, _⟩ := isSaturatedChain_split3 hxy hyz hc
    obtain ⟨hu_ne, hcmp⟩ := tcl_ascent_first_two_labels hTCL hasc hc hne
    simpa only [labelSeq_cons_cons, labelSeq_singleton] using
      ccRelabel_pair_lex_of_lam_pair_lex hcompat hr (isSaturatedChain_triple hxy hyz)
        hc hu_ne.symm hcmp

/-- Lemma (`lem:lex cc from tcl gives shelling`, `ct-hershstadnyk.tex:785-808`): whenever `Gamma`
is compatible with a TCL-labeling `lam`, the relabeling `ccRelabel Gamma` is a CC-labeling. -/
theorem ccRelabel_isCCLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [DecidableEq P] [PartialOrder Λ] {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam)
    {t : ℕ} {Gamma : Fin t ≃ {m : List P // IsMaximalChain m}}
    (hcompat : IsLexCompatible lam Gamma) : IsCCLabeling (ccRelabel Gamma) :=
  isCCLabeling_of_topAsc_iff_of_noPrefix hTCL.hasUniqueTopAscending
    (fun _ _ _ _ _ _ _ ↦ isTopologicalAscent_ccRelabel_iff hTCL hcompat)
    (ccRelabel_labelSeq_ne_and_not_prefix Gamma)

/-- Theorem (`thm: tcl iff cc`, `ct-hershstadnyk.tex:814-817`): a finite bounded poset `P` is
TCL-shellable if and only if it is CC-shellable. -/
theorem isTCLShellable_iff_isCCShellable (P : Type*) [PartialOrder P] [BoundedOrder P]
    [Finite P] : IsTCLShellable P ↔ IsCCShellable P := by
  constructor
  · intro hTCL; obtain ⟨_, _, _, hlam⟩ := (isTCLShellable_def P).mp hTCL
    obtain ⟨lamN, hlamN, _⟩ := exists_nat_isTCLLabeling_of_isTCLLabeling hlam
    obtain ⟨_, Gamma, hcompat⟩ := exists_lexCompatible_of_celabeling lamN
    let _ : DecidableEq P := Classical.decEq P
    exact (isCCShellable_def P).mpr
      ⟨ℕ, inferInstance, ccRelabel Gamma, ccRelabel_isCCLabeling hlamN hcompat⟩
  · exact IsCCShellable.isTCLShellable

end MainEquivalence

end Papers.arxiv_2503_22110
