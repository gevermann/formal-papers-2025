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

public import Papers.arxiv_2503_22110.Defs

import Mathlib.Data.Finset.Max

/-!
# Hierarchy of Lexicographic Shellability, Label Extensions, and Condition (2)

Foundational Section 2 and Section 3 results for Lacina and Stadnyk,
*Equivalences and Distinctions in Lexicographic Shellability of Posets* (`arXiv:2503.22110v1`):

- Strictness, asymmetry, transitivity, and splice-monotonicity of `List.Lex (· < ·)`.
- Hierarchy implications: `EC → CC → TCL`, `EL → CL → TCL`, and `SelfConsistentTCL → TCL`.
- Equivalence of topological descent sets (`HasUniqueTopAscending` and upgrading to `IsCCLabeling`
  over a `LinearOrder` when label sequences are distinct and prefix-free, per `rmk: descent sets`).
- Preservation of `IsTCLLabeling` under `StrictMono` label linear extensions and reduction to `ℕ`
  (`rmk:lin ext of label set preserves tcl`), together with a 4-element diamond counterexample
  showing EL- and CL-labelings are not preserved by linear extensions of partial label posets.
- Direct standard-Lean-axioms proof that `IsRAO`, `IsGradedRAO`, `IsGRAO`, and `IsCLLabeling`
  (`IsCLShellable`) all imply `∃ ord, SatisfiesAtomOrderCond2 P ord` (for any `PartialOrder Λ`).

## Source correspondence

- `ct-hershstadnyk.tex`:
  - Section 2 (`sec:background`, L209–332): `IsELLabeling.isCLLabeling`,
    `IsECLabeling.isCCLabeling`, `IsCCLabeling.isTCLLabeling`, `IsCLLabeling.isTCLLabeling`,
    `hasUniqueTopAscending_of_topAsc_iff` (`rmk: descent sets`),
    `exists_nat_isTCLLabeling_of_isTCLLabeling` (`rmk:lin ext of label set preserves tcl`),
    `exists_elLabeling_linearExtension_not_el`, `IsRAO.satisfiesAtomOrderCond2`,
    `IsGradedRAO.satisfiesAtomOrderCond2`, `IsGRAO.satisfiesAtomOrderCond2`.
  - Section 3 (`sec:cc not cl`, L617–621): `IsCLLabeling.satisfiesAtomOrderCond2` and
    `isCLShellable_implies_exists_cond2` (underpinning the `¬ IsCLShellable` proofs of
    `thm:cc but not cl posets`).

## Formalization Notes

- For `rmk: descent sets` (`ct-hershstadnyk.tex:235-238`), matching topological ascents/descents
  preserves uniqueness of the topologically ascending chain in every rooted interval
  (`HasUniqueTopAscending`) unconditionally; when `Λ'` is linearly ordered and label sequences
  are distinct and prefix-free (`isCCLabeling_of_topAsc_iff_of_noPrefix`), the stronger lex-first
  condition of `IsTCLLabeling`/`IsCCLabeling` also holds, whereas without no-prefix it can fail
  (`exists_same_topAsc_not_lexFirst`).
-/

public section

namespace Papers.arxiv_2503_22110

open Order

/-! ### 1. List lexicographic order and finiteness of saturated chains -/

section ListLexAndChains

/-- Cons-cell characterization of `List.Lex`. -/
theorem list_lex_cons_iff {α : Type*} {r : α → α → Prop} {a b : α} {as bs : List α} :
    List.Lex r (a :: as) (b :: bs) ↔ r a b ∨ a = b ∧ List.Lex r as bs := by
  constructor
  · intro h
    cases h with
    | rel hab => exact Or.inl hab
    | cons h' => exact Or.inr ⟨rfl, h'⟩
  · rintro (hab | ⟨rfl, h'⟩)
    · exact List.Lex.rel hab
    · exact List.Lex.cons h'

/-- Asymmetry of `List.Lex (· < ·)` on a `PartialOrder`. -/
theorem list_lex_asymm {α : Type*} [PartialOrder α] :
    ∀ {l₁ l₂ : List α}, List.Lex (· < ·) l₁ l₂ → ¬ List.Lex (· < ·) l₂ l₁
  | [], [], h => by cases h
  | [], _ :: _, _ => fun h2 ↦ by cases h2
  | _ :: _, [], h1 => by cases h1
  | a :: as, b :: bs, h1 => by
    intro h2
    rw [list_lex_cons_iff] at h1 h2
    rcases h1 with hab | ⟨rfl, h1'⟩
    · rcases h2 with hba | ⟨rfl, _⟩
      · exact hab.asymm hba
      · exact hab.ne rfl
    · rcases h2 with hba | ⟨_, h2'⟩
      · exact hba.ne rfl
      · exact list_lex_asymm h1' h2'

/-- Irreflexivity of `List.Lex (· < ·)` on a `PartialOrder`. -/
theorem list_lex_irrefl {α : Type*} [PartialOrder α] (l : List α) : ¬ List.Lex (· < ·) l l :=
  fun h ↦ list_lex_asymm h h

/-- Transitivity of `List.Lex (· < ·)` on a `PartialOrder`. -/
theorem list_lex_trans {α : Type*} [PartialOrder α] :
    ∀ {l₁ l₂ l₃ : List α},
      List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ → List.Lex (· < ·) l₁ l₃
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => List.Lex.nil
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    rw [list_lex_cons_iff] at h1 h2 ⊢
    rcases h1 with hab | ⟨rfl, h1'⟩
    · rcases h2 with hbc | ⟨rfl, _⟩
      · exact Or.inl (hab.trans hbc)
      · exact Or.inl hab
    · rcases h2 with hbc | ⟨rfl, h2'⟩
      · exact Or.inl hbc
      · exact Or.inr ⟨rfl, list_lex_trans h1' h2'⟩

/-- Dichotomy of `List.Lex (· < ·)` on a `LinearOrder`: distinct lists are strictly comparable. -/
theorem list_lex_trichotomy {α : Type*} [LinearOrder α] :
    ∀ l₁ l₂ : List α, List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl List.Lex.nil
  | _ :: _, [] => Or.inr (Or.inr List.Lex.nil)
  | a :: as, b :: bs => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (List.Lex.rel hab)
    · rcases list_lex_trichotomy as bs with h | rfl | h
      · exact Or.inl (List.Lex.cons h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.Lex.cons h))
    · exact Or.inr (Or.inr (List.Lex.rel hba))

/-- Prepending a common prefix preserves `List.Lex`. -/
theorem list_lex_append_left {α : Type*} {r : α → α → Prop} :
    ∀ (p : List α) {l₁ l₂ : List α}, List.Lex r l₁ l₂ → List.Lex r (p ++ l₁) (p ++ l₂)
  | [], _, _, h => h
  | _ :: ps, _, _, h => List.Lex.cons (list_lex_append_left ps h)

/-- When `l₁` lexicographically precedes `l₂` without being a prefix, appending arbitrary suffixes
preserves `List.Lex`. -/
theorem list_lex_append_right_of_not_prefix {α : Type*} {r : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, List.Lex r l₁ l₂ → ¬ (l₁ <+: l₂) →
      ∀ s₁ s₂ : List α, List.Lex r (l₁ ++ s₁) (l₂ ++ s₂)
  | [], _, _, hnp, _, _ => absurd List.nil_prefix hnp
  | _ :: _, [], h, _, _, _ => by cases h
  | _ :: as, _ :: bs, h, hnp, s₁, s₂ => by
    rw [list_lex_cons_iff] at h
    rcases h with hab | ⟨rfl, h'⟩
    · exact List.Lex.rel hab
    · have hnp' : ¬ (as <+: bs) := fun ⟨t, ht⟩ ↦ hnp ⟨t, by simpa using ht⟩
      exact List.Lex.cons (list_lex_append_right_of_not_prefix h' hnp' s₁ s₂)

/-- When `l₁` lexicographically precedes `l₂` without being a prefix (with `r` irreflexive),
`l₁ ++ s₁` cannot be a prefix of `l₂ ++ s₂`. -/
theorem not_prefix_append_of_lex_of_not_prefix {α : Type*} {r : α → α → Prop}
    (hirr : ∀ x, ¬ r x x) :
    ∀ {l₁ l₂ : List α}, List.Lex r l₁ l₂ → ¬ (l₁ <+: l₂) →
      ∀ s₁ s₂ : List α, ¬ (l₁ ++ s₁ <+: l₂ ++ s₂)
  | [], _, _, hnp, _, _ => absurd List.nil_prefix hnp
  | _ :: _, [], h, _, _, _ => by cases h
  | _ :: as, b :: bs, h, hnp, s₁, s₂ => by
    rw [list_lex_cons_iff] at h
    rcases h with hab | ⟨rfl, h'⟩
    · rintro ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      exact hirr b (ht.1 ▸ hab)
    · rintro ⟨t, ht⟩
      have hnp' : ¬ (as <+: bs) := fun ⟨u, hu⟩ ↦ hnp ⟨u, by simpa using hu⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      exact not_prefix_append_of_lex_of_not_prefix hirr h' hnp' s₁ s₂ ⟨t, ht.2⟩

/-- Mapping a `StrictMono` function preserves `List.Lex (· < ·)`. -/
theorem list_lex_map_of_strictMono {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : StrictMono f) :
    ∀ {l₁ l₂ : List α}, List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) (l₁.map f) (l₂.map f)
  | [], [], h => by cases h
  | [], _ :: _, _ => List.Lex.nil
  | _ :: _, [], h => by cases h
  | _ :: as, _ :: bs, h => by
    rw [list_lex_cons_iff] at h
    rcases h with hab | ⟨rfl, h'⟩
    · exact List.Lex.rel (hf hab)
    · exact List.Lex.cons (list_lex_map_of_strictMono hf h')

/-- Computing `labelSeq` of a mapped CE-labeling maps `f` over the label sequence. -/
theorem labelSeq_comp {P Λ Λ' : Type*} (lam : CELabeling P Λ) (f : Λ → Λ')
    (r : List P) : ∀ c : List P,
      labelSeq (fun r' u v ↦ f (lam r' u v)) r c = (labelSeq lam r c).map f
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
    simp only [labelSeq_cons_cons, List.map_cons]
    exact congrArg (f (lam r x y) :: ·) (labelSeq_comp lam f (r ++ [y]) (y :: rest))

/-- Replacing the inner subchain `[u, w]` of a saturated chain `c` strictly decreases `labelSeq`
when the replacement strictly precedes without being a prefix. -/
theorem labelSeq_splice_lt_of_lt {P Λ : Type*} [PartialOrder P] [LT Λ] (lam : CELabeling P Λ)
    (r : List P) {a u w b : P} {p m₁ m₂ q : List P}
    (hp : IsSaturatedChain a u p) (hm₁ : IsSaturatedChain u w m₁)
    (hm₂ : IsSaturatedChain u w m₂) (hq : IsSaturatedChain w b q)
    (hlex : List.Lex (· < ·) (labelSeq lam (r ++ p.tail) m₁) (labelSeq lam (r ++ p.tail) m₂))
    (hnp : ¬ (labelSeq lam (r ++ p.tail) m₁ <+: labelSeq lam (r ++ p.tail) m₂)) :
    List.Lex (· < ·)
      (labelSeq lam r (chainSplice (chainSplice p m₁) q))
      (labelSeq lam r (chainSplice (chainSplice p m₂) q)) := by
  have h₁ := isSaturatedChain_splice hp hm₁
  have h₂ := isSaturatedChain_splice hp hm₂
  rw [labelSeq_splice lam r h₁ hq, labelSeq_splice lam r h₂ hq,
    labelSeq_splice lam r hp hm₁, labelSeq_splice lam r hp hm₂]
  simp only [List.append_assoc]
  exact list_lex_append_left (labelSeq lam r p)
    (list_lex_append_right_of_not_prefix hlex hnp _ _)

/-- In a finite type `P`, the subtype of duplicate-free lists is finite. -/
theorem finite_nodup_lists (P : Type*) [Finite P] : Finite {l : List P // l.Nodup} := by
  classical
  let f : {l : List P // l.Nodup} → Fin (Nat.card P) → Option P := fun l i ↦ l.1[i.1]?
  let : Fintype P := Fintype.ofFinite P
  refine Finite.of_injective f fun l₁ l₂ h ↦ ?_
  apply Subtype.ext
  have hlen₁ : l₁.1.length ≤ Nat.card P :=
    Nat.card_eq_fintype_card (α := P) ▸ l₁.2.length_le_card
  have hlen₂ : l₂.1.length ≤ Nat.card P :=
    Nat.card_eq_fintype_card (α := P) ▸ l₂.2.length_le_card
  refine List.ext_getElem? fun i ↦ ?_
  by_cases hi : i < Nat.card P
  · exact congrFun h ⟨i, hi⟩
  · have h1 : l₁.1.length ≤ i := le_trans hlen₁ (Nat.le_of_not_lt hi)
    have h2 : l₂.1.length ≤ i := le_trans hlen₂ (Nat.le_of_not_lt hi)
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- In a finite poset `P`, `{c : List P // IsSaturatedChain a b c}` is finite. -/
theorem finite_isSaturatedChain {P : Type*} [PartialOrder P] [Finite P] (a b : P) :
    Finite {c : List P // IsSaturatedChain a b c} := by
  have := finite_nodup_lists P
  exact Finite.of_injective
    (fun c : {c : List P // IsSaturatedChain a b c} ↦
      (⟨c.1, isSaturatedChain_nodup c.2⟩ : {l : List P // l.Nodup}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {l : List P // l.Nodup} ↦ x.1) h)

private theorem eq_pair_of_covBy_of_isSaturatedChain {P : Type*} [PartialOrder P]
    {x y : P} (hxy : x ⋖ y) {c : List P} (hc : IsSaturatedChain x y c) : c = [x, y] := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons a as =>
    have ha : a = x := by simpa using hc.2.1
    subst ha
    cases as with
    | nil => exact absurd (by simpa using hc.2.2) hxy.ne
    | cons b bs =>
      have h1 := isSaturatedChain_cons_cons.mp hc
      cases bs with
      | nil =>
        have hb : b = y := by simpa using h1.2.2
        subst hb; rfl
      | cons d ds =>
        have h2 := isSaturatedChain_cons_cons.mp h1.2
        exact absurd (h2.1.lt.trans_le h2.2.le) (hxy.2 h1.1.lt)

end ListLexAndChains

/-! ### 2. Basic shellability hierarchy and CL → TCL -/

section Hierarchy

/-- Every EC-labeling is a CC-labeling. -/
theorem IsECLabeling.isCCLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    {lam : EdgeLabeling P Λ} (h : IsECLabeling lam) : IsCCLabeling (edgeToCE lam) :=
  (isECLabeling_def lam).mp h

/-- Every EC-shellable poset is CC-shellable. -/
theorem IsECShellable.isCCShellable {P : Type*} [PartialOrder P] [BoundedOrder P]
    (h : IsECShellable P) : IsCCShellable P := by
  obtain ⟨Λ, _, lam, hlam⟩ := (isECShellable_def P).mp h
  exact (isCCShellable_def P).mpr ⟨Λ, inferInstance, edgeToCE lam, hlam.isCCLabeling⟩

/-- Every CC-labeling is a TCL-labeling. -/
theorem IsCCLabeling.isTCLLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    {lam : CELabeling P Λ} (h : IsCCLabeling lam) : IsTCLLabeling lam :=
  ((isCCLabeling_def lam).mp h).1

/-- Every CC-shellable poset is TCL-shellable. -/
theorem IsCCShellable.isTCLShellable {P : Type*} [PartialOrder P] [BoundedOrder P]
    (h : IsCCShellable P) : IsTCLShellable P := by
  obtain ⟨Λ, _, lam, hlam⟩ := (isCCShellable_def P).mp h
  exact (isTCLShellable_def P).mpr ⟨Λ, inferInstance, lam, hlam.isTCLLabeling⟩

/-- Every EL-labeling is a CL-labeling. -/
theorem IsELLabeling.isCLLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    {lam : EdgeLabeling P Λ} (h : IsELLabeling lam) : IsCLLabeling (edgeToCE lam) :=
  (isELLabeling_def lam).mp h

/-- Every EL-shellable poset is CL-shellable. -/
theorem IsELShellable.isCLShellable {P : Type*} [PartialOrder P] [BoundedOrder P]
    (h : IsELShellable P) : IsCLShellable P := by
  obtain ⟨Λ, _, lam, hlam⟩ := (isELShellable_def P).mp h
  exact (isCLShellable_def P).mpr ⟨Λ, inferInstance, edgeToCE lam, hlam.isCLLabeling⟩

/-- Every self-consistent TCL-labeling is a TCL-labeling. -/
theorem IsSelfConsistentTCL.isTCLLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] {lam : CELabeling P Λ} (h : IsSelfConsistentTCL lam) : IsTCLLabeling lam :=
  ((isSelfConsistentTCL_def lam).mp h).1

private lemma isSaturatedChain_triple_rec {P : Type*} [PartialOrder P] [BoundedOrder P]
    {y : P} (Q : List P → List P → Prop)
    (h1 : ∀ r u, Q r [u]) (h2 : ∀ r u v, u ⋖ v → Q r [u, v])
    (hstep : ∀ r u v w ws, IsSaturatedChain ⊥ u r → u ⋖ v → v ⋖ w →
      IsSaturatedChain v y (v :: w :: ws) → Q (r ++ [v]) (v :: w :: ws) →
      Q r (u :: v :: w :: ws)) :
    ∀ ⦃x : P⦄ ⦃r c : List P⦄, IsSaturatedChain ⊥ x r → IsSaturatedChain x y c → Q r c
  | _, _, [], _, hc => absurd rfl hc.ne_nil
  | _, r, [u], _, _ => h1 r u
  | x, r, [u, v], _, hc => by
    have hxu : u = x := by simpa using hc.2.1
    subst hxu; exact h2 r u v (isSaturatedChain_cons_cons.mp hc).1
  | x, r, u :: v :: w :: ws, hr, hc => by
    have hxu : u = x := by simpa using hc.2.1
    subst hxu
    have h1' := isSaturatedChain_cons_cons.mp hc
    have h2' := isSaturatedChain_cons_cons.mp h1'.2
    exact hstep r u v w ws hr h1'.1 h2'.1 h1'.2
      (isSaturatedChain_triple_rec Q h1 h2 hstep (isSaturatedChain_append_covBy hr h1'.1) h1'.2)

private theorem isTopologicallyAscending_of_isChain_of_isCL {P Λ : Type*} [PartialOrder P]
    [BoundedOrder P] [PartialOrder Λ] {lam : CELabeling P Λ} (hCL : IsCLLabeling lam) :
    ∀ ⦃x y : P⦄ ⦃r c : List P⦄, IsSaturatedChain ⊥ x r → IsSaturatedChain x y c →
      (labelSeq lam r c).IsChain (· < ·) → IsTopologicallyAscending lam r c := by
  intro x y r c hr hc hinc
  refine isSaturatedChain_triple_rec (y := y)
    (fun r₀ c₀ ↦ (labelSeq lam r₀ c₀).IsChain (· < ·) → IsTopologicallyAscending lam r₀ c₀)
    (fun _ _ _ ↦ by simp) (fun _ _ _ huv _ ↦ by simp [huv])
    (fun r₀ u v w ws hr₀ huv hvw _ ih hinc₀ ↦ ?_) hr hc hinc
  rw [labelSeq_cons_cons, labelSeq_cons_cons, List.isChain_cons_cons] at hinc₀
  refine (isTopologicallyAscending_cons_cons_cons lam r₀ u v w ws).mpr
    ⟨(isTopologicalAscent_def lam r₀ u v w).mpr ⟨hr₀, huv, hvw, fun c' hc' hne ↦ ?_⟩,
      ih (by rw [labelSeq_cons_cons]; exact hinc₀.2)⟩
  have hsub : IsSaturatedChain u w [u, v, w] :=
    isSaturatedChain_cons_cons.mpr ⟨huv, isSaturatedChain_cons_cons.mpr
      ⟨hvw, isSaturatedChain_singleton.mpr rfl⟩⟩
  have hinc_sub : (labelSeq lam r₀ [u, v, w]).IsChain (· < ·) := by
    simp only [labelSeq_cons_cons, labelSeq_singleton, List.isChain_cons_cons,
      List.IsChain.singleton, and_true]
    exact hinc₀.1
  obtain ⟨c₀, _, _, hc₀_uniq, hc₀_lex⟩ := (isCLLabeling_def lam).mp hCL (huv.lt.trans hvw.lt) hr₀
  obtain rfl := hc₀_uniq [u, v, w] hsub hinc_sub
  simpa [labelSeq_cons_cons, labelSeq_singleton] using hc₀_lex c' hc' hne

private theorem isChain_of_isTopologicallyAscending_of_isCL {P Λ : Type*} [PartialOrder P]
    [BoundedOrder P] [PartialOrder Λ] {lam : CELabeling P Λ} (hCL : IsCLLabeling lam) :
    ∀ ⦃x y : P⦄ ⦃r c : List P⦄, IsSaturatedChain ⊥ x r → IsSaturatedChain x y c →
      IsTopologicallyAscending lam r c → (labelSeq lam r c).IsChain (· < ·) := by
  intro x y r c hr hc hta
  refine isSaturatedChain_triple_rec (y := y)
    (fun r₀ c₀ ↦ IsTopologicallyAscending lam r₀ c₀ → (labelSeq lam r₀ c₀).IsChain (· < ·))
    (fun _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun r₀ u v w _ hr₀ huv hvw _ ih hta₀ ↦ ?_) hr hc hta
  rw [isTopologicallyAscending_cons_cons_cons] at hta₀
  rw [labelSeq_cons_cons, labelSeq_cons_cons, List.isChain_cons_cons]
  refine ⟨?_, by rw [← labelSeq_cons_cons]; exact ih hta₀.2⟩
  have hsub : IsSaturatedChain u w [u, v, w] :=
    isSaturatedChain_cons_cons.mpr ⟨huv, isSaturatedChain_cons_cons.mpr
      ⟨hvw, isSaturatedChain_singleton.mpr rfl⟩⟩
  obtain ⟨c₀, hc₀, hc₀_inc, _, hc₀_lex⟩ := (isCLLabeling_def lam).mp hCL (huv.lt.trans hvw.lt) hr₀
  have hc₀_eq : c₀ = [u, v, w] := by
    by_contra hne
    have hlex1 := hc₀_lex [u, v, w] hsub (Ne.symm hne)
    have hlex2 := ((isTopologicalAscent_def lam r₀ u v w).mp hta₀.1).2.2.2 c₀ hc₀ hne
    rw [← labelSeq_singleton lam (r₀ ++ [v] ++ [w]) w, ← labelSeq_cons_cons lam (r₀ ++ [v]),
      ← labelSeq_cons_cons lam r₀] at hlex2
    exact list_lex_asymm hlex1 hlex2
  subst hc₀_eq
  simpa [labelSeq_cons_cons, labelSeq_singleton] using hc₀_inc

/-- Every CL-labeling is a TCL-labeling (for any `PartialOrder Λ`). -/
theorem IsCLLabeling.isTCLLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    {lam : CELabeling P Λ} (hCL : IsCLLabeling lam) : IsTCLLabeling lam := by
  refine (isTCLLabeling_def lam).mpr fun x y r hxy hr ↦ ?_
  obtain ⟨c, hc, hinc, huniq, hlex⟩ := (isCLLabeling_def lam).mp hCL hxy hr
  exact ⟨c, hc, isTopologicallyAscending_of_isChain_of_isCL hCL hr hc hinc,
    fun c' hc' hta' ↦ huniq c' hc' (isChain_of_isTopologicallyAscending_of_isCL hCL hr hc' hta'),
    hlex⟩

/-- Every CL-shellable poset is TCL-shellable. -/
theorem IsCLShellable.isTCLShellable {P : Type*} [PartialOrder P] [BoundedOrder P]
    (h : IsCLShellable P) : IsTCLShellable P := by
  obtain ⟨Λ, _, lam, hlam⟩ := (isCLShellable_def P).mp h
  exact (isTCLShellable_def P).mpr ⟨Λ, inferInstance, lam, hlam.isTCLLabeling⟩

end Hierarchy

/-! ### 3. Descent-set equivalence (`rmk: descent sets`) and linear extensions -/

section RemarksAndExtensions

/-- Literal topological-descent uniqueness condition (`def:TCL` / `rmk: descent sets`): every rooted
interval `[x, y]_r` (`x < y`) has a unique topologically ascending maximal chain. -/
def HasUniqueTopAscending {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) : Prop :=
  ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
    ∃! c : List P, IsSaturatedChain x y c ∧ IsTopologicallyAscending lam r c

/-- Definitional characterization of `HasUniqueTopAscending`. -/
theorem hasUniqueTopAscending_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [LT Λ]
    (lam : CELabeling P Λ) :
    HasUniqueTopAscending lam ↔
      ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
        ∃! c : List P, IsSaturatedChain x y c ∧ IsTopologicallyAscending lam r c := Iff.rfl

/-- Every `IsTCLLabeling` satisfies `HasUniqueTopAscending`. -/
theorem IsTCLLabeling.hasUniqueTopAscending {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] {lam : CELabeling P Λ} (h : IsTCLLabeling lam) :
    HasUniqueTopAscending lam := by
  intro x y r hxy hr
  obtain ⟨c, hc, hta, huniq, _⟩ := (isTCLLabeling_def lam).mp h hxy hr
  exact ⟨c, ⟨hc, hta⟩, fun c' ⟨hc', hta'⟩ ↦ huniq c' hc' hta'⟩

private theorem isTopologicallyAscending_iff_of_topAsc_iff {P Λ₁ Λ₂ : Type*}
    [PartialOrder P] [BoundedOrder P] [LT Λ₁] [LT Λ₂]
    {lam₁ : CELabeling P Λ₁} {lam₂ : CELabeling P Λ₂}
    (htop : ∀ ⦃r : List P⦄ ⦃x y z : P⦄, IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z →
      (IsTopologicalAscent lam₂ r x y z ↔ IsTopologicalAscent lam₁ r x y z)) :
    ∀ ⦃x y : P⦄ ⦃r c : List P⦄, IsSaturatedChain ⊥ x r → IsSaturatedChain x y c →
      (IsTopologicallyAscending lam₂ r c ↔ IsTopologicallyAscending lam₁ r c) := by
  intro x y r c hr hc
  refine isSaturatedChain_triple_rec (y := y)
    (fun r₀ c₀ ↦ IsTopologicallyAscending lam₂ r₀ c₀ ↔ IsTopologicallyAscending lam₁ r₀ c₀)
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun r₀ u v w _ hr₀ huv hvw _ ih ↦ by
      rw [isTopologicallyAscending_cons_cons_cons, isTopologicallyAscending_cons_cons_cons,
        htop hr₀ huv hvw, ih]) hr hc

/-- Remark (`rmk: descent sets`, `ct-hershstadnyk.tex:235-238`): if `lam` has unique topologically
ascending chains and `lam'` has the exact same topological ascents/descents on all rooted 2-step
chains, then `lam'` also has unique topologically ascending chains in every rooted interval. -/
theorem hasUniqueTopAscending_of_topAsc_iff {P Λ₁ Λ₂ : Type*} [PartialOrder P] [BoundedOrder P]
    [LT Λ₁] [LT Λ₂] {lam₁ : CELabeling P Λ₁} {lam₂ : CELabeling P Λ₂}
    (h1 : HasUniqueTopAscending lam₁)
    (htop : ∀ ⦃r : List P⦄ ⦃x y z : P⦄, IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z →
      (IsTopologicalAscent lam₂ r x y z ↔ IsTopologicalAscent lam₁ r x y z)) :
    HasUniqueTopAscending lam₂ := by
  intro x y r hxy hr
  obtain ⟨c, ⟨hc, hta⟩, huniq⟩ := h1 hxy hr
  exact ⟨c, ⟨hc, (isTopologicallyAscending_iff_of_topAsc_iff htop hr hc).mpr hta⟩,
    fun c' ⟨hc', hta'⟩ ↦ huniq c'
      ⟨hc', (isTopologicallyAscending_iff_of_topAsc_iff htop hr hc').mp hta'⟩⟩

/-- Upgrading `rmk: descent sets` to `IsCCLabeling` (and `IsTCLLabeling`): if `Λ'` is a
`LinearOrder`, `lam'` has the same topological ascents/descents as a `HasUniqueTopAscending`
labeling `lam`, and in every rooted interval distinct maximal chains under `lam'` have distinct
prefix-free label sequences, then `lam'` is a `CC`-labeling (and hence a `TCL`-labeling). -/
private theorem exists_min_list_lex {α Λ : Type*} [LinearOrder Λ]
    (f : α → List Λ) (s : Finset α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f b ≠ f a → List.Lex (· < ·) (f a) (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := ih hne
      rcases list_lex_trichotomy (f x) (f a) with hxa | heq | hax
      · refine ⟨x, Finset.mem_insert_self x s, fun b hb hne_bx ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact absurd rfl hne_bx
        · by_cases hba : f b = f a
          · exact hba ▸ hxa
          · exact list_lex_trans hxa (hmin b hbs hba)
      · refine ⟨x, Finset.mem_insert_self x s, fun b hb hne_bx ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact absurd rfl hne_bx
        · exact heq ▸ hmin b hbs (heq ▸ hne_bx)
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb hne_ba ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hax
        · exact hmin b hbs hne_ba
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨x, Finset.mem_insert_self x ∅, fun b hb hne_bx ↦
        absurd (Finset.mem_singleton.mp hb) (fun heq ↦ hne_bx (congrArg f heq))⟩

theorem isCCLabeling_of_topAsc_iff_of_noPrefix {P Λ₁ Λ₂ : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [LT Λ₁] [LinearOrder Λ₂] {lam₁ : CELabeling P Λ₁} {lam₂ : CELabeling P Λ₂}
    (h1 : HasUniqueTopAscending lam₁)
    (htop : ∀ ⦃r : List P⦄ ⦃x y z : P⦄, IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z →
      (IsTopologicalAscent lam₂ r x y z ↔ IsTopologicalAscent lam₁ r x y z))
    (hnop : ∀ ⦃x y : P⦄ ⦃r : List P⦄, x < y → IsSaturatedChain ⊥ x r →
      ∀ c₁ c₂ : List P, IsSaturatedChain x y c₁ → IsSaturatedChain x y c₂ → c₁ ≠ c₂ →
        labelSeq lam₂ r c₁ ≠ labelSeq lam₂ r c₂ ∧ ¬ (labelSeq lam₂ r c₁ <+: labelSeq lam₂ r c₂)) :
    IsCCLabeling lam₂ := by
  classical
  have huniq₂ : HasUniqueTopAscending lam₂ := hasUniqueTopAscending_of_topAsc_iff h1 htop
  refine (isCCLabeling_def lam₂).mpr ⟨(isTCLLabeling_def lam₂).mpr fun x y r hxy hr ↦ ?_, hnop⟩
  have := finite_isSaturatedChain x y
  let instFS : Fintype {c : List P // IsSaturatedChain x y c} := Fintype.ofFinite _
  let instFP : Fintype P := Fintype.ofFinite P
  let instLF : LocallyFiniteOrder P :=
    @Fintype.toLocallyFiniteOrder P _ instFP (Classical.decRel _) (Classical.decRel _)
  obtain ⟨c₀, hc₀⟩ := @exists_isSaturatedChain_of_le_of_locallyFinite P _ instLF x y hxy.le
  let univC : Finset {c : List P // IsSaturatedChain x y c} := @Finset.univ _ instFS
  have hne_fin : univC.Nonempty := ⟨⟨c₀, hc₀⟩, @Finset.mem_univ _ instFS _⟩
  obtain ⟨⟨cmin, hcmin⟩, _, hcmin_le⟩ :=
    exists_min_list_lex (fun c ↦ labelSeq lam₂ r c.1) univC hne_fin
  have hlex_min : ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ cmin →
      List.Lex (· < ·) (labelSeq lam₂ r cmin) (labelSeq lam₂ r c') := fun c' hc' hne ↦
    hcmin_le ⟨c', hc'⟩ (@Finset.mem_univ _ instFS _) (hnop hxy hr c' cmin hc' hcmin hne).1
  have hfind : ∀ ⦃a b : P⦄ ⦃r₀ m : List P⦄,
      IsSaturatedChain ⊥ a r₀ → IsSaturatedChain a b m → ¬ IsTopologicallyAscending lam₂ r₀ m →
      ∃ m' : List P, IsSaturatedChain a b m' ∧
        List.Lex (· < ·) (labelSeq lam₂ r₀ m') (labelSeq lam₂ r₀ m) ∧
        ¬ (labelSeq lam₂ r₀ m' <+: labelSeq lam₂ r₀ m) := by
    intro a b r₀ m hr₀ hm hnm
    induction m generalizing a r₀ with
    | nil => exact absurd rfl hm.ne_nil
    | cons u us ih =>
      cases us with
      | nil => exact absurd (isTopologicallyAscending_singleton lam₂ r₀ u) hnm
      | cons v vs =>
        have hau : u = a := by simpa using hm.2.1
        subst hau
        have h1 := isSaturatedChain_cons_cons.mp hm
        cases vs with
        | nil => exact absurd ((isTopologicallyAscending_pair lam₂ r₀ u v).mpr h1.1) hnm
        | cons w ws =>
          have h2 := isSaturatedChain_cons_cons.mp h1.2
          have hr₀' := isSaturatedChain_append_covBy hr₀ h1.1
          rw [isTopologicallyAscending_cons_cons_cons, not_and_or] at hnm
          rcases hnm with hdesc | htail
          · have hnd : ¬ IsTopologicalAscent lam₂ r₀ u v w := hdesc
            rw [isTopologicalAscent_def] at hnd
            push Not at hnd
            obtain ⟨e, he, hene, hnlex⟩ := hnd hr₀ h1.1 h2.1
            have huw : u < w := h1.1.lt.trans h2.1.lt
            have huvw : IsSaturatedChain u w [u, v, w] :=
              isSaturatedChain_cons_cons.mpr ⟨h1.1, isSaturatedChain_cons_cons.mpr
                ⟨h2.1, isSaturatedChain_singleton.mpr rfl⟩⟩
            have hne_lbl := (hnop huw hr₀ e [u, v, w] he huvw hene).1
            have hnp_lbl := (hnop huw hr₀ e [u, v, w] he huvw hene).2
            have he_lt : List.Lex (· < ·) (labelSeq lam₂ r₀ e) (labelSeq lam₂ r₀ [u, v, w]) :=
              (list_lex_trichotomy (labelSeq lam₂ r₀ [u, v, w]) (labelSeq lam₂ r₀ e)).elim
                (fun h ↦ absurd (by simpa [labelSeq_cons_cons, labelSeq_singleton] using h) hnlex)
                (fun h ↦ h.elim (fun heq ↦ absurd heq.symm hne_lbl) id)
            refine ⟨chainSplice e (w :: ws), isSaturatedChain_splice he h2.2, ?_, ?_⟩
            · have hsp : chainSplice [u, v, w] (w :: ws) = u :: v :: w :: ws := by
                simp [chainSplice_def]
              rw [← hsp, labelSeq_splice lam₂ r₀ he h2.2, labelSeq_splice lam₂ r₀ huvw h2.2]
              exact list_lex_append_right_of_not_prefix he_lt hnp_lbl _ _
            · have hsp : chainSplice [u, v, w] (w :: ws) = u :: v :: w :: ws := by
                simp [chainSplice_def]
              rw [← hsp, labelSeq_splice lam₂ r₀ he h2.2, labelSeq_splice lam₂ r₀ huvw h2.2]
              exact not_prefix_append_of_lex_of_not_prefix (fun _ ↦ lt_irrefl _) he_lt hnp_lbl _ _
          · obtain ⟨m'', hm'', hlex'', hnp''⟩ := ih hr₀' h1.2 htail
            refine ⟨u :: m'', ?_, ?_, ?_⟩
            · cases m'' with
              | nil => exact absurd rfl hm''.ne_nil
              | cons y ys =>
                have hyv : y = v := by simpa using hm''.2.1
                subst hyv
                exact isSaturatedChain_cons_cons.mpr ⟨h1.1, hm''⟩
            · cases m'' with
              | nil => exact absurd rfl hm''.ne_nil
              | cons y ys =>
                have hyv : y = v := by simpa using hm''.2.1
                subst hyv
                rw [labelSeq_cons_cons, labelSeq_cons_cons]
                exact List.Lex.cons hlex''
            · cases m'' with
              | nil => exact absurd rfl hm''.ne_nil
              | cons y ys =>
                have hyv : y = v := by simpa using hm''.2.1
                subst hyv
                rw [labelSeq_cons_cons, labelSeq_cons_cons]
                exact fun h ↦ hnp'' (List.cons_prefix_cons.mp h).2
  have hta_min : IsTopologicallyAscending lam₂ r cmin := by
    by_contra hnot_ta
    obtain ⟨m', hm', hlex', _⟩ := hfind hr hcmin hnot_ta
    have hm_ne : labelSeq lam₂ r m' ≠ labelSeq lam₂ r cmin := fun heq ↦
      list_lex_irrefl _ (heq ▸ hlex')
    exact list_lex_asymm hlex' (hcmin_le ⟨m', hm'⟩ (@Finset.mem_univ _ instFS _) hm_ne)
  obtain ⟨c, ⟨hc, hta⟩, huniq⟩ := huniq₂ hxy hr
  have heq : cmin = c := huniq cmin ⟨hcmin, hta_min⟩
  subst heq
  exact ⟨cmin, hcmin, hta_min, fun c' hc' hta' ↦ huniq c' ⟨hc', hta'⟩, hlex_min⟩

private inductive SameAscP : Type
  | bot | a1 | b1 | v | w | top
  deriving DecidableEq

private def sameAscLe (x y : SameAscP) : Bool :=
  match x, y with
  | .bot, _ | _, .top | .a1, .a1 | .a1, .b1 | .b1, .b1 | .v, .v | .w, .w => true
  | _, _ => false

private local instance instPartialOrderSameAscP : PartialOrder SameAscP where
  le x y := sameAscLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [sameAscLe]
  le_antisymm x y h1 h2 := by cases x <;> cases y <;> simp_all [sameAscLe]

private local instance instBoundedOrderSameAscP : BoundedOrder SameAscP where
  top := .top
  bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

private local instance instDecidableRelSameAscP :
    DecidableRel ((· ≤ ·) : SameAscP → SameAscP → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (sameAscLe x y = true))

private local instance instDecidableLTSameAscP : DecidableLT SameAscP :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

private lemma sameAsc_lt_iff (x y : SameAscP) :
    x < y ↔ sameAscLe x y = true ∧ sameAscLe y x = false := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Bool.eq_false_iff.mpr (show sameAscLe y x ≠ true from h2)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, show ¬ sameAscLe y x = true from Bool.eq_false_iff.mp h2⟩⟩

private def sameAscLam : CELabeling SameAscP ℕ := fun _ x y ↦
  match x, y with
  | .bot, .a1 => 0
  | .a1, .b1 | .b1, .top => 1
  | .bot, .v | .bot, .w => 2
  | .v, .top => 9
  | .w, .top => 8
  | _, _ => 0

private def sameAscLam' : CELabeling SameAscP ℕ := fun _ x y ↦
  match x, y with
  | .bot, .a1 => 9
  | .w, .top => 9
  | _, _ => sameAscLam [] x y

private lemma sameAsc_covBy_iff (x y : SameAscP) :
    x ⋖ y ↔
      (x = .bot ∧ (y = .a1 ∨ y = .v ∨ y = .w)) ∨
      (x = .a1 ∧ y = .b1) ∨ ((x = .b1 ∨ x = .v ∨ x = .w) ∧ y = .top) := by
  constructor
  · rintro ⟨hlt, hno⟩
    cases x <;> cases y <;> first
      | exact absurd hlt (by decide)
      | exact False.elim (hno (c := .a1) (by decide) (by decide))
      | exact False.elim (hno (c := .b1) (by decide) (by decide))
      | simp
  · intro h
    rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ <;>
      exact ⟨by decide, fun c hc1 hc2 ↦ by cases c <;> simp_all [sameAsc_lt_iff, sameAscLe]⟩

private lemma sameAsc_chain_split {x y : SameAscP} {c : List SameAscP} (hlt : x < y)
    (hc : IsSaturatedChain x y c) :
    ∃ u rest, c = x :: u :: rest ∧ x ⋖ u ∧ IsSaturatedChain u y (u :: rest) := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons a as =>
    obtain rfl : a = x := by simpa using hc.2.1
    cases as with
    | nil => exact absurd (by simpa using hc.2.2) hlt.ne
    | cons u rest =>
      have h1 := isSaturatedChain_cons_cons.mp hc
      exact ⟨u, rest, rfl, h1.1, h1.2⟩

private lemma sameAsc_chain_bot_b1 {c : List SameAscP} (hc : IsSaturatedChain .bot .b1 c) :
    c = [.bot, .a1, .b1] := by
  obtain ⟨u, rest, rfl, hu, hrest⟩ := sameAsc_chain_split (by decide) hc
  rw [sameAsc_covBy_iff] at hu
  rcases hu with ⟨_, rfl | rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rw [eq_pair_of_covBy_of_isSaturatedChain ((sameAsc_covBy_iff _ _).mpr (by simp)) hrest]
  · exact absurd hrest.le (by decide)
  · exact absurd hrest.le (by decide)
  all_goals exact absurd h (by decide)

private lemma sameAsc_chain_a1_top {c : List SameAscP} (hc : IsSaturatedChain .a1 .top c) :
    c = [.a1, .b1, .top] := by
  obtain ⟨u, rest, rfl, hu, hrest⟩ := sameAsc_chain_split (by decide) hc
  rw [sameAsc_covBy_iff] at hu
  rcases hu with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
  · exact absurd h (by decide)
  · rw [eq_pair_of_covBy_of_isSaturatedChain ((sameAsc_covBy_iff _ _).mpr (by simp)) hrest]
  · exact absurd h (by decide)

private lemma sameAsc_chain_bot_top {c : List SameAscP} (hc : IsSaturatedChain .bot .top c) :
    c = [.bot, .a1, .b1, .top] ∨ c = [.bot, .v, .top] ∨ c = [.bot, .w, .top] := by
  obtain ⟨u, rest, rfl, hu, hrest⟩ := sameAsc_chain_split (by decide) hc
  rw [sameAsc_covBy_iff] at hu
  rcases hu with ⟨_, rfl | rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl (congrArg (SameAscP.bot :: ·) (sameAsc_chain_a1_top hrest))
  · exact Or.inr (Or.inl (congrArg (SameAscP.bot :: ·)
      (eq_pair_of_covBy_of_isSaturatedChain ((sameAsc_covBy_iff _ _).mpr (by simp)) hrest)))
  · exact Or.inr (Or.inr (congrArg (SameAscP.bot :: ·)
      (eq_pair_of_covBy_of_isSaturatedChain ((sameAsc_covBy_iff _ _).mpr (by simp)) hrest)))
  all_goals exact absurd h (by decide)

private lemma sameAsc_topAsc_iff_aux (lam : CELabeling SameAscP ℕ)
    (hdesc : ∀ r : List SameAscP,
      (∃ c₁, IsSaturatedChain .bot .top c₁ ∧ c₁ ≠ [.bot, .v, .top] ∧
        ¬ List.Lex (· < ·) [lam r .bot .v, lam (r ++ [.v]) .v .top] (labelSeq lam r c₁)) ∧
      (∃ c₂, IsSaturatedChain .bot .top c₂ ∧ c₂ ≠ [.bot, .w, .top] ∧
        ¬ List.Lex (· < ·) [lam r .bot .w, lam (r ++ [.w]) .w .top] (labelSeq lam r c₂)))
    {r : List SameAscP} {x y z : SameAscP} :
    IsTopologicalAscent lam r x y z ↔
      IsSaturatedChain .bot x r ∧
        ((x = .bot ∧ y = .a1 ∧ z = .b1) ∨ (x = .a1 ∧ y = .b1 ∧ z = .top)) := by
  rw [isTopologicalAscent_def]
  constructor
  · rintro ⟨hr, hxy, hyz, hlex⟩
    refine ⟨hr, ?_⟩
    rw [sameAsc_covBy_iff] at hxy hyz
    rcases hxy with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ <;>
    rcases hyz with ⟨h2, rfl | rfl | rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
    (try exact absurd h2 (by decide))
    · simp
    · obtain ⟨⟨c₁, hc₁, hne₁, hn₁⟩, _⟩ := hdesc r
      exact absurd (hlex c₁ hc₁ hne₁) hn₁
    · obtain ⟨_, ⟨c₂, hc₂, hne₂, hn₂⟩⟩ := hdesc r
      exact absurd (hlex c₂ hc₂ hne₂) hn₂
    · simp
  · rintro ⟨hr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨hr, (sameAsc_covBy_iff _ _).mpr (by simp), (sameAsc_covBy_iff _ _).mpr (by simp),
        fun c' hc' hne ↦ absurd (sameAsc_chain_bot_b1 hc') hne⟩
    · exact ⟨hr, (sameAsc_covBy_iff _ _).mpr (by simp), (sameAsc_covBy_iff _ _).mpr (by simp),
        fun c' hc' hne ↦ absurd (sameAsc_chain_a1_top hc') hne⟩

/-- Without the prefix-free / distinctness assumption, preserving topological ascents/descents
need not preserve the global lexicographic minimality clause of `IsTCLLabeling`. -/
theorem exists_same_topAsc_not_lexFirst :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (lam lam' : CELabeling P ℕ),
      IsTCLLabeling lam ∧
      (∀ ⦃r : List P⦄ ⦃x y z : P⦄, IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z →
        (IsTopologicalAscent lam' r x y z ↔ IsTopologicalAscent lam r x y z)) ∧
      ¬ IsTCLLabeling lam' := by
  have hc_a : IsSaturatedChain SameAscP.bot SameAscP.top [.bot, .a1, .b1, .top] :=
    isSaturatedChain_cons_cons.mpr ⟨(sameAsc_covBy_iff _ _).mpr (by simp),
      isSaturatedChain_cons_cons.mpr ⟨(sameAsc_covBy_iff _ _).mpr (by simp),
        isSaturatedChain_cons_cons.mpr ⟨(sameAsc_covBy_iff _ _).mpr (by simp),
          isSaturatedChain_singleton.mpr rfl⟩⟩⟩
  have hc_v : IsSaturatedChain SameAscP.bot SameAscP.top [.bot, .v, .top] :=
    isSaturatedChain_cons_cons.mpr ⟨(sameAsc_covBy_iff _ _).mpr (by simp),
      isSaturatedChain_cons_cons.mpr ⟨(sameAsc_covBy_iff _ _).mpr (by simp),
        isSaturatedChain_singleton.mpr rfl⟩⟩
  have hc_w : IsSaturatedChain SameAscP.bot SameAscP.top [.bot, .w, .top] :=
    isSaturatedChain_cons_cons.mpr ⟨(sameAsc_covBy_iff _ _).mpr (by simp),
      isSaturatedChain_cons_cons.mpr ⟨(sameAsc_covBy_iff _ _).mpr (by simp),
        isSaturatedChain_singleton.mpr rfl⟩⟩
  have hiff : ∀ {r : List SameAscP} {x y z : SameAscP},
      IsTopologicalAscent sameAscLam r x y z ↔
        IsSaturatedChain .bot x r ∧
          ((x = .bot ∧ y = .a1 ∧ z = .b1) ∨ (x = .a1 ∧ y = .b1 ∧ z = .top)) :=
    fun {_ _ _ _} ↦ sameAsc_topAsc_iff_aux sameAscLam fun r ↦
      ⟨⟨_, hc_a, by decide, by
        simp only [sameAscLam, labelSeq_cons_cons, labelSeq_singleton]; decide⟩,
       ⟨_, hc_a, by decide, by
        simp only [sameAscLam, labelSeq_cons_cons, labelSeq_singleton]; decide⟩⟩
  have hiff' : ∀ {r : List SameAscP} {x y z : SameAscP},
      IsTopologicalAscent sameAscLam' r x y z ↔
        IsSaturatedChain .bot x r ∧
          ((x = .bot ∧ y = .a1 ∧ z = .b1) ∨ (x = .a1 ∧ y = .b1 ∧ z = .top)) :=
    fun {_ _ _ _} ↦ sameAsc_topAsc_iff_aux sameAscLam' fun r ↦
      ⟨⟨_, hc_w, by decide, by
        simp [sameAscLam', sameAscLam, labelSeq_cons_cons, labelSeq_singleton]⟩,
       ⟨_, hc_v, by decide, by
        simp [sameAscLam', sameAscLam, labelSeq_cons_cons, labelSeq_singleton]⟩⟩
  have htcl : IsTCLLabeling sameAscLam := by
    refine (isTCLLabeling_def sameAscLam).mpr fun x y r hxy hr ↦ ?_
    have hcov : x ⋖ y ∨ (x = .bot ∧ y = .b1) ∨ (x = .a1 ∧ y = .top) ∨
        (x = .bot ∧ y = .top) := by
      rw [sameAsc_covBy_iff]
      cases x <;> cases y <;> simp_all [sameAsc_lt_iff, sameAscLe]
    rcases hcov with hcv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨[x, y], isSaturatedChain_cons_cons.mpr ⟨hcv, isSaturatedChain_singleton.mpr rfl⟩,
        (isTopologicallyAscending_pair _ _ _ _).mpr hcv,
        fun c' hc' _ ↦ eq_pair_of_covBy_of_isSaturatedChain hcv hc',
        fun c' hc' hne ↦ absurd (eq_pair_of_covBy_of_isSaturatedChain hcv hc') hne⟩
    · refine ⟨[.bot, .a1, .b1], isSaturatedChain_cons_cons.mpr
        ⟨(sameAsc_covBy_iff _ _).mpr (by simp), isSaturatedChain_cons_cons.mpr
          ⟨(sameAsc_covBy_iff _ _).mpr (by simp), isSaturatedChain_singleton.mpr rfl⟩⟩, ?_,
        fun c' hc' _ ↦ sameAsc_chain_bot_b1 hc',
        fun c' hc' hne ↦ absurd (sameAsc_chain_bot_b1 hc') hne⟩
      rw [isTopologicallyAscending_cons_cons_cons, isTopologicallyAscending_pair, hiff]
      exact ⟨⟨hr, Or.inl ⟨rfl, rfl, rfl⟩⟩, (sameAsc_covBy_iff _ _).mpr (by simp)⟩
    · refine ⟨[.a1, .b1, .top], isSaturatedChain_cons_cons.mpr
        ⟨(sameAsc_covBy_iff _ _).mpr (by simp), isSaturatedChain_cons_cons.mpr
          ⟨(sameAsc_covBy_iff _ _).mpr (by simp), isSaturatedChain_singleton.mpr rfl⟩⟩, ?_,
        fun c' hc' _ ↦ sameAsc_chain_a1_top hc',
        fun c' hc' hne ↦ absurd (sameAsc_chain_a1_top hc') hne⟩
      rw [isTopologicallyAscending_cons_cons_cons, isTopologicallyAscending_pair, hiff]
      exact ⟨⟨hr, Or.inr ⟨rfl, rfl, rfl⟩⟩, (sameAsc_covBy_iff _ _).mpr (by simp)⟩
    · refine ⟨[.bot, .a1, .b1, .top], hc_a, ?_, fun c' hc' hta' ↦ ?_, fun c' hc' hne ↦ ?_⟩
      · rw [isTopologicallyAscending_cons_cons_cons, isTopologicallyAscending_cons_cons_cons,
          hiff, hiff]
        refine ⟨⟨hr, Or.inl ⟨rfl, rfl, rfl⟩⟩,
          ⟨isSaturatedChain_append_covBy hr ((sameAsc_covBy_iff _ _).mpr (by simp)),
            Or.inr ⟨rfl, rfl, rfl⟩⟩,
          (isTopologicallyAscending_pair _ _ _ _).mpr ((sameAsc_covBy_iff _ _).mpr (by simp))⟩
      · rcases sameAsc_chain_bot_top hc' with rfl | rfl | rfl
        · rfl
        · rw [isTopologicallyAscending_cons_cons_cons, hiff] at hta'
          rcases hta'.1.2 with ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h
        · rw [isTopologicallyAscending_cons_cons_cons, hiff] at hta'
          rcases hta'.1.2 with ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h
      · rcases sameAsc_chain_bot_top hc' with rfl | rfl | rfl
        · exact absurd rfl hne
        · simp only [sameAscLam, labelSeq_cons_cons, labelSeq_singleton]
          exact List.Lex.rel (by decide)
        · simp only [sameAscLam, labelSeq_cons_cons, labelSeq_singleton]
          exact List.Lex.rel (by decide)
  refine ⟨SameAscP, inferInstance, inferInstance, sameAscLam, sameAscLam', htcl, ?_, ?_⟩
  · intro r x y z _ _ _
    simp [hiff, hiff']
  · intro htcl'
    have hbot : IsSaturatedChain SameAscP.bot SameAscP.bot [SameAscP.bot] :=
      isSaturatedChain_singleton.mpr rfl
    obtain ⟨c, _, _, huniq, hlex⟩ :=
      (isTCLLabeling_def sameAscLam').mp htcl' (by decide : SameAscP.bot < SameAscP.top) hbot
    have hta_a : IsTopologicallyAscending sameAscLam' [.bot] [.bot, .a1, .b1, .top] := by
      rw [isTopologicallyAscending_cons_cons_cons, isTopologicallyAscending_cons_cons_cons,
        hiff', hiff']
      refine ⟨⟨hbot, Or.inl ⟨rfl, rfl, rfl⟩⟩,
        ⟨isSaturatedChain_append_covBy hbot ((sameAsc_covBy_iff _ _).mpr (by simp)),
          Or.inr ⟨rfl, rfl, rfl⟩⟩,
        (isTopologicallyAscending_pair _ _ _ _).mpr ((sameAsc_covBy_iff _ _).mpr (by simp))⟩
    obtain rfl := huniq _ hc_a hta_a
    have hl := hlex _ hc_v (by decide)
    simp only [labelSeq_cons_cons, labelSeq_singleton, sameAscLam', sameAscLam] at hl
    exact (by decide : ¬ List.Lex (· < ·) [9, 1, 1] [2, 9]) hl

/-- Preserving `IsTCLLabeling` under a `StrictMono` map between label posets (`rmk:lin ext of
label set preserves tcl`, `ct-hershstadnyk.tex:240-242`). -/
theorem IsTCLLabeling.comp_strictMono {P Λ Λ' : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] [PartialOrder Λ'] {lam : CELabeling P Λ} (hlam : IsTCLLabeling lam)
    {f : Λ → Λ'} (hf : StrictMono f) :
    IsTCLLabeling (fun r x y ↦ f (lam r x y)) := by
  refine (isTCLLabeling_def _).mpr fun x y r hxy hr ↦ ?_
  obtain ⟨c, hc, hta, huniq, hlex⟩ := (isTCLLabeling_def lam).mp hlam hxy hr
  have htop : ∀ ⦃r₀ : List P⦄ ⦃u v w : P⦄, IsSaturatedChain ⊥ u r₀ → u ⋖ v → v ⋖ w →
      (IsTopologicalAscent (fun r' a b ↦ f (lam r' a b)) r₀ u v w ↔
        IsTopologicalAscent lam r₀ u v w) := by
    intro r₀ u v w hr₀ huv hvw
    rw [isTopologicalAscent_def, isTopologicalAscent_def]
    refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
    have huvw : IsSaturatedChain u w [u, v, w] :=
      isSaturatedChain_cons_cons.mpr ⟨huv, isSaturatedChain_cons_cons.mpr
        ⟨hvw, isSaturatedChain_singleton.mpr rfl⟩⟩
    constructor
    · intro h c' hc' hne
      obtain ⟨c₀, hc₀, _, _, hc₀_lex⟩ := (isTCLLabeling_def lam).mp hlam (huv.lt.trans hvw.lt) hr₀
      by_cases heq : c₀ = [u, v, w]
      · subst heq
        have h1 := hc₀_lex c' hc' hne
        simpa [labelSeq_cons_cons, labelSeq_singleton] using h1
      · have hlex1 := hc₀_lex [u, v, w] huvw (Ne.symm heq)
        have hlex2 := h c₀ hc₀ heq
        rw [← labelSeq_singleton (fun r' a b ↦ f (lam r' a b)) (r₀ ++ [v] ++ [w]) w,
          ← labelSeq_cons_cons (fun r' a b ↦ f (lam r' a b)) (r₀ ++ [v]),
          ← labelSeq_cons_cons (fun r' a b ↦ f (lam r' a b)) r₀] at hlex2
        rw [labelSeq_comp, labelSeq_comp] at hlex2
        exact absurd (list_lex_map_of_strictMono hf hlex1) (list_lex_asymm hlex2)
    · intro h c' hc' hne
      have h1 := list_lex_map_of_strictMono hf (h c' hc' hne)
      rw [← labelSeq_comp lam f r₀ c'] at h1
      simpa [labelSeq_cons_cons, labelSeq_singleton] using h1
  refine ⟨c, hc, (isTopologicallyAscending_iff_of_topAsc_iff htop hr hc).mpr hta,
    fun c' hc' hta' ↦ huniq c' hc'
      ((isTopologicallyAscending_iff_of_topAsc_iff htop hr hc').mp hta'),
    fun c' hc' hne ↦ ?_⟩
  rw [labelSeq_comp, labelSeq_comp]
  exact list_lex_map_of_strictMono hf (hlex c' hc' hne)

/-- Any TCL-shellable finite poset admits an `ℕ`-valued (equivalently `ℤ`-valued) TCL-labeling
(`rmk:lin ext of label set preserves tcl`, `ct-hershstadnyk.tex:240-242`). -/
theorem exists_nat_isTCLLabeling_of_isTCLLabeling {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [PartialOrder Λ] {lam : CELabeling P Λ} (hlam : IsTCLLabeling lam) :
    ∃ lamN : CELabeling P ℕ, IsTCLLabeling lamN ∧
      ∀ ⦃x y : P⦄ ⦃r c₁ c₂ : List P⦄, IsSaturatedChain ⊥ x r →
        IsSaturatedChain x y c₁ → IsSaturatedChain x y c₂ →
        List.Lex (· < ·) (labelSeq lam r c₁) (labelSeq lam r c₂) →
        List.Lex (· < ·) (labelSeq lamN r c₁) (labelSeq lamN r c₂) := by
  classical
  have := finite_nodup_lists P
  have : Finite {r : List P // ∃ x : P, IsSaturatedChain ⊥ x r} :=
    Finite.of_injective
      (fun r : {r : List P // ∃ x : P, IsSaturatedChain ⊥ x r} ↦
        (⟨r.1, isSaturatedChain_nodup r.2.choose_spec⟩ : {l : List P // l.Nodup}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {l : List P // l.Nodup} ↦ x.1) h)
  let R := {q : List P × P × P // IsSaturatedChain ⊥ q.2.1 q.1 ∧ q.2.1 ⋖ q.2.2}
  have : Finite R :=
    Finite.of_injective
      (fun q : R ↦ ((⟨q.1.1, ⟨q.1.2.1, q.2.1⟩⟩ : {r : List P // ∃ x, IsSaturatedChain ⊥ x r}),
        q.1.2.1, q.1.2.2))
      fun _ _ h ↦ Subtype.ext (Prod.ext
        (congrArg (fun p : {r : List P // ∃ x, IsSaturatedChain ⊥ x r} × P × P ↦ p.1.1) h)
        (Prod.ext (congrArg (·.2.1) h) (congrArg (·.2.2) h)))
  let S := Set.range (fun q : R ↦ lam q.1.1 q.1.2.1 q.1.2.2)
  have : Finite S := Set.finite_range _
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard S
  let lamN : CELabeling P ℕ := fun r x y ↦
    if h : IsSaturatedChain ⊥ x r ∧ x ⋖ y then
      (e.symm ⟨lam r x y, ⟨⟨(r, x, y), h⟩, rfl⟩⟩).1
    else 0
  have hlex_pres : ∀ ⦃x y : P⦄ ⦃r c₁ c₂ : List P⦄, IsSaturatedChain ⊥ x r →
      IsSaturatedChain x y c₁ → IsSaturatedChain x y c₂ →
      List.Lex (· < ·) (labelSeq lam r c₁) (labelSeq lam r c₂) →
      List.Lex (· < ·) (labelSeq lamN r c₁) (labelSeq lamN r c₂) := by
    intro x y r c₁ c₂ hr hc₁ hc₂ hlex
    have hmap : ∀ ⦃u v : P⦄ ⦃r₀ c : List P⦄, IsSaturatedChain ⊥ u r₀ → IsSaturatedChain u v c →
        labelSeq lamN r₀ c = (labelSeq lam r₀ c).map (fun l ↦
          if hl : l ∈ S then (e.symm ⟨l, hl⟩).1 else 0) := by
      intro u v r₀ c hr₀ hc
      induction c generalizing u r₀ with
      | nil => exact absurd rfl hc.ne_nil
      | cons a as ih =>
        cases as with
        | nil => simp
        | cons b bs =>
          have hau : a = u := by simpa using hc.2.1
          subst hau
          have h1 := isSaturatedChain_cons_cons.mp hc
          have hmem : lam r₀ a b ∈ S := ⟨⟨(r₀, a, b), ⟨hr₀, h1.1⟩⟩, rfl⟩
          rw [labelSeq_cons_cons, labelSeq_cons_cons, List.map_cons,
            ih (isSaturatedChain_append_covBy hr₀ h1.1) h1.2]
          congr 1
          dsimp only [lamN]
          split_ifs
          · rfl
          · exact absurd (⟨hr₀, h1.1⟩ : IsSaturatedChain ⊥ a r₀ ∧ a ⋖ b) ‹_›
    rw [hmap hr hc₁, hmap hr hc₂]
    have hrec : ∀ {l₁ l₂ : List Λ}, (∀ z ∈ l₁, z ∈ S) → (∀ z ∈ l₂, z ∈ S) →
        List.Lex (· < ·) l₁ l₂ →
        List.Lex (· < ·)
          (l₁.map fun l ↦ if hl : l ∈ S then (e.symm ⟨l, hl⟩).1 else 0)
          (l₂.map fun l ↦ if hl : l ∈ S then (e.symm ⟨l, hl⟩).1 else 0) := by
      intro l₁ l₂ hl₁ hl₂ hlx
      induction hlx with
      | nil => exact List.Lex.nil
      | @rel a as b bs hab =>
        simp only [List.map_cons]
        have haS : a ∈ S := hl₁ a List.mem_cons_self
        have hbS : b ∈ S := hl₂ b List.mem_cons_self
        split_ifs
        exact List.Lex.rel (Fin.lt_def.mp (he.symm_lt_of_lt (Subtype.mk_lt_mk.mpr hab)))
      | @cons a as bs _ ih =>
        simp only [List.map_cons]
        exact List.Lex.cons (ih (fun z hz ↦ hl₁ z (List.mem_cons_of_mem a hz))
          (fun z hz ↦ hl₂ z (List.mem_cons_of_mem a hz)))
    have hmem_seq : ∀ ⦃u v : P⦄ ⦃r₀ c : List P⦄, IsSaturatedChain ⊥ u r₀ →
        IsSaturatedChain u v c → ∀ l ∈ labelSeq lam r₀ c, l ∈ S := by
      intro u v r₀ c hr₀ hc l hl
      induction c generalizing u r₀ with
      | nil => exact absurd rfl hc.ne_nil
      | cons a as ih =>
        cases as with
        | nil => simp at hl
        | cons b bs =>
          have hau : a = u := by simpa using hc.2.1
          subst hau
          have h1 := isSaturatedChain_cons_cons.mp hc
          rw [labelSeq_cons_cons, List.mem_cons] at hl
          rcases hl with rfl | hl'
          · exact ⟨⟨(r₀, a, b), ⟨hr₀, h1.1⟩⟩, rfl⟩
          · exact ih (isSaturatedChain_append_covBy hr₀ h1.1) h1.2 hl'
    exact hrec (hmem_seq hr hc₁) (hmem_seq hr hc₂) hlex
  refine ⟨lamN, (isTCLLabeling_def lamN).mpr fun x y r hxy hr ↦ ?_, hlex_pres⟩
  have htop : ∀ ⦃r₀ : List P⦄ ⦃u v w : P⦄, IsSaturatedChain ⊥ u r₀ → u ⋖ v → v ⋖ w →
      (IsTopologicalAscent lamN r₀ u v w ↔ IsTopologicalAscent lam r₀ u v w) := by
    intro r₀ u v w hr₀ huv hvw
    rw [isTopologicalAscent_def, isTopologicalAscent_def]
    refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
    have huvw : IsSaturatedChain u w [u, v, w] :=
      isSaturatedChain_cons_cons.mpr ⟨huv, isSaturatedChain_cons_cons.mpr
        ⟨hvw, isSaturatedChain_singleton.mpr rfl⟩⟩
    constructor
    · intro h c' hc' hne
      obtain ⟨c₀, hc₀, _, _, hc₀_lex⟩ := (isTCLLabeling_def lam).mp hlam (huv.lt.trans hvw.lt) hr₀
      by_cases heq : c₀ = [u, v, w]
      · subst heq
        have hl1 := hc₀_lex c' hc' hne
        simpa [labelSeq_cons_cons, labelSeq_singleton] using hl1
      · have hlex1 := hlex_pres hr₀ hc₀ huvw (hc₀_lex [u, v, w] huvw (Ne.symm heq))
        have hlex2 := h c₀ hc₀ heq
        rw [← labelSeq_singleton lamN (r₀ ++ [v] ++ [w]) w,
          ← labelSeq_cons_cons lamN (r₀ ++ [v]), ← labelSeq_cons_cons lamN r₀] at hlex2
        exact absurd hlex1 (list_lex_asymm hlex2)
    · intro h c' hc' hne
      have h1 : List.Lex (· < ·) (labelSeq lam r₀ [u, v, w]) (labelSeq lam r₀ c') := by
        simpa [labelSeq_cons_cons, labelSeq_singleton] using h c' hc' hne
      have h2 := hlex_pres hr₀ huvw hc' h1
      simpa [labelSeq_cons_cons, labelSeq_singleton] using h2
  obtain ⟨c, hc, hta, huniq, hlex⟩ := (isTCLLabeling_def lam).mp hlam hxy hr
  exact ⟨c, hc, (isTopologicallyAscending_iff_of_topAsc_iff htop hr hc).mpr hta,
    fun c' hc' hta' ↦ huniq c' hc'
      ((isTopologicallyAscending_iff_of_topAsc_iff htop hr hc').mp hta'),
    fun c' hc' hne ↦ hlex_pres hr hc hc' (hlex c' hc' hne)⟩

private inductive DiamondP : Type
  | bot | left | right | top
  deriving DecidableEq

private def diamondLe (x y : DiamondP) : Bool :=
  match x, y with
  | .bot, _ | _, .top => true
  | .left, .left | .right, .right => true
  | _, _ => false

private local instance instPartialOrderDiamondP : PartialOrder DiamondP where
  le x y := diamondLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [diamondLe]
  le_antisymm x y h1 h2 := by cases x <;> cases y <;> simp_all [diamondLe]

private local instance instBoundedOrderDiamondP : BoundedOrder DiamondP where
  top := .top; bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

private local instance instDecidableRelDiamondP :
    DecidableRel ((· ≤ ·) : DiamondP → DiamondP → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (diamondLe x y = true))

private local instance instDecidableLTDiamondP : DecidableLT DiamondP :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

private lemma diamond_lt_iff (x y : DiamondP) :
    x < y ↔ diamondLe x y = true ∧ diamondLe y x = false := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Bool.eq_false_iff.mpr (show diamondLe y x ≠ true from h2)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, show ¬ diamondLe y x = true from Bool.eq_false_iff.mp h2⟩⟩

private inductive VeeLambda : Type
  | zero | one | two
  deriving DecidableEq

private def veeLe (x y : VeeLambda) : Bool :=
  match x, y with
  | .zero, _ => true
  | .one, .one | .two, .two => true
  | _, _ => false

private local instance instPartialOrderVeeLambda : PartialOrder VeeLambda where
  le x y := veeLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [veeLe]
  le_antisymm x y h1 h2 := by cases x <;> cases y <;> simp_all [veeLe]

private local instance instDecidableRelVeeLambda :
    DecidableRel ((· ≤ ·) : VeeLambda → VeeLambda → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (veeLe x y = true))

private local instance instDecidableLTVeeLambda : DecidableLT VeeLambda :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

private lemma vee_lt_iff (x y : VeeLambda) :
    x < y ↔ veeLe x y = true ∧ veeLe y x = false := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Bool.eq_false_iff.mpr (show veeLe y x ≠ true from h2)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, show ¬ veeLe y x = true from Bool.eq_false_iff.mp h2⟩⟩

private lemma diamond_covBy_left : (DiamondP.bot : DiamondP) ⋖ .left :=
  ⟨by decide, fun c hc1 hc2 ↦ by cases c <;> simp_all [diamond_lt_iff, diamondLe]⟩

private lemma diamond_covBy_right : (DiamondP.bot : DiamondP) ⋖ .right :=
  ⟨by decide, fun c hc1 hc2 ↦ by cases c <;> simp_all [diamond_lt_iff, diamondLe]⟩

private lemma diamond_covBy_left_top : (DiamondP.left : DiamondP) ⋖ .top :=
  ⟨by decide, fun c hc1 hc2 ↦ by cases c <;> simp_all [diamond_lt_iff, diamondLe]⟩

private lemma diamond_covBy_right_top : (DiamondP.right : DiamondP) ⋖ .top :=
  ⟨by decide, fun c hc1 hc2 ↦ by cases c <;> simp_all [diamond_lt_iff, diamondLe]⟩

/-- Counterexample (`rmk:lin ext of label set preserves tcl`, `ct-hershstadnyk.tex:242`): linear
extension of a partial label poset `Λ` does not preserve EL- or CL-labelings. On the diamond
`{⊥, left, right, ⊤}` labeled in `{0 < 1, 0 < 2}` (`1, 2` incomparable), the linear extension
`0 < 2 < 1` breaks both EL and CL. -/
theorem exists_elLabeling_linearExtension_not_el :
    ∃ (P Λ : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : PartialOrder Λ)
      (lam : EdgeLabeling P Λ) (f : Λ → ℕ),
      IsELLabeling lam ∧ StrictMono f ∧ ¬ IsCLLabeling (edgeToCE (fun x y ↦ f (lam x y))) := by
  let lam : EdgeLabeling DiamondP VeeLambda := fun x y ↦
    match x, y with
    | .bot, .left => .zero
    | .left, .top => .two
    | .bot, .right => .two
    | .right, .top => .one
    | _, _ => .zero
  let f : VeeLambda → ℕ
    | .zero => 0
    | .two => 1
    | .one => 2
  have hf : StrictMono f := fun a b hab ↦ by
    cases a <;> cases b <;> simp_all [vee_lt_iff, veeLe, f]
  have hbot_top_mem : ∀ c' : List DiamondP, IsSaturatedChain .bot .top c' →
      c' = [.bot, .left, .top] ∨ c' = [.bot, .right, .top] := by
    intro c' hc'
    cases c' with
    | nil => exact absurd rfl hc'.ne_nil
    | cons a l =>
      obtain rfl : a = .bot := by simpa using hc'.2.1
      cases l with
      | nil => exact absurd (by simpa using hc'.2.2) (by decide : (DiamondP.bot : DiamondP) ≠ .top)
      | cons b bs =>
        have h1 := isSaturatedChain_cons_cons.mp hc'
        cases b
        · exact absurd h1.1.lt (by decide)
        · exact Or.inl (congrArg (DiamondP.bot :: ·)
            (eq_pair_of_covBy_of_isSaturatedChain diamond_covBy_left_top h1.2))
        · exact Or.inr (congrArg (DiamondP.bot :: ·)
            (eq_pair_of_covBy_of_isSaturatedChain diamond_covBy_right_top h1.2))
        · exact absurd
            (h1.1.2 (by decide : DiamondP.bot < .left) (by decide : DiamondP.left < .top)) id
  have hEL : IsELLabeling lam := by
    rw [isELLabeling_def, isCLLabeling_def]
    intro x y r hxy hr
    have hcases : (x = .bot ∧ y = .top) ∨ (x = .bot ∧ y = .left) ∨ (x = .bot ∧ y = .right) ∨
        (x = .left ∧ y = .top) ∨ (x = .right ∧ y = .top) := by
      cases x <;> cases y <;> simp_all [diamond_lt_iff, diamondLe]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hL : IsSaturatedChain DiamondP.bot DiamondP.top [.bot, .left, .top] :=
        isSaturatedChain_cons_cons.mpr ⟨diamond_covBy_left, isSaturatedChain_cons_cons.mpr
          ⟨diamond_covBy_left_top, isSaturatedChain_singleton.mpr rfl⟩⟩
      refine ⟨[.bot, .left, .top], hL, ?_, fun c' hc' hinc' ↦ ?_, fun c' hc' hne ↦ ?_⟩
      · simp [labelSeq_cons_cons, labelSeq_singleton, edgeToCE_apply, lam, vee_lt_iff, veeLe]
      · rcases hbot_top_mem c' hc' with rfl | rfl
        · rfl
        · simp [labelSeq_cons_cons, labelSeq_singleton, edgeToCE_apply, lam,
            vee_lt_iff, veeLe] at hinc'
      · rcases hbot_top_mem c' hc' with rfl | rfl
        · exact absurd rfl hne
        · simp only [labelSeq_cons_cons, labelSeq_singleton, edgeToCE_apply, lam]
          exact List.Lex.rel (by decide : VeeLambda.zero < .two)
    · refine (fun (hcov : DiamondP.bot ⋖ .left) ↦ ?_) diamond_covBy_left
      exact ⟨[_, _], isSaturatedChain_cons_cons.mpr ⟨hcov, isSaturatedChain_singleton.mpr rfl⟩,
        by simp [labelSeq_cons_cons, labelSeq_singleton],
        fun c' hc' _ ↦ eq_pair_of_covBy_of_isSaturatedChain hcov hc',
        fun c' hc' hne ↦ absurd (eq_pair_of_covBy_of_isSaturatedChain hcov hc') hne⟩
    · refine (fun (hcov : DiamondP.bot ⋖ .right) ↦ ?_) diamond_covBy_right
      exact ⟨[_, _], isSaturatedChain_cons_cons.mpr ⟨hcov, isSaturatedChain_singleton.mpr rfl⟩,
        by simp [labelSeq_cons_cons, labelSeq_singleton],
        fun c' hc' _ ↦ eq_pair_of_covBy_of_isSaturatedChain hcov hc',
        fun c' hc' hne ↦ absurd (eq_pair_of_covBy_of_isSaturatedChain hcov hc') hne⟩
    · refine (fun (hcov : DiamondP.left ⋖ .top) ↦ ?_) diamond_covBy_left_top
      exact ⟨[_, _], isSaturatedChain_cons_cons.mpr ⟨hcov, isSaturatedChain_singleton.mpr rfl⟩,
        by simp [labelSeq_cons_cons, labelSeq_singleton],
        fun c' hc' _ ↦ eq_pair_of_covBy_of_isSaturatedChain hcov hc',
        fun c' hc' hne ↦ absurd (eq_pair_of_covBy_of_isSaturatedChain hcov hc') hne⟩
    · refine (fun (hcov : DiamondP.right ⋖ .top) ↦ ?_) diamond_covBy_right_top
      exact ⟨[_, _], isSaturatedChain_cons_cons.mpr ⟨hcov, isSaturatedChain_singleton.mpr rfl⟩,
        by simp [labelSeq_cons_cons, labelSeq_singleton],
        fun c' hc' _ ↦ eq_pair_of_covBy_of_isSaturatedChain hcov hc',
        fun c' hc' hne ↦ absurd (eq_pair_of_covBy_of_isSaturatedChain hcov hc') hne⟩
  refine ⟨DiamondP, VeeLambda, inferInstance, inferInstance, inferInstance, lam, f, hEL, hf, ?_⟩
  intro hCL
  obtain ⟨c, hc, _, huniq, _⟩ := (isCLLabeling_def _).mp hCL
    (by decide : DiamondP.bot < DiamondP.top) (isSaturatedChain_singleton.mpr rfl)
  have h1 : IsSaturatedChain DiamondP.bot DiamondP.top [.bot, .left, .top] :=
    isSaturatedChain_cons_cons.mpr ⟨diamond_covBy_left, isSaturatedChain_cons_cons.mpr
      ⟨diamond_covBy_left_top, isSaturatedChain_singleton.mpr rfl⟩⟩
  have h2 : IsSaturatedChain DiamondP.bot DiamondP.top [.bot, .right, .top] :=
    isSaturatedChain_cons_cons.mpr ⟨diamond_covBy_right, isSaturatedChain_cons_cons.mpr
      ⟨diamond_covBy_right_top, isSaturatedChain_singleton.mpr rfl⟩⟩
  have heq1 := huniq _ h1 (by simp [labelSeq_cons_cons, labelSeq_singleton, edgeToCE_apply, lam, f])
  have heq2 := huniq _ h2 (by simp [labelSeq_cons_cons, labelSeq_singleton, edgeToCE_apply, lam, f])
  exact (by decide : ([DiamondP.bot, .left, .top] : List DiamondP) ≠ [.bot, .right, .top])
    (heq1.trans heq2.symm)

end RemarksAndExtensions

/-! ### 4. Atom-ordering condition (2) from RAO, Graded RAO, GRAO, and CL-shellability -/

section AtomOrderingsAndCL

private lemma cond2_of_flat {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hflat : ∀ z : P, z = ⊥ ∨ z = ⊤) : ∃ ord : List P, SatisfiesAtomOrderCond2 P ord := by
  by_cases hbot : (⊥ : P) = ⊤
  · refine ⟨[], (satisfiesAtomOrderCond2_def P []).mpr ⟨List.nodup_nil, fun a ↦ ⟨by simp, ?_⟩,
      fun i ↦ Fin.elim0 i⟩⟩
    intro ha
    rcases hflat a with rfl | rfl
    · exact absurd rfl ha.ne
    · exact absurd hbot ha.ne
  · have hcov : (⊥ : P) ⋖ ⊤ :=
      ⟨lt_of_le_of_ne bot_le hbot, fun c hc1 hc2 ↦ by
        rcases hflat c with rfl | rfl
        · exact hc1.false
        · exact hc2.false⟩
    refine ⟨[⊤], (satisfiesAtomOrderCond2_def P [⊤]).mpr ⟨by simp, fun a ↦ ?_,
      fun i j hij ↦ absurd hij (by
        have hi := i.isLt; have hj := j.isLt
        simp only [List.length_singleton] at hi hj; omega)⟩⟩
    constructor
    · intro ha; rcases List.mem_singleton.mp ha with rfl; exact hcov
    · intro ha
      rcases hflat a with rfl | rfl
      · exact absurd rfl ha.ne
      · exact List.mem_singleton.mpr rfl

/-- Any `IsRAO P` yields an atom ordering satisfying `SatisfiesAtomOrderCond2 P ord`. -/
theorem IsRAO.satisfiesAtomOrderCond2 {P : Type*} [PartialOrder P] [BoundedOrder P]
    (h : IsRAO P) : ∃ ord : List P, SatisfiesAtomOrderCond2 P ord := by
  rw [isRAO_def] at h
  cases h with
  | base hflat => exact cond2_of_flat fun z ↦ hflat z bot_le
  | step ord _ _ hcond _ => exact ⟨ord, (satisfiesAtomOrderCond2_def P ord).mpr
      ((satisfiesAtomOrderCond2At_def P ⊥ ord).mp hcond)⟩

/-- Any `IsGradedRAO P` yields an atom ordering satisfying `SatisfiesAtomOrderCond2 P ord`. -/
theorem IsGradedRAO.satisfiesAtomOrderCond2 {P : Type*} [PartialOrder P] [BoundedOrder P]
    (h : IsGradedRAO P) : ∃ ord : List P, SatisfiesAtomOrderCond2 P ord := by
  rw [isGradedRAO_def] at h
  cases h with
  | base hflat => exact cond2_of_flat fun z ↦ hflat z bot_le
  | step ord _ _ hcond _ => exact ⟨ord, (satisfiesAtomOrderCond2_def P ord).mpr
      ((satisfiesAtomOrderCond2At_def P ⊥ ord).mp hcond)⟩

/-- Any `IsGRAO P` yields an atom ordering satisfying `SatisfiesAtomOrderCond2 P ord`. -/
theorem IsGRAO.satisfiesAtomOrderCond2 {P : Type*} [PartialOrder P] [BoundedOrder P]
    (h : IsGRAO P) : ∃ ord : List P, SatisfiesAtomOrderCond2 P ord := by
  rw [isGRAO_def] at h
  rcases h with hflat | ⟨ord, hgrao⟩
  · exact cond2_of_flat hflat
  · cases hgrao with
    | base hflat hnodup hmem =>
      refine ⟨ord, (satisfiesAtomOrderCond2_def P ord).mpr ⟨hnodup, hmem, fun i j hij _ _ _ ↦ ?_⟩⟩
      exfalso
      have hi_mem : (⊥ : P) ⋖ ord[i] := (hmem ord[i]).mp (List.getElem_mem _)
      have hj_mem : (⊥ : P) ⋖ ord[j] := (hmem ord[j]).mp (List.getElem_mem _)
      have hi_top : ord[i] = ⊤ := (hflat ord[i] bot_le).resolve_left hi_mem.ne'
      have hj_top : ord[j] = ⊤ := (hflat ord[j] bot_le).resolve_left hj_mem.ne'
      exact hij.ne (List.nodup_iff_injective_getElem.mp hnodup (hi_top.trans hj_top.symm))
    | step _ _ _ hcond _ _ => exact ⟨ord, (satisfiesAtomOrderCond2_def P ord).mpr
        ((satisfiesAtomOrderCond2At_def P ⊥ ord).mp hcond)⟩

/-- Any finite bounded poset with a CL-labeling (with labels in any `PartialOrder Λ`) admits an
atom ordering satisfying `SatisfiesAtomOrderCond2 P ord` (Björner–Wachs). -/
theorem IsCLLabeling.satisfiesAtomOrderCond2 {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [PartialOrder Λ] {lam : CELabeling P Λ} (hCL : IsCLLabeling lam) :
    ∃ ord : List P, SatisfiesAtomOrderCond2 P ord := by
  classical
  let A := {a : P // (⊥ : P) ⋖ a}
  let poA : PartialOrder A :=
    { le := fun a b ↦ a = b ∨ lam [⊥] ⊥ a.1 < lam [⊥] ⊥ b.1
      lt := fun a b ↦ a ≠ b ∧ lam [⊥] ⊥ a.1 < lam [⊥] ⊥ b.1
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun _ _ _ hab hbc ↦ by
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · exact Or.inr (hab.trans hbc)
      lt_iff_le_not_ge := fun _ _ ↦
        ⟨fun ⟨hne, hlt⟩ ↦ ⟨Or.inr hlt, fun hge ↦
          hge.elim (fun hba ↦ hne hba.symm) fun hlt' ↦ hlt.asymm hlt'⟩,
        fun ⟨hle, hnot⟩ ↦ hle.elim (fun heq ↦ absurd (Or.inl heq.symm) hnot)
          fun hlt ↦ ⟨fun heq ↦ hlt.ne (congrArg (fun x ↦ lam [⊥] ⊥ x.1) heq), hlt⟩⟩
      le_antisymm := fun _ _ hab hba ↦
        hab.elim id fun h1 ↦ hba.elim Eq.symm fun h2 ↦ absurd h1 h2.asymm }
  obtain ⟨e, he⟩ := @Equiv.exists_isLinearExtension_natCard A poA _
  let ord : List P := (List.finRange (Nat.card A)).map (fun i ↦ (e i).1)
  have hord_len : ord.length = Nat.card A := by simp [ord]
  have hord_get : ∀ i : Fin ord.length,
      ord[i] = (e ⟨i.1, hord_len ▸ i.2⟩).1 := fun i ↦ by simp [ord]
  have hnot_rev : ∀ ⦃i j : Fin ord.length⦄, i < j →
      ¬ (lam [⊥] ⊥ ord[j] < lam [⊥] ⊥ ord[i]) := by
    intro i j hij hlt
    rw [hord_get i, hord_get j] at hlt
    have hne : e ⟨j.1, hord_len ▸ j.2⟩ ≠ e ⟨i.1, hord_len ▸ i.2⟩ :=
      fun heq ↦ hij.ne (Fin.ext (congrArg Fin.val (e.injective heq)).symm)
    have hltA : poA.lt (e ⟨j.1, hord_len ▸ j.2⟩) (e ⟨i.1, hord_len ▸ i.2⟩) := ⟨hne, hlt⟩
    have hs := he.symm_lt_of_lt hltA
    rw [e.symm_apply_apply, e.symm_apply_apply] at hs
    exact hij.asymm (Fin.lt_def.mpr (Fin.lt_def.mp hs))
  refine ⟨ord, (satisfiesAtomOrderCond2_def P ord).mpr ⟨?_, ?_, fun i j hij y hiy hjy ↦ ?_⟩⟩
  · refine (List.nodup_map_iff (Subtype.coe_injective.comp e.injective)).mpr
      (List.nodup_finRange _)
  · intro a
    simp only [ord, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  · have hbot_chain : IsSaturatedChain (⊥ : P) ⊥ [⊥] := isSaturatedChain_singleton.mpr rfl
    have hcov_i : (⊥ : P) ⋖ ord[i] := hord_get i ▸ (e ⟨i.1, hord_len ▸ i.2⟩).2
    have hcov_j : (⊥ : P) ⋖ ord[j] := hord_get j ▸ (e ⟨j.1, hord_len ▸ j.2⟩).2
    have hbot_i : IsSaturatedChain (⊥ : P) ord[i] [⊥, ord[i]] :=
      isSaturatedChain_cons_cons.mpr ⟨hcov_i, isSaturatedChain_singleton.mpr rfl⟩
    have hbot_j : IsSaturatedChain (⊥ : P) ord[j] [⊥, ord[j]] :=
      isSaturatedChain_cons_cons.mpr ⟨hcov_j, isSaturatedChain_singleton.mpr rfl⟩
    obtain ⟨di, hdi, hdi_inc, _, _⟩ := (isCLLabeling_def lam).mp hCL hiy hbot_i
    obtain ⟨dj, hdj, hdj_inc, _, _⟩ := (isCLLabeling_def lam).mp hCL hjy hbot_j
    cases dj with
    | nil => exact absurd rfl hdj.ne_nil
    | cons j0 jrest =>
      have hj0 : j0 = ord[j] := by simpa using hdj.2.1
      subst hj0
      cases jrest with
      | nil => exact absurd (by simpa using hdj.2.2) hjy.ne
      | cons z zs =>
        have hdj1 := isSaturatedChain_cons_cons.mp hdj
        have hzy : z ≤ y := hdj1.2.le
        obtain ⟨cz, hcz, hcz_inc, hcz_uniq, hcz_lex⟩ :=
          (isCLLabeling_def lam).mp hCL (hcov_j.lt.trans hdj1.1.lt) hbot_chain
        cases cz with
        | nil => exact absurd rfl hcz.ne_nil
        | cons b0 brest =>
          have hb0 : b0 = ⊥ := by simpa using hcz.2.1
          subst hb0
          cases brest with
          | nil => exact absurd (by simpa using hcz.2.2) (hcov_j.lt.trans hdj1.1.lt).ne
          | cons a_star czrest =>
            have hcz1 := isSaturatedChain_cons_cons.mp hcz
            have ha_cov : (⊥ : P) ⋖ a_star := hcz1.1
            have ha_le_z : a_star ≤ z := hcz1.2.le
            have ha_ne_j : a_star ≠ ord[j] := by
              intro ha_eq
              have hdj_full : IsSaturatedChain (⊥ : P) y (⊥ :: ord[j] :: z :: zs) :=
                isSaturatedChain_cons_cons.mpr ⟨hcov_j, hdj⟩
              have hcz_eq : (⊥ :: a_star :: czrest) = [⊥, ord[j], z] := by
                cases czrest with
                | nil =>
                  have haz : a_star = z := by simpa using hcz1.2.2
                  exact absurd (ha_eq ▸ haz) hdj1.1.ne
                | cons u us =>
                  have hcz2 := isSaturatedChain_cons_cons.mp hcz1.2
                  have hu_le : u ≤ z := hcz2.2.le
                  rcases eq_or_lt_of_le hu_le with rfl | huz
                  · have hus : us = [] := by
                      cases us with
                      | nil => rfl
                      | cons w ws =>
                        have hcz3 := isSaturatedChain_cons_cons.mp hcz2.2
                        exact absurd (hcz3.1.lt.trans_le hcz3.2.le) (lt_irrefl _)
                    subst hus; rw [ha_eq]
                  · exact absurd huz (fun hlt ↦ hdj1.1.2 (ha_eq ▸ hcz2.1.lt) hlt)
              have hcz_lbl := hcz_inc
              rw [hcz_eq, labelSeq_cons_cons, labelSeq_cons_cons, labelSeq_singleton,
                List.isChain_cons_cons] at hcz_lbl
              have hdj_inc' : (labelSeq lam [⊥] (⊥ :: ord[j] :: z :: zs)).IsChain (· < ·) := by
                rw [labelSeq_cons_cons, labelSeq_cons_cons]
                refine List.isChain_cons_cons.mpr ⟨hcz_lbl.1, ?_⟩
                rw [← labelSeq_cons_cons]
                exact hdj_inc
              have hdi_full : IsSaturatedChain (⊥ : P) y (⊥ :: di) := by
                cases di with
                | nil => exact absurd rfl hdi.ne_nil
                | cons i0 irest =>
                  have hi0 : i0 = ord[i] := by simpa using hdi.2.1
                  subst hi0
                  exact isSaturatedChain_cons_cons.mpr ⟨hcov_i, hdi⟩
              obtain ⟨cy, _, _, hcy_uniq, hcy_lex⟩ :=
                (isCLLabeling_def lam).mp hCL (hcov_j.lt.trans hjy) hbot_chain
              have hcy_eq : cy = ⊥ :: ord[j] :: z :: zs :=
                (hcy_uniq _ hdj_full hdj_inc').symm
              subst hcy_eq
              have hne_ij : (⊥ :: di) ≠ (⊥ :: ord[j] :: z :: zs) := by
                intro heq
                have hdi_head : di.head? = some ord[i] := hdi.2.1
                have heq' : di = ord[j] :: z :: zs := (List.cons.inj heq).2
                rw [heq', List.head?_cons, Option.some.injEq] at hdi_head
                have hnd : ord.Nodup := (List.nodup_map_iff
                  (Subtype.coe_injective.comp e.injective)).mpr (List.nodup_finRange _)
                exact hij.ne (List.nodup_iff_injective_getElem.mp hnd hdi_head).symm
              have hlex_ji := hcy_lex (⊥ :: di) hdi_full hne_ij
              cases di with
              | nil => exact absurd rfl hdi.ne_nil
              | cons i0 irest =>
                have hi0 : i0 = ord[i] := by simpa using hdi.2.1
                subst hi0
                cases irest with
                | nil => exact absurd (by simpa using hdi.2.2) hiy.ne
                | cons u us =>
                  rw [labelSeq_cons_cons, labelSeq_cons_cons, labelSeq_cons_cons,
                    labelSeq_cons_cons, list_lex_cons_iff] at hlex_ji
                  rcases hlex_ji with hlt_ji | ⟨heq_ji, hlex_tail⟩
                  · exact hnot_rev hij hlt_ji
                  · rw [list_lex_cons_iff] at hlex_tail
                    have hlt_iu : lam [⊥] ⊥ ord[i] < lam [⊥, ord[i]] ord[i] u := by
                      rcases hlex_tail with h | ⟨heq_tail, _⟩
                      · exact heq_ji ▸ hcz_lbl.1.trans h
                      · exact heq_tail ▸ heq_ji ▸ hcz_lbl.1
                    have hdi_inc' : (labelSeq lam [⊥] (⊥ :: ord[i] :: u :: us)).IsChain
                        (· < ·) := by
                      rw [labelSeq_cons_cons, labelSeq_cons_cons]
                      refine List.isChain_cons_cons.mpr ⟨hlt_iu, ?_⟩
                      rw [← labelSeq_cons_cons]; exact hdi_inc
                    exact hne_ij (hcy_uniq _ hdi_full hdi_inc')
            have ha_lt_z : a_star < z := lt_of_le_of_ne ha_le_z fun heq ↦
              ha_cov.2 hcov_j.lt (heq ▸ hdj1.1.lt)
            have hbot_jz : IsSaturatedChain (⊥ : P) z [⊥, ord[j], z] :=
              isSaturatedChain_cons_cons.mpr ⟨hcov_j, isSaturatedChain_cons_cons.mpr
                ⟨hdj1.1, isSaturatedChain_singleton.mpr rfl⟩⟩
            have hne_cz : [⊥, ord[j], z] ≠ ⊥ :: a_star :: czrest := by
              intro heq; exact ha_ne_j (List.cons.inj (List.cons.inj heq).2).1.symm
            have hlex_az := hcz_lex [⊥, ord[j], z] hbot_jz hne_cz
            have hlt_ak_j : lam [⊥] ⊥ a_star < lam [⊥] ⊥ ord[j] := by
              cases czrest with
              | nil =>
                have haz : a_star = z := by simpa using hcz1.2.2
                exact absurd haz ha_lt_z.ne
              | cons w ws =>
                rw [labelSeq_cons_cons, labelSeq_cons_cons, labelSeq_cons_cons,
                  labelSeq_cons_cons, labelSeq_singleton, list_lex_cons_iff] at hlex_az
                rcases hlex_az with hlt | ⟨heq_ak_j, hlex2⟩
                · exact hlt
                · exfalso
                  rw [list_lex_cons_iff] at hlex2
                  have hlt_aw : lam [⊥] ⊥ a_star < lam [⊥, a_star] a_star w := by
                    rw [labelSeq_cons_cons, labelSeq_cons_cons, List.isChain_cons_cons] at hcz_inc
                    exact hcz_inc.1
                  rcases hlex2 with hlt_w | ⟨_, hlex_nil⟩
                  · have hinc_jz : (labelSeq lam [⊥] [⊥, ord[j], z]).IsChain (· < ·) := by
                      rw [labelSeq_cons_cons, labelSeq_cons_cons, labelSeq_singleton,
                        List.isChain_cons_cons]
                      exact ⟨(heq_ak_j ▸ hlt_aw).trans hlt_w, List.IsChain.singleton _⟩
                    exact hne_cz (hcz_uniq [⊥, ord[j], z] hbot_jz hinc_jz)
                  · exact absurd hlex_nil (by simp)
            let k : Fin ord.length :=
              ⟨(e.symm ⟨a_star, ha_cov⟩).1, Nat.lt_of_lt_of_eq (e.symm ⟨a_star, ha_cov⟩).2
                hord_len.symm⟩
            have hka : ord[k] = a_star := by simp [k, hord_get]
            have hkj : k < j := by
              have hltA : poA.lt (e ⟨k.1, hord_len ▸ k.2⟩) (e ⟨j.1, hord_len ▸ j.2⟩) :=
                ⟨fun heq ↦ ha_ne_j (by
                  have := congrArg Subtype.val heq
                  simpa [k, hord_get] using this),
                  by simpa [k, hord_get] using hlt_ak_j⟩
              have hs := he.symm_lt_of_lt hltA
              rw [e.symm_apply_apply, e.symm_apply_apply] at hs
              exact Fin.lt_def.mpr (Fin.lt_def.mp hs)
            exact ⟨k, z, hkj, hdj1.1, hzy, hka.symm ▸ ha_lt_z⟩

/-- Any CL-shellable finite bounded poset satisfies `SatisfiesAtomOrderCond2`. -/
theorem isCLShellable_implies_exists_cond2 {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] (hCL : IsCLShellable P) : ∃ ord : List P, SatisfiesAtomOrderCond2 P ord := by
  obtain ⟨Λ, _, lam, hlam⟩ := (isCLShellable_def P).mp hCL
  exact hlam.satisfiesAtomOrderCond2

end AtomOrderingsAndCL

end Papers.arxiv_2503_22110
