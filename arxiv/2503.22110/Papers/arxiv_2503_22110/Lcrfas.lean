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

public import Papers.arxiv_2503_22110.TclEquivCc
public import Papers.arxiv_2503_22110.Rfas

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Labeling-Compatible Recursive First Atom Sets and Equivalence to TCL-Shellability

Formalization of Section 6 (`sec:lcrfas`, `ct-hershstadnyk.tex:1148-1445`) of Lacina and Stadnyk,
*Equivalences and Distinctions in Lexicographic Shellability of Posets* (`arXiv:2503.22110v1`),
under standard Lean axioms:

- `IsLCRFAS.antisymm`: the maximal-chain order `RFASPreorder Omega` of an LCRFAS is antisymmetric.
- `isTCLShellable_implies_admitsLCRFAS` (`lem:TCL implies RFAS`, `L1163-1186`): every finite
  bounded TCL-shellable poset admits an LCRFAS.
- `isLCRFAS_implies_exists_compatible` (`lem: RFAS has compatible labeling`, `L1287-1316`): every
  LCRFAS admits a compatible `ℕ`-valued CE-labeling, proved using interval path reachability
  (`exists_interval_path_to_firstAtomChain`) without relying on the refuted global antisymmetry
  claim `prop:compatible max chain order from RFAS`.
- `isTopologicalDescent_of_isPseudoDescentIn` and `isTCLLabeling_of_isRFAS_of_isCompatibleRFAS`
  (`rmk:only need compatible with RFAS to get TCL`, `L1334-1336`).
- `isTCLShellable_iff_admitsLCRFAS` and `isCCShellable_iff_admitsLCRFAS` (`thm: tcl iff RFAS`,
  `L1320-1332`).
- `P_15`, `Omega_15`, `isRFAS_omega15`, `rfas_path_ex15`, `not_isLCRFAS_omega15`, and
  `not_exists_compatible_omega15` (`ex:RFAS not LCRFAS`, `fig:RFAS not LCRFAS`, `L1338-1445`).

## Source correspondence

- `ct-hershstadnyk.tex`, Section 6 (`L1148-1445`).
-/

public section

namespace Papers.arxiv_2503_22110

open Order

/-! ### 1. Basic chain helpers and antisymmetry of LCRFAS -/

section HelpersAndAntisymm

private lemma head_eq_of_isSaturatedChain {P : Type*} [PartialOrder P] {a b u : P} {l : List P}
    (hc : IsSaturatedChain a b (u :: l)) : u = a := by simpa using hc.2.1

private lemma eq_of_isSaturatedChain_singleton {P : Type*} [PartialOrder P] {a b u : P}
    (hc : IsSaturatedChain a b [u]) : a = b :=
  (head_eq_of_isSaturatedChain hc).symm.trans (by simpa using hc.2.2)

private lemma tail_nil_of_isSaturatedChain_eq {P : Type*} [PartialOrder P] {a : P}
    {rest : List P} (hc : IsSaturatedChain a a (a :: rest)) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons _ _ =>
    have h := isSaturatedChain_cons_cons.mp hc
    exact absurd (h.1.lt.trans_le h.2.le) (lt_irrefl _)

private lemma isSaturatedChain_triple {P : Type*} [PartialOrder P] {x y z : P}
    (hxy : x ⋖ y) (hyz : y ⋖ z) : IsSaturatedChain x z [x, y, z] :=
  isSaturatedChain_cons_cons.mpr
    ⟨hxy, isSaturatedChain_cons_cons.mpr ⟨hyz, isSaturatedChain_singleton.mpr rfl⟩⟩

private lemma bot_tail_eq {P : Type*} [PartialOrder P] [BoundedOrder P] {x : P} {r : List P}
    (hr : IsSaturatedChain ⊥ x r) : [⊥] ++ r.tail = r := by
  cases r with
  | nil => exact absurd rfl hr.ne_nil
  | cons a _ => rw [head_eq_of_isSaturatedChain hr]; rfl

private lemma chainSplice_cons {P : Type*} (r : List P) (b : P) (l : List P) :
    chainSplice r (b :: l) = r ++ l := by rw [chainSplice_def, List.tail_cons]

private lemma eq_of_prefix_append_both {P : Type*} {r m : List P} {a b : P}
    (ha : r ++ [a] <+: m) (hb : r ++ [b] <+: m) : a = b := by
  obtain ⟨_, hs₁⟩ := ha; obtain ⟨_, hs₂⟩ := hb; have h := hs₁.trans hs₂.symm
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
    List.cons.injEq] at h
  exact h.1

private lemma isSaturatedChain_cons_covBy {P : Type*} [PartialOrder P] {a b c : P} {l : List P}
    (hab : a ⋖ b) (hbc : IsSaturatedChain b c l) : IsSaturatedChain a c (a :: l) := by
  cases l with
  | nil => exact absurd rfl hbc.ne_nil
  | cons x _ =>
    obtain rfl : x = b := head_eq_of_isSaturatedChain hbc
    exact isSaturatedChain_cons_cons.mpr ⟨hab, hbc⟩

private lemma sat_pairwise {P : Type*} [PartialOrder P] {a b : P} {c : List P}
    (hc : IsSaturatedChain a b c) : c.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp (hc.1.imp fun _ _ h ↦ h.lt)

private lemma sat_pre_lt {P : Type*} [PartialOrder P] {a b x : P} {pre suf : List P}
    (hc : IsSaturatedChain a b (pre ++ x :: suf)) : ∀ u ∈ pre, u < x := fun u hu ↦
  (List.pairwise_append.mp (sat_pairwise hc)).2.2 u hu x List.mem_cons_self

private lemma sat_suf_gt {P : Type*} [PartialOrder P] {a b x : P} {pre suf : List P}
    (hc : IsSaturatedChain a b (pre ++ x :: suf)) : ∀ u ∈ suf, x < u := fun u hu ↦
  (List.pairwise_cons.mp (List.pairwise_append.mp (sat_pairwise hc)).2.1).1 u hu

private lemma sat_chainDown_pre {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b x : P} {pre suf : List P}
    (hc : IsSaturatedChain a b (pre ++ x :: suf)) :
    chainDown (pre ++ x :: suf) x = pre ++ [x] := by
  have h1 : pre.filter (fun z ↦ decide (z ≤ x)) = pre :=
    List.filter_eq_self.mpr fun z hz ↦ decide_eq_true (sat_pre_lt hc z hz).le
  have h2 : suf.filter (fun z ↦ decide (z ≤ x)) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
    simp only [decide_eq_true_eq]; exact (sat_suf_gt hc z hz).not_ge
  simp only [chainDown_def, List.filter_append, List.filter_cons, decide_eq_true le_rfl,
    ↓reduceIte, h1, h2]

private lemma sat_chainUp_suf {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b x : P} {pre suf : List P}
    (hc : IsSaturatedChain a b (pre ++ x :: suf)) :
    chainUp (pre ++ x :: suf) x = x :: suf := by
  have h1 : pre.filter (fun z ↦ decide (x ≤ z)) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
    simp only [decide_eq_true_eq]; exact (sat_pre_lt hc z hz).not_ge
  have h2 : suf.filter (fun z ↦ decide (x ≤ z)) = suf :=
    List.filter_eq_self.mpr fun z hz ↦ decide_eq_true (sat_suf_gt hc z hz).le
  simp only [chainUp_def, List.filter_append, List.filter_cons, decide_eq_true le_rfl,
    ↓reduceIte, h1, h2, List.nil_append]

private lemma chainSplice_triple_recover {P : Type*} [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {a b u v w : P} {pre suf m : List P}
    (hm : IsSaturatedChain a b m) (hm_eq : m = pre ++ u :: v :: w :: suf) :
    chainSplice (chainSplice (chainDown m u) [u, v, w]) (chainUp m w) = m := by
  have hm_u : IsSaturatedChain a b (pre ++ u :: v :: w :: suf) := hm_eq ▸ hm
  have hm_w : IsSaturatedChain a b ((pre ++ [u, v]) ++ w :: suf) := by
    simpa [List.append_assoc] using hm_u
  rw [hm_eq, sat_chainDown_pre hm_u,
    show pre ++ u :: v :: w :: suf = (pre ++ [u, v]) ++ w :: suf by simp, sat_chainUp_suf hm_w]
  simp [chainSplice_def]

private lemma firstAtomChain_ne_triple {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r : List P} {u v w : P}
    (hr : IsSaturatedChain ⊥ u r) (huv : u ⋖ v) (hvw : v ⋖ w) (hne : v ≠ Omega r u w) :
    firstAtomChain Omega r u w ≠ [u, v, w] := by
  intro heq
  have hmem := firstAtomChain_mem_second hOmega (huv.lt.trans hvw.lt) hr
  rw [heq] at hmem
  have hcov := ((isRFAS_def Omega).mp hOmega).1 (huv.lt.trans hvw.lt) hr
  rcases List.mem_cons.mp hmem with h | h
  · exact hcov.1.ne h.symm
  · rcases List.mem_cons.mp h with rfl | h
    · exact hne rfl
    · exact hcov.1.2 huv.lt ((List.mem_singleton.mp h).symm ▸ hvw.lt)

private lemma isSaturatedChain_of_prefix_pair {P : Type*} [PartialOrder P] [BoundedOrder P]
    {y : P} {r m : List P} (hm : IsMaximalChain m) (hpre : r ++ [y] <+: m) (hyz : y < ⊤) :
    ∃ z' s, y ⋖ z' ∧ m = r ++ y :: z' :: s := by
  obtain ⟨suf, hsuf⟩ := hpre
  rcases suf with _ | ⟨z', s⟩
  · have hlast := hm.2.2
    rw [← hsuf, List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd hlast hyz.ne
  · have hm' : IsMaximalChain ((r ++ [y]) ++ z' :: s) := hsuf.symm ▸ hm
    exact ⟨z', s, (List.isChain_append.mp hm'.1).2.2 y (by simp) z' (by simp),
      by rw [← hsuf, List.append_assoc, List.cons_append, List.nil_append]⟩

private lemma labelSeq_bot_append_covBy {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    (lam : CELabeling P Λ) {x a : P} {r : List P} (hr : IsSaturatedChain ⊥ x r)
    (hxa : x ⋖ a) : labelSeq lam [⊥] (r ++ [a]) = labelSeq lam [⊥] r ++ [lam r x a] := by
  rw [← show chainSplice r [x, a] = r ++ [a] by rw [chainSplice_def]; rfl,
    labelSeq_splice lam [⊥] hr (isSaturatedChain_cons_cons.mpr ⟨hxa,
      isSaturatedChain_singleton.mpr rfl⟩),
    bot_tail_eq hr, labelSeq_cons_cons, labelSeq_singleton]

private lemma labelSeq_prefix_of_prefix {P Λ : Type*} (lam : CELabeling P Λ) :
    ∀ {r₀ r m : List P}, r ≠ [] → r <+: m → labelSeq lam r₀ r <+: labelSeq lam r₀ m
  | _, [], _, hne, _ => absurd rfl hne
  | _, [_], _, _, _ => by rw [labelSeq_singleton]; exact List.nil_prefix
  | r₀, _ :: y :: rs, _, _, ⟨t, ht⟩ => by
    rw [← ht]; simp only [List.cons_append, labelSeq_cons_cons]
    exact List.cons_prefix_cons.mpr
      ⟨rfl, labelSeq_prefix_of_prefix lam (List.cons_ne_nil y rs) ⟨t, rfl⟩⟩

private lemma labelSeq_cons_lex {P Λ : Type*} [PartialOrder P] [LT Λ] {lam : CELabeling P Λ}
    {r c₁ c₂ : List P} {x u y : P} (huy : u < y) (hc₁ : IsSaturatedChain u y c₁)
    (hc₂ : IsSaturatedChain u y c₂)
    (hlex : List.Lex (· < ·) (labelSeq lam (r ++ [u]) c₁) (labelSeq lam (r ++ [u]) c₂)) :
    List.Lex (· < ·) (labelSeq lam r (x :: c₁)) (labelSeq lam r (x :: c₂)) := by
  have h2 : ∀ {c : List P}, IsSaturatedChain u y c → ∃ q qs, c = u :: q :: qs := by
    intro c hc; rcases c with _ | ⟨w, _ | ⟨q, qs⟩⟩
    · exact absurd rfl hc.ne_nil
    · exact absurd (eq_of_isSaturatedChain_singleton hc) huy.ne
    · obtain rfl : w = u := head_eq_of_isSaturatedChain hc; exact ⟨q, qs, rfl⟩
  obtain ⟨q₁, qs₁, rfl⟩ := h2 hc₁; obtain ⟨q₂, qs₂, rfl⟩ := h2 hc₂
  rw [labelSeq_cons_cons lam r x u (q₁ :: qs₁), labelSeq_cons_cons lam r x u (q₂ :: qs₂)]
  exact List.Lex.cons hlex

private lemma list_lex_of_append_left {α : Type*} [PartialOrder α] :
    ∀ {p l₁ l₂ : List α}, List.Lex (· < ·) (p ++ l₁) (p ++ l₂) → List.Lex (· < ·) l₁ l₂
  | [], _, _, h => h
  | _ :: _, _, _, h => by
    rw [List.cons_append, List.cons_append, list_lex_cons_iff] at h
    exact h.elim (fun hlt ↦ absurd hlt (lt_irrefl _)) fun ⟨_, h'⟩ ↦ list_lex_of_append_left h'

private lemma lex_sandwich_cons {α : Type*} [PartialOrder α] :
    ∀ {p s₁ s₂ s₃ : List α},
      List.Lex (· < ·) (p ++ s₁) s₂ → List.Lex (· < ·) s₂ (p ++ s₃) → p <+: s₂
  | [], _, _, _, _, _ => List.nil_prefix
  | _ :: _, _, [], _, h₁, _ => by cases h₁
  | _ :: _, _, _ :: _, _, h₁, h₂ => by
    rw [List.cons_append, list_lex_cons_iff] at h₁ h₂
    rcases h₁ with hlt₁ | ⟨rfl, ht₁⟩ <;> rcases h₂ with hlt₂ | ⟨heq, ht₂⟩
    · exact absurd hlt₁ (lt_asymm hlt₂)
    · exact absurd hlt₁ (heq ▸ lt_irrefl _)
    · exact absurd hlt₂ (lt_irrefl _)
    · exact List.cons_prefix_cons.mpr ⟨rfl, lex_sandwich_cons ht₁ ht₂⟩

private lemma finite_of_bounded {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] : Finite P :=
  Finite.of_injective (fun x : P ↦ (⟨x, Finset.mem_Icc.mpr ⟨bot_le, le_top⟩⟩ :
    Finset.Icc (⊥ : P) ⊤)) fun _ _ h ↦ congrArg Subtype.val h

private lemma isMaximalChain_of_rfasPreorder_ne {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} {m₁ m₂ : List P} (h : RFASPreorder Omega m₁ m₂)
    (hne : m₁ ≠ m₂) : IsMaximalChain m₁ ∧ IsMaximalChain m₂ := by
  rw [rfasPreorder_def] at h
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c _ hs ih =>
    have hbc := (rfasStep_def Omega b c).mp hs
    by_cases hmb : m₁ = b
    · subst hmb; exact ⟨hbc.1, hbc.2.1⟩
    · exact ⟨(ih hmb).1, hbc.2.1⟩

private lemma rfasPreorder_lex_lt_of_step {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)] [PartialOrder Λ]
    {Omega : FirstAtomChoice P} {lam : CELabeling P Λ} (hOmega : IsRFAS Omega)
    (hstep : ∀ ⦃r : List P⦄ ⦃u v w : P⦄, IsSaturatedChain ⊥ u r → u ⋖ v → v ⋖ w →
      v ≠ Omega r u w →
      List.Lex (· < ·) (labelSeq lam r (firstAtomChain Omega r u w))
        (labelSeq lam r [u, v, w]) ∧
      ¬ (labelSeq lam r (firstAtomChain Omega r u w) <+: labelSeq lam r [u, v, w]))
    {m₁ m₂ : List P} (hpre : RFASPreorder Omega m₁ m₂) (hne : m₁ ≠ m₂) :
    List.Lex (· < ·) (labelSeq lam [⊥] m₁) (labelSeq lam [⊥] m₂) := by
  have hs_lex : ∀ {a b : List P}, RFASStep Omega a b →
      List.Lex (· < ·) (labelSeq lam [⊥] a) (labelSeq lam [⊥] b) := fun hs ↦ by
    obtain ⟨_, hm₂, u, v, w, hpd, rfl⟩ := (rfasStep_def Omega _ _).mp hs
    obtain ⟨_, ⟨pre, suf, hm₂_eq⟩, huv, hvw, hne_v⟩ := (isPseudoDescent_def Omega _ u v w).mp hpd
    have hdown_sat := (chainDown_and_chainUp_of_mem hm₂ (by rw [hm₂_eq]; simp : u ∈ _)).1
    have hup_sat := (chainDown_and_chainUp_of_mem hm₂ (by rw [hm₂_eq]; simp : w ∈ _)).2.1
    have hfc_sat := firstAtomChain_isSaturatedChain hOmega (huv.lt.le.trans hvw.lt.le) hdown_sat
    obtain ⟨hlex, hnp⟩ := hstep hdown_sat huv hvw hne_v
    conv_rhs => rw [← chainSplice_triple_recover hm₂ hm₂_eq]
    refine labelSeq_splice_lt_of_lt lam [⊥] hdown_sat hfc_sat
      (isSaturatedChain_triple huv hvw) hup_sat ?_ ?_ <;> rw [bot_tail_eq hdown_sat]
    exacts [hlex, hnp]
  rw [rfasPreorder_def] at hpre
  induction hpre with
  | refl => exact absurd rfl hne
  | @tail b c _ hs ih =>
    by_cases hmb : m₁ = b; · subst hmb; exact hs_lex hs
    · exact list_lex_trans (ih hmb) (hs_lex hs)

/-- If `Omega` is an LCRFAS on `P`, then `RFASPreorder Omega` is antisymmetric (`def:LCRFAS`). -/
theorem IsLCRFAS.antisymm {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {Omega : FirstAtomChoice P} (h : IsLCRFAS Omega)
    {m₁ m₂ : List P} (h₁₂ : RFASPreorder Omega m₁ m₂) (h₂₁ : RFASPreorder Omega m₂ m₁) :
    m₁ = m₂ := by
  by_cases heq : m₁ = m₂; · exact heq
  · obtain ⟨hm₁, hm₂⟩ := isMaximalChain_of_rfasPreorder_ne h₁₂ heq
    obtain ⟨_, _, Gamma, hGamma, _⟩ := (isLCRFAS_def Omega).mp h
    let i := Gamma.symm ⟨m₁, hm₁⟩; let j := Gamma.symm ⟨m₂, hm₂⟩
    have hij : i ≤ j := (isRFASLinearExtension_def Omega Gamma).mp hGamma
      (by simp [i, j, h₁₂])
    have hji : j ≤ i := (isRFASLinearExtension_def Omega Gamma).mp hGamma
      (by simp [i, j, h₂₁])
    have := congrArg (fun k ↦ (Gamma k).1) (le_antisymm hij hji)
    simpa [i, j] using this

end HelpersAndAntisymm

/-! ### 2. `lem:TCL implies RFAS` (`L1163-1186`) -/

section TCLImpliesLCRFAS

private noncomputable def topAscAtom {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam)
    (r : List P) (x y : P) : P :=
  @dite _ (x < y ∧ IsSaturatedChain ⊥ x r) (Classical.propDecidable _)
    (fun h ↦ (((isTCLLabeling_def lam).mp hTCL h.1 h.2).choose.tail.head?).getD y)
    (fun _ ↦ y)

private lemma topAscAtom_spec {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam) {r : List P} {x y : P}
    (hxy : x < y) (hr : IsSaturatedChain ⊥ x r) :
    let u := topAscAtom hTCL r x y
    ∃ rest : List P, IsSaturatedChain x y (x :: u :: rest) ∧
      IsTopologicallyAscending lam r (x :: u :: rest) ∧ x ⋖ u ∧ u ≤ y := by
  dsimp only [topAscAtom]; rw [dite_eq_left (⟨hxy, hr⟩ : x < y ∧ IsSaturatedChain ⊥ x r)]
  have hspec := ((isTCLLabeling_def lam).mp hTCL hxy hr).choose_spec
  cases hch : ((isTCLLabeling_def lam).mp hTCL hxy hr).choose with
  | nil => exact absurd hch hspec.1.ne_nil
  | cons x₀ xs =>
    have hc : IsSaturatedChain x y (x₀ :: xs) := hch ▸ hspec.1
    have hta : IsTopologicallyAscending lam r (x₀ :: xs) := hch ▸ hspec.2.1
    obtain rfl : x₀ = x := head_eq_of_isSaturatedChain hc
    cases xs with
    | nil => exact absurd (eq_of_isSaturatedChain_singleton hc) hxy.ne
    | cons u rest =>
      have hc1 := isSaturatedChain_cons_cons.mp hc
      exact ⟨rest, hc, hta, hc1.1, hc1.2.le⟩

private lemma topAscAtom_eq_of_chain {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam) {r : List P}
    {x y u : P} {rest : List P} (hr : IsSaturatedChain ⊥ x r)
    (hc : IsSaturatedChain x y (x :: u :: rest))
    (hta : IsTopologicallyAscending lam r (x :: u :: rest)) :
    topAscAtom hTCL r x y = u := by
  have hc1 := isSaturatedChain_cons_cons.mp hc
  have hxy : x < y := hc1.1.lt.trans_le hc1.2.le
  dsimp only [topAscAtom]; rw [dite_eq_left (⟨hxy, hr⟩ : x < y ∧ IsSaturatedChain ⊥ x r)]
  have heq : ((isTCLLabeling_def lam).mp hTCL hxy hr).choose = x :: u :: rest :=
    (((isTCLLabeling_def lam).mp hTCL hxy hr).choose_spec.2.2.1 _ hc hta).symm
  simp only [heq, List.tail_cons, List.head?_cons, Option.getD_some]

private lemma isSaturatedChain_eq_triple_of_covBy {P : Type*} [PartialOrder P] {x a b : P}
    {rest : List P} (hab : a ⋖ b) (hc : IsSaturatedChain x b (x :: a :: rest)) :
    x :: a :: rest = [x, a, b] := by
  have hc1 := isSaturatedChain_cons_cons.mp hc
  cases rest with
  | nil => exact absurd (eq_of_isSaturatedChain_singleton hc1.2) hab.ne
  | cons b₀ bs =>
    have hc2 := isSaturatedChain_cons_cons.mp hc1.2
    rcases hc2.2.le.eq_or_lt with rfl | hlt
    · rw [tail_nil_of_isSaturatedChain_eq hc2.2]
    · exact absurd hlt (hab.2 hc2.1.lt)

private lemma topAscAtom_rfas_cond1_iff {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam) {x y a : P}
    {r : List P} (hxy : x < y) (hr : IsSaturatedChain ⊥ x r) (hxa : x ⋖ a) (hay : a < y) :
    let Omega := topAscAtom hTCL
    a = Omega r x y ↔ a = Omega r x (Omega (r ++ [a]) a y) := by
  intro Omega
  have hra := isSaturatedChain_append_covBy hr hxa
  obtain ⟨rest_b, hc_ay, hta_ay, hab, _⟩ := topAscAtom_spec hTCL hay hra
  constructor
  · intro heq; obtain ⟨rest_y, hc_xy, hta_xy, _, _⟩ := topAscAtom_spec hTCL hxy hr
    dsimp only [Omega] at heq; rw [← heq] at hc_xy hta_xy
    cases rest_y with
    | nil => exact absurd (eq_of_isSaturatedChain_singleton
        (isSaturatedChain_cons_cons.mp hc_xy).2) hay.ne
    | cons w ws =>
      rw [isTopologicallyAscending_cons_cons_cons] at hta_xy
      have huniq := ((isTCLLabeling_def lam).mp hTCL hay hra).choose_spec.2.2.1
      have heq_ch := (huniq _ (isSaturatedChain_cons_cons.mp hc_xy).2 hta_xy.2).trans
        (huniq _ hc_ay hta_ay).symm
      obtain rfl : w = Omega (r ++ [a]) a y := (List.cons.inj (List.cons.inj heq_ch).2).1
      exact (topAscAtom_eq_of_chain hTCL hr (isSaturatedChain_triple hxa hab)
        ((isTopologicallyAscending_cons_cons_cons lam r x a _ []).mpr
          ⟨hta_xy.1, (isTopologicallyAscending_pair lam (r ++ [a]) a _).mpr hab⟩)).symm
  · intro heq
    obtain ⟨rest_b', hc_xb, hta_xb, _, _⟩ := topAscAtom_spec hTCL (hxa.lt.trans hab.lt) hr
    dsimp only [Omega] at heq ⊢; rw [← heq] at hc_xb hta_xb
    rw [isSaturatedChain_eq_triple_of_covBy hab hc_xb,
      isTopologicallyAscending_cons_cons_cons] at hta_xb
    exact (topAscAtom_eq_of_chain hTCL hr (isSaturatedChain_cons_cons.mpr ⟨hxa, hc_ay⟩)
      ((isTopologicallyAscending_cons_cons_cons lam r x a _ rest_b).mpr
        ⟨hta_xb.1, hta_ay⟩)).symm

private lemma topAscAtom_rfas_cond2 {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [PartialOrder Λ] {lam : CELabeling P Λ} (hCC : IsCCLabeling lam) {x y a : P} {r : List P}
    (hxy : x < y) (hr : IsSaturatedChain ⊥ x r) (hxa : x ⋖ a) (hay : a < y)
    (_hne : a ≠ topAscAtom hCC.isTCLLabeling r x y) :
    let Omega := topAscAtom hCC.isTCLLabeling
    let b := Omega (r ++ [a]) a y
    ∃ (n : ℕ) (as : Fin (n + 1) → P) (bs : Fin n → P),
      as 0 = Omega r x y ∧ as (Fin.last n) = Omega r x b ∧
      (∀ i : Fin (n + 1), x ⋖ as i ∧ as i ≤ y) ∧
      ∀ k : Fin n,
        bs k = Omega (r ++ [as k.succ]) (as k.succ) y ∧ as k.castSucc = Omega r x (bs k) := by
  classical
  have hTCL := hCC.isTCLLabeling; let Omega := topAscAtom hTCL
  have := finite_isSaturatedChain x y
  let instFS : Fintype {c : List P // IsSaturatedChain x y c} := Fintype.ofFinite _
  let rank : {c : List P // IsSaturatedChain x y c} → ℕ := fun c ↦
    (@Finset.univ _ instFS).filter (fun c' ↦
      List.Lex (· < ·) (labelSeq lam r c'.1) (labelSeq lam r c.1)) |>.card
  let chainU : ∀ (u : P), x ⋖ u → u < y → {c : List P // IsSaturatedChain x y c} :=
    fun u hxu huy ↦ ⟨x :: ((isTCLLabeling_def lam).mp hTCL huy
      (isSaturatedChain_append_covBy hr hxu)).choose,
      isSaturatedChain_cons_covBy hxu ((isTCLLabeling_def lam).mp hTCL huy
        (isSaturatedChain_append_covBy hr hxu)).choose_spec.1⟩
  have hrank_lt : ∀ {c₁ c₂ : {c : List P // IsSaturatedChain x y c}},
      List.Lex (· < ·) (labelSeq lam r c₁.1) (labelSeq lam r c₂.1) → rank c₁ < rank c₂ := by
    intro c₁ c₂ hlex
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c' hc' ↦ ?_).mpr
      ⟨c₁, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instFS _, hlex⟩,
        fun hc₁ ↦ list_lex_irrefl _ (Finset.mem_filter.mp hc₁).2⟩)
    rw [Finset.mem_filter] at hc' ⊢
    exact ⟨@Finset.mem_univ _ instFS _, list_lex_trans hc'.2 hlex⟩
  have hstep_lex : ∀ {u : P} (hxu : x ⋖ u) (huy : u < y) (hu_ne : u ≠ Omega r x y),
      ∃ (u' : P) (hxu' : x ⋖ u') (hu'y : u' < y), u' = Omega r x (Omega (r ++ [u]) u y) ∧
        List.Lex (· < ·) (labelSeq lam r (chainU u' hxu' hu'y).1)
          (labelSeq lam r (chainU u hxu huy).1) := by
    intro u hxu huy hu_ne
    have hru := isSaturatedChain_append_covBy hr hxu; let v := Omega (r ++ [u]) u y
    obtain ⟨rest_v, hcv_sat, hta_v, huv, hvy⟩ := topAscAtom_spec hTCL huy hru
    have hc_u_eq : (chainU u hxu huy).1 = x :: u :: v :: rest_v := by
      dsimp only [chainU]
      have huniq := ((isTCLLabeling_def lam).mp hTCL huy hru).choose_spec.2.2.1
      rw [← huniq _ hcv_sat hta_v]
    have hxv : x < v := hxu.lt.trans huv.lt; let u' := Omega r x v
    obtain ⟨d_rest, hd, hd_ta, hxu', hu'v⟩ := topAscAtom_spec hTCL hxv hr
    have hu'y : u' < y := (hu'v.trans hvy).lt_of_ne fun heq ↦ hxu'.2 hxu.lt (heq ▸ huy)
    have hu'ne : u' ≠ u :=
      fun heq ↦ hu_ne ((topAscAtom_rfas_cond1_iff hTCL hxy hr hxu huy).mpr heq.symm)
    refine ⟨u', hxu', hu'y, rfl, ?_⟩
    have hd_ne : x :: u' :: d_rest ≠ [x, u, v] :=
      fun h ↦ hu'ne (List.cons.inj (List.cons.inj h).2).1
    have hd_spec := ((isTCLLabeling_def lam).mp hTCL hxv hr).choose_spec
    have hd_eq : x :: u' :: d_rest = ((isTCLLabeling_def lam).mp hTCL hxv hr).choose :=
      hd_spec.2.2.1 _ hd hd_ta
    have hd_lex : List.Lex (· < ·) (labelSeq lam r (x :: u' :: d_rest))
        (labelSeq lam r [x, u, v]) := by
      rw [hd_eq]; exact hd_spec.2.2.2 [x, u, v] (isSaturatedChain_triple hxu huv)
        (hd_eq ▸ hd_ne.symm)
    have hd_np := (((isCCLabeling_def lam).mp hCC).2 hxv hr _ _ hd
      (isSaturatedChain_triple hxu huv) hd_ne).2
    have hs_vy : IsSaturatedChain v y (v :: rest_v) := (isSaturatedChain_cons_cons.mp hcv_sat).2
    have hsp_lt : List.Lex (· < ·)
        (labelSeq lam r (chainSplice (x :: u' :: d_rest) (v :: rest_v)))
        (labelSeq lam r (chainU u hxu huy).1) := by
      have hsp_u : chainSplice [x, u, v] (v :: rest_v) = (chainU u hxu huy).1 := by
        rw [hc_u_eq]; simp [chainSplice_def]
      rw [← hsp_u, labelSeq_splice lam r hd hs_vy,
        labelSeq_splice lam r (isSaturatedChain_triple hxu huv) hs_vy]
      exact list_lex_append_right_of_not_prefix hd_lex hd_np _ _
    have hsub_sat : IsSaturatedChain u' y (chainSplice (u' :: d_rest) (v :: rest_v)) :=
      isSaturatedChain_splice (isSaturatedChain_cons_cons.mp hd).2 hs_vy
    have hsp_eq : chainSplice (x :: u' :: d_rest) (v :: rest_v) =
        x :: chainSplice (u' :: d_rest) (v :: rest_v) := by simp [chainSplice_def]
    have hru' := isSaturatedChain_append_covBy hr hxu'
    have hu'_spec := ((isTCLLabeling_def lam).mp hTCL hu'y hru').choose_spec
    by_cases hceq : ((isTCLLabeling_def lam).mp hTCL hu'y hru').choose =
        chainSplice (u' :: d_rest) (v :: rest_v)
    · have : (chainU u' hxu' hu'y).1 = chainSplice (x :: u' :: d_rest) (v :: rest_v) := by
        rw [hsp_eq, ← hceq]
      rwa [this]
    · rw [hsp_eq] at hsp_lt
      exact list_lex_trans (labelSeq_cons_lex hu'y hu'_spec.1 hsub_sat
        (hu'_spec.2.2.2 _ hsub_sat (Ne.symm hceq))) hsp_lt
  have hbuild : ∀ (N : ℕ) (u : P) (hxu : x ⋖ u) (huy : u < y),
      rank (chainU u hxu huy) = N →
      ∃ (n : ℕ) (as : Fin (n + 1) → P) (bs : Fin n → P),
        as 0 = Omega r x y ∧ as (Fin.last n) = u ∧
        (∀ i : Fin (n + 1), x ⋖ as i ∧ as i ≤ y) ∧
        ∀ k : Fin n,
          bs k = Omega (r ++ [as k.succ]) (as k.succ) y ∧
          as k.castSucc = Omega r x (bs k) := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u hxu huy hN
      by_cases hu_eq : u = Omega r x y
      · refine ⟨0, ![u], Fin.elim0, hu_eq, rfl, fun i ↦ ?_, fun k ↦ k.elim0⟩
        fin_cases i; exact ⟨hxu, huy.le⟩
      · obtain ⟨u', hxu', hu'y, hu'_eq, hlex⟩ := hstep_lex hxu huy hu_eq
        obtain ⟨n, as, bs, ha0, halast, has_p, hbs_p⟩ :=
          ih _ (hN ▸ hrank_lt hlex) u' hxu' hu'y rfl
        refine ⟨n + 1, fun i ↦ if hi : i.1 < n + 1 then as ⟨i.1, hi⟩ else u,
          fun k ↦ if hk : k.1 < n then bs ⟨k.1, hk⟩ else Omega (r ++ [u]) u y,
          by simp [ha0], by simp [Fin.last], fun i ↦ ?_, fun k ↦ ?_⟩
        · dsimp only; split_ifs with hi; exacts [has_p ⟨i.1, hi⟩, ⟨hxu, huy.le⟩]
        · dsimp only; by_cases hk : k.1 < n
          · have h1 : (k.succ : Fin (n + 2)).1 < n + 1 := by simp only [Fin.val_succ]; omega
            have h2 : (k.castSucc : Fin (n + 2)).1 < n + 1 := by
              simp only [Fin.val_castSucc]; omega
            simp only [hk, h1, h2, ↓reduceDIte]; exact hbs_p ⟨k.1, hk⟩
          · have hkn : k.1 = n := by omega
            have h1 : ¬ ((k.succ : Fin (n + 2)).1 < n + 1) := by simp [Fin.val_succ, hkn]
            have h2 : (k.castSucc : Fin (n + 2)).1 < n + 1 := by
              simp only [Fin.val_castSucc]; omega
            simp only [hk, h1, h2, ↓reduceDIte]
            have hc_last : (⟨k.castSucc.1, h2⟩ : Fin (n + 1)) = Fin.last n :=
              Fin.ext (by simp [Fin.val_castSucc, hkn, Fin.last])
            exact ⟨trivial, by rw [hc_last, halast, hu'_eq]⟩
  obtain ⟨_, _, _, hab, hby⟩ := topAscAtom_spec hTCL hay (isSaturatedChain_append_covBy hr hxa)
  obtain ⟨_, _, _, hxu₀, hu₀b⟩ := topAscAtom_spec hTCL (hxa.lt.trans hab.lt) hr
  have hu₀y : Omega r x (Omega (r ++ [a]) a y) < y :=
    (hu₀b.trans hby).lt_of_ne fun heq ↦ hxu₀.2 hxa.lt (heq.symm ▸ hay)
  exact hbuild _ _ hxu₀ hu₀y rfl

private lemma topAscAtom_isRFAS {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [PartialOrder Λ] {lam : CELabeling P Λ} (hCC : IsCCLabeling lam) :
    IsRFAS (topAscAtom hCC.isTCLLabeling) := by
  have hTCL := hCC.isTCLLabeling
  refine (isRFAS_def _).mpr ⟨fun x y r hxy hr ↦ ?_, fun x y r a hxy hr hxa hay ↦ ?_⟩
  · obtain ⟨_, _, _, h1, h2⟩ := topAscAtom_spec hTCL hxy hr; exact ⟨h1, h2⟩
  · exact ⟨topAscAtom_rfas_cond1_iff hTCL hxy hr hxa hay,
      topAscAtom_rfas_cond2 hCC hxy hr hxa hay⟩

private lemma firstAtomChain_eq_topAscChain {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)] [PartialOrder Λ]
    {lam : CELabeling P Λ} (hTCL : IsTCLLabeling lam) {x y : P} {r : List P}
    (hxy : x ≤ y) (hr : IsSaturatedChain ⊥ x r) :
    IsTopologicallyAscending lam r (firstAtomChain (topAscAtom hTCL) r x y) ∧
      IsSaturatedChain x y (firstAtomChain (topAscAtom hTCL) r x y) := by
  let Omega := topAscAtom hTCL
  suffices ∀ N (x : P) (r : List P), (Finset.Icc x y).card = N → x ≤ y →
      IsSaturatedChain ⊥ x r →
      IsTopologicallyAscending lam r (firstAtomChain Omega r x y) ∧
        IsSaturatedChain x y (firstAtomChain Omega r x y) from this _ x r rfl hxy hr
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x r hc hxy hr
    rcases hxy.eq_or_lt with rfl | hlt
    · rw [firstAtomChain_self]
      exact ⟨isTopologicallyAscending_singleton lam r x, isSaturatedChain_singleton.mpr rfl⟩
    · obtain ⟨rest, hsat, hta, hxa, hay⟩ := topAscAtom_spec hTCL hlt hr
      let a := Omega r x y
      have hsub : (Finset.Icc a y).card < N := by
        rw [← hc]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ Finset.mem_Icc.mpr
          ⟨hxa.lt.le.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩).mpr
          ⟨x, Finset.left_mem_Icc.mpr hlt.le, fun hx ↦ hxa.lt.not_ge (Finset.mem_Icc.mp hx).1⟩)
      obtain ⟨ih_ta, ih_sat⟩ :=
        ih _ hsub a (r ++ [a]) rfl hay (isSaturatedChain_append_covBy hr hxa)
      rw [firstAtomChain_eq_cons Omega r hxa.lt hay]
      cases rest with
      | nil =>
        have ha_eq : topAscAtom hTCL r x y = y :=
          eq_of_isSaturatedChain_singleton (isSaturatedChain_cons_cons.mp hsat).2
        have hta' : IsTopologicallyAscending lam r [x, y] := by rwa [ha_eq] at hta
        have hsat' : IsSaturatedChain x y [x, y] := by rwa [ha_eq] at hsat
        rw [show Omega r x y = y from ha_eq, firstAtomChain_self]; exact ⟨hta', hsat'⟩
      | cons b rest' =>
        have hsat_a := (isSaturatedChain_cons_cons.mp hsat).2
        have hay_lt : a < y := (isSaturatedChain_cons_cons.mp hsat_a).1.lt.trans_le
          (isSaturatedChain_cons_cons.mp hsat_a).2.le
        rw [isTopologicallyAscending_cons_cons_cons] at hta
        have huniq := ((isTCLLabeling_def lam).mp hTCL hay_lt
          (isSaturatedChain_append_covBy hr hxa)).choose_spec.2.2.1
        rw [(huniq _ ih_sat ih_ta).trans (huniq _ hsat_a hta.2).symm]
        exact ⟨(isTopologicallyAscending_cons_cons_cons lam r x a b rest').mpr hta, hsat⟩

/-- Every finite bounded poset admitting a TCL-labeling admits an LCRFAS
(`lem:TCL implies RFAS`). -/
theorem isTCLShellable_implies_admitsLCRFAS {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (hTCL : IsTCLShellable P) : AdmitsLCRFAS P := by
  have _ : Finite P := finite_of_bounded
  let _ := Classical.decEq P
  obtain ⟨_, _, lam₀, hlam₀⟩ := (isTCLShellable_def P).mp hTCL
  obtain ⟨lamN, hlamN, _⟩ := exists_nat_isTCLLabeling_of_isTCLLabeling hlam₀
  obtain ⟨t₀, Gamma₀, hcompat₀⟩ := exists_lexCompatible_of_celabeling lamN
  let lam' : CELabeling P ℕ := ccRelabel Gamma₀
  have hCC' : IsCCLabeling lam' := ccRelabel_isCCLabeling hlamN hcompat₀
  let Omega : FirstAtomChoice P := topAscAtom hCC'.isTCLLabeling
  have hOmega : IsRFAS Omega := topAscAtom_isRFAS hCC'
  obtain ⟨t, Gamma, hcompat⟩ := exists_lexCompatible_of_celabeling lam'
  refine (admitsLCRFAS_def P).mpr ⟨Omega, (isLCRFAS_def Omega).mpr ⟨hOmega, t, Gamma, ?_, ?_⟩⟩
  · refine (isRFASLinearExtension_def Omega Gamma).mpr fun i j hpre ↦ ?_
    by_cases hij : i = j; · exact hij.le
    · have hne : (Gamma i).1 ≠ (Gamma j).1 := fun h ↦ hij (Gamma.injective (Subtype.ext h))
      refine (hcompat.lt_of_lex (rfasPreorder_lex_lt_of_step hOmega (fun r u v w hr huv hvw hne ↦
        ?_) hpre hne)).le
      obtain ⟨hfc_ta, hfc_sat⟩ :=
        firstAtomChain_eq_topAscChain hCC'.isTCLLabeling (huv.lt.le.trans hvw.lt.le) hr
      have hfc_ne := firstAtomChain_ne_triple hOmega hr huv hvw hne
      have hspec := ((isTCLLabeling_def lam').mp hCC'.isTCLLabeling (huv.lt.trans hvw.lt)
        hr).choose_spec
      have hfc_eq := hspec.2.2.1 _ hfc_sat hfc_ta
      exact ⟨hfc_eq ▸ hspec.2.2.2 [u, v, w] (isSaturatedChain_triple huv hvw)
          (fun h ↦ hfc_ne (h.trans hfc_eq.symm).symm),
        (((isCCLabeling_def lam').mp hCC').2 (huv.lt.trans hvw.lt) hr _ _ hfc_sat
          (isSaturatedChain_triple huv hvw) hfc_ne).2⟩
  · intro i j k r x y y' z hij hjk hr hxy hyz hxy' hs₁ hs₂ hs₃
    obtain ⟨s₁, hs₁⟩ := hs₁; obtain ⟨s₂, hs₂⟩ := hs₂; obtain ⟨s₃, hs₃⟩ := hs₃
    rw [chainSplice_cons] at hs₁ hs₂ hs₃
    have hy'_top : y' < ⊤ :=
      lt_of_le_of_ne le_top fun heq ↦ hxy'.2 hxy.lt (hyz.lt.trans_le (heq ▸ le_top))
    obtain ⟨z', s₂', hy'z', hmj_eq⟩ := isSaturatedChain_of_prefix_pair (r := r) (Gamma j).2
      ⟨s₂, by rw [← hs₂, List.append_assoc]; rfl⟩ hy'_top
    have hryz : IsSaturatedChain ⊥ z (r ++ [y, z]) := by
      rw [show r ++ [y, z] = (r ++ [y]) ++ [z] by simp]
      exact isSaturatedChain_append_covBy (isSaturatedChain_append_covBy hr hxy) hyz
    obtain ⟨t₁, ht₁⟩ := labelSeq_prefix_of_between_of_tcl hcompat hryz hij.le hjk.le
      ⟨s₁, by rw [← hs₁, List.append_assoc]; rfl⟩ ⟨s₃, by rw [← hs₃, List.append_assoc]; rfl⟩
    obtain ⟨t₂, ht₂⟩ := labelSeq_prefix_of_prefix lam' (r₀ := [⊥]) (m := (Gamma j).1)
      (isSaturatedChain_append_covBy (isSaturatedChain_append_covBy hr hxy') hy'z').ne_nil
      ⟨s₂', by rw [hmj_eq]; simp [List.append_assoc]⟩
    have heq_seq : labelSeq lam' [⊥] (r ++ [y, z]) = labelSeq lam' [⊥] (r ++ [y', z']) := by
      simpa [show (labelSeq lam' [⊥] (r ++ [y, z])).length =
        (labelSeq lam' [⊥] (r ++ [y', z'])).length by simp [labelSeq_length]] using
        congrArg (List.take (labelSeq lam' [⊥] (r ++ [y, z])).length) (ht₁.trans ht₂.symm)
    have hl : ∀ a b, x ⋖ a → a ⋖ b → labelSeq lam' [⊥] (r ++ [a, b]) =
        labelSeq lam' [⊥] r ++ [lam' r x a, lam' (r ++ [a]) a b] := fun a b hxa hab ↦ by
      rw [show r ++ [a, b] = (r ++ [a]) ++ [b] by simp,
        labelSeq_bot_append_covBy lam' (isSaturatedChain_append_covBy hr hxa) hab,
        labelSeq_bot_append_covBy lam' hr hxa, List.append_assoc]; rfl
    rw [hl y z hxy hyz, hl y' z' hxy' hy'z', List.append_cancel_left_eq] at heq_seq
    have heq_snd : lam' (r ++ [y]) y z = lam' (r ++ [y']) y' z' :=
      (List.cons.inj (List.cons.inj heq_seq).2).1
    obtain ⟨i₁, hi₁_pre, hi₁_eq⟩ :=
      ccRelabel_exists_chain_eq Gamma₀ (isSaturatedChain_append_covBy hr hxy) hyz
    obtain ⟨i₂, hi₂_pre, hi₂_eq⟩ :=
      ccRelabel_exists_chain_eq Gamma₀ (isSaturatedChain_append_covBy hr hxy') hy'z'
    exact (eq_of_prefix_append_both (Fin.ext (hi₁_eq.symm.trans (heq_snd.trans hi₂_eq)) ▸
      hi₁_pre) hi₂_pre).symm

end TCLImpliesLCRFAS

/-! ### 3. `lem: RFAS has compatible labeling` (`L1287-1316`) -/

section LCRFASHasCompatible

private lemma firstAtomChain_prefix_second {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {r d : List P} {u w : P}
    (hr : IsSaturatedChain ⊥ u r) (huw : u < w) :
    r ++ [Omega r u w] <+: chainSplice (chainSplice r (firstAtomChain Omega r u w)) d := by
  obtain ⟨huv', hv'w⟩ := ((isRFAS_def Omega).mp hOmega).1 huw hr
  have hc_eq := firstAtomChain_eq_cons Omega r huv'.lt hv'w
  cases hf : firstAtomChain Omega (r ++ [Omega r u w]) (Omega r u w) w with
  | nil => exact absurd hf (firstAtomChain_ne_nil _ _ _ _)
  | cons a' as' =>
    have hhd := firstAtomChain_head? Omega (r ++ [Omega r u w]) (Omega r u w) w
    rw [hf, List.head?_cons, Option.some.injEq] at hhd; subst a'
    exact ⟨as' ++ d.tail, by rw [hc_eq, hf]; simp [chainSplice_def, List.append_assoc]⟩

private lemma gamma_firstAtomChain_lt_triple {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})
    (hGamma : IsRFASLinearExtension Omega Gamma) {r : List P} {u v w : P}
    (hr : IsSaturatedChain ⊥ u r) (huv : u ⋖ v) (hvw : v ⋖ w) (hne : v ≠ Omega r u w) :
    ∃ (d : List P)
      (hm_c : IsMaximalChain (chainSplice (chainSplice r (firstAtomChain Omega r u w)) d))
      (hm_v : IsMaximalChain (chainSplice (chainSplice r [u, v, w]) d)),
      Gamma.symm ⟨_, hm_c⟩ < Gamma.symm ⟨_, hm_v⟩ := by
  obtain ⟨d, hd⟩ := exists_isSaturatedChain_of_le_of_locallyFinite (a := w) (b := ⊤) le_top
  have huw := huv.lt.trans hvw.lt
  have hc := firstAtomChain_isSaturatedChain hOmega huw.le hr
  have hm_c : IsMaximalChain (chainSplice (chainSplice r (firstAtomChain Omega r u w)) d) :=
    isSaturatedChain_splice (isSaturatedChain_splice hr hc) hd
  have hm_v : IsMaximalChain (chainSplice (chainSplice r [u, v, w]) d) :=
    isSaturatedChain_splice (isSaturatedChain_splice hr (isSaturatedChain_triple huv hvw)) hd
  have hm_ne : chainSplice (chainSplice r (firstAtomChain Omega r u w)) d ≠
      chainSplice (chainSplice r [u, v, w]) d := fun heq ↦ hne.symm <| eq_of_prefix_append_both
    (firstAtomChain_prefix_second hOmega hr huw)
    (heq ▸ (⟨w :: d.tail, by simp [chainSplice_def, List.append_assoc]⟩ :
      r ++ [v] <+: chainSplice (chainSplice r [u, v, w]) d))
  refine ⟨d, hm_c, hm_v, ((isRFASLinearExtension_def Omega Gamma).mp hGamma ?_).lt_of_ne
    fun h ↦ hm_ne (congrArg Subtype.val (Gamma.symm.injective h))⟩
  simpa using exists_interval_path_to_firstAtomChain hOmega huw hr
    (isSaturatedChain_triple huv hvw) hd

private lemma ccRelabel_label_le_of_pseudoDescent {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})
    (hGamma : IsRFASLinearExtension Omega Gamma) {r : List P} {u v w : P}
    (hr : IsSaturatedChain ⊥ u r) (huv : u ⋖ v) (hvw : v ⋖ w) (hne : v ≠ Omega r u w) :
    ccRelabel Gamma r u (Omega r u w) ≤ ccRelabel Gamma r u v := by
  have hfin : Finite P := finite_of_bounded
  let v' := Omega r u w; have huw := huv.lt.trans hvw.lt
  obtain ⟨huv', hv'w⟩ := ((isRFAS_def Omega).mp hOmega).1 huw hr
  by_contra hgt; rw [not_le] at hgt
  let as := atomsByGamma Gamma r u
  have hv'_lt : as.idxOf v' < as.length :=
    List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr huv')
  have hv_lt : as.idxOf v < as.length :=
    List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr huv)
  have hv'_get : as[as.idxOf v'] = v' := List.getElem_idxOf hv'_lt
  have hv_get : as[as.idxOf v] = v := List.getElem_idxOf hv_lt
  have hne_idx : as.idxOf v' ≠ as.idxOf v := fun h ↦ hne.symm <| by
    have he := congrArg (as[·]?) h
    rwa [List.getElem?_eq_getElem hv'_lt, List.getElem?_eq_getElem hv_lt,
      hv'_get, hv_get, Option.some.injEq] at he
  rcases lt_or_gt_of_ne hne_idx with h12 | h21
  · obtain ⟨_, next, hnext_cov, hnext_pre, hnext_eq⟩ :=
      exists_chain_containing_root_with_label Gamma hr huv
    have hidx_lt : firstChainIdxWith Gamma r next < firstChainIdxWith Gamma r v' := lt_of_lt_of_le
      ((firstChainIdxWith_le_of_prefix Gamma hnext_pre).trans_lt hgt)
      (ccRelabel_le_firstChainIdx Gamma r u v')
    have hj₀_lt : as.idxOf next < as.length :=
      List.idxOf_lt_length_of_mem ((mem_atomsByGamma_iff Gamma hr).mpr hnext_cov)
    have hj₀_get : as[as.idxOf next] = next := List.getElem_idxOf hj₀_lt
    have hj₀_lt_v' : as.idxOf next < as.idxOf v' := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt'
      · have he : v' = next := by
          have h := congrArg (as[·]?) heq
          rwa [List.getElem?_eq_getElem hv'_lt, List.getElem?_eq_getElem hj₀_lt,
            hv'_get, hj₀_get, Option.some.injEq] at h
        rw [he] at hidx_lt; exact lt_irrefl _ hidx_lt
      · have hfc := firstChainIdxWith_getElem_lt Gamma hlt' hj₀_lt
        rw [hv'_get, hj₀_get] at hfc; exact hidx_lt.asymm hfc
    have heq_02 : ccRelabel Gamma r u as[as.idxOf next] =
        ccRelabel Gamma r u as[as.idxOf v] := by simpa [hj₀_get, hv_get] using hnext_eq
    have heq_01 := ccRelabel_eq_interval_of_eq Gamma hr hj₀_lt_v'.le h12.le hv_lt heq_02
    exact hgt.ne (hnext_eq.symm.trans (by convert heq_01; exacts [hj₀_get.symm, hv'_get.symm]))
  · obtain ⟨d, hm_c, hm_v, hic_iv⟩ :=
      gamma_firstAtomChain_lt_triple hOmega Gamma hGamma hr huv hvw hne
    have hpre_c : r ++ [v'] <+: chainSplice (chainSplice r (firstAtomChain Omega r u w)) d :=
      firstAtomChain_prefix_second hOmega hr huw
    have hpre_v : r ++ [v] <+: chainSplice (chainSplice r [u, v, w]) d :=
      ⟨w :: d.tail, by simp [chainSplice_def, List.append_assoc]⟩
    have hsame := ccRelabel_sandwich_eq Gamma hr hv'_lt h21
      (k := ⟨firstChainIdxWith Gamma r v, firstChainIdxWith_lt Gamma hr huv⟩)
      (l := Gamma.symm ⟨_, hm_v⟩)
      (by dsimp only; rw [← hv_get]; exact firstChainIdxWith_getElem_lt Gamma h21 hv'_lt)
      (by rw [hv'_get]; exact (firstChainIdxWith_le_of_prefix Gamma
          (by simpa using hpre_c)).trans_lt hic_iv)
      (by rw [hv_get]; exact firstChainIdxWith_prefix Gamma hr huv)
      (by rw [hv_get, Equiv.apply_symm_apply]; exact hpre_v)
    rw [hv'_get, hv_get] at hsame; exact hgt.ne hsame.symm

private lemma firstAtomChain_lex_lt_triple_of_isLCRFAS {P : Type*} [PartialOrder P]
    [BoundedOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] {Omega : FirstAtomChoice P}
    (hOmega : IsRFAS Omega) {t : ℕ} (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})
    (hGamma : IsRFASLinearExtension Omega Gamma)
    (hLC : ∀ ⦃i j k : Fin t⦄ ⦃r : List P⦄ ⦃x y y' z : P⦄,
      i < j → j < k → IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z → x ⋖ y' →
      (∃ s₁, chainSplice r (x :: y :: z :: s₁) = (Gamma i).1) →
      (∃ s₂, chainSplice r (x :: y' :: s₂) = (Gamma j).1) →
      (∃ s₃, chainSplice r (x :: y :: z :: s₃) = (Gamma k).1) → y' = y)
    {r : List P} {u v w : P} (hr : IsSaturatedChain ⊥ u r) (huv : u ⋖ v) (hvw : v ⋖ w)
    (hne : v ≠ Omega r u w) :
    List.Lex (· < ·) (labelSeq (ccRelabel Gamma) r (firstAtomChain Omega r u w))
      (labelSeq (ccRelabel Gamma) r [u, v, w]) := by
  classical
  have hfin : Finite P := finite_of_bounded
  let lam := ccRelabel Gamma; let v' := Omega r u w; have huw := huv.lt.trans hvw.lt
  obtain ⟨huv', hv'w⟩ := ((isRFAS_def Omega).mp hOmega).1 huw hr
  have hv'_lt_w : v' < w := hv'w.lt_of_ne fun heq ↦ huv'.2 huv.lt (heq.symm ▸ hvw.lt)
  have hr_v' := isSaturatedChain_append_covBy hr huv'
  have hr_v := isSaturatedChain_append_covBy hr huv
  let w' := Omega (r ++ [v']) v' w
  obtain ⟨hv'w', hw'w⟩ := ((isRFAS_def Omega).mp hOmega).1 hv'_lt_w hr_v'
  obtain ⟨suf_tl, hfc_eq⟩ : ∃ tl, firstAtomChain Omega r u w = u :: v' :: w' :: tl := by
    rw [firstAtomChain_eq_cons Omega r huv'.lt hv'w,
      firstAtomChain_eq_cons Omega (r ++ [v']) hv'w'.lt hw'w]
    cases hf : firstAtomChain Omega (r ++ [v'] ++ [w']) w' w with
    | nil => exact absurd hf (firstAtomChain_ne_nil _ _ _ _)
    | cons q qs =>
      have hhd := firstAtomChain_head? Omega (r ++ [v'] ++ [w']) w' w
      rw [hf, List.head?_cons, Option.some.injEq] at hhd; exact ⟨qs, by subst q; rfl⟩
  rw [hfc_eq, labelSeq_cons_cons, labelSeq_cons_cons, labelSeq_cons_cons lam r u v [w],
    labelSeq_cons_cons lam (r ++ [v]) v w [], labelSeq_singleton]
  have hle1 : lam r u v' ≤ lam r u v :=
    ccRelabel_label_le_of_pseudoDescent hOmega Gamma hGamma hr huv hvw hne
  rcases hle1.eq_or_lt with heq1 | hlt1
  · change List.Lex (· < ·) (lam r u v' :: lam (r ++ [v']) v' w' ::
        labelSeq lam (r ++ [v'] ++ [w']) (w' :: suf_tl)) [lam r u v, lam (r ++ [v]) v w]
    rw [heq1]; refine List.Lex.cons (List.Lex.rel ?_)
    have hne2 : lam (r ++ [v']) v' w' ≠ lam (r ++ [v]) v w := fun heq ↦ by
      obtain ⟨i₁, hi₁_pre, hi₁_eq⟩ := ccRelabel_exists_chain_eq Gamma hr_v' hv'w'
      obtain ⟨i₂, hi₂_pre, hi₂_eq⟩ := ccRelabel_exists_chain_eq Gamma hr_v hvw
      exact hne (eq_of_prefix_append_both (Fin.ext (hi₁_eq.symm.trans (heq.trans hi₂_eq)) ▸
        hi₁_pre) hi₂_pre).symm
    by_contra hnot
    have hlt2 := lt_of_le_of_ne (Nat.le_of_not_lt hnot) hne2.symm
    obtain ⟨d, hm_c, hm_v, hc_lt_mv⟩ :=
      gamma_firstAtomChain_lt_triple hOmega Gamma hGamma hr huv hvw hne
    have hm_c_pre : r ++ [v', w'] <+:
        chainSplice (chainSplice r (firstAtomChain Omega r u w)) d :=
      ⟨suf_tl ++ d.tail, by rw [hfc_eq]; simp [chainSplice_def, List.append_assoc]⟩
    have hm_v_pre : r ++ [v, w] <+: chainSplice (chainSplice r [u, v, w]) d :=
      ⟨d.tail, by simp [chainSplice_def, List.append_assoc]⟩
    let S_j : Finset (Fin t) := Finset.univ.filter fun q ↦ (r ++ [v', w']).isPrefixOf (Gamma q).1
    have hSj_ne : S_j.Nonempty := ⟨Gamma.symm ⟨_, hm_c⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, List.isPrefixOf_iff_prefix.mpr (by simpa using hm_c_pre)⟩⟩
    let j := S_j.min' hSj_ne
    have hj_pre : r ++ [v', w'] <+: (Gamma j).1 :=
      List.isPrefixOf_iff_prefix.mp (Finset.mem_filter.mp (Finset.min'_mem S_j hSj_ne)).2
    have hj_lt_mv : j < Gamma.symm ⟨_, hm_v⟩ := lt_of_le_of_lt (Finset.min'_le S_j _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.isPrefixOf_iff_prefix.mpr
        (by simpa using hm_c_pre)⟩)) hc_lt_mv
    have h_lt_j : lam (r ++ [v]) v w < j.1 := hlt2.trans_le
      ((ccRelabel_le_firstChainIdx Gamma (r ++ [v']) v' w').trans
        (firstChainIdxWith_le_of_prefix Gamma (by simpa [List.append_assoc] using hj_pre)))
    let h := lam (r ++ [v]) v w
    let S' : Finset (Fin t) := Finset.univ.filter fun q ↦ j < q ∧
      ∃ w_hat : P, v ⋖ w_hat ∧ r ++ [v, w_hat] <+: (Gamma q).1 ∧ lam (r ++ [v]) v w_hat = h
    have hS'_ne : S'.Nonempty := ⟨Gamma.symm ⟨_, hm_v⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj_lt_mv, w, hvw, by simpa using hm_v_pre, rfl⟩⟩
    let idx' := S'.min' hS'_ne
    obtain ⟨hj_idx', w_hat, hvw_hat, hidx'_pre, hidx'_lbl⟩ :=
      (Finset.mem_filter.mp (Finset.min'_mem S' hS'_ne)).2
    have hidx'_min : ∀ q : Fin t, j < q → q < idx' →
        ¬ ∃ w₀ : P, v ⋖ w₀ ∧ r ++ [v, w₀] <+: (Gamma q).1 ∧ lam (r ++ [v]) v w₀ = h :=
      fun q hjq hq_lt hq ↦ (Finset.min'_le S' q (Finset.mem_filter.mpr ⟨Finset.mem_univ q,
        hjq, hq⟩)).not_gt hq_lt
    let idx_first : Fin t := ⟨firstChainIdxWith Gamma (r ++ [v]) w_hat,
      firstChainIdxWith_lt Gamma hr_v hvw_hat⟩
    have hfirst_pre : r ++ [v, w_hat] <+: (Gamma idx_first).1 := by
      simpa [List.append_assoc] using firstChainIdxWith_prefix Gamma hr_v hvw_hat
    have hfirst_le : idx_first ≤ idx' := Fin.le_def.mpr
      (firstChainIdxWith_le_of_prefix Gamma (by simpa [List.append_assoc] using hidx'_pre))
    have hmk_spl : ∀ {q : Fin t} {a₀ b₀ : P}, r ++ [a₀, b₀] <+: (Gamma q).1 →
        ∃ s, chainSplice r (u :: a₀ :: b₀ :: s) = (Gamma q).1 := fun ⟨s, hs⟩ ↦
      ⟨s, by rw [chainSplice_cons, ← hs]; simp [List.append_assoc]⟩
    have hj_v' : r ++ [v'] <+: (Gamma j).1 :=
      let ⟨s, hs⟩ := hj_pre; ⟨w' :: s, by rw [← hs]; simp [List.append_assoc]⟩
    have hj_spl : ∃ s, chainSplice r (u :: v' :: s) = (Gamma j).1 :=
      let ⟨s, hs⟩ := hj_v'; ⟨s, by rw [chainSplice_cons, ← hs]; simp [List.append_assoc]⟩
    rcases hfirst_le.eq_or_lt with hfirst_eq | hfirst_lt
    · have h1 : firstChainIdxWith Gamma (r ++ [v]) w_hat = idx'.1 := congrArg Fin.val hfirst_eq
      obtain ⟨w_tilde, i', l', hvw_tilde, hi'_pre, hl'_pre, _, hi'_lt, hl'_lt, hsame_lbl⟩ :=
        exists_sandwich_of_ccRelabel_lt Gamma hr_v hvw_hat (by
          rw [h1]; change lam (r ++ [v]) v w_hat < ↑idx'
          rw [hidx'_lbl]; exact h_lt_j.trans hj_idx')
      have hi'_pre' : r ++ [v, w_tilde] <+: (Gamma i').1 := by
        simpa [List.append_assoc] using hi'_pre
      have hl'_pre' : r ++ [v, w_tilde] <+: (Gamma l').1 := by
        simpa [List.append_assoc] using hl'_pre
      have hi'_v : r ++ [v] <+: (Gamma i').1 :=
        let ⟨s, hs⟩ := hi'_pre'; ⟨w_tilde :: s, by rw [← hs]; simp [List.append_assoc]⟩
      have hi'_lt_j : i' < j := by
        rcases lt_trichotomy i' j with hlt | rfl | hgt
        · exact hlt
        · exact absurd (eq_of_prefix_append_both hi'_v hj_v') hne
        · exact absurd ⟨w_tilde, hvw_tilde, hi'_pre', hsame_lbl.trans hidx'_lbl⟩
            (hidx'_min i' hgt (Fin.lt_def.mpr (h1 ▸ hi'_lt)))
      exact hne.symm (hLC hi'_lt_j (hj_idx'.trans (Fin.lt_def.mpr (h1 ▸ hl'_lt))) hr huv
        hvw_tilde huv' (hmk_spl hi'_pre') hj_spl (hmk_spl hl'_pre'))
    · have hfirst_v : r ++ [v] <+: (Gamma idx_first).1 :=
        let ⟨s, hs⟩ := hfirst_pre; ⟨w_hat :: s, by rw [← hs]; simp [List.append_assoc]⟩
      have hfirst_lt_j : idx_first < j := by
        rcases lt_trichotomy idx_first j with hlt | heq | hgt
        · exact hlt
        · exact absurd (eq_of_prefix_append_both (heq ▸ hfirst_v) hj_v') hne
        · exact absurd ⟨w_hat, hvw_hat, hfirst_pre, hidx'_lbl⟩
            (hidx'_min idx_first hgt hfirst_lt)
      exact hne.symm (hLC hfirst_lt_j hj_idx' hr huv hvw_hat huv' (hmk_spl hfirst_pre)
        hj_spl (hmk_spl hidx'_pre))
  · exact List.Lex.rel hlt1

private lemma rfasPreorder_lex_lt_of_isLCRFAS {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})
    (hGamma : IsRFASLinearExtension Omega Gamma)
    (hLC : ∀ ⦃i j k : Fin t⦄ ⦃r : List P⦄ ⦃x y y' z : P⦄,
      i < j → j < k → IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z → x ⋖ y' →
      (∃ s₁, chainSplice r (x :: y :: z :: s₁) = (Gamma i).1) →
      (∃ s₂, chainSplice r (x :: y' :: s₂) = (Gamma j).1) →
      (∃ s₃, chainSplice r (x :: y :: z :: s₃) = (Gamma k).1) → y' = y) :
    ∀ {m₁ m₂ : List P}, RFASPreorder Omega m₁ m₂ → m₁ ≠ m₂ →
      List.Lex (· < ·) (labelSeq (ccRelabel Gamma) [⊥] m₁)
        (labelSeq (ccRelabel Gamma) [⊥] m₂) := by
  intro m₁ m₂ hpre hne
  have hfin : Finite P := finite_of_bounded
  exact rfasPreorder_lex_lt_of_step hOmega (fun r u v w hr huv hvw hne' ↦
    ⟨firstAtomChain_lex_lt_triple_of_isLCRFAS hOmega Gamma hGamma hLC hr huv hvw hne',
      (ccRelabel_labelSeq_ne_and_not_prefix Gamma (huv.lt.trans hvw.lt) hr _ _
        (firstAtomChain_isSaturatedChain hOmega (huv.lt.le.trans hvw.lt.le) hr)
        (isSaturatedChain_triple huv hvw) (firstAtomChain_ne_triple hOmega hr huv hvw hne')).2⟩)
    hpre hne

/-- If `Omega` is an LCRFAS witnessed by linear extension `Gamma`, then `ccRelabel Gamma` is
compatible with `Omega`. -/
theorem isCompatibleRFAS_ccRelabel_of_isLCRFAS {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hOmega : IsRFAS Omega) {t : ℕ}
    (Gamma : Fin t ≃ {m : List P // IsMaximalChain m})
    (hGamma : IsRFASLinearExtension Omega Gamma)
    (hLC : ∀ ⦃i j k : Fin t⦄ ⦃r : List P⦄ ⦃x y y' z : P⦄,
      i < j → j < k → IsSaturatedChain ⊥ x r → x ⋖ y → y ⋖ z → x ⋖ y' →
      (∃ s₁, chainSplice r (x :: y :: z :: s₁) = (Gamma i).1) →
      (∃ s₂, chainSplice r (x :: y' :: s₂) = (Gamma j).1) →
      (∃ s₃, chainSplice r (x :: y :: z :: s₃) = (Gamma k).1) → y' = y) :
    IsCompatibleRFAS (ccRelabel Gamma) Omega := by
  have hfin : Finite P := finite_of_bounded; let lam := ccRelabel Gamma
  refine (isCompatibleRFAS_def lam Omega).mpr fun x y r hxy hr ↦ ?_
  let c := firstAtomChain Omega r x y
  have hc : IsSaturatedChain x y c := firstAtomChain_isSaturatedChain hOmega hxy.le hr
  refine ⟨c, hc, firstAtomChain_mem_second hOmega hxy hr, fun c' hc' hne ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_isSaturatedChain_of_le_of_locallyFinite (a := y) (b := ⊤) le_top
  have hm_ne : chainSplice (chainSplice r c) d ≠ chainSplice (chainSplice r c') d := by
    intro heq
    simp only [chainSplice_def, List.append_cancel_right_eq, List.append_cancel_left_eq] at heq
    cases hcf : c with
    | nil => exact absurd hcf hc.ne_nil
    | cons u _ => cases hcf' : c' with
      | nil => exact absurd hcf' hc'.ne_nil
      | cons v _ =>
        obtain rfl := head_eq_of_isSaturatedChain (hcf ▸ hc)
        obtain rfl := head_eq_of_isSaturatedChain (hcf' ▸ hc')
        exact hne (by simpa [hcf, hcf'] using heq.symm)
  have hlex_m := rfasPreorder_lex_lt_of_isLCRFAS hOmega Gamma hGamma hLC
    (exists_interval_path_to_firstAtomChain hOmega hxy hr hc' hd) hm_ne
  rw [labelSeq_splice lam [⊥] (isSaturatedChain_splice hr hc) hd,
    labelSeq_splice lam [⊥] (isSaturatedChain_splice hr hc') hd,
    labelSeq_splice lam [⊥] hr hc, labelSeq_splice lam [⊥] hr hc', bot_tail_eq hr] at hlex_m
  simp only [List.append_assoc] at hlex_m
  have hlex_s := list_lex_of_append_left hlex_m
  obtain ⟨hne_l, hnp_l⟩ := ccRelabel_labelSeq_ne_and_not_prefix Gamma hxy hr c' c hc' hc hne
  rcases list_lex_trichotomy (labelSeq lam r c) (labelSeq lam r c') with hlt | heq | hgt
  · exact hlt
  · exact absurd heq.symm hne_l
  · exact absurd (list_lex_append_right_of_not_prefix hgt hnp_l _ _) (list_lex_asymm hlex_s)

/-- Every LCRFAS admits a compatible `ℕ`-valued CE-labeling (`lem: RFAS has compatible labeling`).
-/
theorem isLCRFAS_implies_exists_compatible {P : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {Omega : FirstAtomChoice P} (hLCRFAS : IsLCRFAS Omega) :
    ∃ lam : CELabeling P ℕ, IsCompatibleRFAS lam Omega := by
  let _ := Classical.decEq P
  obtain ⟨hOmega, _, Gamma, hGamma, hLC⟩ := (isLCRFAS_def Omega).mp hLCRFAS
  exact ⟨ccRelabel Gamma, isCompatibleRFAS_ccRelabel_of_isLCRFAS hOmega Gamma hGamma hLC⟩

end LCRFASHasCompatible

/-! ### 4. Compatibility implies TCL (`rmk:only need compatible with RFAS to get TCL`) -/

section CompatibilityAndMainIff

private lemma firstAtomChain_eq_of_isCompatibleRFAS {P Λ : Type*} [PartialOrder P]
    [BoundedOrder P] [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    [PartialOrder Λ] {Omega : FirstAtomChoice P} {lam : CELabeling P Λ}
    (hOmega : IsRFAS Omega) (hcompat : IsCompatibleRFAS lam Omega) :
    ∀ {x y : P} {r : List P}, x < y → IsSaturatedChain ⊥ x r →
      IsSaturatedChain x y (firstAtomChain Omega r x y) ∧
        ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ firstAtomChain Omega r x y →
          List.Lex (· < ·) (labelSeq lam r (firstAtomChain Omega r x y)) (labelSeq lam r c') := by
  suffices ∀ N (x y : P) (r : List P), (Finset.Icc x y).card = N → x < y →
      IsSaturatedChain ⊥ x r →
      IsSaturatedChain x y (firstAtomChain Omega r x y) ∧
        ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ firstAtomChain Omega r x y →
          List.Lex (· < ·) (labelSeq lam r (firstAtomChain Omega r x y)) (labelSeq lam r c') from
    fun {x y r} hxy hr ↦ this _ x y r rfl hxy hr
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x y r hc hxy hr
    obtain ⟨c, hc_sat, ha_mem, hc_lex⟩ := (isCompatibleRFAS_def lam Omega).mp hcompat hxy hr
    obtain ⟨hxa, hay⟩ := ((isRFAS_def Omega).mp hOmega).1 hxy hr
    have hc_head_snd : ∃ rest, c = x :: Omega r x y :: rest := by
      cases hc_eq0 : c with
      | nil => exact absurd hc_eq0 hc_sat.ne_nil
      | cons x₀ xs =>
        have hc_sat' : IsSaturatedChain x y (x₀ :: xs) := hc_eq0 ▸ hc_sat
        obtain rfl : x₀ = x := head_eq_of_isSaturatedChain hc_sat'
        cases xs with
        | nil => exact absurd (eq_of_isSaturatedChain_singleton hc_sat') hxy.ne
        | cons a₁ rest =>
          have h1 := isSaturatedChain_cons_cons.mp hc_sat'
          rcases List.mem_cons.mp (hc_eq0 ▸ ha_mem) with ha' | ha'
          · exact absurd ha'.symm hxa.ne
          · rcases List.mem_cons.mp ha' with ha'' | ha''
            · exact ⟨rest, by rw [ha'']⟩
            · exact absurd ((List.pairwise_cons.mp (sat_pairwise h1.2)).1 _ ha'') (hxa.2 h1.1.lt)
    obtain ⟨rest, hc_eq⟩ := hc_head_snd
    have hc_fc : c = firstAtomChain Omega r x y := by
      rw [firstAtomChain_eq_cons Omega r hxa.lt hay]
      rcases hay.eq_or_lt with hay_eq | hay_lt
      · have hrest := tail_nil_of_isSaturatedChain_eq
          (hay_eq ▸ (isSaturatedChain_cons_cons.mp (hc_eq ▸ hc_sat)).2)
        rw [hc_eq, hrest, hay_eq, firstAtomChain_self]
      · have hsub : (Finset.Icc (Omega r x y) y).card < N := by
          rw [← hc]
          exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ Finset.mem_Icc.mpr
            ⟨hxa.lt.le.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩).mpr
            ⟨x, Finset.left_mem_Icc.mpr hxy.le, fun hx ↦ hxa.lt.not_ge (Finset.mem_Icc.mp hx).1⟩)
        obtain ⟨hfc_a, hlex_a⟩ := ih _ hsub (Omega r x y) y (r ++ [Omega r x y]) rfl hay_lt
          (isSaturatedChain_append_covBy hr hxa)
        have hrest_sat : IsSaturatedChain (Omega r x y) y (Omega r x y :: rest) :=
          (isSaturatedChain_cons_cons.mp (hc_eq ▸ hc_sat)).2
        have htail_eq : Omega r x y :: rest =
            firstAtomChain Omega (r ++ [Omega r x y]) (Omega r x y) y := by
          by_contra hne
          have hlt_c := hc_lex _ (isSaturatedChain_cons_covBy hxa hfc_a)
            fun h ↦ hne (List.cons.inj (hc_eq ▸ h)).2.symm
          have hcons_lt :=
            hc_eq ▸ labelSeq_cons_lex hay_lt hfc_a hrest_sat (hlex_a _ hrest_sat hne)
          exact list_lex_asymm hlt_c hcons_lt
        rw [hc_eq, htail_eq]
    exact ⟨hc_fc ▸ hc_sat, fun c' hc' hne ↦ hc_fc ▸ hc_lex c' hc' (hc_fc.symm ▸ hne)⟩

private lemma isTopologicallyAscending_iff_forall_triples {P Λ : Type*} [PartialOrder P]
    [BoundedOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)] [LT Λ]
    {lam : CELabeling P Λ} :
    ∀ {x y : P} {r m : List P}, IsSaturatedChain ⊥ x r → IsSaturatedChain x y m →
      (IsTopologicallyAscending lam r m ↔
        ∀ (pre suf : List P) (u v w : P), m = pre ++ u :: v :: w :: suf →
          IsTopologicalAscent lam (chainSplice r (chainDown m u)) u v w) := by
  intro x y r m hr hm
  induction m generalizing x r with
  | nil => exact absurd rfl hm.ne_nil
  | cons a l ih =>
    obtain rfl : a = x := head_eq_of_isSaturatedChain hm
    cases l with
    | nil =>
      exact ⟨fun _ _ _ _ _ _ heq ↦ by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons, List.length_nil] at this; omega,
        fun _ ↦ isTopologicallyAscending_singleton lam r a⟩
    | cons b l' =>
      have hm1 := isSaturatedChain_cons_cons.mp hm
      cases l' with
      | nil =>
        exact ⟨fun _ _ _ _ _ _ heq ↦ by
          have := congrArg List.length heq
          simp only [List.length_append, List.length_cons, List.length_nil] at this; omega,
          fun _ ↦ (isTopologicallyAscending_pair lam r a b).mpr hm1.1⟩
      | cons c cs =>
        rw [isTopologicallyAscending_cons_cons_cons,
          ih (isSaturatedChain_append_covBy hr hm1.1) hm1.2]
        have hsp_step : ∀ u ∈ b :: c :: cs,
            chainSplice r (chainDown (a :: b :: c :: cs) u) =
              chainSplice (r ++ [b]) (chainDown (b :: c :: cs) u) := by
          intro u hmem_u
          have hdown_cons :
              chainDown (a :: b :: c :: cs) u = a :: chainDown (b :: c :: cs) u := by
            simp only [chainDown_def, List.filter_cons, decide_eq_true
              (hm1.1.lt.le.trans (mem_Icc_of_isSaturatedChain hm1.2 hmem_u).1), ↓reduceIte]
          have hdown_head := (chainDown_and_chainUp_of_mem hm1.2 hmem_u).1.2.1
          rw [hdown_cons, chainSplice_def, List.tail_cons]
          cases hd : chainDown (b :: c :: cs) u with
          | nil => simp [hd] at hdown_head
          | cons q qs =>
            rw [hd, List.head?_cons, Option.some.injEq] at hdown_head; subst q
            simp [chainSplice_def, List.append_assoc]
        have hdown0 : chainDown (a :: b :: c :: cs) a = [a] := by
          simpa using sat_chainDown_pre (pre := []) (by simpa using hm)
        constructor
        · rintro ⟨hasc, htail⟩ pre suf u v w heq
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; rwa [hdown0, chainSplice_singleton_right]
          | cons _ ps =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨rfl, htail_eq⟩ := heq
            rw [hsp_step u (by rw [htail_eq]; simp)]; exact htail ps suf u v w htail_eq
        · intro h; refine ⟨?_, fun pre suf u v w heq ↦ ?_⟩
          · have h0 := h [] cs a b c rfl; rwa [hdown0, chainSplice_singleton_right] at h0
          · have h1 := h (a :: pre) suf u v w (by simp [heq])
            rwa [hsp_step u (by rw [heq]; simp)] at h1

/-- Every relative pseudo descent with respect to an RFAS `Omega` is a topological descent with
respect to any compatible CE-labeling `lam` (`rmk:only need compatible with RFAS to get TCL`). -/
theorem isTopologicalDescent_of_isPseudoDescentIn {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)] [PartialOrder Λ]
    {Omega : FirstAtomChoice P} {lam : CELabeling P Λ} (hOmega : IsRFAS Omega)
    (hcompat : IsCompatibleRFAS lam Omega) {x y u v w : P} {r m : List P}
    (hr : IsSaturatedChain ⊥ x r) (hm : IsSaturatedChain x y m)
    (hpd : IsPseudoDescentIn Omega r m u v w) :
    IsTopologicalDescent lam (chainSplice r (chainDown m u)) u v w := by
  obtain ⟨⟨pre, suf, hm_eq⟩, huv, hvw, hne⟩ := (isPseudoDescentIn_def Omega r m u v w).mp hpd
  have hu_mem : u ∈ m := by rw [hm_eq]; simp
  have hr_u : IsSaturatedChain ⊥ u (chainSplice r (chainDown m u)) :=
    isSaturatedChain_splice hr (chainDown_and_chainUp_of_mem hm hu_mem).1
  refine (isTopologicalDescent_def lam _ u v w).mpr ⟨hr_u, huv, hvw, fun hasc ↦ ?_⟩
  let r_u := chainSplice r (chainDown m u)
  obtain ⟨hfc_sat, hfc_lex⟩ := firstAtomChain_eq_of_isCompatibleRFAS hOmega hcompat
    (huv.lt.trans hvw.lt) hr_u
  have hfc_ne := firstAtomChain_ne_triple hOmega hr_u huv hvw hne
  have hlex2 := ((isTopologicalAscent_def lam r_u u v w).mp hasc).2.2.2 _ hfc_sat hfc_ne
  rw [← labelSeq_singleton lam (r_u ++ [v] ++ [w]) w,
    ← labelSeq_cons_cons lam (r_u ++ [v]), ← labelSeq_cons_cons lam r_u] at hlex2
  exact list_lex_asymm (hfc_lex [u, v, w] (isSaturatedChain_triple huv hvw) hfc_ne.symm) hlex2

/-- Every CE-labeling compatible with an RFAS is a TCL-labeling
(`rmk:only need compatible with RFAS to get TCL`). -/
theorem isTCLLabeling_of_isRFAS_of_isCompatibleRFAS {P Λ : Type*} [PartialOrder P]
    [BoundedOrder P] [LocallyFiniteOrder P] [PartialOrder Λ] {Omega : FirstAtomChoice P}
    {lam : CELabeling P Λ} (hOmega : IsRFAS Omega) (hcompat : IsCompatibleRFAS lam Omega) :
    IsTCLLabeling lam := by
  let _ := Classical.decRel ((· ≤ ·) : P → P → Prop)
  refine (isTCLLabeling_def lam).mpr fun x y r hxy hr ↦ ?_
  let c := firstAtomChain Omega r x y
  obtain ⟨hc, hlex⟩ := firstAtomChain_eq_of_isCompatibleRFAS hOmega hcompat hxy hr
  have hta : IsTopologicallyAscending lam r c := by
    refine (isTopologicallyAscending_iff_forall_triples hr hc).mpr fun pre suf u v w heq ↦ ?_
    have h1 := (List.isChain_append.mp (heq ▸ hc).1).2.1
    have huv : u ⋖ v := (List.isChain_cons_cons.mp h1).1
    have hvw : v ⋖ w := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h1).2).1
    have hveq : v = Omega (chainSplice r (chainDown c u)) u w := by
      by_contra hne
      exact firstAtomChain_no_pseudoDescentIn hOmega hxy.le hr
        ((isPseudoDescentIn_def Omega r c u v w).mpr ⟨⟨pre, suf, heq⟩, huv, hvw, hne⟩)
    have hu_mem : u ∈ c := by dsimp only [c]; rw [heq]; simp
    let r_u := chainSplice r (chainDown c u)
    have hr_u : IsSaturatedChain ⊥ u r_u :=
      isSaturatedChain_splice hr (chainDown_and_chainUp_of_mem hc hu_mem).1
    have hfc_uw : firstAtomChain Omega r_u u w = [u, v, w] := by
      have hfst : firstAtomChain Omega r_u u w = u :: firstAtomChain Omega (r_u ++ [v]) v w := by
        rw [firstAtomChain_eq_cons Omega r_u (hveq ▸ huv.lt) (hveq ▸ hvw.lt.le), ← hveq]
      obtain ⟨hvw_a, hw_le⟩ := ((isRFAS_def Omega).mp hOmega).1 hvw.lt
        (isSaturatedChain_append_covBy hr_u huv)
      have hvw_eq : Omega (r_u ++ [v]) v w = w :=
        hw_le.eq_or_lt.resolve_right fun hlt ↦ hvw.2 hvw_a.lt hlt
      rw [hfst, firstAtomChain_eq_cons Omega (r_u ++ [v]) (hvw_eq ▸ hvw_a.lt)
        (hvw_eq ▸ hw_le), hvw_eq, firstAtomChain_self]
    have hlex_uw := (firstAtomChain_eq_of_isCompatibleRFAS hOmega hcompat
      (huv.lt.trans hvw.lt) hr_u).2
    rw [hfc_uw] at hlex_uw
    refine (isTopologicalAscent_def lam r_u u v w).mpr ⟨hr_u, huv, hvw, fun c' hc' hne' ↦ ?_⟩
    simpa [labelSeq_cons_cons, labelSeq_singleton] using hlex_uw c' hc' hne'
  refine ⟨c, hc, hta, fun c' hc' hta' ↦ ?_, hlex⟩
  by_contra hne
  obtain ⟨u, v, w, hpd⟩ := exists_pseudoDescentIn_of_ne_firstAtomChain hOmega hr hc' hne
  have hdesc := isTopologicalDescent_of_isPseudoDescentIn hOmega hcompat hr hc' hpd
  obtain ⟨⟨pre, suf, heq⟩, _⟩ := (isPseudoDescentIn_def Omega r c' u v w).mp hpd
  exact ((isTopologicalDescent_def lam _ u v w).mp hdesc).2.2.2
    (((isTopologicallyAscending_iff_forall_triples hr hc').mp hta') pre suf u v w heq)

/-- A finite bounded poset `P` is TCL-shellable if and only if it admits an LCRFAS
(`thm: tcl iff RFAS`). -/
theorem isTCLShellable_iff_admitsLCRFAS (P : Type*) [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)] :
    IsTCLShellable P ↔ AdmitsLCRFAS P := by
  have _ : Finite P := finite_of_bounded
  refine ⟨isTCLShellable_implies_admitsLCRFAS, fun hLCRFAS ↦ ?_⟩
  obtain ⟨Omega, hO⟩ := (admitsLCRFAS_def P).mp hLCRFAS
  obtain ⟨lam, hcompat⟩ := isLCRFAS_implies_exists_compatible hO
  exact (isTCLShellable_def P).mpr ⟨ℕ, inferInstance, lam,
    isTCLLabeling_of_isRFAS_of_isCompatibleRFAS ((isLCRFAS_def Omega).mp hO).1 hcompat⟩

/-- A finite bounded poset `P` is CC-shellable if and only if it admits an LCRFAS. -/
theorem isCCShellable_iff_admitsLCRFAS (P : Type*) [PartialOrder P] [BoundedOrder P]
    [LocallyFiniteOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)] :
    IsCCShellable P ↔ AdmitsLCRFAS P := by
  have _ : Finite P := finite_of_bounded
  exact (isTCLShellable_iff_isCCShellable P).symm.trans (isTCLShellable_iff_admitsLCRFAS P)

end CompatibilityAndMainIff

/-! ### 5. Counterexample `ex:RFAS not LCRFAS` (`fig:RFAS not LCRFAS`, `L1338-1445`) -/

section CounterexampleP15

/-- Fifteen-element poset of `ex:RFAS not LCRFAS` (`fig:RFAS not LCRFAS`), indexed as
`0=zh, 1=a, 2=b, 3=c, 4=d, 5=e, 6=f, 7=g, 8=h, 9=i, 10=r, 11=k, 12=n, 13=j, 14=oneh`. -/
structure P_15 where
  /-- Underlying `Fin 15` index. -/
  val : Fin 15
  deriving DecidableEq

instance : Fintype P_15 :=
  Fintype.ofEquiv (Fin 15) ⟨P_15.mk, P_15.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- Rank function on `P_15`. -/
@[expose] def p15Rank (x : P_15) : ℕ :=
  match x.val.1 with
  | 0 => 0
  | 1 | 2 | 3 => 1
  | 4 | 5 | 6 | 7 | 8 | 9 => 2
  | 10 | 11 | 12 | 13 => 3
  | _ => 4

/-- Upward cover list in `P_15` (`fig:RFAS not LCRFAS`). -/
@[expose] def p15Cov (x : P_15) : List P_15 :=
  match x.val.1 with
  | 0 => [⟨1⟩, ⟨2⟩, ⟨3⟩]
  | 1 => [⟨4⟩, ⟨5⟩, ⟨8⟩] | 2 => [⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨9⟩] | 3 => [⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩]
  | 4 => [⟨10⟩, ⟨11⟩, ⟨13⟩] | 5 => [⟨11⟩, ⟨12⟩] | 6 => [⟨10⟩, ⟨11⟩] | 7 => [⟨11⟩]
  | 8 => [⟨11⟩, ⟨12⟩, ⟨13⟩] | 9 => [⟨11⟩, ⟨13⟩]
  | 10 | 11 | 12 | 13 => [⟨14⟩]
  | _ => []

private lemma p15_cov_rank {x y : P_15} (h : y ∈ p15Cov x) : p15Rank y = p15Rank x + 1 :=
  (by decide : ∀ i j : Fin 15, (⟨j⟩ : P_15) ∈ p15Cov ⟨i⟩ →
    p15Rank ⟨j⟩ = p15Rank ⟨i⟩ + 1) x.val y.val h

/-- Strict order decision on `P_15`. -/
@[expose] def p15LtB (x y : P_15) : Bool :=
  decide (p15Rank x + 2 ≤ p15Rank y) || decide (y ∈ p15Cov x)

/-- Order decision on `P_15`. -/
@[expose] def p15LeB (x y : P_15) : Bool := decide (x = y) || p15LtB x y

private lemma p15LtB_rank {x y : P_15} (h : p15LtB x y = true) : p15Rank x < p15Rank y := by
  simp only [p15LtB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h; · omega
  · have := p15_cov_rank h; omega

instance : PartialOrder P_15 where
  le x y := x = y ∨ p15LtB x y = true
  lt x y := p15LtB x y = true
  le_refl _ := Or.inl rfl
  le_trans x y z h₁ h₂ := by
    rcases h₁ with rfl | h₁; · exact h₂
    rcases h₂ with rfl | h₂; · exact Or.inr h₁
    exact Or.inr (by
      have := p15LtB_rank h₁; have := p15LtB_rank h₂
      simp only [p15LtB, Bool.or_eq_true, decide_eq_true_eq]; left; omega)
  lt_iff_le_not_ge x y := ⟨fun h ↦ ⟨Or.inr h, by
    have := p15LtB_rank h; rintro (rfl | hge); · omega
    exact absurd (p15LtB_rank hge) (by omega)⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.resolve_left fun h ↦ h₂ (Or.inl h.symm)⟩
  le_antisymm x y h₁ h₂ := by
    rcases h₁ with rfl | h₁; · rfl
    rcases h₂ with rfl | h₂; · rfl
    exact absurd (p15LtB_rank h₂) (by have := p15LtB_rank h₁; omega)

instance : DecidableRel ((· ≤ ·) : P_15 → P_15 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ p15LtB x y = true))

instance : DecidableLT P_15 :=
  fun x y ↦ inferInstanceAs (Decidable (p15LtB x y = true))

private lemma p15LeB_iff {x y : P_15} : p15LeB x y = true ↔ x ≤ y := by simp [p15LeB, LE.le]

instance : BoundedOrder P_15 where
  bot := ⟨0⟩
  top := ⟨14⟩
  bot_le x := by
    rcases x with ⟨x⟩; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr (by decide)
  le_top x := by
    rcases x with ⟨x⟩; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr (by decide)

instance : LocallyFiniteOrder P_15 :=
  LocallyFiniteOrder.ofIcc P_15 (fun a b ↦ Finset.univ.filter fun z ↦ a ≤ z ∧ z ≤ b)
    (fun _ _ _ ↦ by simp)

private lemma p15_covBy_iff (x y : P_15) : x ⋖ y ↔ y ∈ p15Cov x := by
  have hwit : ∀ i j : Fin 15, p15LtB ⟨i⟩ ⟨j⟩ = true →
      ∃ z ∈ p15Cov ⟨i⟩, p15LeB z ⟨j⟩ = true := by decide
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  constructor
  · rintro ⟨hxy, hmid⟩; obtain ⟨z, hz, hzy⟩ := hwit x y hxy
    rcases eq_or_lt_of_le (p15LeB_iff.mp hzy) with rfl | hltz; · exact hz
    · exact absurd hltz (hmid (by simp [LT.lt, p15LtB, hz]))
  · intro hy; refine ⟨by simp [LT.lt, p15LtB, hy], fun ⟨w⟩ hxw hwy ↦ ?_⟩
    obtain ⟨z, hz, hzw⟩ := hwit x w hxw
    have := p15_cov_rank hy; have := p15_cov_rank hz
    have := p15LtB_rank (lt_of_le_of_lt (p15LeB_iff.mp hzw) hwy); omega

private lemma p15_bot_eq : (⊥ : P_15) = ⟨0⟩ := rfl

private lemma p15_sat_length {x y : P_15} {c : List P_15} (hc : IsSaturatedChain x y c) :
    c.length = p15Rank y - p15Rank x + 1 := by
  induction c generalizing x with
  | nil => exact absurd rfl hc.ne_nil
  | cons a rest ih =>
    obtain rfl : a = x := head_eq_of_isSaturatedChain hc
    cases rest with
    | nil => obtain rfl : a = y := eq_of_isSaturatedChain_singleton hc; simp
    | cons b bs =>
      have h1 := isSaturatedChain_cons_cons.mp hc
      have hr_cov := p15_cov_rank ((p15_covBy_iff a b).mp h1.1)
      have hr_le : p15Rank b ≤ p15Rank y :=
        h1.2.le.elim (· ▸ le_rfl) (Nat.le_of_lt ∘ p15LtB_rank)
      have hih := ih h1.2; simp only [List.length_cons] at hih ⊢; omega

/-- Leftmost atom of `[x, y]` in `fig:RFAS not LCRFAS`. -/
@[expose] def p15LeftmostAtom (x y : P_15) : P_15 :=
  ((p15Cov x).find? (fun z ↦ p15LeB z y)).getD y

/-- Root-independent normal form of `Omega_15` on valid saturated roots. -/
@[expose] def omega15Base (x y : P_15) : P_15 :=
  match x.val.1, y.val.1 with
  | 0, 5 => ⟨2⟩ | 0, 9 => ⟨3⟩ | 0, 12 => ⟨2⟩
  | 2, 13 => ⟨9⟩ | 3, 11 => ⟨7⟩ | 3, 14 => ⟨7⟩ | 6, 14 => ⟨11⟩
  | _, _ => p15LeftmostAtom x y

/-- First-atom choice `Ω` of `ex:RFAS not LCRFAS` (`ct-hershstadnyk.tex:1339`). -/
@[expose] def Omega_15 : FirstAtomChoice P_15 := fun r x y ↦
  match x.val.1, y.val.1, r with
  | 0, 5, [⟨0⟩] => ⟨2⟩ | 0, 9, [⟨0⟩] => ⟨3⟩ | 0, 12, [⟨0⟩] => ⟨2⟩
  | 2, 13, [⟨0⟩, ⟨2⟩] => ⟨9⟩ | 3, 11, [⟨0⟩, ⟨3⟩] => ⟨7⟩ | 3, 14, [⟨0⟩, ⟨3⟩] => ⟨7⟩
  | 6, 14, _ => ⟨11⟩ | _, _, _ => p15LeftmostAtom x y

/-- Definitional evaluation of `Omega_15`. -/
@[simp]
theorem Omega_15_apply (r : List P_15) (x y : P_15) :
    Omega_15 r x y =
      match x.val.1, y.val.1, r with
      | 0, 5, [⟨0⟩] => ⟨2⟩ | 0, 9, [⟨0⟩] => ⟨3⟩ | 0, 12, [⟨0⟩] => ⟨2⟩
      | 2, 13, [⟨0⟩, ⟨2⟩] => ⟨9⟩ | 3, 11, [⟨0⟩, ⟨3⟩] => ⟨7⟩ | 3, 14, [⟨0⟩, ⟨3⟩] => ⟨7⟩
      | 6, 14, _ => ⟨11⟩ | _, _, _ => p15LeftmostAtom x y := rfl

private lemma omega15_eq_base {r : List P_15} {x y : P_15} (hr : IsSaturatedChain ⊥ x r) :
    Omega_15 r x y = omega15Base x y := by
  rw [p15_bot_eq] at hr
  have hlen : r.length = p15Rank x + 1 := by simpa [p15Rank] using p15_sat_length hr
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, ds⟩⟩⟩
  · simp at hlen
  · obtain rfl : a = ⟨0⟩ := head_eq_of_isSaturatedChain hr
    obtain rfl : x = ⟨0⟩ := (eq_of_isSaturatedChain_singleton hr).symm
    rcases y with ⟨y⟩; change Omega_15 [⟨0⟩] ⟨0⟩ ⟨y⟩ = _; fin_cases y <;> dsimp only <;> rfl
  · obtain rfl : a = ⟨0⟩ := head_eq_of_isSaturatedChain hr
    obtain rfl : b = x := by simpa using hr.2.2
    have hrx : p15Rank b = 1 := by simpa using hlen
    rcases b with ⟨x⟩; change Omega_15 [⟨0⟩, ⟨x⟩] ⟨x⟩ y = _
    fin_cases x <;> dsimp only <;> first | (simp [p15Rank] at hrx; done) |
      (rcases y with ⟨y⟩; fin_cases y <;> dsimp only <;> rfl)
  · have hge : 2 ≤ p15Rank x := by simp only [List.length_cons] at hlen; omega
    rcases x with ⟨x⟩; fin_cases x <;> dsimp only <;>
      first | (simp [p15Rank] at hge; done)
            | rfl
            | (rcases y with ⟨y⟩; fin_cases y <;> dsimp only <;> rfl)

/-- `Omega_15` is an RFAS of `P_15` (`ex:RFAS not LCRFAS`). -/
theorem isRFAS_omega15 : IsRFAS Omega_15 := by
  have h1 : ∀ i j : Fin 15, p15LtB ⟨i⟩ ⟨j⟩ = true →
      omega15Base ⟨i⟩ ⟨j⟩ ∈ p15Cov ⟨i⟩ ∧ p15LeB (omega15Base ⟨i⟩ ⟨j⟩) ⟨j⟩ = true := by decide
  have h21 : ∀ i j k : Fin 15, p15LtB ⟨i⟩ ⟨j⟩ = true → ⟨k⟩ ∈ p15Cov ⟨i⟩ →
      p15LtB ⟨k⟩ ⟨j⟩ = true →
      (⟨k⟩ = omega15Base ⟨i⟩ ⟨j⟩ ↔ ⟨k⟩ = omega15Base ⟨i⟩ (omega15Base ⟨k⟩ ⟨j⟩)) := by decide
  have h22 : ∀ i j k : Fin 15, p15LtB ⟨i⟩ ⟨j⟩ = true → ⟨k⟩ ∈ p15Cov ⟨i⟩ →
      p15LtB ⟨k⟩ ⟨j⟩ = true →
      let u₀ := omega15Base ⟨i⟩ (omega15Base ⟨k⟩ ⟨j⟩)
      u₀ = omega15Base ⟨i⟩ ⟨j⟩ ∨ (u₀ ∈ p15Cov ⟨i⟩ ∧ p15LeB u₀ ⟨j⟩ = true ∧
        omega15Base ⟨i⟩ (omega15Base u₀ ⟨j⟩) = omega15Base ⟨i⟩ ⟨j⟩) := by decide
  refine (isRFAS_def Omega_15).mpr ⟨fun x y r hxy hr ↦ ?_, fun x y r a hxy hr hxa hay ↦ ?_⟩
  · rw [omega15_eq_base hr, p15_covBy_iff]
    exact ⟨(h1 x.val y.val hxy).1, p15LeB_iff.mp (h1 x.val y.val hxy).2⟩
  · have ha_cov : a ∈ p15Cov x := (p15_covBy_iff x a).mp hxa
    have hb_eq : Omega_15 (r ++ [a]) a y = omega15Base a y :=
      omega15_eq_base (isSaturatedChain_append_covBy hr hxa)
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [omega15_eq_base hr, hb_eq, omega15_eq_base hr]
      exact h21 x.val y.val a.val hxy ha_cov hay
    · rw [omega15_eq_base hr, hb_eq, omega15_eq_base hr]
      rcases h22 x.val y.val a.val hxy ha_cov hay with hu₀ | ⟨hu₀_cov, hu₀y, hstep⟩
      · refine ⟨0, ![omega15Base x y], Fin.elim0, rfl, hu₀.symm, fun i ↦ ?_, fun k ↦ k.elim0⟩
        fin_cases i; dsimp only
        exact ⟨(p15_covBy_iff x _).mpr (h1 x.val y.val hxy).1,
          p15LeB_iff.mp (h1 x.val y.val hxy).2⟩
      · let u₀ := omega15Base x (omega15Base a y)
        refine ⟨1, ![omega15Base x y, u₀], ![omega15Base u₀ y], rfl, rfl, fun i ↦ ?_, fun k ↦ ?_⟩
        · fin_cases i <;> dsimp only
          · exact ⟨(p15_covBy_iff x _).mpr (h1 x.val y.val hxy).1,
              p15LeB_iff.mp (h1 x.val y.val hxy).2⟩
          · exact ⟨(p15_covBy_iff x _).mpr hu₀_cov, p15LeB_iff.mp hu₀y⟩
        · fin_cases k; dsimp only
          exact ⟨(omega15_eq_base (isSaturatedChain_append_covBy hr
            ((p15_covBy_iff x u₀).mpr hu₀_cov))).symm,
            hstep.symm.trans (omega15_eq_base hr).symm⟩

private lemma p15_maxChain {a b c : Fin 15}
    (h1 : ⟨a⟩ ∈ p15Cov ⟨0⟩ := by decide) (h2 : ⟨b⟩ ∈ p15Cov ⟨a⟩ := by decide)
    (h3 : ⟨c⟩ ∈ p15Cov ⟨b⟩ := by decide) (h4 : ⟨14⟩ ∈ p15Cov ⟨c⟩ := by decide) :
    IsMaximalChain ([⟨0⟩, ⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨14⟩] : List P_15) :=
  isSaturatedChain_cons_cons.mpr ⟨(p15_covBy_iff ..).mpr h1,
    isSaturatedChain_cons_cons.mpr ⟨(p15_covBy_iff ..).mpr h2,
    isSaturatedChain_cons_cons.mpr ⟨(p15_covBy_iff ..).mpr h3,
    isSaturatedChain_cons_cons.mpr ⟨(p15_covBy_iff ..).mpr h4,
    isSaturatedChain_singleton.mpr rfl⟩⟩⟩⟩

private lemma p15_rfasStep {pre suf : List P_15} {u v' v w : P_15}
    (hm₁ : IsMaximalChain (pre ++ u :: v' :: w :: suf))
    (hm₂ : IsMaximalChain (pre ++ u :: v :: w :: suf))
    (h : v ∈ p15Cov u ∧ w ∈ p15Cov v ∧ v' ∈ p15Cov u ∧ w ∈ p15Cov v' ∧
      omega15Base u w = v' ∧ omega15Base v' w = w ∧ v ≠ v' := by decide) :
    RFASStep Omega_15 (pre ++ u :: v' :: w :: suf) (pre ++ u :: v :: w :: suf) := by
  obtain ⟨huv, hvw, hv'u, hv'w, h1, h2, hne⟩ := h
  have huv' := (p15_covBy_iff u v).mpr huv; have hvw' := (p15_covBy_iff v w).mpr hvw
  have hv'u' := (p15_covBy_iff u v').mpr hv'u; have hv'w' := (p15_covBy_iff v' w).mpr hv'w
  have hm₂w : IsSaturatedChain ⊥ ⊤ ((pre ++ [u, v]) ++ w :: suf) := by
    rw [isMaximalChain_def] at hm₂; simpa [List.append_assoc] using hm₂
  have hdown_sat := (chainDown_and_chainUp_of_mem hm₂ (by simp : u ∈ pre ++ u :: v :: w :: suf)).1
  have hdown_eq : chainDown (pre ++ u :: v :: w :: suf) u = pre ++ [u] := sat_chainDown_pre hm₂
  have hup_eq : chainUp (pre ++ u :: v :: w :: suf) w = w :: suf := by
    rw [show pre ++ u :: v :: w :: suf = (pre ++ [u, v]) ++ w :: suf by simp]
    exact sat_chainUp_suf hm₂w
  have hfc : firstAtomChain Omega_15 (pre ++ [u]) u w = [u, v', w] := by
    have hr_pre : IsSaturatedChain ⊥ u (pre ++ [u]) := hdown_eq ▸ hdown_sat
    have hom1 : Omega_15 (pre ++ [u]) u w = v' := (omega15_eq_base hr_pre).trans h1
    have hom2 : Omega_15 ((pre ++ [u]) ++ [v']) v' w = w :=
      (omega15_eq_base (isSaturatedChain_append_covBy hr_pre hv'u')).trans h2
    rw [firstAtomChain_eq_cons Omega_15 (pre ++ [u]) (hom1 ▸ hv'u'.lt) (hom1 ▸ hv'w'.lt.le),
      hom1, firstAtomChain_eq_cons Omega_15 ((pre ++ [u]) ++ [v'])
        (hom2.symm ▸ hv'w'.lt) (hom2.symm ▸ le_rfl), hom2, firstAtomChain_self]
  refine (rfasStep_def Omega_15 _ _).mpr ⟨hm₁, hm₂, u, v, w, ?_, ?_⟩
  · refine (isPseudoDescent_def Omega_15 _ u v w).mpr ⟨hm₂, ⟨pre, suf, rfl⟩, huv', hvw', ?_⟩
    rw [hdown_eq, omega15_eq_base (hdown_eq ▸ hdown_sat), h1]; exact hne
  · rw [hdown_eq, hup_eq, hfc]; simp [chainSplice_def]

/-- Explicit RFAS paths in `P_15` (`ct-hershstadnyk.tex:1341`). -/
theorem rfas_path_ex15 :
    RFASPreorder Omega_15 [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨10⟩, ⟨14⟩] [⟨0⟩, ⟨3⟩, ⟨9⟩, ⟨13⟩, ⟨14⟩] ∧
    RFASPreorder Omega_15 [⟨0⟩, ⟨3⟩, ⟨9⟩, ⟨13⟩, ⟨14⟩] [⟨0⟩, ⟨2⟩, ⟨9⟩, ⟨13⟩, ⟨14⟩] ∧
    RFASPreorder Omega_15 [⟨0⟩, ⟨2⟩, ⟨9⟩, ⟨13⟩, ⟨14⟩] [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨13⟩, ⟨14⟩] := by
  have c24b := p15_maxChain (a := 2) (b := 4) (c := 11)
  have c27b := p15_maxChain (a := 2) (b := 7) (c := 11)
  have c37b := p15_maxChain (a := 3) (b := 7) (c := 11)
  have c39b := p15_maxChain (a := 3) (b := 9) (c := 11)
  have c39d := p15_maxChain (a := 3) (b := 9) (c := 13)
  have c29d := p15_maxChain (a := 2) (b := 9) (c := 13)
  have s1 := p15_rfasStep (pre := [⟨0⟩, ⟨2⟩]) (suf := [])
    (p15_maxChain (a := 2) (b := 4) (c := 10)) c24b
  have s2 := p15_rfasStep (pre := [⟨0⟩]) (suf := [⟨14⟩]) c24b c27b
  have s3 := p15_rfasStep (pre := []) (suf := [⟨11⟩, ⟨14⟩]) c27b c37b
  have s4 := p15_rfasStep (pre := [⟨0⟩]) (suf := [⟨14⟩]) c37b c39b
  have s5 := p15_rfasStep (pre := [⟨0⟩, ⟨3⟩]) (suf := []) c39b c39d
  have s6 := p15_rfasStep (pre := []) (suf := [⟨13⟩, ⟨14⟩]) c39d c29d
  have s7 := p15_rfasStep (pre := [⟨0⟩]) (suf := [⟨14⟩]) c29d
    (p15_maxChain (a := 2) (b := 4) (c := 13))
  simp only [rfasPreorder_def]
  exact ⟨((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5,
    Relation.ReflTransGen.single s6, Relation.ReflTransGen.single s7⟩

/-- `Omega_15` violates condition (LC) and therefore is not an LCRFAS (`ex:RFAS not LCRFAS`). -/
theorem not_isLCRFAS_omega15 : ¬ IsLCRFAS Omega_15 := by
  intro hLCRFAS
  obtain ⟨_, t, Gamma, hGamma, hLC⟩ := (isLCRFAS_def Omega_15).mp hLCRFAS
  obtain ⟨p12, p23, p34⟩ := rfas_path_ex15
  let m₁ : List P_15 := [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨10⟩, ⟨14⟩]
  let m₂ : List P_15 := [⟨0⟩, ⟨3⟩, ⟨9⟩, ⟨13⟩, ⟨14⟩]
  let m₃ : List P_15 := [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨13⟩, ⟨14⟩]
  let i := Gamma.symm ⟨m₁, p15_maxChain (a := 2) (b := 4) (c := 10)⟩
  let j := Gamma.symm ⟨m₂, p15_maxChain (a := 3) (b := 9) (c := 13)⟩
  let k := Gamma.symm ⟨m₃, p15_maxChain (a := 2) (b := 4) (c := 13)⟩
  have hij : i < j := ((isRFASLinearExtension_def Omega_15 Gamma).mp hGamma
    (by simp only [i, j, Equiv.apply_symm_apply]; exact p12)).lt_of_ne
    (fun heq ↦ by have := congrArg (fun q ↦ (Gamma q).1) heq; simp [i, j, m₁, m₂] at this)
  have hjk : j < k := ((isRFASLinearExtension_def Omega_15 Gamma).mp hGamma (by
    simp only [j, k, Equiv.apply_symm_apply]; rw [rfasPreorder_def] at p23 p34 ⊢
    exact p23.trans p34)).lt_of_ne
    (fun heq ↦ by have := congrArg (fun q ↦ (Gamma q).1) heq; simp [j, k, m₂, m₃] at this)
  have hc : ∀ a b : Fin 15, ⟨b⟩ ∈ p15Cov ⟨a⟩ → (⟨a⟩ : P_15) ⋖ ⟨b⟩ :=
    fun a b h ↦ (p15_covBy_iff ⟨a⟩ ⟨b⟩).mpr h
  exact (by decide : (⟨3⟩ : P_15) ≠ ⟨2⟩) (hLC hij hjk
    (isSaturatedChain_singleton.mpr rfl : IsSaturatedChain ⊥ (⟨0⟩ : P_15) [⟨0⟩])
    (hc 0 2 (by decide)) (hc 2 4 (by decide)) (hc 0 3 (by decide))
    ⟨[⟨10⟩, ⟨14⟩], by simp [p15_bot_eq, i, m₁, chainSplice_def]⟩
    ⟨[⟨9⟩, ⟨13⟩, ⟨14⟩], by simp [p15_bot_eq, j, m₂, chainSplice_def]⟩
    ⟨[⟨13⟩, ⟨14⟩], by simp [p15_bot_eq, k, m₃, chainSplice_def]⟩)

/-- There exists no CE-labeling compatible with `Omega_15` (`ex:RFAS not LCRFAS`). -/
theorem not_exists_compatible_omega15 :
    ¬ ∃ (Λ : Type*) (_ : PartialOrder Λ) (lam : CELabeling P_15 Λ),
      IsCompatibleRFAS lam Omega_15 := by
  rintro ⟨Λ, _, lam, hcompat⟩
  have hpre_lex : ∀ {m₁ m₂ : List P_15}, RFASPreorder Omega_15 m₁ m₂ → m₁ ≠ m₂ →
      List.Lex (· < ·) (labelSeq lam [⊥] m₁) (labelSeq lam [⊥] m₂) :=
    rfasPreorder_lex_lt_of_step isRFAS_omega15 fun r u v w hr huv hvw hne ↦ by
      obtain ⟨hfc_sat, hfc_lex⟩ :=
        firstAtomChain_eq_of_isCompatibleRFAS isRFAS_omega15 hcompat (huv.lt.trans hvw.lt) hr
      have hlex_fc := hfc_lex [u, v, w] (isSaturatedChain_triple huv hvw)
        (firstAtomChain_ne_triple isRFAS_omega15 hr huv hvw hne).symm
      exact ⟨hlex_fc, fun hpre ↦ list_lex_irrefl _ ((hpre.eq_of_length (by
        simp only [labelSeq_length, p15_sat_length hfc_sat,
          p15_sat_length (isSaturatedChain_triple huv hvw)])) ▸ hlex_fc)⟩
  obtain ⟨p12, p23, p34⟩ := rfas_path_ex15
  have h12 := hpre_lex p12 (by decide); have h23 := hpre_lex p23 (by decide)
  have h34 := hpre_lex p34 (by decide); have h24 := list_lex_trans h23 h34
  simp only [show (⊥ : P_15) = ⟨0⟩ from rfl, labelSeq_cons_cons, labelSeq_singleton]
    at h12 h23 h34 h24
  have hpre_024 : [lam [⟨0⟩] ⟨0⟩ ⟨2⟩, lam [⟨0⟩, ⟨2⟩] ⟨2⟩ ⟨4⟩] <+:
      [lam [⟨0⟩] ⟨0⟩ ⟨3⟩, lam [⟨0⟩, ⟨3⟩] ⟨3⟩ ⟨9⟩, lam [⟨0⟩, ⟨3⟩, ⟨9⟩] ⟨9⟩ ⟨13⟩,
        lam [⟨0⟩, ⟨3⟩, ⟨9⟩, ⟨13⟩] ⟨13⟩ ⟨14⟩] := lex_sandwich_cons h12 h24
  have heq0 : lam [⟨0⟩] ⟨0⟩ ⟨2⟩ = lam [⟨0⟩] ⟨0⟩ ⟨3⟩ := (List.cons_prefix_cons.mp hpre_024).1
  have heq1 : lam [⟨0⟩, ⟨2⟩] ⟨2⟩ ⟨4⟩ = lam [⟨0⟩, ⟨3⟩] ⟨3⟩ ⟨9⟩ :=
    (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hpre_024).2).1
  rw [list_lex_cons_iff] at h23 h34
  have hle23 : lam [⟨0⟩, ⟨3⟩] ⟨3⟩ ⟨9⟩ ≤ lam [⟨0⟩, ⟨2⟩] ⟨2⟩ ⟨9⟩ := h23.elim
    (fun hlt ↦ absurd (heq0 ▸ hlt) (lt_irrefl _))
    fun ⟨_, ht⟩ ↦ (list_lex_cons_iff.mp ht).elim le_of_lt fun ⟨h, _⟩ ↦ h.le
  have hle34 : lam [⟨0⟩, ⟨2⟩] ⟨2⟩ ⟨9⟩ ≤ lam [⟨0⟩, ⟨2⟩] ⟨2⟩ ⟨4⟩ := h34.elim
    (fun hlt ↦ absurd hlt (lt_irrefl _))
    fun ⟨_, ht⟩ ↦ (list_lex_cons_iff.mp ht).elim le_of_lt fun ⟨h, _⟩ ↦ h.le
  have heq29 : lam [⟨0⟩, ⟨3⟩] ⟨3⟩ ⟨9⟩ = lam [⟨0⟩, ⟨2⟩] ⟨2⟩ ⟨9⟩ :=
    le_antisymm hle23 (hle34.trans heq1.le)
  have hc : ∀ i j : Fin 15, ⟨j⟩ ∈ p15Cov ⟨i⟩ → (⟨i⟩ : P_15) ⋖ ⟨j⟩ :=
    fun i j h ↦ (p15_covBy_iff ⟨i⟩ ⟨j⟩).mpr h
  have hfc_09 : firstAtomChain Omega_15 [⟨0⟩] ⟨0⟩ ⟨9⟩ = [⟨0⟩, ⟨3⟩, ⟨9⟩] := by
    have hom1 : Omega_15 [⟨0⟩] ⟨0⟩ ⟨9⟩ = ⟨3⟩ := rfl
    have hom2 : Omega_15 [⟨0⟩, ⟨3⟩] ⟨3⟩ ⟨9⟩ = ⟨9⟩ := rfl
    rw [firstAtomChain_eq_cons Omega_15 [⟨0⟩] (by decide : (⟨0⟩ : P_15) < ⟨3⟩)
        (by decide : (⟨3⟩ : P_15) ≤ ⟨9⟩), hom1,
      show [⟨0⟩] ++ [⟨3⟩] = ([⟨0⟩, ⟨3⟩] : List P_15) from rfl,
      firstAtomChain_eq_cons Omega_15 [⟨0⟩, ⟨3⟩] (hom2.symm ▸ (by decide : (⟨3⟩ : P_15) < ⟨9⟩))
        (hom2.symm ▸ le_rfl), hom2, firstAtomChain_self]
  have hr0 : IsSaturatedChain ⊥ (⟨0⟩ : P_15) [⟨0⟩] := isSaturatedChain_singleton.mpr rfl
  have hlex_09 := (firstAtomChain_eq_of_isCompatibleRFAS isRFAS_omega15 hcompat
    (by decide : (⟨0⟩ : P_15) < ⟨9⟩) hr0).2 [⟨0⟩, ⟨2⟩, ⟨9⟩]
    (isSaturatedChain_triple (hc 0 2 (by decide)) (hc 2 9 (by decide)))
    (by rw [hfc_09]; decide)
  simp only [hfc_09, labelSeq_cons_cons, labelSeq_singleton,
    List.cons_append, List.nil_append, heq0, heq29] at hlex_09
  exact list_lex_irrefl _ hlex_09

end CounterexampleP15

end Papers.arxiv_2503_22110
