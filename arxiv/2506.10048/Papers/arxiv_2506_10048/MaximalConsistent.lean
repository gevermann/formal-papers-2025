/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Bilotta, "Growing a Modular
   Framework for Modal Systems- HOLMS: a HOL Light Library", arXiv:2506.10048 (v1),
   https://arxiv.org/abs/2506.10048v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10048.HilbertRulesAndSubst
public import Papers.arxiv_2506_10048.RelationsAndSyntax
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Tauto

/-!
# HOLMS Maximal Consistency, Parametric Truth Lemma, Countermodels, and FMP Cardinality Bound

This module formalizes Sections 1.6.2.1–1.6.2.2, 4.4.2.1–4.4.2.2, and 4.5 (Listings 4.20–4.22)
from Antonella Bilotta, *"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light
Library"* (`arXiv:2506.10048v1`):

* **Consistency & Lindenbaum Maximal Extension (`consistent.ml`, Listings 4.20–4.21)**:
  `FALSE_IMP_NOT_CONSISTENT` (Lemma 1.6.1), `CONSISTENT_MEM_NOT_MEM`, `CONSISTENT_SUBSET_IMP`,
  `CONSISTENT_EXTEND_ONE`, `MAXIMAL_CONSISTENT_MEM_NOT` (Lemma 1.6.2),
  `EXTEND_MAXIMAL_CONSISTENT` (Lemma 1.6.3), `NONEMPTY_MAXIMAL_CONSISTENT` (Lemma 1.6.4), and
  `MAXIMAL_CONSISTENT_LEMMA` (Lemma 1.6.5).
* **Parametric Truth & Countermodel Lemmas (`gen_completeness.ml`, Listing 4.22)**:
  `GEN_TRUTH_LEMMA` (Lemma 1.6.6, across all 9 constructors of `Form`), `GEN_COUNTERMODEL` and
  its verbatim HOLMS signature `GEN_COUNTERMODEL_HOLMS` (Lemma 1.6.7), and
  `finite_standard_universe` (via `FINITE_NOREPETITION` and `finite_subset_subsentences`).
* **Chapter 1 Set-Based Counterparts & FMP Bound (Section 4.5)**:
  `SetConsistent`, `SetMaxConsistent`, equivalence with duplicate-free list consistency, and the
  explicit finite model property cardinality bound `card_setMaxFinset_le_two_pow` ($≤ 2^n$, where
  $n = (\mathrm{subformulas}\ p).\mathrm{card}$).
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u

/-! ## Subformula Closure Helpers on `Form` -/

namespace Form

theorem subformula_of_neg {p q : Form} (h : Subformula (.neg p) q) : Subformula p q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_neg]

theorem subformula_of_and_left {p₁ p₂ q : Form} (h : Subformula (.and p₁ p₂) q) :
    Subformula p₁ q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_and]

theorem subformula_of_and_right {p₁ p₂ q : Form} (h : Subformula (.and p₁ p₂) q) :
    Subformula p₂ q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_and]

theorem subformula_of_or_left {p₁ p₂ q : Form} (h : Subformula (.or p₁ p₂) q) :
    Subformula p₁ q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_or]

theorem subformula_of_or_right {p₁ p₂ q : Form} (h : Subformula (.or p₁ p₂) q) :
    Subformula p₂ q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_or]

theorem subformula_of_imp_left {p₁ p₂ q : Form} (h : Subformula (.imp p₁ p₂) q) :
    Subformula p₁ q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_imp]

theorem subformula_of_imp_right {p₁ p₂ q : Form} (h : Subformula (.imp p₁ p₂) q) :
    Subformula p₂ q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_imp]

theorem subformula_of_iff_left {p₁ p₂ q : Form} (h : Subformula (.iff p₁ p₂) q) :
    Subformula p₁ q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_iff]

theorem subformula_of_iff_right {p₁ p₂ q : Form} (h : Subformula (.iff p₁ p₂) q) :
    Subformula p₂ q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_iff]

theorem subformula_of_box {p q : Form} (h : Subformula (.box p) q) : Subformula p q := by
  refine Subformula.trans ?_ h
  simp [subformula_iff_mem_subformulas, subformulas_box]

end Form

/-! ## Sections 1.6.2.1 & 4.4.2.1: Consistency and Maximal Consistency (`consistent.ml`) -/

/-- `conjList (p :: l)` is provably equivalent to `p ∧ conjList l` in any normal modal system. -/
theorem MLK_conjList_cons_iff {S : Form → Prop} {H : Set Form} (p : Form) (l : List Form) :
    ModProves S H (.iff (conjList (p :: l)) (.and p (conjList l))) := by
  cases l with
  | nil =>
    simp only [conjList_singleton, conjList_nil]
    apply ModProves.of_isPropTautology
    intro v
    simp only [evalProp_iff, evalProp_and, evalProp_top]
    cases evalProp v p <;> rfl
  | cons q qs =>
    rw [conjList_cons_cons]
    exact MLK_iff_refl _

/-- **Lemma 1.6.1 (`FALSE_IMP_NOT_CONSISTENT`, Section 1.6.2.1, Listing 4.20)**:
No `S`-consistent list of formulas can contain `⊥`. -/
theorem FALSE_IMP_NOT_CONSISTENT {S : Form → Prop} {X : List Form} (hbot : .bot ∈ X) :
    ¬ CONSISTENT S X := by
  intro hcons
  rw [consistent_iff] at hcons
  exact hcons (.mp (MLK_imp_bot_neg (conjList X)) (MLK_conjList_mem hbot))

/-- Consistency forbids containing both a formula `q` and its negation `¬q`. -/
theorem CONSISTENT_MEM_NOT_MEM {S : Form → Prop} {X : List Form} {q : Form}
    (hcons : CONSISTENT S X) (hq : q ∈ X) (hnq : .neg q ∈ X) : False := by
  rw [consistent_iff] at hcons
  have h1 : Proves S (.imp (conjList X) q) := MLK_conjList_mem hq
  have h2 : Proves S (.imp (conjList X) (.neg q)) := MLK_conjList_mem hnq
  have hth : Proves S (.imp (.imp (conjList X) q)
      (.imp (.imp (conjList X) (.neg q)) (.neg (conjList X)))) := by
    apply Proves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_neg]
    cases evalProp v (conjList X) <;> cases evalProp v q <;> rfl
  exact hcons (.mp (.mp hth h1) h2)

/-- Any list whose elements all belong to an `S`-consistent list `Y` is `S`-consistent. -/
theorem CONSISTENT_SUBSET_IMP {S : Form → Prop} {X Y : List Form}
    (hcons : CONSISTENT S Y) (hXY : ∀ q ∈ X, q ∈ Y) : CONSISTENT S X := by
  rw [consistent_iff] at hcons ⊢
  intro hprov
  have himp : Proves S (.imp (conjList Y) (conjList X)) :=
    MLK_imp_conjList (fun q hq => MLK_conjList_mem (hXY q hq))
  exact hcons (.mp (MLK_contra himp) hprov)

/-- One-step Lindenbaum extension preserving `S`-consistency. -/
theorem CONSISTENT_EXTEND_ONE {S : Form → Prop} {X : List Form} (hcons : CONSISTENT S X)
    (q : Form) : CONSISTENT S (q :: X) ∨ CONSISTENT S (.neg q :: X) := by
  by_contra hneither
  rw [not_or, consistent_iff, not_not, consistent_iff, not_not] at hneither
  rcases hneither with ⟨hp1, hp2⟩
  have hneg_q : Proves S (.imp (conjList X) (.neg q)) := by
    have hiff := MLK_conjList_cons_iff (S := S) (H := ∅) q X
    have hth : Proves S (.imp (.iff (conjList (q :: X)) (.and q (conjList X)))
        (.imp (.neg (conjList (q :: X))) (.imp (conjList X) (.neg q)))) := by
      apply Proves.of_isPropTautology
      intro v
      simp only [evalProp_imp, evalProp_iff, evalProp_and, evalProp_neg]
      cases evalProp v (conjList (q :: X)) <;> cases evalProp v q <;>
        cases evalProp v (conjList X) <;> rfl
    exact .mp (.mp hth hiff) hp1
  have hneg_nq : Proves S (.imp (conjList X) (.neg (.neg q))) := by
    have hiff := MLK_conjList_cons_iff (S := S) (H := ∅) (.neg q) X
    have hth : Proves S (.imp (.iff (conjList (.neg q :: X)) (.and (.neg q) (conjList X)))
        (.imp (.neg (conjList (.neg q :: X))) (.imp (conjList X) (.neg (.neg q))))) := by
      apply Proves.of_isPropTautology
      intro v
      simp only [evalProp_imp, evalProp_iff, evalProp_and, evalProp_neg]
      cases evalProp v (conjList (.neg q :: X)) <;> cases evalProp v q <;>
        cases evalProp v (conjList X) <;> rfl
    exact .mp (.mp hth hiff) hp2
  have hth : Proves S (.imp (.imp (conjList X) (.neg q))
      (.imp (.imp (conjList X) (.neg (.neg q))) (.neg (conjList X)))) := by
    apply Proves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_neg]
    cases evalProp v (conjList X) <;> cases evalProp v q <;> rfl
  rw [consistent_iff] at hcons
  exact hcons (.mp (.mp hth hneg_q) hneg_nq)

/-- **Lemma 1.6.2 (`MAXIMAL_CONSISTENT_MEM_NOT`, Section 1.6.2.1, Listing 4.21)**:
In an `S, p`-maximal consistent list `X`, for every subformula `q` of `p`,
`¬q ∈ X ↔ q ∉ X`. -/
theorem MAXIMAL_CONSISTENT_MEM_NOT {S : Form → Prop} {X : List Form} {p q : Form}
    (hmax : MAXIMAL_CONSISTENT S p X) (hsub : Form.Subformula q p) :
    .neg q ∈ X ↔ q ∉ X := by
  rw [maximal_consistent_iff] at hmax
  constructor
  · intro hnq hq
    exact CONSISTENT_MEM_NOT_MEM hmax.1 hq hnq
  · intro hnq
    rcases hmax.2.2 q hsub with hmem | hmem
    · exact False.elim (hnq hmem)
    · exact hmem

private theorem extend_list_aux {S : Form → Prop} {p : Form} (L X : List Form)
    (hcons : CONSISTENT S X) (hnodup : X.Nodup)
    (hsubs : ∀ r ∈ X, Form.Subsentence r p)
    (hL : ∀ q ∈ L, Form.Subformula q p) :
    ∃ M : List Form, CONSISTENT S M ∧ M.Nodup ∧
      (∀ r ∈ M, Form.Subsentence r p) ∧ (∀ r ∈ X, r ∈ M) ∧
      (∀ q ∈ L, q ∈ M ∨ .neg q ∈ M) := by
  induction L generalizing X with
  | nil =>
    exact ⟨X, hcons, hnodup, hsubs, fun _ hr => hr, fun _ hq => False.elim (List.not_mem_nil hq)⟩
  | cons a L ih =>
    have ha : Form.Subformula a p := hL a List.mem_cons_self
    have hL' : ∀ q ∈ L, Form.Subformula q p := fun q hq => hL q (List.mem_cons_of_mem a hq)
    by_cases haX : a ∈ X ∨ .neg a ∈ X
    · obtain ⟨M, hcM, hdM, hsM, hXM, hLM⟩ := ih X hcons hnodup hsubs hL'
      refine ⟨M, hcM, hdM, hsM, hXM, fun q hq => ?_⟩
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact haX.elim (fun h => Or.inl (hXM q h)) (fun h => Or.inr (hXM (.neg q) h))
      · exact hLM q hq'
    · rw [not_or] at haX
      rcases CONSISTENT_EXTEND_ONE hcons a with hc1 | hc2
      · have hsubs1 : ∀ r ∈ a :: X, Form.Subsentence r p := by
          intro r hr
          rw [List.mem_cons] at hr
          rcases hr with heq | hr'
          · rw [heq]; exact Or.inl ha
          · exact hsubs r hr'
        obtain ⟨M, hcM, hdM, hsM, hXM, hLM⟩ :=
          ih (a :: X) hc1 (List.nodup_cons.mpr ⟨haX.1, hnodup⟩) hsubs1 hL'
        refine ⟨M, hcM, hdM, hsM, fun r hr => hXM r (List.mem_cons_of_mem a hr), fun q hq => ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with heq | hq'
        · rw [heq]; exact Or.inl (hXM a List.mem_cons_self)
        · exact hLM q hq'
      · have hsubs2 : ∀ r ∈ .neg a :: X, Form.Subsentence r p := by
          intro r hr
          rw [List.mem_cons] at hr
          rcases hr with heq | hr'
          · rw [heq]; exact Or.inr ⟨a, rfl, ha⟩
          · exact hsubs r hr'
        obtain ⟨M, hcM, hdM, hsM, hXM, hLM⟩ :=
          ih (.neg a :: X) hc2 (List.nodup_cons.mpr ⟨haX.2, hnodup⟩) hsubs2 hL'
        refine ⟨M, hcM, hdM, hsM, fun r hr => hXM r (List.mem_cons_of_mem _ hr), fun q hq => ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with heq | hq'
        · rw [heq]; exact Or.inr (hXM (.neg a) List.mem_cons_self)
        · exact hLM q hq'

/-- **Lemma 1.6.3 (`EXTEND_MAXIMAL_CONSISTENT`, Section 1.6.2.1, Listing 4.21)**:
Every `S`-consistent list `X` of subsentences of `p` extends to a duplicate-free
`S, p`-maximal consistent list `M` of subsentences of `p`. -/
theorem EXTEND_MAXIMAL_CONSISTENT {S : Form → Prop} {p : Form} {X : List Form}
    (hcons : CONSISTENT S X) (hsubs : ∀ q ∈ X, Form.Subsentence q p) :
    ∃ M : List Form, MAXIMAL_CONSISTENT S p M ∧
      (∀ q ∈ M, Form.Subsentence q p) ∧ (∀ q ∈ X, q ∈ M) := by
  classical
  have hsub_dedup : ∀ r ∈ X.dedup, r ∈ X := fun _ hr => List.mem_dedup.mp hr
  have hcons_dedup : CONSISTENT S X.dedup := CONSISTENT_SUBSET_IMP hcons hsub_dedup
  have hsubs_dedup : ∀ r ∈ X.dedup, Form.Subsentence r p := fun r hr => hsubs r (hsub_dedup r hr)
  have hL : ∀ q ∈ (Form.subformulas p).toList, Form.Subformula q p := fun q hq =>
    (Form.subformula_iff_mem_subformulas q p).mpr (Finset.mem_toList.mp hq)
  obtain ⟨M, hcM, hdM, hsM, hXM, hLM⟩ :=
    extend_list_aux (Form.subformulas p).toList X.dedup hcons_dedup (List.nodup_dedup X)
      hsubs_dedup hL
  refine ⟨M, ⟨hcM, hdM, fun q hq => hLM q (Finset.mem_toList.mpr hq)⟩, hsM,
    fun q hq => hXM q (List.mem_dedup.mpr hq)⟩

/-- **Lemma 1.6.4 (`NONEMPTY_MAXIMAL_CONSISTENT`, Section 1.6.2.1, Listing 4.21)**:
If `p` is not provable in `S`, there exists an `S, p`-maximal consistent list `M` of subsentences
of `p` containing `¬p`. -/
theorem NONEMPTY_MAXIMAL_CONSISTENT {S : Form → Prop} {p : Form} (hnot : ¬ Proves S p) :
    ∃ M : List Form, MAXIMAL_CONSISTENT S p M ∧
      .neg p ∈ M ∧ (∀ q ∈ M, Form.Subsentence q p) := by
  have hcons : CONSISTENT S [.neg p] := by
    rw [consistent_iff, conjList_singleton]
    intro hnn
    have hth : Proves S (.imp (.neg (.neg p)) p) := MLK_not_not_th p
    exact hnot (.mp hth hnn)
  have hsubs : ∀ q ∈ [.neg p], Form.Subsentence q p := by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact Or.inr ⟨p, rfl, Form.subformula_refl p⟩
  obtain ⟨M, hmax, hsM, hsub⟩ := EXTEND_MAXIMAL_CONSISTENT hcons hsubs
  exact ⟨M, hmax, hsub (.neg p) List.mem_cons_self, hsM⟩

/-- **Lemma 1.6.5 (`MAXIMAL_CONSISTENT_LEMMA`, Section 1.6.2.1, Listing 4.21)**:
An `S, p`-maximal consistent list `X` is deductively closed inside `Form.subformulas p` under
`S`-provable implications from finite conjunctions of elements of `X`. -/
theorem MAXIMAL_CONSISTENT_LEMMA {S : Form → Prop} {p b : Form} {X A : List Form}
    (hmax : MAXIMAL_CONSISTENT S p X) (hAX : ∀ q ∈ A, q ∈ X)
    (hb : Form.Subformula b p) (hprov : Proves S (.imp (conjList A) b)) : b ∈ X := by
  by_contra hbX
  have hnb : .neg b ∈ X := (MAXIMAL_CONSISTENT_MEM_NOT hmax hb).mpr hbX
  have himp_neg : Proves S (.imp (conjList X) (.neg b)) := MLK_conjList_mem hnb
  have himp_A : Proves S (.imp (conjList X) (conjList A)) :=
    MLK_imp_conjList (fun q hq => MLK_conjList_mem (hAX q hq))
  have himp_b : Proves S (.imp (conjList X) b) := MLK_imp_trans himp_A hprov
  have hth : Proves S (.imp (.imp (conjList X) b)
      (.imp (.imp (conjList X) (.neg b)) (.neg (conjList X)))) := by
    apply Proves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_neg]
    cases evalProp v (conjList X) <;> cases evalProp v b <;> rfl
  rw [maximal_consistent_iff, consistent_iff] at hmax
  exact hmax.1 (.mp (.mp hth himp_b) himp_neg)

/-- Any theorem of `S` that is a subformula of `p` belongs to every `S, p`-maximal consistent
list. -/
theorem MAXIMAL_CONSISTENT.mem_of_proves {S : Form → Prop} {p b : Form} {X : List Form}
    (hmax : MAXIMAL_CONSISTENT S p X) (hb : Form.Subformula b p) (hprov : Proves S b) :
    b ∈ X :=
  MAXIMAL_CONSISTENT_LEMMA hmax (A := []) (fun _ h => False.elim (List.not_mem_nil h)) hb
    (MLK_add_assum .top hprov)

/-- Closure of `MAXIMAL_CONSISTENT` under provable single-antecedent implications. -/
theorem MAXIMAL_CONSISTENT.mem_of_imp {S : Form → Prop} {p a b : Form} {X : List Form}
    (hmax : MAXIMAL_CONSISTENT S p X) (ha : a ∈ X) (hb : Form.Subformula b p)
    (hprov : Proves S (.imp a b)) : b ∈ X :=
  MAXIMAL_CONSISTENT_LEMMA hmax (A := [a])
    (fun _ h => by rw [List.mem_singleton] at h; subst h; exact ha)
    hb hprov

/-! ## Sections 1.6.2.2 & 4.4.2.2: Parametric Truth and Countermodel (`gen_completeness.ml`) -/

/-- **Lemma 1.6.6 (`GEN_TRUTH_LEMMA`, Section 1.6.2.2, Listing 4.22)**:
In any `GEN_STANDARD_MODEL S p W R V`, for every subformula `q` of `p` and every world `w ∈ W`,
`q ∈ w` holds if and only if `holds W R V q w`. Strictly generalizes the HOLMS signature by
omitting the redundant `¬ Proves S p` premise. -/
theorem GEN_TRUTH_LEMMA {S : Form → Prop} {W : Set (List Form)}
    {R : List Form → List Form → Prop} {p : Form} {V : String → List Form → Prop}
    {q : Form} (hmod : GEN_STANDARD_MODEL S p W R V)
    (hq : Form.Subformula q p) : ∀ w ∈ W, q ∈ w ↔ holds W R V q w := by
  rw [gen_standard_model_iff, mem_GEN_STANDARD_FRAME_iff] at hmod
  rcases hmod with ⟨⟨happr, hW, hR_box⟩, hV⟩
  dsimp only at hW hR_box
  have hW_mem : ∀ w ∈ W, MAXIMAL_CONSISTENT S p w ∧ ∀ r ∈ w, Form.Subsentence r p := by
    intro w hw
    rw [hW, Set.mem_ofPred_eq] at hw
    exact hw
  induction q with
  | bot =>
    intro w hw
    simp only [holds_bot, iff_false]
    intro hbot
    exact FALSE_IMP_NOT_CONSISTENT hbot (hW_mem w hw).1.1
  | top =>
    intro w hw
    simp only [holds_top, iff_true]
    exact (hW_mem w hw).1.mem_of_proves hq MLK_top
  | atom a =>
    intro w hw
    simp only [holds_atom, hV a w hw]
    exact ⟨fun h => ⟨h, hq⟩, fun h => h.1⟩
  | neg q₁ ih =>
    intro w hw
    have hq₁ : Form.Subformula q₁ p := Form.subformula_of_neg hq
    rw [holds_neg, MAXIMAL_CONSISTENT_MEM_NOT (hW_mem w hw).1 hq₁, ih hq₁ w hw]
  | and q₁ q₂ ih₁ ih₂ =>
    intro w hw
    have hq₁ : Form.Subformula q₁ p := Form.subformula_of_and_left hq
    have hq₂ : Form.Subformula q₂ p := Form.subformula_of_and_right hq
    have hmax := (hW_mem w hw).1
    rw [holds_and, ← ih₁ hq₁ w hw, ← ih₂ hq₂ w hw]
    constructor
    · intro hand
      exact ⟨hmax.mem_of_imp hand hq₁ (MLK_and_left_th q₁ q₂),
        hmax.mem_of_imp hand hq₂ (MLK_and_right_th q₁ q₂)⟩
    · rintro ⟨h1, h2⟩
      exact MAXIMAL_CONSISTENT_LEMMA hmax (A := [q₁, q₂])
        (by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact h1
          · rw [List.mem_singleton] at hr'; subst hr'; exact h2)
        hq (MLK_imp_refl (.and q₁ q₂))
  | or q₁ q₂ ih₁ ih₂ =>
    intro w hw
    have hq₁ : Form.Subformula q₁ p := Form.subformula_of_or_left hq
    have hq₂ : Form.Subformula q₂ p := Form.subformula_of_or_right hq
    have hmax := (hW_mem w hw).1
    rw [holds_or, ← ih₁ hq₁ w hw, ← ih₂ hq₂ w hw]
    constructor
    · intro hor
      by_contra hneither
      rw [not_or] at hneither
      have hn1 : .neg q₁ ∈ w := (MAXIMAL_CONSISTENT_MEM_NOT hmax hq₁).mpr hneither.1
      have hn2 : .neg q₂ ∈ w := (MAXIMAL_CONSISTENT_MEM_NOT hmax hq₂).mpr hneither.2
      have hth : Proves S (.imp (conjList [.or q₁ q₂, .neg q₁, .neg q₂]) .bot) := by
        simp only [conjList_cons_cons, conjList_singleton]
        apply Proves.of_isPropTautology
        intro v
        simp only [evalProp_imp, evalProp_and, evalProp_or, evalProp_neg, evalProp_bot]
        cases evalProp v q₁ <;> cases evalProp v q₂ <;> rfl
      have hsub_mem : ∀ r ∈ [.or q₁ q₂, .neg q₁, .neg q₂], r ∈ w := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hor
        · exact hn1
        · exact hn2
      have hneg_cons : ¬ CONSISTENT S [.or q₁ q₂, .neg q₁, .neg q₂] := by
        rw [consistent_iff]
        exact not_not.mpr
          (ModProves.mp (MLK_imp_bot_neg (conjList [.or q₁ q₂, .neg q₁, .neg q₂])) hth)
      exact hneg_cons (CONSISTENT_SUBSET_IMP hmax.1 hsub_mem)
    · rintro (h1 | h2)
      · exact hmax.mem_of_imp h1 hq (MLK_or_introl_th q₁ q₂)
      · exact hmax.mem_of_imp h2 hq (MLK_or_intror_th q₁ q₂)
  | imp q₁ q₂ ih₁ ih₂ =>
    intro w hw
    have hq₁ : Form.Subformula q₁ p := Form.subformula_of_imp_left hq
    have hq₂ : Form.Subformula q₂ p := Form.subformula_of_imp_right hq
    have hmax := (hW_mem w hw).1
    rw [holds_imp, ← ih₁ hq₁ w hw, ← ih₂ hq₂ w hw]
    constructor
    · intro himp h1
      exact MAXIMAL_CONSISTENT_LEMMA hmax (A := [.imp q₁ q₂, q₁])
        (by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact himp
          · rw [List.mem_singleton] at hr'; subst hr'; exact h1)
        hq₂ (by
          simp only [conjList_cons_cons, conjList_singleton]
          apply Proves.of_isPropTautology
          intro v
          simp only [evalProp_imp, evalProp_and]
          cases evalProp v q₁ <;> cases evalProp v q₂ <;> rfl)
    · intro h12
      by_cases h1 : q₁ ∈ w
      · have h2 := h12 h1
        exact hmax.mem_of_imp h2 hq (.kAxiom (.ax_k q₂ q₁))
      · have hn1 : .neg q₁ ∈ w := (MAXIMAL_CONSISTENT_MEM_NOT hmax hq₁).mpr h1
        refine hmax.mem_of_imp hn1 hq ?_
        apply Proves.of_isPropTautology
        intro v
        simp only [evalProp_imp, evalProp_neg]
        cases evalProp v q₁ <;> cases evalProp v q₂ <;> rfl
  | iff q₁ q₂ ih₁ ih₂ =>
    intro w hw
    have hq₁ : Form.Subformula q₁ p := Form.subformula_of_iff_left hq
    have hq₂ : Form.Subformula q₂ p := Form.subformula_of_iff_right hq
    have hmax := (hW_mem w hw).1
    rw [holds_iff, ← ih₁ hq₁ w hw, ← ih₂ hq₂ w hw]
    constructor
    · intro hiff
      constructor
      · exact fun h1 => MAXIMAL_CONSISTENT_LEMMA hmax (A := [.iff q₁ q₂, q₁])
          (by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hiff
            · rw [List.mem_singleton] at hr'; subst hr'; exact h1)
          hq₂ (by
            simp only [conjList_cons_cons, conjList_singleton]
            apply Proves.of_isPropTautology
            intro v
            simp only [evalProp_imp, evalProp_and, evalProp_iff]
            cases evalProp v q₁ <;> cases evalProp v q₂ <;> rfl)
      · exact fun h2 => MAXIMAL_CONSISTENT_LEMMA hmax (A := [.iff q₁ q₂, q₂])
          (by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hiff
            · rw [List.mem_singleton] at hr'; subst hr'; exact h2)
          hq₁ (by
            simp only [conjList_cons_cons, conjList_singleton]
            apply Proves.of_isPropTautology
            intro v
            simp only [evalProp_imp, evalProp_and, evalProp_iff]
            cases evalProp v q₁ <;> cases evalProp v q₂ <;> rfl)
    · intro heqv
      by_cases h1 : q₁ ∈ w
      · have h2 := heqv.mp h1
        refine MAXIMAL_CONSISTENT_LEMMA hmax (A := [q₁, q₂]) ?_ hq ?_
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact h1
          · rw [List.mem_singleton] at hr'; subst hr'; exact h2
        · simp only [conjList_cons_cons, conjList_singleton]
          apply Proves.of_isPropTautology
          intro v
          simp only [evalProp_imp, evalProp_and, evalProp_iff]
          cases evalProp v q₁ <;> cases evalProp v q₂ <;> rfl
      · have h2 : q₂ ∉ w := fun h => h1 (heqv.mpr h)
        have hn1 : .neg q₁ ∈ w := (MAXIMAL_CONSISTENT_MEM_NOT hmax hq₁).mpr h1
        have hn2 : .neg q₂ ∈ w := (MAXIMAL_CONSISTENT_MEM_NOT hmax hq₂).mpr h2
        refine MAXIMAL_CONSISTENT_LEMMA hmax (A := [.neg q₁, .neg q₂]) ?_ hq ?_
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hn1
          · rw [List.mem_singleton] at hr'; subst hr'; exact hn2
        · simp only [conjList_cons_cons, conjList_singleton]
          apply Proves.of_isPropTautology
          intro v
          simp only [evalProp_imp, evalProp_and, evalProp_neg, evalProp_iff]
          cases evalProp v q₁ <;> cases evalProp v q₂ <;> rfl
  | box q₁ ih =>
    intro w hw
    have hq₁ : Form.Subformula q₁ p := Form.subformula_of_box hq
    rw [hR_box q₁ w hq hw, holds_box]
    have hbin : IsBinaryRelOn R W := (mem_APPR_iff S (W, R)).mp happr |>.1.1.2
    constructor
    · intro hx x hxW hrx
      exact (ih hq₁ x hxW).mp (hx x hrx)
    · intro hx x hrx
      have hxW : x ∈ W := (hbin w x hrx).2
      exact (ih hq₁ x hxW).mpr (hx x hxW hrx)

/-- **Lemma 1.6.7 (`GEN_COUNTERMODEL`, Section 1.6.2.2, Listing 4.22)**:
Any formula `p` is falsified at a maximal consistent subsentence world `m` containing `¬p` in any
`GEN_STANDARD_MODEL S p W R V`. Strictly generalizes the HOLMS statement by omitting the
redundant `¬ Proves S p` premise (which follows from `hmax` and `hnp`). -/
theorem GEN_COUNTERMODEL {S : Form → Prop} {W : Set (List Form)}
    {R : List Form → List Form → Prop} {V : String → List Form → Prop}
    {m : List Form} {p : Form}
    (hmax : MAXIMAL_CONSISTENT S p m) (hnp : .neg p ∈ m)
    (hsubs : ∀ q ∈ m, Form.Subsentence q p) (hmod : GEN_STANDARD_MODEL S p W R V) :
    ¬ holds W R V p m := by
  have hmW : m ∈ W := by
    have hW := (mem_GEN_STANDARD_FRAME_iff S p (W, R)).mp
      ((gen_standard_model_iff S p W R V).mp hmod).1 |>.2.1
    dsimp only at hW
    rw [hW, Set.mem_ofPred_eq]
    exact ⟨hmax, hsubs⟩
  have hp_not : p ∉ m := (MAXIMAL_CONSISTENT_MEM_NOT hmax (Form.subformula_refl p)).mp hnp
  intro hholds
  exact hp_not ((GEN_TRUTH_LEMMA hmod (Form.subformula_refl p) m hmW).mpr hholds)

/-- Exact HOLMS signature of `GEN_COUNTERMODEL` (`HOLMS.tex`, Listing 4.22, lines 707–713),
retaining the explicit `¬ Proves S p` hypothesis alongside the generalized `GEN_COUNTERMODEL`. -/
theorem GEN_COUNTERMODEL_HOLMS {S : Form → Prop} {W : Set (List Form)}
    {R : List Form → List Form → Prop} {V : String → List Form → Prop}
    {m : List Form} {p : Form}
    (_hnot : ¬ Proves S p) (hmax : MAXIMAL_CONSISTENT S p m) (hnp : .neg p ∈ m)
    (hsubs : ∀ q ∈ m, Form.Subsentence q p) (hmod : GEN_STANDARD_MODEL S p W R V) :
    ¬ holds W R V p m :=
  GEN_COUNTERMODEL hmax hnp hsubs hmod

/-- Finiteness of the canonical universe `{w : List Form | MAXIMAL_CONSISTENT S p w ∧
∀ q ∈ w, Form.Subsentence q p}` via `FINITE_NOREPETITION` and `Form.FINITE_SUBSENTENCE`. -/
theorem finite_standard_universe (S : Form → Prop) (p : Form) :
    {w : List Form | MAXIMAL_CONSISTENT S p w ∧ ∀ q ∈ w, Form.Subsentence q p}.Finite := by
  have hfin_sub : {q : Form | Form.Subsentence q p}.Finite := Form.FINITE_SUBSENTENCE p
  refine (FINITE_NOREPETITION hfin_sub).subset ?_
  intro w hw
  rw [Set.mem_ofPred_eq] at hw ⊢
  exact ⟨hw.1.2.1, hw.2⟩

/-! ## Chapter 1 Set-Based Counterparts and Section 4.5 FMP Cardinality Bound (`≤ 2^n`) -/

/-- Set-based `S`-consistency from Chapter 1 (`modal-Logic.tex`, §1.6.2.1): every finite
sublist of `X : Set Form` is `S`-consistent. -/
def SetConsistent (S : Form → Prop) (X : Set Form) : Prop :=
  ∀ l : List Form, (∀ q ∈ l, q ∈ X) → CONSISTENT S l

/-- Set-based `S, p`-maximal consistency from Chapter 1 (`W^p_S`, §1.6.2.1): `X` is a set of
subsentences of `p` that is `S`-consistent and decides every subformula of `p`. -/
def SetMaxConsistent (S : Form → Prop) (p : Form) (X : Set Form) : Prop :=
  SetConsistent S X ∧ (∀ q ∈ X, Form.Subsentence q p) ∧
    ∀ q : Form, Form.Subformula q p → q ∈ X ∨ .neg q ∈ X

/-- Every duplicate-free `S, p`-maximal consistent list `w` of subsentences of `p` induces a
`SetMaxConsistent S p` set `{q | q ∈ w}`. -/
theorem MAXIMAL_CONSISTENT.toSetMaxConsistent {S : Form → Prop} {p : Form} {w : List Form}
    (hmax : MAXIMAL_CONSISTENT S p w) (hsubs : ∀ q ∈ w, Form.Subsentence q p) :
    SetMaxConsistent S p {q | q ∈ w} :=
  ⟨fun _ hl => CONSISTENT_SUBSET_IMP hmax.1 (fun q hq => hl q hq),
    fun q hq => hsubs q hq, fun q hq => hmax.2.2 q hq⟩

/-- Every finite `SetMaxConsistent` set `X` converts back to a duplicate-free `MAXIMAL_CONSISTENT`
list `X.toList`. -/
theorem SetMaxConsistent.to_list {S : Form → Prop} {p : Form} {X : Finset Form}
    (hmax : SetMaxConsistent S p (X : Set Form)) :
    MAXIMAL_CONSISTENT S p X.toList ∧ ∀ q ∈ X.toList, Form.Subsentence q p := by
  refine ⟨⟨hmax.1 X.toList (fun q hq => Finset.mem_coe.mpr (Finset.mem_toList.mp hq)),
    Finset.nodup_toList X, fun q hq => ?_⟩, fun q hq => hmax.2.1 q (Finset.mem_toList.mp hq)⟩
  rcases hmax.2.2 q hq with h | h
  · exact Or.inl (Finset.mem_toList.mpr h)
  · exact Or.inr (Finset.mem_toList.mpr h)

/-- **Section 4.5 FMP Cardinality Bound**:
The number of `S, p`-maximal consistent sets of subsentences of `p` (`MAX^p_S ∩ P(subs(p))`)
is at most `2 ^ (Form.subformulas p).card`. -/
theorem card_setMaxFinset_le_two_pow (S : Form → Prop) (p : Form) :
    Nat.card {X : Finset Form // SetMaxConsistent S p (X : Set Form)} ≤
      2 ^ (Form.subformulas p).card := by
  classical
  let proj : {X : Finset Form // SetMaxConsistent S p (X : Set Form)} →
      (Form.subformulas p).powerset := fun X =>
    ⟨(Form.subformulas p).filter (fun q => q ∈ X.1),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hinj : Function.Injective proj := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ heq
    have hfilt : (Form.subformulas p).filter (fun q => q ∈ X) =
        (Form.subformulas p).filter (fun q => q ∈ Y) := Subtype.ext_iff.mp heq
    have hsub_iff : ∀ q, Form.Subformula q p → (q ∈ X ↔ q ∈ Y) := by
      intro q hq
      have hq' : q ∈ Form.subformulas p := (Form.subformula_iff_mem_subformulas q p).mpr hq
      have hmem := Finset.ext_iff.mp hfilt q
      simpa only [Finset.mem_filter, hq', true_and] using hmem
    apply Subtype.ext
    ext q
    constructor
    · intro hqX
      rcases hX.2.1 q hqX with hsub | ⟨r, rfl, hr⟩
      · exact (hsub_iff q hsub).mp hqX
      · have hrX : r ∉ X := by
          intro hrX
          have hcons : CONSISTENT S [r, .neg r] := hX.1 [r, .neg r] (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_coe.mpr hrX
            · exact Finset.mem_coe.mpr hqX)
          exact CONSISTENT_MEM_NOT_MEM hcons List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrY : r ∉ Y := fun hrY => hrX ((hsub_iff r hr).mpr hrY)
        rcases hY.2.2 r hr with h1 | h2
        · exact False.elim (hrY h1)
        · exact h2
    · intro hqY
      rcases hY.2.1 q hqY with hsub | ⟨r, rfl, hr⟩
      · exact (hsub_iff q hsub).mpr hqY
      · have hrY : r ∉ Y := by
          intro hrY
          have hcons : CONSISTENT S [r, .neg r] := hY.1 [r, .neg r] (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_coe.mpr hrY
            · exact Finset.mem_coe.mpr hqY)
          exact CONSISTENT_MEM_NOT_MEM hcons List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrX : r ∉ X := fun hrX => hrY ((hsub_iff r hr).mp hrX)
        rcases hX.2.2 r hr with h1 | h2
        · exact False.elim (hrX h1)
        · exact h2
  calc Nat.card {X : Finset Form // SetMaxConsistent S p (X : Set Form)}
      ≤ Nat.card ((Form.subformulas p).powerset) :=
        Nat.card_le_card_of_injective proj hinj
    _ = 2 ^ (Form.subformulas p).card := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

end Papers.arxiv_2506_10048

end
