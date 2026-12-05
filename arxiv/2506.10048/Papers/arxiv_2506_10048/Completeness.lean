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

public import Papers.arxiv_2506_10048.MaximalConsistent
public import Papers.arxiv_2506_10048.SoundnessAndCube
import Mathlib.Tactic.Tauto

/-!
# HOLMS Completeness Within the Modal Cube on `List Form`

This module formalizes Section 1.6.2.3 and Section 4.4.2.3 (Lemmas 1.6.8–1.6.9, Theorem 1.6.4,
and Listings `k_completeness.ml`–`gl_completeness.ml`) from Antonella Bilotta, *"Growing a Modular
Framework for Modal Systems- HOLMS: a HOL Light Library"* (`arXiv:2506.10048v1`):

* **Standard Universe & Valuation**: `stdUniverse S p` and `stdVal p`, with nonemptiness and
  finiteness guarantees.
* **Lemma 1.6.8 (`*_MAXIMAL_CONSISTENT`, Section 1.6.2.3)**: Verification that the standard
  frame `(stdUniverse S p, *_STANDARD_REL p)` belongs to its appropriate finite frame class for
  all 8 logics (`K, D, T, K4, S4, B, S5, GL`). For `D`, seriality is established faithfully via a
  genuine `DAx`-consistent successor rather than `x = w`, and `D_standard_rel_not_refl` records
  a counterexample refuting the `x = w` claim in `chapters/Modal-Logic.tex` (lines 2062–2070).
* **Lemma 1.6.9 (`*_ACCESSIBILITY_LEMMA`, Section 1.6.2.3)**: Verification of the box-accessibility
  biconditional for all 8 standard relations.
* **Theorem 1.6.4 (`*_COMPLETENESS_THM` & `*_ADEQUACY_LIST`)**: Completeness and adequacy of all
  8 modal systems over frames with world carrier `List Form`, plus Chapter 3's `GL_ITF_VALID` and
  `GL_COMPLETENESS_THEOREM` (`Previous.tex`, lines 234–239).
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

/-! ## Canonical Universe, Valuation, and Shared Accessibility Helpers -/

/-- Canonical universe `W^p_S` of duplicate-free `S, p`-maximal consistent lists of
subsentences of `p`. -/
def stdUniverse (S : Form → Prop) (p : Form) : Set (List Form) :=
  {w : List Form | MAXIMAL_CONSISTENT S p w ∧ ∀ q ∈ w, Form.Subsentence q p}

@[simp]
theorem mem_stdUniverse_iff (S : Form → Prop) (p : Form) (w : List Form) :
    w ∈ stdUniverse S p ↔ MAXIMAL_CONSISTENT S p w ∧ ∀ q ∈ w, Form.Subsentence q p :=
  Iff.rfl

/-- Canonical valuation `V^p` on `List Form` worlds. -/
def stdVal (p : Form) : String → List Form → Prop :=
  fun a w => .atom a ∈ w ∧ Form.Subformula (.atom a) p

@[simp]
theorem stdVal_apply (p : Form) (a : String) (w : List Form) :
    stdVal p a w ↔ .atom a ∈ w ∧ Form.Subformula (.atom a) p :=
  Iff.rfl

theorem stdUniverse_finite (S : Form → Prop) (p : Form) : (stdUniverse S p).Finite :=
  finite_standard_universe S p

theorem stdUniverse_nonempty {S : Form → Prop} {p : Form} (hnot : ¬ Proves S p) :
    (stdUniverse S p).Nonempty := by
  obtain ⟨m, hmax, _, hsubs⟩ := NONEMPTY_MAXIMAL_CONSISTENT hnot
  exact ⟨m, hmax, hsubs⟩

/-- Extracts all formulas `B` such that `□B ∈ w`. -/
private def unboxList (w : List Form) : List Form :=
  w.filterMap (fun r => match r with | .box B => some B | _ => none)

private theorem mem_unboxList_iff {w : List Form} {B : Form} :
    B ∈ unboxList w ↔ .box B ∈ w := by
  unfold unboxList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    cases r with
    | box C =>
      simp only [Option.some.injEq] at hmatch
      subst hmatch
      exact hr
    | bot | top | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ => simp at hmatch
  · intro hb
    exact ⟨.box B, hb, rfl⟩

/-- Extracts all formulas `E` such that `¬□E ∈ w`. -/
private def unnegBoxList (w : List Form) : List Form :=
  w.filterMap (fun r => match r with | .neg (.box E) => some E | _ => none)

private theorem mem_unnegBoxList_iff {w : List Form} {E : Form} :
    E ∈ unnegBoxList w ↔ .neg (.box E) ∈ w := by
  unfold unnegBoxList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    cases r with
    | neg u =>
      cases u with
      | box F =>
        simp only [Option.some.injEq] at hmatch
        subst hmatch
        exact hr
      | bot | top | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ => simp at hmatch
    | bot | top | atom _ | and _ _ | or _ _ | imp _ _ | iff _ _ | box _ => simp at hmatch
  · intro hnb
    exact ⟨.neg (.box E), hnb, rfl⟩

/-- Extracts all `E` such that `□E` is a subformula of `p` and `¬E ∈ w` (for `B`). -/
private noncomputable def bMirrorList (p : Form) (w : List Form) : List Form :=
  (Form.subformulas p).toList.filterMap
    (fun r => match r with | .box E => if .neg E ∈ w then some E else none | _ => none)

private theorem mem_bMirrorList_iff {p : Form} {w : List Form} {E : Form} :
    E ∈ bMirrorList p w ↔ Form.Subformula (.box E) p ∧ .neg E ∈ w := by
  unfold bMirrorList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    have hsub : Form.Subformula r p :=
      (Form.subformula_iff_mem_subformulas r p).mpr (Finset.mem_toList.mp hr)
    cases r with
    | box F =>
      dsimp only at hmatch
      by_cases hnf : .neg F ∈ w
      · simp only [hnf, ↓reduceIte, Option.some.injEq] at hmatch
        subst hmatch
        exact ⟨hsub, hnf⟩
      · simp only [hnf, ↓reduceIte] at hmatch
        cases hmatch
    | bot | top | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ => simp at hmatch
  · rintro ⟨hsub, hnf⟩
    have hmem : .box E ∈ (Form.subformulas p).toList :=
      Finset.mem_toList.mpr ((Form.subformula_iff_mem_subformulas (.box E) p).mp hsub)
    refine ⟨.box E, hmem, ?_⟩
    simp only [hnf, ↓reduceIte]

/-- Any element of `w` (a list of subsentences of `p`) whose outermost constructor is `.box B`
must satisfy `Form.Subformula (.box B) p`. -/
private theorem subformula_box_of_mem_subsentences {B p : Form} {w : List Form}
    (hsubs : ∀ r ∈ w, Form.Subsentence r p) (hb : .box B ∈ w) :
    Form.Subformula (.box B) p := by
  rcases hsubs (.box B) hb with hsub | ⟨r, heq, _⟩
  · exact hsub
  · cases heq

private theorem subsentence_unbox_of_mem {B p : Form} {w : List Form}
    (hsubs : ∀ r ∈ w, Form.Subsentence r p) (hb : B ∈ unboxList w) :
    Form.Subsentence B p :=
  Or.inl (Form.subformula_of_box
    (subformula_box_of_mem_subsentences hsubs (mem_unboxList_iff.mp hb)))

private theorem subsentence_box_of_mem {B p : Form} {w : List Form}
    (hsubs : ∀ r ∈ w, Form.Subsentence r p) (hb : B ∈ unboxList w) :
    Form.Subsentence (.box B) p :=
  Or.inl (subformula_box_of_mem_subsentences hsubs (mem_unboxList_iff.mp hb))

/-- Common `K`/`D`/`T` accessibility lemma for `GEN_STANDARD_REL S p`. -/
private theorem gen_standard_rel_accessibility {S : Form → Prop} {p q : Form} {w : List Form}
    (hw : w ∈ stdUniverse S p) (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, GEN_STANDARD_REL S p w x → q ∈ x) : .box q ∈ w := by
  rw [mem_stdUniverse_iff] at hw
  by_contra hnot
  have hcons : CONSISTENT S (.neg q :: unboxList w) := by
    rw [consistent_iff]
    intro hprov
    have hiff := MLK_conjList_cons_iff (S := S) (H := ∅) (.neg q) (unboxList w)
    have himp_C_q : Proves S (.imp (conjList (unboxList w)) q) := by
      have hth : Proves S (.imp (.iff (conjList (.neg q :: unboxList w))
            (.and (.neg q) (conjList (unboxList w))))
          (.imp (.neg (conjList (.neg q :: unboxList w)))
            (.imp (conjList (unboxList w)) q))) := by
        apply Proves.of_isPropTautology
        intro v
        simp only [evalProp_imp, evalProp_iff, evalProp_and, evalProp_neg]
        cases evalProp v (conjList (.neg q :: unboxList w)) <;> cases evalProp v q <;>
          cases evalProp v (conjList (unboxList w)) <;> rfl
      exact .mp (.mp hth hiff) hprov
    have hbox_imp : Proves S (.imp (.box (conjList (unboxList w))) (.box q)) :=
      MLK_imp_box himp_C_q
    have hbox_C : Proves S (.imp (conjList ((unboxList w).map Form.box)) (.box q)) :=
      MLK_imp_trans (MLK_box_conjList (unboxList w)) hbox_imp
    have hbox_mem : ∀ r ∈ (unboxList w).map Form.box, r ∈ w := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨B, hB, rfl⟩
      exact mem_unboxList_iff.mp hB
    exact hnot (MAXIMAL_CONSISTENT_LEMMA hw.1 hbox_mem hq hbox_C)
  have hsubsX : ∀ r ∈ .neg q :: unboxList w, Form.Subsentence r p := by
    intro r hr
    rw [List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact Or.inr ⟨q, rfl, Form.subformula_of_box hq⟩
    · exact subsentence_unbox_of_mem hw.2 hr'
  obtain ⟨x, hx_max, hx_subs, hx_sup⟩ := EXTEND_MAXIMAL_CONSISTENT hcons hsubsX
  have hrel : GEN_STANDARD_REL S p w x := by
    rw [gen_standard_rel_iff]
    refine ⟨hw.1, hw.2, hx_max, hx_subs, fun B hB => ?_⟩
    exact hx_sup B (List.mem_cons_of_mem _ (mem_unboxList_iff.mpr hB))
  have hq_in : q ∈ x := hnext x hrel
  have hnq_in : .neg q ∈ x := hx_sup (.neg q) List.mem_cons_self
  exact CONSISTENT_MEM_NOT_MEM hx_max.1 hq_in hnq_in

/-- Common `K4`/`S4` accessibility lemma. -/
private theorem k4_like_accessibility {S : Form → Prop}
    (h4 : ∀ B : Form, Proves S (.imp (.box B) (.box (.box B))))
    {p q : Form} {w : List Form} (hw : w ∈ stdUniverse S p) (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form,
      (GEN_STANDARD_REL S p w x ∧ ∀ B : Form, .box B ∈ w → .box B ∈ x) → q ∈ x) :
    .box q ∈ w := by
  rw [mem_stdUniverse_iff] at hw
  by_contra hnot
  let C := unboxList w
  let BC := C.map Form.box
  let X := .neg q :: (C ++ BC)
  have hcons : CONSISTENT S X := by
    rw [consistent_iff]
    intro hprov
    have hiff := MLK_conjList_cons_iff (S := S) (H := ∅) (.neg q) (C ++ BC)
    have himp_C_q : Proves S (.imp (conjList (C ++ BC)) q) := by
      have hth : Proves S (.imp (.iff (conjList X) (.and (.neg q) (conjList (C ++ BC))))
          (.imp (.neg (conjList X)) (.imp (conjList (C ++ BC)) q))) := by
        apply Proves.of_isPropTautology
        intro v
        simp only [evalProp_imp, evalProp_iff, evalProp_and, evalProp_neg]
        cases evalProp v (conjList X) <;> cases evalProp v q <;>
          cases evalProp v (conjList (C ++ BC)) <;> rfl
      exact .mp (.mp hth hiff) hprov
    have himp_BC_q : Proves S (.imp (conjList BC) (.box q)) := by
      have hsplit :
          Proves S (.imp (conjList BC) (conjList (C.map Form.box ++ BC.map Form.box))) := by
        refine MLK_imp_conjList ?_
        intro r hr
        rw [List.mem_append, List.mem_map, List.mem_map] at hr
        rcases hr with ⟨B, hB, rfl⟩ | ⟨B', hB', rfl⟩
        · exact MLK_conjList_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)
        · rw [List.mem_map] at hB'
          rcases hB' with ⟨B, hB, rfl⟩
          exact MLK_imp_trans (MLK_conjList_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)) (h4 B)
      have hjoin :
          Proves S (.imp (conjList ((C ++ BC).map Form.box)) (.box (conjList (C ++ BC)))) :=
        MLK_box_conjList (C ++ BC)
      have hmap : ((C ++ BC).map Form.box) = C.map Form.box ++ BC.map Form.box := by simp
      rw [hmap] at hjoin
      exact MLK_imp_trans (MLK_imp_trans hsplit hjoin) (MLK_imp_box himp_C_q)
    have hBC_mem : ∀ r ∈ BC, r ∈ w := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨B, hB, rfl⟩
      exact mem_unboxList_iff.mp hB
    exact hnot (MAXIMAL_CONSISTENT_LEMMA hw.1 hBC_mem hq himp_BC_q)
  have hsubsX : ∀ r ∈ X, Form.Subsentence r p := by
    intro r hr
    simp only [X, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hrC | hrBC
    · exact Or.inr ⟨q, rfl, Form.subformula_of_box hq⟩
    · exact subsentence_unbox_of_mem hw.2 hrC
    · rw [List.mem_map] at hrBC
      rcases hrBC with ⟨B, hB, rfl⟩
      exact subsentence_box_of_mem hw.2 hB
  obtain ⟨x, hx_max, hx_subs, hx_sup⟩ := EXTEND_MAXIMAL_CONSISTENT hcons hsubsX
  have hrel : GEN_STANDARD_REL S p w x ∧ ∀ B : Form, .box B ∈ w → .box B ∈ x := by
    refine ⟨?_, fun B hB => hx_sup (.box B) ?_⟩
    · rw [gen_standard_rel_iff]
      refine ⟨hw.1, hw.2, hx_max, hx_subs, fun B hB => hx_sup B ?_⟩
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_unboxList_iff.mpr hB))
    · exact List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.mpr ⟨B, mem_unboxList_iff.mpr hB, rfl⟩))
  have hq_in : q ∈ x := hnext x hrel
  have hnq_in : .neg q ∈ x := hx_sup (.neg q) List.mem_cons_self
  exact CONSISTENT_MEM_NOT_MEM hx_max.1 hq_in hnq_in

/-! ## Lemma 1.6.8 (`*_MAXIMAL_CONSISTENT`) & Erratum #2 (`D`) -/

/-- **Lemma 1.6.8(1) (`K_MAXIMAL_CONSISTENT`, Listing 4.23)**:
`(stdUniverse KAx p, K_STANDARD_REL p)` belongs to `FiniteFrame` whenever `¬ Proves KAx p`. -/
theorem K_MAXIMAL_CONSISTENT {p : Form} (hnot : ¬ Proves KAx p) :
    (stdUniverse KAx p, K_STANDARD_REL p) ∈ FiniteFrame := by
  refine ⟨⟨stdUniverse_nonempty hnot, ?_⟩, stdUniverse_finite KAx p⟩
  rintro w x ⟨h1, h2, h3, h4, _⟩
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- **Lemma 1.6.8(2) (`SERF_MAXIMAL_CONSISTENT`)**:
`(stdUniverse DAx p, D_STANDARD_REL p)` belongs to `SERF` whenever `¬ Proves DAx p`.
The witness `x` for seriality is constructed from `{B | □B ∈ w}` using axiom `D` and
`EXTEND_MAXIMAL_CONSISTENT` (unlike the `x = w` argument in the paper). -/
theorem SERF_MAXIMAL_CONSISTENT {p : Form} (hnot : ¬ Proves DAx p) :
    (stdUniverse DAx p, D_STANDARD_REL p) ∈ SERF := by
  have hfin : (stdUniverse DAx p, D_STANDARD_REL p) ∈ FiniteFrame := by
    refine ⟨⟨stdUniverse_nonempty hnot, ?_⟩, stdUniverse_finite DAx p⟩
    rintro w x ⟨h1, h2, h3, h4, _⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨hfin, hfin.1.2, fun w hw => ?_⟩
  rw [mem_stdUniverse_iff] at hw
  let C := unboxList w
  have hcons : CONSISTENT DAx C := by
    rw [consistent_iff]
    intro hneg
    have hbox_neg : Proves DAx (.box (.neg (conjList C))) := .nec hneg
    have hd : Proves DAx (.imp (.box (conjList C)) (Form.diam (conjList C))) :=
      .sysAxiom ⟨conjList C, rfl⟩
    have hneg_boxC : Proves DAx (.neg (.box (conjList C))) := by
      have hth : Proves DAx (.imp (.imp (.box (conjList C)) (Form.diam (conjList C)))
          (.imp (.box (.neg (conjList C))) (.neg (.box (conjList C))))) := by
        apply Proves.of_isPropTautology
        intro v
        simp only [evalProp_imp, evalProp_neg, evalProp_box, Form.diam_def]
        cases v (.box (conjList C)) <;> cases v (.box (.neg (conjList C))) <;> rfl
      exact .mp (.mp hth hd) hbox_neg
    have hneg_BC : Proves DAx (.neg (conjList (C.map Form.box))) :=
      .mp (MLK_contra (MLK_box_conjList C)) hneg_boxC
    have hC_in : ∀ r ∈ C.map Form.box, r ∈ w := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨B, hB, rfl⟩
      exact mem_unboxList_iff.mp hB
    exact (CONSISTENT_SUBSET_IMP hw.1.1 hC_in) hneg_BC
  have hsubsC : ∀ q ∈ C, Form.Subsentence q p := fun q hq => subsentence_unbox_of_mem hw.2 hq
  obtain ⟨x, hx_max, hx_subs, hx_sup⟩ := EXTEND_MAXIMAL_CONSISTENT hcons hsubsC
  refine ⟨x, ⟨hx_max, hx_subs⟩, ?_⟩
  dsimp only
  rw [d_standard_rel_iff, gen_standard_rel_iff]
  exact ⟨hw.1, hw.2, hx_max, hx_subs, fun B hB => hx_sup B (mem_unboxList_iff.mpr hB)⟩

/-- **Counterexample to the proof of Lemma 1.6.8(2)** (`chapters/Modal-Logic.tex`, lines
2062–2070): choosing `x = w` fails to produce a `D_STANDARD_REL p`-successor for the
unprovable formula `p := □a → a`. -/
theorem D_standard_rel_not_refl :
    let p : Form := .imp (.box (.atom "a")) (.atom "a")
    ∃ w ∈ stdUniverse DAx p, ¬ D_STANDARD_REL p w w := by
  intro p
  obtain ⟨w, hw_max, hnp, hw_subs⟩ := NONEMPTY_MAXIMAL_CONSISTENT not_proves_D_T
  refine ⟨w, ⟨hw_max, hw_subs⟩, fun hrel => ?_⟩
  have hbox_a : .box (.atom "a") ∈ w := by
    refine hw_max.mem_of_imp hnp (Form.subformula_of_imp_left (Form.subformula_refl p)) ?_
    apply Proves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_neg, evalProp_box, evalProp_atom]
    cases v (.box (.atom "a")) <;> cases v (.atom "a") <;> rfl
  have ha_w : .atom "a" ∈ w := by
    rw [d_standard_rel_iff, gen_standard_rel_iff] at hrel
    exact hrel.2.2.2.2 (.atom "a") hbox_a
  have hcons_sub : CONSISTENT DAx [.neg p, .atom "a"] :=
    CONSISTENT_SUBSET_IMP hw_max.1 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hnp
      · exact ha_w)
  rw [consistent_iff] at hcons_sub
  refine hcons_sub ?_
  simp only [conjList_cons_cons, conjList_singleton]
  apply Proves.of_isPropTautology
  intro v
  simp only [p, evalProp_neg, evalProp_and, evalProp_imp, evalProp_box, evalProp_atom]
  cases v (.box (.atom "a")) <;> cases v (.atom "a") <;> rfl

/-- **Lemma 1.6.8(3) (`RF_MAXIMAL_CONSISTENT`, Listing 4.23)**:
`(stdUniverse TAx p, T_STANDARD_REL p)` belongs to `RF` whenever `¬ Proves TAx p`. -/
theorem RF_MAXIMAL_CONSISTENT {p : Form} (hnot : ¬ Proves TAx p) :
    (stdUniverse TAx p, T_STANDARD_REL p) ∈ RF := by
  have hfin : (stdUniverse TAx p, T_STANDARD_REL p) ∈ FiniteFrame := by
    refine ⟨⟨stdUniverse_nonempty hnot, ?_⟩, stdUniverse_finite TAx p⟩
    rintro w x ⟨h1, h2, h3, h4, _⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨hfin.1, hfin.1.2, fun w hw => ?_⟩, hfin.2⟩
  rw [mem_stdUniverse_iff] at hw
  dsimp only
  rw [t_standard_rel_iff, gen_standard_rel_iff]
  refine ⟨hw.1, hw.2, hw.1, hw.2, fun B hB => ?_⟩
  have hsubB : Form.Subformula B p :=
    Form.subformula_of_box (subformula_box_of_mem_subsentences hw.2 hB)
  exact hw.1.mem_of_imp hB hsubB (.sysAxiom ⟨B, rfl⟩)

/-- **Lemma 1.6.8(4) (`TF_MAXIMAL_CONSISTENT`, Listing 4.23)**:
`(stdUniverse K4Ax p, K4_STANDARD_REL p)` belongs to `TF` whenever `¬ Proves K4Ax p`. -/
theorem TF_MAXIMAL_CONSISTENT {p : Form} (hnot : ¬ Proves K4Ax p) :
    (stdUniverse K4Ax p, K4_STANDARD_REL p) ∈ TF := by
  have hfin : (stdUniverse K4Ax p, K4_STANDARD_REL p) ∈ FiniteFrame := by
    refine ⟨⟨stdUniverse_nonempty hnot, ?_⟩, stdUniverse_finite K4Ax p⟩
    rintro w x ⟨⟨h1, h2, h3, h4, _⟩, _⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨hfin.1, hfin.1.2, ?_⟩, hfin.2⟩
  rintro w hw x hx y hy ⟨⟨_, _, _, _, hwx_b⟩, hwx_bb⟩ ⟨⟨_, _, _, _, hxy_b⟩, hxy_bb⟩
  rw [mem_stdUniverse_iff] at hw hy
  refine ⟨⟨hw.1, hw.2, hy.1, hy.2, fun B hB => hxy_b B (hwx_bb B hB)⟩,
    fun B hB => hxy_bb B (hwx_bb B hB)⟩

/-- **Lemma 1.6.8(5) (`S4F_MAXIMAL_CONSISTENT`)**:
`(stdUniverse S4Ax p, S4_STANDARD_REL p)` belongs to `S4F` whenever `¬ Proves S4Ax p`. -/
theorem S4F_MAXIMAL_CONSISTENT {p : Form} (hnot : ¬ Proves S4Ax p) :
    (stdUniverse S4Ax p, S4_STANDARD_REL p) ∈ S4F := by
  have hfin : (stdUniverse S4Ax p, S4_STANDARD_REL p) ∈ FiniteFrame := by
    refine ⟨⟨stdUniverse_nonempty hnot, ?_⟩, stdUniverse_finite S4Ax p⟩
    rintro w x ⟨⟨h1, h2, h3, h4, _⟩, _⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨hfin.1, ⟨hfin.1.2, fun w hw => ?_⟩, ⟨hfin.1.2, ?_⟩⟩, hfin.2⟩
  · rw [mem_stdUniverse_iff] at hw
    refine ⟨⟨hw.1, hw.2, hw.1, hw.2, fun B hB => ?_⟩, fun B hB => hB⟩
    have hsubB : Form.Subformula B p :=
      Form.subformula_of_box (subformula_box_of_mem_subsentences hw.2 hB)
    exact hw.1.mem_of_imp hB hsubB (.sysAxiom (Or.inl ⟨B, rfl⟩))
  · rintro w hw x hx y hy ⟨⟨_, _, _, _, hwx_b⟩, hwx_bb⟩ ⟨⟨_, _, _, _, hxy_b⟩, hxy_bb⟩
    rw [mem_stdUniverse_iff] at hw hy
    exact ⟨⟨hw.1, hw.2, hy.1, hy.2, fun B hB => hxy_b B (hwx_bb B hB)⟩,
      fun B hB => hxy_bb B (hwx_bb B hB)⟩

/-- **Lemma 1.6.8(6) (`BF_MAXIMAL_CONSISTENT`)**:
`(stdUniverse BAx p, B_STANDARD_REL p)` belongs to `BF` whenever `¬ Proves BAx p`. -/
theorem BF_MAXIMAL_CONSISTENT {p : Form} (hnot : ¬ Proves BAx p) :
    (stdUniverse BAx p, B_STANDARD_REL p) ∈ BF := by
  have hfin : (stdUniverse BAx p, B_STANDARD_REL p) ∈ FiniteFrame := by
    refine ⟨⟨stdUniverse_nonempty hnot, ?_⟩, stdUniverse_finite BAx p⟩
    rintro w x ⟨⟨h1, h2, h3, h4, _⟩, _⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨hfin.1, ⟨hfin.1.2, fun w hw => ?_⟩, ⟨hfin.1.2, ?_⟩⟩, hfin.2⟩
  · rw [mem_stdUniverse_iff] at hw
    have href : ∀ B : Form, .box B ∈ w → B ∈ w := fun B hB =>
      hw.1.mem_of_imp hB (Form.subformula_of_box (subformula_box_of_mem_subsentences hw.2 hB))
        (.sysAxiom (Or.inl ⟨B, rfl⟩))
    exact ⟨⟨hw.1, hw.2, hw.1, hw.2, href⟩, href⟩
  · rintro w hw x hx ⟨⟨h1, h2, h3, h4, hwx⟩, hxw⟩
    exact ⟨⟨h3, h4, h1, h2, hxw⟩, hwx⟩

/-- **Lemma 1.6.8(7) (`S5F_MAXIMAL_CONSISTENT`)**:
`(stdUniverse S5Ax p, S5_STANDARD_REL p)` belongs to `S5F` whenever `¬ Proves S5Ax p`. -/
theorem S5F_MAXIMAL_CONSISTENT {p : Form} (hnot : ¬ Proves S5Ax p) :
    (stdUniverse S5Ax p, S5_STANDARD_REL p) ∈ S5F := by
  have hfin : (stdUniverse S5Ax p, S5_STANDARD_REL p) ∈ FiniteFrame := by
    refine ⟨⟨stdUniverse_nonempty hnot, ?_⟩, stdUniverse_finite S5Ax p⟩
    rintro w x ⟨h1, h2, h3, h4, _⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨hfin.1, ⟨hfin.1.2, fun w hw => ?_⟩, ⟨hfin.1.2, ?_⟩⟩, hfin.2⟩
  · rw [mem_stdUniverse_iff] at hw
    exact ⟨hw.1, hw.2, hw.1, hw.2, fun _ => Iff.rfl⟩
  · rintro w hw x hx y hy ⟨_, _, _, _, hwx⟩ ⟨_, _, _, _, hwy⟩
    rw [mem_stdUniverse_iff] at hx hy
    exact ⟨hx.1, hx.2, hy.1, hy.2, fun B => (hwx B).symm.trans (hwy B)⟩

/-- **Lemma 1.6.8(8) (`ITF_MAXIMAL_CONSISTENT`, Listing 4.23)**:
`(stdUniverse GLAx p, GL_STANDARD_REL p)` belongs to `ITF` whenever `¬ Proves GLAx p`. -/
theorem ITF_MAXIMAL_CONSISTENT {p : Form} (hnot : ¬ Proves GLAx p) :
    (stdUniverse GLAx p, GL_STANDARD_REL p) ∈ ITF := by
  have hfin : (stdUniverse GLAx p, GL_STANDARD_REL p) ∈ FiniteFrame := by
    refine ⟨⟨stdUniverse_nonempty hnot, ?_⟩, stdUniverse_finite GLAx p⟩
    rintro w x ⟨⟨h1, h2, h3, h4, _⟩, _⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨hfin, ⟨hfin.1.2, fun w hw hrel => ?_⟩, ⟨hfin.1.2, ?_⟩⟩
  · rcases hrel with ⟨⟨hw_max, _⟩, _, E, hE, hnE⟩
    exact CONSISTENT_MEM_NOT_MEM hw_max.1 hE hnE
  · rintro w hw x hx y hy ⟨⟨_, _, _, _, hwx_b⟩, hwx_bb, E, hEx, hnEw⟩
      ⟨⟨_, _, _, _, hxy_b⟩, hxy_bb, _⟩
    rw [mem_stdUniverse_iff] at hw hy
    exact ⟨⟨hw.1, hw.2, hy.1, hy.2, fun B hB => hxy_b B (hwx_bb B hB)⟩,
      fun B hB => hxy_bb B (hwx_bb B hB), ⟨E, hxy_bb E hEx, hnEw⟩⟩

/-! ## Lemma 1.6.9 (`*_ACCESSIBILITY_LEMMA`) -/

theorem K_ACCESSIBILITY_LEMMA {p q : Form} {w : List Form} (hw : w ∈ stdUniverse KAx p)
    (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, K_STANDARD_REL p w x → q ∈ x) : .box q ∈ w :=
  gen_standard_rel_accessibility hw hq hnext

theorem D_ACCESSIBILITY_LEMMA {p q : Form} {w : List Form} (hw : w ∈ stdUniverse DAx p)
    (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, D_STANDARD_REL p w x → q ∈ x) : .box q ∈ w :=
  gen_standard_rel_accessibility hw hq hnext

theorem T_ACCESSIBILITY_LEMMA {p q : Form} {w : List Form} (hw : w ∈ stdUniverse TAx p)
    (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, T_STANDARD_REL p w x → q ∈ x) : .box q ∈ w :=
  gen_standard_rel_accessibility hw hq hnext

theorem K4_ACCESSIBILITY_LEMMA {p q : Form} {w : List Form} (hw : w ∈ stdUniverse K4Ax p)
    (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, K4_STANDARD_REL p w x → q ∈ x) : .box q ∈ w :=
  k4_like_accessibility (fun B => .sysAxiom ⟨B, rfl⟩) hw hq hnext

theorem S4_ACCESSIBILITY_LEMMA {p q : Form} {w : List Form} (hw : w ∈ stdUniverse S4Ax p)
    (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, S4_STANDARD_REL p w x → q ∈ x) : .box q ∈ w :=
  k4_like_accessibility (fun B => .sysAxiom (Or.inr ⟨B, rfl⟩)) hw hq hnext

theorem B_ACCESSIBILITY_LEMMA {p : Form} {w : List Form} {q : Form}
    (hw : w ∈ stdUniverse BAx p) (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, B_STANDARD_REL p w x → q ∈ x) : .box q ∈ w := by
  rw [mem_stdUniverse_iff] at hw
  by_contra hnot
  let C := unboxList w
  let EList := bMirrorList p w
  let nbE := EList.map (fun E => Form.neg (.box E))
  let X := .neg q :: (C ++ nbE)
  have hcons : CONSISTENT BAx X := by
    rw [consistent_iff]
    intro hprov
    have hiff := MLK_conjList_cons_iff (S := BAx) (H := ∅) (.neg q) (C ++ nbE)
    have himp_C_q : Proves BAx (.imp (conjList (C ++ nbE)) q) := by
      have hth : Proves BAx (.imp (.iff (conjList X) (.and (.neg q) (conjList (C ++ nbE))))
          (.imp (.neg (conjList X)) (.imp (conjList (C ++ nbE)) q))) := by
        apply Proves.of_isPropTautology
        intro v
        simp only [evalProp_imp, evalProp_iff, evalProp_and, evalProp_neg]
        cases evalProp v (conjList X) <;> cases evalProp v q <;>
          cases evalProp v (conjList (C ++ nbE)) <;> rfl
      exact .mp (.mp hth hiff) hprov
    have hneg_imp_box : ∀ E : Form, Proves BAx (.imp (.neg E) (.box (.neg (.box E)))) := by
      intro E
      have hb : Proves BAx (.imp (.neg E) (.box (Form.diam (.neg E)))) :=
        .sysAxiom (Or.inr ⟨.neg E, rfl⟩)
      have hbox_dne : Proves BAx (.iff (.box (.neg (.neg E))) (.box E)) :=
        MLK_iff_box (MLK_not_not_iff E)
      have hdiam_eq : Proves BAx (.iff (Form.diam (.neg E)) (.neg (.box E))) :=
        MLK_iff_neg hbox_dne
      exact MLK_imp_trans hb (MLK_iff_imp1 (MLK_iff_box hdiam_eq))
    have hsplit : Proves BAx (.imp (conjList (C.map Form.box ++ EList.map Form.neg))
        (conjList ((C ++ nbE).map Form.box))) := by
      refine MLK_imp_conjList ?_
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨u, hu, rfl⟩
      rw [List.mem_append] at hu
      rcases hu with huC | huE
      · exact MLK_conjList_mem (List.mem_append_left _ (List.mem_map.mpr ⟨u, huC, rfl⟩))
      · rw [List.mem_map] at huE
        rcases huE with ⟨E, hE, rfl⟩
        exact MLK_imp_trans
          (MLK_conjList_mem (List.mem_append_right _ (List.mem_map.mpr ⟨E, hE, rfl⟩)))
          (hneg_imp_box E)
    have himp_w_q : Proves BAx (.imp (conjList (C.map Form.box ++ EList.map Form.neg)) (.box q)) :=
      MLK_imp_trans (MLK_imp_trans hsplit (MLK_box_conjList (C ++ nbE))) (MLK_imp_box himp_C_q)
    have hw_mem : ∀ r ∈ C.map Form.box ++ EList.map Form.neg, r ∈ w := by
      intro r hr
      rw [List.mem_append, List.mem_map, List.mem_map] at hr
      rcases hr with ⟨B, hB, rfl⟩ | ⟨E, hE, rfl⟩
      · exact mem_unboxList_iff.mp hB
      · exact (mem_bMirrorList_iff.mp hE).2
    exact hnot (MAXIMAL_CONSISTENT_LEMMA hw.1 hw_mem hq himp_w_q)
  have hsubsX : ∀ r ∈ X, Form.Subsentence r p := by
    intro r hr
    simp only [X, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hrC | hrE
    · exact Or.inr ⟨q, rfl, Form.subformula_of_box hq⟩
    · exact subsentence_unbox_of_mem hw.2 hrC
    · rw [List.mem_map] at hrE
      rcases hrE with ⟨E, hE, rfl⟩
      exact Or.inr ⟨.box E, rfl, (mem_bMirrorList_iff.mp hE).1⟩
  obtain ⟨x, hx_max, hx_subs, hx_sup⟩ := EXTEND_MAXIMAL_CONSISTENT hcons hsubsX
  have hrel : B_STANDARD_REL p w x := by
    rw [b_standard_rel_iff, gen_standard_rel_iff]
    refine ⟨⟨hw.1, hw.2, hx_max, hx_subs, fun B hB => hx_sup B ?_⟩, fun E hEx => ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_unboxList_iff.mpr hB))
    · have hboxE_sub : Form.Subformula (.box E) p :=
        subformula_box_of_mem_subsentences hx_subs hEx
      have hE_sub : Form.Subformula E p := Form.subformula_of_box hboxE_sub
      by_contra hEw
      have hnEw : .neg E ∈ w := (MAXIMAL_CONSISTENT_MEM_NOT hw.1 hE_sub).mpr hEw
      have hnEx : .neg (.box E) ∈ x := hx_sup (.neg (.box E))
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨E, mem_bMirrorList_iff.mpr ⟨hboxE_sub, hnEw⟩, rfl⟩)))
      exact CONSISTENT_MEM_NOT_MEM hx_max.1 hEx hnEx
  have hq_in : q ∈ x := hnext x hrel
  have hnq_in : .neg q ∈ x := hx_sup (.neg q) List.mem_cons_self
  exact CONSISTENT_MEM_NOT_MEM hx_max.1 hq_in hnq_in

theorem S5_ACCESSIBILITY_LEMMA {p : Form} {w : List Form} {q : Form}
    (hw : w ∈ stdUniverse S5Ax p) (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, S5_STANDARD_REL p w x → q ∈ x) : .box q ∈ w := by
  rw [mem_stdUniverse_iff] at hw
  by_contra hnot
  let C := unboxList w
  let D := unnegBoxList w
  let BC := C.map Form.box
  let NBD := D.map (fun E => Form.neg (.box E))
  let X := .neg q :: (BC ++ NBD)
  have hcons : CONSISTENT S5Ax X := by
    rw [consistent_iff]
    intro hprov
    have hiff := MLK_conjList_cons_iff (S := S5Ax) (H := ∅) (.neg q) (BC ++ NBD)
    have himp_C_q : Proves S5Ax (.imp (conjList (BC ++ NBD)) q) := by
      have hth : Proves S5Ax (.imp (.iff (conjList X) (.and (.neg q) (conjList (BC ++ NBD))))
          (.imp (.neg (conjList X)) (.imp (conjList (BC ++ NBD)) q))) := by
        apply Proves.of_isPropTautology
        intro v
        simp only [evalProp_imp, evalProp_iff, evalProp_and, evalProp_neg]
        cases evalProp v (conjList X) <;> cases evalProp v q <;>
          cases evalProp v (conjList (BC ++ NBD)) <;> rfl
      exact .mp (.mp hth hiff) hprov
    have hnb_box_nb : ∀ E : Form,
        Proves S5Ax (.imp (.neg (.box E)) (.box (.neg (.box E)))) := by
      intro E
      have h5 : Proves S5Ax (.imp (Form.diam (.neg E)) (.box (Form.diam (.neg E)))) :=
        .sysAxiom (Or.inr ⟨.neg E, rfl⟩)
      have hbox_dne : Proves S5Ax (.iff (.box (.neg (.neg E))) (.box E)) :=
        MLK_iff_box (MLK_not_not_iff E)
      have hdiam_eq : Proves S5Ax (.iff (Form.diam (.neg E)) (.neg (.box E))) :=
        MLK_iff_neg hbox_dne
      exact MLK_imp_trans (MLK_imp_trans (MLK_iff_imp2 hdiam_eq) h5)
        (MLK_iff_imp1 (MLK_iff_box hdiam_eq))
    have hsplit : Proves S5Ax (.imp (conjList (BC ++ NBD))
        (conjList ((BC ++ NBD).map Form.box))) := by
      refine MLK_imp_conjList ?_
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨u, hu, rfl⟩
      rw [List.mem_append] at hu
      rcases hu with huB | huN
      · rw [List.mem_map] at huB
        rcases huB with ⟨B, hB, rfl⟩
        exact MLK_imp_trans
          (MLK_conjList_mem (List.mem_append_left _ (List.mem_map.mpr ⟨B, hB, rfl⟩)))
          (K4_in_S5 B)
      · rw [List.mem_map] at huN
        rcases huN with ⟨E, hE, rfl⟩
        exact MLK_imp_trans
          (MLK_conjList_mem (List.mem_append_right _ (List.mem_map.mpr ⟨E, hE, rfl⟩)))
          (hnb_box_nb E)
    have himp_w_q : Proves S5Ax (.imp (conjList (BC ++ NBD)) (.box q)) :=
      MLK_imp_trans (MLK_imp_trans hsplit (MLK_box_conjList (BC ++ NBD))) (MLK_imp_box himp_C_q)
    have hw_mem : ∀ r ∈ BC ++ NBD, r ∈ w := by
      intro r hr
      rw [List.mem_append, List.mem_map, List.mem_map] at hr
      rcases hr with ⟨B, hB, rfl⟩ | ⟨E, hE, rfl⟩
      · exact mem_unboxList_iff.mp hB
      · exact mem_unnegBoxList_iff.mp hE
    exact hnot (MAXIMAL_CONSISTENT_LEMMA hw.1 hw_mem hq himp_w_q)
  have hsubsX : ∀ r ∈ X, Form.Subsentence r p := by
    intro r hr
    simp only [X, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hrBC | hrNBD
    · exact Or.inr ⟨q, rfl, Form.subformula_of_box hq⟩
    · rw [List.mem_map] at hrBC
      rcases hrBC with ⟨B, hB, rfl⟩
      exact subsentence_box_of_mem hw.2 hB
    · rw [List.mem_map] at hrNBD
      rcases hrNBD with ⟨E, hE, rfl⟩
      exact hw.2 (.neg (.box E)) (mem_unnegBoxList_iff.mp hE)
  obtain ⟨x, hx_max, hx_subs, hx_sup⟩ := EXTEND_MAXIMAL_CONSISTENT hcons hsubsX
  have hrel : S5_STANDARD_REL p w x := by
    rw [s5_standard_rel_iff]
    refine ⟨hw.1, hw.2, hx_max, hx_subs, fun B => ⟨fun hBw => hx_sup (.box B) ?_, fun hBx => ?_⟩⟩
    · exact List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨B, mem_unboxList_iff.mpr hBw, rfl⟩))
    · have hboxB_sub : Form.Subformula (.box B) p :=
        subformula_box_of_mem_subsentences hx_subs hBx
      by_contra hBw
      have hnBw : .neg (.box B) ∈ w := (MAXIMAL_CONSISTENT_MEM_NOT hw.1 hboxB_sub).mpr hBw
      have hnBx : .neg (.box B) ∈ x := hx_sup (.neg (.box B))
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨B, mem_unnegBoxList_iff.mpr hnBw, rfl⟩)))
      exact CONSISTENT_MEM_NOT_MEM hx_max.1 hBx hnBx
  have hq_in : q ∈ x := hnext x hrel
  have hnq_in : .neg q ∈ x := hx_sup (.neg q) List.mem_cons_self
  exact CONSISTENT_MEM_NOT_MEM hx_max.1 hq_in hnq_in

theorem GL_ACCESSIBILITY_LEMMA {p : Form} {w : List Form} {q : Form}
    (hw : w ∈ stdUniverse GLAx p) (hq : Form.Subformula (.box q) p)
    (hnext : ∀ x : List Form, GL_STANDARD_REL p w x → q ∈ x) : .box q ∈ w := by
  rw [mem_stdUniverse_iff] at hw
  by_contra hnot
  let C := unboxList w
  let BC := C.map Form.box
  let X := .neg q :: .box q :: (C ++ BC)
  have hcons : CONSISTENT GLAx X := by
    rw [consistent_iff]
    intro hprov
    have hiff1 := MLK_conjList_cons_iff (S := GLAx) (H := ∅) (.neg q) (.box q :: (C ++ BC))
    have hiff2 := MLK_conjList_cons_iff (S := GLAx) (H := ∅) (.box q) (C ++ BC)
    have himp_C_lob : Proves GLAx (.imp (conjList (C ++ BC)) (.imp (.box q) q)) := by
      have hth : Proves GLAx
          (.imp (.iff (conjList X) (.and (.neg q) (conjList (.box q :: (C ++ BC)))))
          (.imp (.iff (conjList (.box q :: (C ++ BC))) (.and (.box q) (conjList (C ++ BC))))
          (.imp (.neg (conjList X)) (.imp (conjList (C ++ BC)) (.imp (.box q) q))))) := by
        apply Proves.of_isPropTautology
        intro v
        simp only [evalProp_imp, evalProp_iff, evalProp_and, evalProp_neg]
        cases evalProp v (conjList X) <;> cases evalProp v q <;>
          cases evalProp v (conjList (.box q :: (C ++ BC))) <;>
          cases evalProp v (.box q) <;> cases evalProp v (conjList (C ++ BC)) <;> rfl
      exact .mp (.mp (.mp hth hiff1) hiff2) hprov
    have hsplit :
        Proves GLAx (.imp (conjList BC) (conjList (C.map Form.box ++ BC.map Form.box))) := by
      refine MLK_imp_conjList ?_
      intro r hr
      rw [List.mem_append, List.mem_map, List.mem_map] at hr
      rcases hr with ⟨B, hB, rfl⟩ | ⟨B', hB', rfl⟩
      · exact MLK_conjList_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)
      · rw [List.mem_map] at hB'
        rcases hB' with ⟨B, hB, rfl⟩
        exact MLK_imp_trans (MLK_conjList_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)) (GL_schema_4 B)
    have hjoin :
        Proves GLAx (.imp (conjList ((C ++ BC).map Form.box)) (.box (conjList (C ++ BC)))) :=
      MLK_box_conjList (C ++ BC)
    have hmap : ((C ++ BC).map Form.box) = C.map Form.box ++ BC.map Form.box := by simp
    rw [hmap] at hjoin
    have himp_BC_lob : Proves GLAx (.imp (conjList BC) (.box (.imp (.box q) q))) :=
      MLK_imp_trans (MLK_imp_trans hsplit hjoin) (MLK_imp_box himp_C_lob)
    have himp_BC_q : Proves GLAx (.imp (conjList BC) (.box q)) :=
      MLK_imp_trans himp_BC_lob (.sysAxiom ⟨q, rfl⟩)
    have hBC_mem : ∀ r ∈ BC, r ∈ w := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨B, hB, rfl⟩
      exact mem_unboxList_iff.mp hB
    exact hnot (MAXIMAL_CONSISTENT_LEMMA hw.1 hBC_mem hq himp_BC_q)
  have hsubsX : ∀ r ∈ X, Form.Subsentence r p := by
    intro r hr
    simp only [X, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | rfl | hrC | hrBC
    · exact Or.inr ⟨q, rfl, Form.subformula_of_box hq⟩
    · exact Or.inl hq
    · exact subsentence_unbox_of_mem hw.2 hrC
    · rw [List.mem_map] at hrBC
      rcases hrBC with ⟨B, hB, rfl⟩
      exact subsentence_box_of_mem hw.2 hB
  obtain ⟨x, hx_max, hx_subs, hx_sup⟩ := EXTEND_MAXIMAL_CONSISTENT hcons hsubsX
  have hnq_w : .neg (.box q) ∈ w := (MAXIMAL_CONSISTENT_MEM_NOT hw.1 hq).mpr hnot
  have hrel : GL_STANDARD_REL p w x := by
    rw [gl_standard_rel_iff, gen_standard_rel_iff]
    refine ⟨⟨hw.1, hw.2, hx_max, hx_subs, fun B hB => hx_sup B ?_⟩,
      fun B hB => hx_sup (.box B) ?_, ⟨q, hx_sup (.box q) ?_, hnq_w⟩⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (mem_unboxList_iff.mpr hB)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.mpr ⟨B, mem_unboxList_iff.mpr hB, rfl⟩)))
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hq_in : q ∈ x := hnext x hrel
  have hnq_in : .neg q ∈ x := hx_sup (.neg q) List.mem_cons_self
  exact CONSISTENT_MEM_NOT_MEM hx_max.1 hq_in hnq_in

/-! ## Theorem 1.6.4 (`*_COMPLETENESS_THM` on `List Form`) & `*_ADEQUACY_LIST` -/

/-- General bridge assembling `GEN_STANDARD_MODEL` from appropriate-frame membership and
both directions of the box-accessibility property. -/
private theorem completeness_list_of_standard {S : Form → Prop} {p : Form} (hnot : ¬ Proves S p)
    {R : List Form → List Form → Prop} (happr : (stdUniverse S p, R) ∈ APPR S)
    (hacc : ∀ q w, Form.Subformula (.box q) p → w ∈ stdUniverse S p →
      (.box q ∈ w ↔ ∀ x : List Form, R w x → q ∈ x)) :
    ¬ valid (APPR S : Set (Set (List Form) × (List Form → List Form → Prop))) p := by
  have hmod : GEN_STANDARD_MODEL S p (stdUniverse S p) R (stdVal p) :=
    ⟨⟨happr, rfl, hacc⟩, fun _ _ _ => Iff.rfl⟩
  obtain ⟨m, hm_max, hm_np, hm_subs⟩ := NONEMPTY_MAXIMAL_CONSISTENT hnot
  intro hval
  exact GEN_COUNTERMODEL hm_max hm_np hm_subs hmod
    (hval (stdUniverse S p, R) happr (stdVal p) m ⟨hm_max, hm_subs⟩)

/-- **Theorem 1.6.4(1) (`K_COMPLETENESS_THM`, Listing 4.23)**:
Every formula valid in all finite frames on `List Form` is provable in `K`. -/
theorem K_COMPLETENESS_THM {p : Form}
    (h : valid (FiniteFrame : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves KAx p := by
  by_contra hnot
  have happr : (stdUniverse KAx p, K_STANDARD_REL p) ∈ APPR KAx := by
    rw [← FINITE_FRAME_APPR_K]
    exact K_MAXIMAL_CONSISTENT hnot
  refine completeness_list_of_standard hnot happr ?_ ?_
  · intro q w hq hw
    exact ⟨fun hb x hrel => hrel.2.2.2.2 q hb, K_ACCESSIBILITY_LEMMA hw hq⟩
  · rwa [← FINITE_FRAME_APPR_K]

/-- **Theorem 1.6.4(2) (`D_COMPLETENESS_THM`)**:
Every formula valid in all finite serial frames `SERF` on `List Form` is provable in `D`. -/
theorem D_COMPLETENESS_THM {p : Form}
    (h : valid (SERF : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves DAx p := by
  by_contra hnot
  have happr : (stdUniverse DAx p, D_STANDARD_REL p) ∈ APPR DAx := by
    rw [← SERF_APPR_D]
    exact SERF_MAXIMAL_CONSISTENT hnot
  refine completeness_list_of_standard hnot happr ?_ ?_
  · intro q w hq hw
    exact ⟨fun hb x hrel => hrel.2.2.2.2 q hb, D_ACCESSIBILITY_LEMMA hw hq⟩
  · rwa [← SERF_APPR_D]

/-- **Theorem 1.6.4(3) (`T_COMPLETENESS_THM`, Listing 4.23)**:
Every formula valid in all finite reflexive frames `RF` on `List Form` is provable in `T`. -/
theorem T_COMPLETENESS_THM {p : Form}
    (h : valid (RF : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves TAx p := by
  by_contra hnot
  have happr : (stdUniverse TAx p, T_STANDARD_REL p) ∈ APPR TAx := by
    rw [← RF_APPR_T]
    exact RF_MAXIMAL_CONSISTENT hnot
  refine completeness_list_of_standard hnot happr ?_ ?_
  · intro q w hq hw
    exact ⟨fun hb x hrel => hrel.2.2.2.2 q hb, T_ACCESSIBILITY_LEMMA hw hq⟩
  · rwa [← RF_APPR_T]

/-- **Theorem 1.6.4(4) (`K4_COMPLETENESS_THM`, Listing 4.23)**:
Every formula valid in all finite transitive frames `TF` on `List Form` is provable in `K4`. -/
theorem K4_COMPLETENESS_THM {p : Form}
    (h : valid (TF : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves K4Ax p := by
  by_contra hnot
  have happr : (stdUniverse K4Ax p, K4_STANDARD_REL p) ∈ APPR K4Ax := by
    rw [← TF_APPR_K4]
    exact TF_MAXIMAL_CONSISTENT hnot
  refine completeness_list_of_standard hnot happr ?_ ?_
  · intro q w hq hw
    exact ⟨fun hb x hrel => hrel.1.2.2.2.2 q hb, K4_ACCESSIBILITY_LEMMA hw hq⟩
  · rwa [← TF_APPR_K4]

/-- **Theorem 1.6.4(5) (`S4_COMPLETENESS_THM`)**:
Every formula valid in `S4F` on `List Form` is provable in `S4`. -/
theorem S4_COMPLETENESS_THM {p : Form}
    (h : valid (S4F : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves S4Ax p := by
  by_contra hnot
  have happr : (stdUniverse S4Ax p, S4_STANDARD_REL p) ∈ APPR S4Ax := by
    rw [← S4F_APPR_S4]
    exact S4F_MAXIMAL_CONSISTENT hnot
  refine completeness_list_of_standard hnot happr ?_ ?_
  · intro q w hq hw
    exact ⟨fun hb x hrel => hrel.1.2.2.2.2 q hb, S4_ACCESSIBILITY_LEMMA hw hq⟩
  · rwa [← S4F_APPR_S4]

/-- **Theorem 1.6.4(6) (`B_COMPLETENESS_THM`)**:
Every formula valid in `BF` on `List Form` is provable in `B`. -/
theorem B_COMPLETENESS_THM {p : Form}
    (h : valid (BF : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves BAx p := by
  by_contra hnot
  have happr : (stdUniverse BAx p, B_STANDARD_REL p) ∈ APPR BAx := by
    rw [← BF_APPR_B]
    exact BF_MAXIMAL_CONSISTENT hnot
  refine completeness_list_of_standard hnot happr ?_ ?_
  · intro q w hq hw
    exact ⟨fun hb x hrel => hrel.1.2.2.2.2 q hb, B_ACCESSIBILITY_LEMMA hw hq⟩
  · rwa [← BF_APPR_B]

/-- **Theorem 1.6.4(7) (`S5_COMPLETENESS_THM`)**:
Every formula valid in `S5F` on `List Form` is provable in `S5`. -/
theorem S5_COMPLETENESS_THM {p : Form}
    (h : valid (S5F : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves S5Ax p := by
  by_contra hnot
  have happr : (stdUniverse S5Ax p, S5_STANDARD_REL p) ∈ APPR S5Ax := by
    rw [← S5F_APPR_S5]
    exact S5F_MAXIMAL_CONSISTENT hnot
  refine completeness_list_of_standard hnot happr ?_ ?_
  · intro q w hq hw
    refine ⟨fun hb x hrel => ?_, S5_ACCESSIBILITY_LEMMA hw hq⟩
    have hbq_x : .box q ∈ x := (hrel.2.2.2.2 q).mp hb
    exact hrel.2.2.1.mem_of_imp hbq_x (Form.subformula_of_box hq) (.sysAxiom (Or.inl ⟨q, rfl⟩))
  · rwa [← S5F_APPR_S5]

/-- **Theorem 1.6.4(8) (`GL_COMPLETENESS_THM`, Listing 4.23)**:
Every formula valid in `ITF` on `List Form` is provable in `GL`. -/
theorem GL_COMPLETENESS_THM {p : Form}
    (h : valid (ITF : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves GLAx p := by
  by_contra hnot
  have happr : (stdUniverse GLAx p, GL_STANDARD_REL p) ∈ APPR GLAx := by
    rw [← ITF_APPR_GL]
    exact ITF_MAXIMAL_CONSISTENT hnot
  refine completeness_list_of_standard hnot happr ?_ ?_
  · intro q w hq hw
    exact ⟨fun hb x hrel => hrel.1.2.2.2.2 q hb, GL_ACCESSIBILITY_LEMMA hw hq⟩
  · rwa [← ITF_APPR_GL]

/-- Adequacy equivalences on `List Form` for all 8 systems of the modal cube. -/
theorem K_ADEQUACY_LIST (p : Form) :
    Proves KAx p ↔ valid (FiniteFrame : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  ⟨fun hp => K_APPR_VALID hp (by simp), K_COMPLETENESS_THM⟩

theorem D_ADEQUACY_LIST (p : Form) :
    Proves DAx p ↔ valid (SERF : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  ⟨fun hp => D_APPR_VALID hp (by simp), D_COMPLETENESS_THM⟩

theorem T_ADEQUACY_LIST (p : Form) :
    Proves TAx p ↔ valid (RF : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  ⟨fun hp => T_APPR_VALID hp (by simp), T_COMPLETENESS_THM⟩

theorem K4_ADEQUACY_LIST (p : Form) :
    Proves K4Ax p ↔ valid (TF : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  ⟨fun hp => K4_APPR_VALID hp (by simp), K4_COMPLETENESS_THM⟩

theorem S4_ADEQUACY_LIST (p : Form) :
    Proves S4Ax p ↔ valid (S4F : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  ⟨fun hp => S4_APPR_VALID hp (by simp), S4_COMPLETENESS_THM⟩

theorem B_ADEQUACY_LIST (p : Form) :
    Proves BAx p ↔ valid (BF : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  ⟨fun hp => B_APPR_VALID hp (by simp), B_COMPLETENESS_THM⟩

theorem S5_ADEQUACY_LIST (p : Form) :
    Proves S5Ax p ↔ valid (S5F : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  ⟨fun hp => S5_APPR_VALID hp (by simp), S5_COMPLETENESS_THM⟩

theorem GL_ADEQUACY_LIST (p : Form) :
    Proves GLAx p ↔ valid (ITF : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  ⟨fun hp => GL_APPR_VALID hp (by simp), GL_COMPLETENESS_THM⟩

/-- **GL Soundness w.r.t. `ITF` (`GL_ITF_VALID`, Chapter 3, `Previous.tex` lines 234–235)**:
Every theorem of `GL` is valid in all finite irreflexive transitive frames `ITF`. -/
theorem GL_ITF_VALID {α : Type*} {p : Form} (hp : Proves GLAx p) :
    valid (ITF : Set (Set α × (α → α → Prop))) p :=
  GL_APPR_VALID hp (by simp)

/-- **GL Completeness w.r.t. `ITF` (`COMPLETENESS_THEOREM`, Chapter 3, `Previous.tex` lines
237–238)**: Every formula valid in all finite irreflexive transitive frames `ITF` on `List Form`
is provable in `GL`. -/
theorem GL_COMPLETENESS_THEOREM {p : Form}
    (h : valid (ITF : Set (Set (List Form) × (List Form → List Form → Prop))) p) :
    Proves GLAx p :=
  GL_COMPLETENESS_THM h

end Papers.arxiv_2506_10048

end
