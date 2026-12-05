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

public import Papers.arxiv_2506_10048.HilbertDeduction
import Mathlib.Tactic.Tauto

/-!
# HOLMS Modal Rules, Iterated Conjunctions, Uniform Substitution, and `K` Soundness

This module formalizes Sections 1.3, 1.3.1, and 4.3 (Listings 4.9–4.10 & 4.21) from Antonella
Bilotta, *"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`):

* **Classical & Modal Rules (Theorem 1.3.3 & Lemma 1.3.4)**: disjunction, bi-implication,
  shunting/uncurrying, contraposition, double negation, `MLK_imp_box` (Theorem 1.3.3),
  `MLK_box_mp`, `MLK_iff_box`, and `MLK_box_and` / `MLK_box_and_inv` / `MLK_box_and_iff`
  (Lemma 1.3.4).
* **Iterated Conjunctions (`conjList`, Listing 4.21)**: semantic characterization `holds_conjList`
  and syntactic rules `MLK_conjList_mem`, `MLK_imp_conjList`, `MLK_box_conjList`,
  `MLK_box_conjList_inv`, and `MLK_box_conjList_iff`.
* **Uniform Substitution (Listing 4.10)**: `KAxiom.psubst`, closure `isSubstClosed_*` for all
  normal systems (`K` through `GL`), `SUBSTITUTION_LEMMA`, `SUBST_IMP`, `SUBST_IMP_HYP`,
  `SUBSTITUTION_IFF_LEMMA`, and semantic substitution laws `holds_psubst_iff`, `holdsIn_psubst`,
  and `valid_psubst`.
* **Soundness of Minimal Normal Modal Logic `K` (Theorem 1.3.2)**: `KAxiom.holds`,
  `KAxiom.holdsIn`, `ModProves.holds_of_hyps`, `ModProves.holdsIn_of_hyps`, `K_SOUNDNESS`, and
  countermodels showing that necessitation and substitution fail to preserve local truth
  (`rn_not_preserves_local_truth`, `sub_not_preserves_local_truth`).
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u

/-! ## Additional Classical `MLK_*` Combinators -/

/-- Left disjunction introduction theorem `[S . H |~ p → (p ∨ q)]` (`MLK_or_introl_th`). -/
theorem MLK_or_introl_th {S : Form → Prop} {H : Set Form} (p q : Form) :
    ModProves S H (.imp p (.or p q)) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp, evalProp_or]
  cases evalProp v p <;> cases evalProp v q <;> rfl

/-- Right disjunction introduction theorem `[S . H |~ q → (p ∨ q)]` (`MLK_or_intror_th`). -/
theorem MLK_or_intror_th {S : Form → Prop} {H : Set Form} (p q : Form) :
    ModProves S H (.imp q (.or p q)) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp, evalProp_or]
  cases evalProp v p <;> cases evalProp v q <;> rfl

/-- Left disjunction introduction rule (`MLK_or_introl`). -/
theorem MLK_or_introl {S : Form → Prop} {H : Set Form} {p : Form} (q : Form)
    (hp : ModProves S H p) : ModProves S H (.or p q) :=
  .mp (MLK_or_introl_th p q) hp

/-- Right disjunction introduction rule (`MLK_or_intror`). -/
theorem MLK_or_intror {S : Form → Prop} {H : Set Form} (p : Form) {q : Form}
    (hq : ModProves S H q) : ModProves S H (.or p q) :=
  .mp (MLK_or_intror_th p q) hq

/-- Disjunction elimination theorem `[S . H |~ (p → r) → ((q → r) → ((p ∨ q) → r))]`
(`MLK_or_elim_th`). -/
theorem MLK_or_elim_th {S : Form → Prop} {H : Set Form} (p q r : Form) :
    ModProves S H (.imp (.imp p r) (.imp (.imp q r) (.imp (.or p q) r))) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp, evalProp_or]
  cases evalProp v p <;> cases evalProp v q <;> cases evalProp v r <;> rfl

/-- Disjunction elimination rule (`MLK_or_elim`). -/
theorem MLK_or_elim {S : Form → Prop} {H : Set Form} {p q r : Form}
    (hpq : ModProves S H (.or p q)) (hpr : ModProves S H (.imp p r))
    (hqr : ModProves S H (.imp q r)) : ModProves S H r :=
  .mp (.mp (.mp (MLK_or_elim_th p q r) hpr) hqr) hpq

/-- Reflexivity of bi-implication `[S . H |~ p ↔ p]` (`MLK_iff_refl`). -/
theorem MLK_iff_refl {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.iff p p) :=
  MLK_iff_intro (MLK_imp_refl p) (MLK_imp_refl p)

/-- Symmetry of bi-implication (`MLK_iff_symm`). -/
theorem MLK_iff_symm {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.iff p q)) : ModProves S H (.iff q p) :=
  MLK_iff_intro (MLK_iff_imp2 h) (MLK_iff_imp1 h)

/-- Transitivity of bi-implication (`MLK_iff_trans`). -/
theorem MLK_iff_trans {S : Form → Prop} {H : Set Form} {p q r : Form}
    (hpq : ModProves S H (.iff p q)) (hqr : ModProves S H (.iff q r)) :
    ModProves S H (.iff p r) :=
  MLK_iff_intro (MLK_imp_trans (MLK_iff_imp1 hpq) (MLK_iff_imp1 hqr))
    (MLK_imp_trans (MLK_iff_imp2 hqr) (MLK_iff_imp2 hpq))

/-- Currying / shunting rule: if `[S . H |~ (p ∧ q) → r]`, then `[S . H |~ p → (q → r)]`
(`MLK_shunt`, Listing 4.9). -/
theorem MLK_shunt {S : Form → Prop} {H : Set Form} {p q r : Form}
    (h : ModProves S H (.imp (.and p q) r)) : ModProves S H (.imp p (.imp q r)) := by
  have hth : ModProves S H (.imp (.imp (.and p q) r) (.imp p (.imp q r))) := by
    apply ModProves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_and]
    cases evalProp v p <;> cases evalProp v q <;> cases evalProp v r <;> rfl
  exact .mp hth h

/-- Uncurrying / antecedent conjunction rule: if `[S . H |~ p → (q → r)]`, then
`[S . H |~ (p ∧ q) → r]` (`MLK_ante_conj`). -/
theorem MLK_ante_conj {S : Form → Prop} {H : Set Form} {p q r : Form}
    (h : ModProves S H (.imp p (.imp q r))) : ModProves S H (.imp (.and p q) r) := by
  have hth : ModProves S H (.imp (.imp p (.imp q r)) (.imp (.and p q) r)) := by
    apply ModProves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_and]
    cases evalProp v p <;> cases evalProp v q <;> cases evalProp v r <;> rfl
  exact .mp hth h

/-- Contraposition rule: if `[S . H |~ p → q]`, then `[S . H |~ ¬q → ¬p]` (`MLK_contra`). -/
theorem MLK_contra {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.imp p q)) : ModProves S H (.imp (.neg q) (.neg p)) := by
  have hth : ModProves S H (.imp (.imp p q) (.imp (.neg q) (.neg p))) := by
    apply ModProves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_neg]
    cases evalProp v p <;> cases evalProp v q <;> rfl
  exact .mp hth h

/-- Inverse contraposition rule: if `[S . H |~ ¬q → ¬p]`, then `[S . H |~ p → q]`
(`MLK_contra_inv`). -/
theorem MLK_contra_inv {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.imp (.neg q) (.neg p))) : ModProves S H (.imp p q) := by
  have hth : ModProves S H (.imp (.imp (.neg q) (.neg p)) (.imp p q)) := by
    apply ModProves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_neg]
    cases evalProp v p <;> cases evalProp v q <;> rfl
  exact .mp hth h

/-- Double negation elimination theorem `[S . H |~ ¬¬p → p]` (`MLK_not_not_th`). -/
theorem MLK_not_not_th {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.imp (.neg (.neg p)) p) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp, evalProp_neg]
  cases evalProp v p <;> rfl

/-- Double negation introduction theorem `[S . H |~ p → ¬¬p]` (`MLK_imp_not_not_th`). -/
theorem MLK_imp_not_not_th {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.imp p (.neg (.neg p))) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp, evalProp_neg]
  cases evalProp v p <;> rfl

/-- Double negation equivalence `[S . H |~ ¬¬p ↔ p]` (`MLK_not_not_iff`). -/
theorem MLK_not_not_iff {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.iff (.neg (.neg p)) p) :=
  MLK_iff_intro (MLK_not_not_th p) (MLK_imp_not_not_th p)

/-- Congruence of negation under bi-implication (`MLK_iff_neg`). -/
theorem MLK_iff_neg {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.iff p q)) : ModProves S H (.iff (.neg p) (.neg q)) :=
  MLK_iff_intro (MLK_contra (MLK_iff_imp2 h)) (MLK_contra (MLK_iff_imp1 h))

/-! ## Section 1.3 & Listings 4.9 & 4.21: Modal Rules and Iterated Conjunctions -/

/-- **Theorem 1.3.3 (`MLK_imp_box`, Section 1.3, Listing 4.9)**:
If `p → q` is a theorem of `S` (`[S . ∅ |~ p → q]`), then `[S . H |~ □p → □q]`. -/
theorem MLK_imp_box {S : Form → Prop} {H : Set Form} {p q : Form}
    (hpq : Proves S (.imp p q)) : ModProves S H (.imp (.box p) (.box q)) :=
  .mp (.kAxiom (.box_imp p q)) (.nec hpq)

/-- Monotonicity of `□` on theorems of `S` (Theorem 1.3.3). -/
theorem Proves.imp_box {S : Form → Prop} {p q : Form}
    (hpq : Proves S (.imp p q)) : Proves S (.imp (.box p) (.box q)) :=
  MLK_imp_box hpq

/-- Internalized distribution rule (`MLK_box_mp`). -/
theorem MLK_box_mp {S : Form → Prop} {H : Set Form} {p q : Form}
    (hpq : ModProves S H (.box (.imp p q))) (hp : ModProves S H (.box p)) :
    ModProves S H (.box q) :=
  .mp (.mp (.kAxiom (.box_imp p q)) hpq) hp

/-- Congruence of `□` under provable equivalence (`MLK_iff_box`). -/
theorem MLK_iff_box {S : Form → Prop} {H : Set Form} {p q : Form}
    (hpq : Proves S (.iff p q)) : ModProves S H (.iff (.box p) (.box q)) :=
  MLK_iff_intro (MLK_imp_box (MLK_iff_imp1 hpq)) (MLK_imp_box (MLK_iff_imp2 hpq))

/-- **Lemma 1.3.4 (Right-to-Left, `MLK_box_and`, Section 1.3, Listing 4.9)**:
In every normal modal system `S`, `[S . H |~ (□p ∧ □q) → □(p ∧ q)]`. -/
theorem MLK_box_and {S : Form → Prop} {H : Set Form} (p q : Form) :
    ModProves S H (.imp (.and (.box p) (.box q)) (.box (.and p q))) := by
  have h1 : ModProves S H (.imp (.box p) (.box (.imp q (.and p q)))) :=
    MLK_imp_box (MLK_and_pair_th p q)
  have h2 : ModProves S H (.imp (.box (.imp q (.and p q))) (.imp (.box q) (.box (.and p q)))) :=
    .kAxiom (.box_imp q (.and p q))
  exact MLK_ante_conj (MLK_imp_trans h1 h2)

/-- **Lemma 1.3.4 (Left-to-Right, `MLK_box_and_inv`, Section 1.3)**:
In every normal modal system `S`, `[S . H |~ □(p ∧ q) → (□p ∧ □q)]`. -/
theorem MLK_box_and_inv {S : Form → Prop} {H : Set Form} (p q : Form) :
    ModProves S H (.imp (.box (.and p q)) (.and (.box p) (.box q))) := by
  rw [(MODPROVES_DEDUCTION_LEMMA)]
  have hbox : ModProves S (insert (.box (.and p q)) H) (.box (.and p q)) :=
    .hyp (Set.mem_insert _ H)
  have hp : ModProves S (insert (.box (.and p q)) H) (.box p) :=
    .mp (MLK_imp_box (MLK_and_left_th p q)) hbox
  have hq : ModProves S (insert (.box (.and p q)) H) (.box q) :=
    .mp (MLK_imp_box (MLK_and_right_th p q)) hbox
  exact MLK_and_intro hp hq

/-- **Lemma 1.3.4 (`MLK_box_and_iff`, Section 1.3)**:
In every normal modal system `S`, `[S . H |~ □(p ∧ q) ↔ (□p ∧ □q)]`. -/
theorem MLK_box_and_iff {S : Form → Prop} {H : Set Form} (p q : Form) :
    ModProves S H (.iff (.box (.and p q)) (.and (.box p) (.box q))) :=
  MLK_iff_intro (MLK_box_and_inv p q) (MLK_box_and p q)

/-- Forcing of `conjList l` holds iff every formula in `l` holds at `w` (Listing 4.21). -/
@[simp]
theorem holds_conjList {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop)
    (l : List Form) (w : α) :
    holds W R V (conjList l) w ↔ ∀ p ∈ l, holds W R V p w := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil => simp
    | cons q qs =>
      simp only [conjList_cons_cons, holds_and, ih, List.mem_cons, forall_eq_or_imp]

/-- Every member `p ∈ l` is implied by `conjList l` (`MLK_conjList_mem`, Listing 4.21). -/
theorem MLK_conjList_mem {S : Form → Prop} {H : Set Form} {p : Form} {l : List Form}
    (hp : p ∈ l) : ModProves S H (.imp (conjList l) p) := by
  induction l with
  | nil => cases hp
  | cons q qs ih =>
    cases qs with
    | nil =>
      simp only [List.mem_singleton] at hp
      subst hp
      exact MLK_imp_refl p
    | cons r rs =>
      simp only [conjList_cons_cons]
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact MLK_and_left_th p (conjList (r :: rs))
      · exact MLK_imp_trans (MLK_and_right_th q (conjList (r :: rs))) (ih hp')

/-- If `p` implies every member `q ∈ l`, then `p` implies `conjList l`
(`MLK_imp_conjList`, Listing 4.21). -/
theorem MLK_imp_conjList {S : Form → Prop} {H : Set Form} {p : Form} {l : List Form}
    (hl : ∀ q ∈ l, ModProves S H (.imp p q)) : ModProves S H (.imp p (conjList l)) := by
  induction l with
  | nil => exact MLK_add_assum p MLK_top
  | cons q qs ih =>
    cases qs with
    | nil => exact hl q (List.mem_singleton_self q)
    | cons r rs =>
      simp only [conjList_cons_cons]
      rw [(MODPROVES_DEDUCTION_LEMMA)]
      have hp : ModProves S (insert p H) p := .hyp (Set.mem_insert p H)
      have hq : ModProves S (insert p H) q :=
        .mp (MODPROVES_MONO_HYP (Set.subset_insert p H) (hl q List.mem_cons_self)) hp
      have hrs : ModProves S H (.imp p (conjList (r :: rs))) :=
        ih (fun x hx => hl x (List.mem_cons_of_mem q hx))
      have hrs' : ModProves S (insert p H) (conjList (r :: rs)) :=
        .mp (MODPROVES_MONO_HYP (Set.subset_insert p H) hrs) hp
      exact MLK_and_intro hq hrs'

/-- Distribution of `conjList` into `□`:
`[S . H |~ conjList (l.map Form.box) → □(conjList l)]` (`MLK_box_conjList`, Section 4.4.3). -/
theorem MLK_box_conjList {S : Form → Prop} {H : Set Form} (l : List Form) :
    ModProves S H (.imp (conjList (l.map Form.box)) (.box (conjList l))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, conjList_nil]
    exact MLK_add_assum .top (.nec MLK_top)
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [List.map_cons, List.map_nil, conjList_singleton]
      exact MLK_imp_refl (.box p)
    | cons q qs =>
      simp only [List.map_cons, conjList_cons_cons]
      rw [(MODPROVES_DEDUCTION_LEMMA)]
      have hconj : ModProves S (insert (.and (.box p) (conjList ((q :: qs).map Form.box))) H)
          (.and (.box p) (conjList ((q :: qs).map Form.box))) :=
        .hyp (Set.mem_insert _ H)
      have hbp : ModProves S (insert (.and (.box p) (conjList ((q :: qs).map Form.box))) H)
          (.box p) :=
        MLK_and_left hconj
      have hbqs : ModProves S (insert (.and (.box p) (conjList ((q :: qs).map Form.box))) H)
          (.box (conjList (q :: qs))) :=
        .mp (MODPROVES_MONO_HYP (Set.subset_insert _ H) ih) (MLK_and_right hconj)
      exact .mp (MLK_box_and p (conjList (q :: qs))) (MLK_and_intro hbp hbqs)

/-- Converse distribution of `□` over `conjList` (`MLK_box_conjList_inv`). -/
theorem MLK_box_conjList_inv {S : Form → Prop} {H : Set Form} (l : List Form) :
    ModProves S H (.imp (.box (conjList l)) (conjList (l.map Form.box))) := by
  refine MLK_imp_conjList ?_
  intro q hq
  rw [List.mem_map] at hq
  rcases hq with ⟨r, hr, rfl⟩
  exact MLK_imp_box (MLK_conjList_mem hr)

/-- Equivalence between `□(conjList l)` and `conjList (l.map Form.box)`
(`MLK_box_conjList_iff`, Section 4.4.3). -/
theorem MLK_box_conjList_iff {S : Form → Prop} {H : Set Form} (l : List Form) :
    ModProves S H (.iff (.box (conjList l)) (conjList (l.map Form.box))) :=
  MLK_iff_intro (MLK_box_conjList_inv l) (MLK_box_conjList l)

/-! ## Section 1.3 & Listing 4.10: Uniform Substitution Rules & Semantics -/

/-- The minimal normal axiom schema `KAxiom` is closed under uniform substitution. -/
theorem KAxiom.psubst {f : String → Form} {p : Form} (hp : KAxiom p) :
    KAxiom (Form.psubst f p) := by
  cases hp with
  | ax_k p q => exact .ax_k (Form.psubst f p) (Form.psubst f q)
  | ax_s p q r => exact .ax_s (Form.psubst f p) (Form.psubst f q) (Form.psubst f r)
  | ax_dne p => exact .ax_dne (Form.psubst f p)
  | iff_imp1 p q => exact .iff_imp1 (Form.psubst f p) (Form.psubst f q)
  | iff_imp2 p q => exact .iff_imp2 (Form.psubst f p) (Form.psubst f q)
  | imp_iff p q => exact .imp_iff (Form.psubst f p) (Form.psubst f q)
  | top_def => exact .top_def
  | neg_def p => exact .neg_def (Form.psubst f p)
  | and_def p q => exact .and_def (Form.psubst f p) (Form.psubst f q)
  | or_def p q => exact .or_def (Form.psubst f p) (Form.psubst f q)
  | box_imp p q => exact .box_imp (Form.psubst f p) (Form.psubst f q)

/-- `KAx` (`∅`) is closed under uniform substitution. -/
theorem isSubstClosed_KAx : IsSubstClosed KAx := by
  intro _ _ hp
  exact False.elim ((KAx_iff _).mp hp)

/-- `DAx` (`□p → ◇p`) is closed under uniform substitution. -/
theorem isSubstClosed_DAx : IsSubstClosed DAx := by
  rintro f _ ⟨p, rfl⟩
  exact ⟨Form.psubst f p, rfl⟩

/-- `TAx` (`□p → p`) is closed under uniform substitution. -/
theorem isSubstClosed_TAx : IsSubstClosed TAx := by
  rintro f _ ⟨p, rfl⟩
  exact ⟨Form.psubst f p, rfl⟩

/-- `K4Ax` (`□p → □□p`) is closed under uniform substitution. -/
theorem isSubstClosed_K4Ax : IsSubstClosed K4Ax := by
  rintro f _ ⟨p, rfl⟩
  exact ⟨Form.psubst f p, rfl⟩

/-- `FiveAx` (`◇p → □◇p`) is closed under uniform substitution. -/
theorem isSubstClosed_FiveAx : IsSubstClosed FiveAx := by
  rintro f _ ⟨p, rfl⟩
  exact ⟨Form.psubst f p, rfl⟩

/-- `BSchema` (`p → □◇p`) is closed under uniform substitution. -/
theorem isSubstClosed_BSchema : IsSubstClosed BSchema := by
  rintro f _ ⟨p, rfl⟩
  exact ⟨Form.psubst f p, rfl⟩

/-- `S4Ax` (`TAx ∪ K4Ax`) is closed under uniform substitution. -/
theorem isSubstClosed_S4Ax : IsSubstClosed S4Ax := by
  rintro f p (hp | hp)
  · exact Or.inl (isSubstClosed_TAx f p hp)
  · exact Or.inr (isSubstClosed_K4Ax f p hp)

/-- `BAx` (`TAx ∪ BSchema`) is closed under uniform substitution. -/
theorem isSubstClosed_BAx : IsSubstClosed BAx := by
  rintro f p (hp | hp)
  · exact Or.inl (isSubstClosed_TAx f p hp)
  · exact Or.inr (isSubstClosed_BSchema f p hp)

/-- `S5Ax` (`TAx ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_S5Ax : IsSubstClosed S5Ax := by
  rintro f p (hp | hp)
  · exact Or.inl (isSubstClosed_TAx f p hp)
  · exact Or.inr (isSubstClosed_FiveAx f p hp)

/-- `GLAx` (`□(□p → p) → □p`) is closed under uniform substitution. -/
theorem isSubstClosed_GLAx : IsSubstClosed GLAx := by
  rintro f _ ⟨p, rfl⟩
  exact ⟨Form.psubst f p, rfl⟩

private theorem isSubstClosed_or {S₁ S₂ : Form → Prop}
    (h₁ : IsSubstClosed S₁) (h₂ : IsSubstClosed S₂) :
    IsSubstClosed (fun q => S₁ q ∨ S₂ q) := by
  rintro f p (hp | hp)
  · exact Or.inl (h₁ f p hp)
  · exact Or.inr (h₂ f p hp)

/-- `D4Ax` (`DAx ∪ K4Ax`) is closed under uniform substitution. -/
theorem isSubstClosed_D4Ax : IsSubstClosed D4Ax :=
  isSubstClosed_or isSubstClosed_DAx isSubstClosed_K4Ax

/-- `D5Ax` (`DAx ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_D5Ax : IsSubstClosed D5Ax :=
  isSubstClosed_or isSubstClosed_DAx isSubstClosed_FiveAx

/-- `K45Ax` (`K4Ax ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_K45Ax : IsSubstClosed K45Ax :=
  isSubstClosed_or isSubstClosed_K4Ax isSubstClosed_FiveAx

/-- `D45Ax` (`DAx ∪ K4Ax ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_D45Ax : IsSubstClosed D45Ax :=
  isSubstClosed_or isSubstClosed_DAx isSubstClosed_K45Ax

/-- `DBAx` (`DAx ∪ BSchema`) is closed under uniform substitution. -/
theorem isSubstClosed_DBAx : IsSubstClosed DBAx :=
  isSubstClosed_or isSubstClosed_DAx isSubstClosed_BSchema

/-- `KB5Ax` (`BSchema ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_KB5Ax : IsSubstClosed KB5Ax :=
  isSubstClosed_or isSubstClosed_BSchema isSubstClosed_FiveAx

/-- `K4BAx` (`K4Ax ∪ BSchema`) is closed under uniform substitution. -/
theorem isSubstClosed_K4BAx : IsSubstClosed K4BAx :=
  isSubstClosed_or isSubstClosed_K4Ax isSubstClosed_BSchema

/-- `K4B5Ax` (`K4Ax ∪ BSchema ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_K4B5Ax : IsSubstClosed K4B5Ax :=
  isSubstClosed_or isSubstClosed_K4Ax isSubstClosed_KB5Ax

/-- `M45Ax` (`TAx ∪ K4Ax ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_M45Ax : IsSubstClosed M45Ax :=
  isSubstClosed_or isSubstClosed_TAx isSubstClosed_K45Ax

/-- `MB5Ax` (`TAx ∪ BSchema ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_MB5Ax : IsSubstClosed MB5Ax :=
  isSubstClosed_or isSubstClosed_TAx isSubstClosed_KB5Ax

/-- `M4B5Ax` (`TAx ∪ K4Ax ∪ BSchema ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_M4B5Ax : IsSubstClosed M4B5Ax :=
  isSubstClosed_or isSubstClosed_TAx isSubstClosed_K4B5Ax

/-- `DB5Ax` (`DAx ∪ BSchema ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_DB5Ax : IsSubstClosed DB5Ax :=
  isSubstClosed_or isSubstClosed_DAx isSubstClosed_KB5Ax

/-- `D4BAx` (`DAx ∪ K4Ax ∪ BSchema`) is closed under uniform substitution. -/
theorem isSubstClosed_D4BAx : IsSubstClosed D4BAx :=
  isSubstClosed_or isSubstClosed_DAx isSubstClosed_K4BAx

/-- `D4B5Ax` (`DAx ∪ K4Ax ∪ BSchema ∪ FiveAx`) is closed under uniform substitution. -/
theorem isSubstClosed_D4B5Ax : IsSubstClosed D4B5Ax :=
  isSubstClosed_or isSubstClosed_DAx isSubstClosed_K4B5Ax

/-- **General Substitution Lemma**:
If `S` is closed under uniform substitution and every substituted hypothesis `Form.psubst f q`
(`q ∈ H`) is derivable from `H'`, then `[S . H |~ p]` implies `[S . H' |~ Form.psubst f p]`. -/
theorem SUBSTITUTION_LEMMA {S : Form → Prop} {H H' : Set Form} {p : Form}
    (hS : IsSubstClosed S) (f : String → Form)
    (hH : ∀ q ∈ H, ModProves S H' (Form.psubst f q))
    (hp : ModProves S H p) : ModProves S H' (Form.psubst f p) := by
  induction hp generalizing H' with
  | kAxiom hk => exact .kAxiom hk.psubst
  | sysAxiom hs => exact .sysAxiom (hS f _ hs)
  | hyp hmem => exact hH _ hmem
  | mp _ _ ih1 ih2 => exact .mp (ih1 hH) (ih2 hH)
  | nec _ ih =>
    refine .nec (ih ?_)
    intro q hq
    cases hq

/-- **Substitution Rule for Theorems (`SUBST_IMP`)**:
Empty-hypothesis specialization of HOLMS `SUBST_IMP`: if `S` is closed under uniform substitution
and `Proves S p`, then `Proves S (Form.psubst f p)`. -/
theorem SUBST_IMP {S : Form → Prop} {p : Form} (hS : IsSubstClosed S)
    (f : String → Form) (hp : Proves S p) : Proves S (Form.psubst f p) :=
  SUBSTITUTION_LEMMA hS f (fun _ hq => False.elim hq) hp

/-- **Substitution under Image of Hypotheses (`SUBST_IMP_HYP`)**:
Exact formalization of HOLMS `SUBST_IMP`: if `S` is closed under uniform substitution and
`[S . H |~ p]`, then `[S . Form.psubst f '' H |~ Form.psubst f p]`. -/
theorem SUBST_IMP_HYP {S : Form → Prop} {H : Set Form} {p : Form}
    (hS : IsSubstClosed S) (f : String → Form) (hp : ModProves S H p) :
    ModProves S (Form.psubst f '' H) (Form.psubst f p) :=
  SUBSTITUTION_LEMMA hS f (fun q hq => .hyp ⟨q, hq, rfl⟩) hp

/-- **Substitution Congruence for Equivalences (`SUBSTITUTION_IFF_LEMMA`)**:
Exact formalization of HOLMS `SUBSTITUTION_LEMMA`: if `S` is closed under uniform substitution and
`[S . H |~ p ↔ q]`, then `[S . Form.psubst f '' H |~ Form.psubst f p ↔ Form.psubst f q]`. -/
theorem SUBSTITUTION_IFF_LEMMA {S : Form → Prop} {H : Set Form} {p q : Form}
    (hS : IsSubstClosed S) (f : String → Form) (hpq : ModProves S H (.iff p q)) :
    ModProves S (Form.psubst f '' H) (.iff (Form.psubst f p) (Form.psubst f q)) :=
  SUBST_IMP_HYP hS f hpq

/-- Single-atom substitution preserves theoremhood for any substitution-closed system
(Definition 1.3.2, Rule `SUB`). -/
theorem Proves.substAtom {S : Form → Prop} (hS : IsSubstClosed S) (x : String) (a p : Form)
    (hp : Proves S p) : Proves S (Form.substAtom x a p) := by
  rw [Form.substAtom_eq]
  exact SUBST_IMP hS _ hp

/-- Semantic substitution lemma (`holds_psubst_iff`, Section 1.3.1, Listing 4.10). -/
@[simp]
theorem holds_psubst_iff {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (f : String → Form) (p : Form) (w : α) :
    holds W R V (Form.psubst f p) w ↔
      holds W R (fun a u => holds W R V (f a) u) p w := by
  induction p generalizing w <;> simp_all

/-- Semantic single-atom substitution lemma. -/
theorem holds_substAtom_iff {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (x : String) (a p : Form) (w : α) :
    holds W R V (Form.substAtom x a p) w ↔
      holds W R (fun y u => if y = x then holds W R V a u else V y u) p w := by
  rw [Form.substAtom_eq, holds_psubst_iff]
  have hfn : (fun y u => holds W R V (if y = x then a else .atom y) u) =
      (fun y u => if y = x then holds W R V a u else V y u) := by
    funext y u
    split_ifs <;> rfl
  rw [hfn]

/-- Frame validity is preserved under uniform substitution `Form.psubst`
(Section 1.3.1, Proof of Theorem 1.3.2(2)). -/
theorem holdsIn_psubst {α : Type u} {W : Set α} {R : α → α → Prop}
    {p : Form} (hp : holdsIn W R p) (f : String → Form) :
    holdsIn W R (Form.psubst f p) := by
  intro V w hw
  rw [holds_psubst_iff]
  exact hp (fun a u => holds W R V (f a) u) w hw

/-- Frame validity is preserved under single-atom substitution. -/
theorem holdsIn_substAtom {α : Type u} {W : Set α} {R : α → α → Prop}
    {p : Form} (hp : holdsIn W R p) (x : String) (a : Form) :
    holdsIn W R (Form.substAtom x a p) := by
  rw [Form.substAtom_eq]
  exact holdsIn_psubst hp _

/-- Validity across any class of frames `L` is preserved under uniform substitution `Form.psubst`
(Section 1.3.1, Theorem 1.3.2(2)). -/
theorem valid_psubst {α : Type u} {L : Set (Set α × (α → α → Prop))}
    {p : Form} (hp : valid L p) (f : String → Form) :
    valid L (Form.psubst f p) :=
  fun fr hfr => holdsIn_psubst (hp fr hfr) f

/-! ## Section 1.3.1: Theorem 1.3.2 (Soundness of `K` and Local/Frame Soundness) -/

/-- Every instance of an axiom of minimal normal modal logic `K` (`KAxiom`) holds at every world of
every Kripke model (Theorem 1.3.2(1)). -/
theorem KAxiom.holds {α : Type u} {W : Set α} {R : α → α → Prop}
    {V : String → α → Prop} {p : Form} (h : KAxiom p) (w : α) :
    Papers.arxiv_2506_10048.holds W R V p w := by
  cases h with
  | ax_k p q =>
    simp only [holds_imp]
    tauto
  | ax_s p q r =>
    simp only [holds_imp]
    tauto
  | ax_dne p =>
    simp only [holds_imp, holds_bot]
    tauto
  | iff_imp1 p q =>
    simp only [holds_imp, holds_iff]
    tauto
  | iff_imp2 p q =>
    simp only [holds_imp, holds_iff]
    tauto
  | imp_iff p q =>
    simp only [holds_imp, holds_iff]
    tauto
  | top_def => simp
  | neg_def p => simp
  | and_def p q =>
    simp only [holds_iff, holds_and, holds_imp, holds_bot]
    tauto
  | or_def p q =>
    simp only [holds_iff, holds_or, holds_neg, holds_and]
    tauto
  | box_imp p q =>
    simp only [holds_imp, holds_box]
    intro h1 h2 w' hw' hr
    exact h1 w' hw' hr (h2 w' hw' hr)

/-- Every instance of `KAxiom` is valid in every Kripke frame `(W, R)` (Theorem 1.3.2(1)). -/
theorem KAxiom.holdsIn {α : Type u} {W : Set α} {R : α → α → Prop}
    {p : Form} (h : KAxiom p) :
    Papers.arxiv_2506_10048.holdsIn W R p :=
  fun _ _ _ => h.holds _

/-- Local soundness of the parameterized Hilbert calculus `ModProves S H p` (Theorem 1.3.2). -/
theorem ModProves.holds_of_hyps {α : Type u} {W : Set α} {R : α → α → Prop}
    {V : String → α → Prop} {S : Form → Prop} {H : Set Form} {p : Form} {w : α}
    (hS : ∀ q, S q → holdsIn W R q)
    (hH : ∀ q ∈ H, holds W R V q w)
    (hw : w ∈ W)
    (hp : ModProves S H p) :
    holds W R V p w := by
  induction hp generalizing w with
  | kAxiom hk => exact hk.holds w
  | sysAxiom hs => exact hS _ hs V w hw
  | hyp hh => exact hH _ hh
  | mp _ _ ih1 ih2 => exact ih1 hH hw (ih2 hH hw)
  | nec _ ih =>
    intro w' hw' _
    exact ih (by simp) hw'

/-- Frame soundness of `ModProves S H p` (Theorem 1.3.2). -/
theorem ModProves.holdsIn_of_hyps {α : Type u} {W : Set α} {R : α → α → Prop}
    {S : Form → Prop} {H : Set Form} {p : Form}
    (hS : ∀ q, S q → holdsIn W R q)
    (hH : ∀ q ∈ H, holdsIn W R q)
    (hp : ModProves S H p) :
    holdsIn W R p :=
  fun V w hw => hp.holds_of_hyps hS (fun q hq => hH q hq V w hw) hw

/-- Semantic consequence soundness of `ModProves S H p` across any frame class `L` validating all
axioms of `S`. -/
theorem ModProves.entails_of_valid {α : Type u} {S : Form → Prop}
    {L : Set (Set α × (α → α → Prop))} {H : Set Form} {p : Form}
    (hS : ∀ q, S q → valid L q) (hp : ModProves S H p) :
    Entails L H p :=
  fun f hf _ _ hw hH => hp.holds_of_hyps (fun q hq => hS q hq f hf) hH hw

/-- Every derivation `[S . H |~ p]` yields semantic consequence `H ⊨_{CHAR S} p` over the
characteristic frame class `CHAR S`. -/
theorem ModProves.entails_CHAR {α : Type u} {S : Form → Prop} {H : Set Form} {p : Form}
    (hp : ModProves S H p) :
    Entails (CHAR S : Set (Set α × (α → α → Prop))) H p :=
  hp.entails_of_valid fun q hq f hf => ((mem_CHAR_iff S f).mp hf).2 q hq

/-- Every derivation `[S . H |~ p]` yields semantic consequence `H ⊨_{APPR S} p` over the
appropriate finite frame class `APPR S`. -/
theorem ModProves.entails_APPR {α : Type u} {S : Form → Prop} {H : Set Form} {p : Form}
    (hp : ModProves S H p) :
    Entails (APPR S : Set (Set α × (α → α → Prop))) H p :=
  hp.entails_of_valid fun q hq f hf => ((mem_APPR_iff S f).mp hf).2 q (.sysAxiom hq)

/-- **Theorem 1.3.2 (`K_SOUNDNESS`, Section 1.3.1)**:
Every theorem of minimal normal modal logic `K` is valid in the class `FRAME` of all Kripke
frames. -/
theorem K_SOUNDNESS {α : Type u} {p : Form} (hp : Proves KAx p) :
    valid (FRAME : Set (Set α × (α → α → Prop))) p := by
  intro f _
  exact ModProves.holdsIn_of_hyps (by simp) (by simp) hp

/-- Counterexample showing that necessitation (`RN`) does not preserve local truth at a world
(Section 1.3.1, Proof of Theorem 1.3.2(2)). -/
theorem rn_not_preserves_local_truth :
    ∃ (W : Set ℕ) (R : ℕ → ℕ → Prop) (V : String → ℕ → Prop) (w : ℕ) (p : Form),
      (W, R) ∈ FRAME ∧ w ∈ W ∧ holds W R V p w ∧ ¬ holds W R V (.box p) w := by
  refine ⟨{0, 1}, fun x y => x = 0 ∧ y = 1, fun _ u => u = 0, 0, .atom "p",
    ?_, Or.inl rfl, rfl, ?_⟩
  · refine ⟨⟨0, by simp⟩, ?_⟩
    rintro x y ⟨rfl, rfl⟩
    simp
  · intro hbox
    exact Nat.one_ne_zero (hbox 1 (Or.inr rfl) ⟨rfl, rfl⟩)

/-- Counterexample showing that uniform substitution (`SUB`) does not preserve truth in a fixed
Kripke model (Section 1.3.1, Proof of Theorem 1.3.2(2)). -/
theorem sub_not_preserves_local_truth :
    ∃ (W : Set ℕ) (R : ℕ → ℕ → Prop) (V : String → ℕ → Prop) (w : ℕ)
      (p : Form) (f : String → Form),
      (W, R) ∈ FRAME ∧ w ∈ W ∧ holds W R V p w ∧ ¬ holds W R V (Form.psubst f p) w := by
  refine ⟨{0}, fun _ _ => False, fun a _ => a = "p", 0, .atom "p", fun _ => .atom "q",
    ?_, by simp, rfl, ?_⟩
  · exact ⟨⟨0, by simp⟩, fun _ _ h => False.elim h⟩
  · simp

end Papers.arxiv_2506_10048

end
