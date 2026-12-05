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

public import Papers.arxiv_2506_10048.Defs

/-!
# HOLMS Hilbert Deduction Theorem, `MODAL_TAUT`, and Core Propositional Combinators

This module formalizes Sections 1.3 and 4.3.2 (Listings 4.5–4.7) from Antonella Bilotta,
*"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`):

* **Structural Rules & Deduction Theorem (Theorem 1.3.1)**: `MODPROVES_MONO_AX`,
  `MODPROVES_MONO_HYP` (Claim 2), `MODPROVES_EMPTY_SUBSET` (Claim 1), `MODPROVES_MONO_PROVES`,
  `MLK_add_assum`, `MLK_imp_refl`, `MODPROVES_DEDUCTION_SUBSET`, `MODPROVES_DEDUCTION_DELETE`,
  `MODPROVES_DEDUCTION_STEP` (Claim 3), and `MODPROVES_DEDUCTION_LEMMA` (Theorem 1.3.1).
* **Kalmár Propositional Completeness (`MODAL_TAUT`, Section 4.3.2)**:
  `ModProves.of_isPropTautology` and `Proves.of_isPropTautology`, proving every boolean tautology
  on `evalProp` inside any normal modal system `ModProves S H`.
* **Core `MLK_*` Combinators**: transitivity of implication, double-negation elimination,
  explosion, contradiction, case split, bi-implication rules, conjunction/disjunction introduction
  and elimination, shunting/uncurrying, and contraposition.
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

/-! ## Section 1.3 & Section 4.3.2: Structural Properties and the Deduction Theorem -/

/-- Monotonicity of `ModProves` in the characteristic axiom schema `S`
(Section 1.3, Section 4.3.2). -/
theorem MODPROVES_MONO_AX {S₁ S₂ : Form → Prop} {H : Set Form} {p : Form}
    (hS : ∀ q, S₁ q → S₂ q) (hp : ModProves S₁ H p) : ModProves S₂ H p := by
  induction hp with
  | kAxiom hk => exact .kAxiom hk
  | sysAxiom hs => exact .sysAxiom (hS _ hs)
  | hyp hmem => exact .hyp hmem
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

/-- **Claim 2 (Section 1.3, Monotonicity in Hypotheses `MODPROVES_MONO_HYP`)**:
If `H₁ ⊆ H₂` and `[S . H₁ |~ p]`, then `[S . H₂ |~ p]`. -/
theorem MODPROVES_MONO_HYP {S : Form → Prop} {H₁ H₂ : Set Form} {p : Form}
    (hH : H₁ ⊆ H₂) (hp : ModProves S H₁ p) : ModProves S H₂ p := by
  induction hp generalizing H₂ with
  | kAxiom hk => exact .kAxiom hk
  | sysAxiom hs => exact .sysAxiom hs
  | hyp hmem => exact .hyp (hH hmem)
  | mp _ _ ih1 ih2 => exact .mp (ih1 hH) (ih2 hH)
  | nec h0 _ => exact .nec h0

/-- **Claim 1 (Section 1.3, `MODPROVES_EMPTY_SUBSET`)**:
Any theorem `[S . ∅ |~ p]` proved without local hypotheses is derivable under any hypothesis set
`H` (`[S . H |~ p]`). -/
theorem MODPROVES_EMPTY_SUBSET {S : Form → Prop} {H : Set Form} {p : Form}
    (hp : ModProves S ∅ p) : ModProves S H p :=
  MODPROVES_MONO_HYP (Set.empty_subset H) hp

/-- If every axiom in `S₁` is a theorem of `S₂` (`Proves S₂ q`), then every derivation in `S₁`
from hypotheses `H` yields a derivation in `S₂` from `H` (Section 1.4). -/
theorem MODPROVES_MONO_PROVES {S₁ S₂ : Form → Prop} {H : Set Form} {p : Form}
    (hS : ∀ q, S₁ q → Proves S₂ q) (hp : ModProves S₁ H p) : ModProves S₂ H p := by
  induction hp with
  | kAxiom hk => exact .kAxiom hk
  | sysAxiom hs => exact MODPROVES_EMPTY_SUBSET (hS _ hs)
  | hyp hmem => exact .hyp hmem
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

/-- **Claim 1a (Section 1.3, `MLK_add_assum` / `MLK_axiom_addimp`)**:
If `[S . H |~ q]`, then `[S . H |~ p → q]`. -/
theorem MLK_add_assum {S : Form → Prop} {H : Set Form} (p : Form) {q : Form}
    (hq : ModProves S H q) : ModProves S H (.imp p q) :=
  .mp (.kAxiom (.ax_k q p)) hq

/-- Reflexivity of implication `[S . H |~ p → p]` (`MLK_imp_refl`, Section 1.3). -/
theorem MLK_imp_refl {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.imp p p) :=
  .mp (.mp (.kAxiom (.ax_s p (.imp p p) p)) (.kAxiom (.ax_k p (.imp p p))))
    (.kAxiom (.ax_k p p))

/-- General deduction helper: if `[S . H' |~ q]` and `H' ⊆ insert p H`, then
`[S . H |~ p → q]`. -/
theorem MODPROVES_DEDUCTION_SUBSET {S : Form → Prop} {H' H : Set Form} {p q : Form}
    (hq : ModProves S H' q) (hsub : H' ⊆ insert p H) :
    ModProves S H (.imp p q) := by
  induction hq generalizing H with
  | kAxiom hk => exact MLK_add_assum p (.kAxiom hk)
  | sysAxiom hs => exact MLK_add_assum p (.sysAxiom hs)
  | hyp hmem =>
    rcases hsub hmem with rfl | hH
    · exact MLK_imp_refl _
    · exact MLK_add_assum p (.hyp hH)
  | mp _ _ ih1 ih2 =>
    exact .mp (.mp (.kAxiom (.ax_s p _ _)) (ih1 hsub)) (ih2 hsub)
  | nec h0 _ =>
    exact MLK_add_assum p (.nec h0)

/-- **Claim 2 in Theorem 1.3.1 (`MODPROVES_DEDUCTION_DELETE`, Section 1.3, Listing 4.7)**:
If `[S . H |~ q]`, then `[S . H \ {p} |~ p → q]`. -/
theorem MODPROVES_DEDUCTION_DELETE {S : Form → Prop} {H : Set Form} {p q : Form}
    (hq : ModProves S H q) : ModProves S (H \ {p}) (.imp p q) := by
  refine MODPROVES_DEDUCTION_SUBSET hq ?_
  intro r hr
  by_cases hrp : r = p
  · exact Set.mem_insert_iff.mpr (Or.inl hrp)
  · exact Set.mem_insert_iff.mpr (Or.inr ⟨hr, hrp⟩)

/-- **Claim 3 (Section 1.3, `MODPROVES_DEDUCTION_STEP`)**:
If `[S . insert p H |~ q]`, then `[S . H |~ p → q]`. -/
theorem MODPROVES_DEDUCTION_STEP {S : Form → Prop} {H : Set Form} {p q : Form}
    (hq : ModProves S (insert p H) q) : ModProves S H (.imp p q) :=
  MODPROVES_DEDUCTION_SUBSET hq (Set.Subset.refl _)

/-- **Theorem 1.3.1 (Deduction Theorem / `MODPROVES_DEDUCTION_LEMMA`, Section 1.3,
Listing 4.7)**:
`[S . H |~ p → q]` holds if and only if `[S . insert p H |~ q]`. -/
theorem MODPROVES_DEDUCTION_LEMMA {S : Form → Prop} {H : Set Form} {p q : Form} :
    ModProves S H (.imp p q) ↔ ModProves S (insert p H) q := by
  constructor
  · intro hpq
    exact .mp (MODPROVES_MONO_HYP (Set.subset_insert p H) hpq)
      (.hyp (Set.mem_insert p H))
  · exact MODPROVES_DEDUCTION_STEP

/-! ## Section 4.3.2: Propositional Completeness (`MODAL_TAUT`) and Core Combinators -/

/-- For every formula `r ∈ propAtoms p`, `evalProp v r = v r`. -/
theorem evalProp_eq_of_mem_propAtoms {p r : Form} (hr : r ∈ propAtoms p)
    (v : Form → Bool) : evalProp v r = v r := by
  induction p with
  | bot => simp only [propAtoms_bot, Finset.notMem_empty] at hr
  | top => simp only [propAtoms_top, Finset.notMem_empty] at hr
  | atom a =>
    simp only [propAtoms_atom, Finset.mem_singleton] at hr
    subst hr
    exact evalProp_atom v a
  | neg p ih => exact ih hr
  | and p q ihp ihq =>
    simp only [propAtoms_and, Finset.mem_union] at hr
    exact hr.elim ihp ihq
  | or p q ihp ihq =>
    simp only [propAtoms_or, Finset.mem_union] at hr
    exact hr.elim ihp ihq
  | imp p q ihp ihq =>
    simp only [propAtoms_imp, Finset.mem_union] at hr
    exact hr.elim ihp ihq
  | iff p q ihp ihq =>
    simp only [propAtoms_iff, Finset.mem_union] at hr
    exact hr.elim ihp ihq
  | box p =>
    simp only [propAtoms_box, Finset.mem_singleton] at hr
    subst hr
    exact evalProp_box v p

/-- Transitivity of implication in `ModProves`: if `[S . H |~ p → q]` and `[S . H |~ q → r]`,
then `[S . H |~ p → r]` (`MLK_imp_trans`, Listing 4.9). -/
theorem MLK_imp_trans {S : Form → Prop} {H : Set Form} {p q r : Form}
    (hpq : ModProves S H (.imp p q)) (hqr : ModProves S H (.imp q r)) :
    ModProves S H (.imp p r) := by
  rw [(MODPROVES_DEDUCTION_LEMMA)]
  have hp : ModProves S (insert p H) p := .hyp (Set.mem_insert p H)
  have hq : ModProves S (insert p H) q :=
    .mp (MODPROVES_MONO_HYP (Set.subset_insert p H) hpq) hp
  exact .mp (MODPROVES_MONO_HYP (Set.subset_insert p H) hqr) hq

/-- Double negation elimination schema `[S . H |~ ((p → ⊥) → ⊥) → p]` (`MLK_dne`). -/
theorem MLK_dne {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.imp (.imp (.imp p .bot) .bot) p) :=
  .kAxiom (.ax_dne p)

/-- Principle of explosion `[S . H |~ ⊥ → p]` (`MLK_ex_falso`). -/
theorem MLK_ex_falso {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.imp .bot p) :=
  MLK_imp_trans (.kAxiom (.ax_k .bot (.imp p .bot))) (MLK_dne p)

/-- Proof by contradiction rule: if `[S . H |~ (p → ⊥) → p]`, then `[S . H |~ p]`
(`MLK_by_contradiction`). -/
theorem MLK_by_contradiction {S : Form → Prop} {H : Set Form} {p : Form}
    (h : ModProves S H (.imp (.imp p .bot) p)) : ModProves S H p := by
  refine .mp (MLK_dne p) ?_
  rw [(MODPROVES_DEDUCTION_LEMMA)]
  have hnp : ModProves S (insert (.imp p .bot) H) (.imp p .bot) :=
    .hyp (Set.mem_insert _ H)
  have hp : ModProves S (insert (.imp p .bot) H) p :=
    .mp (MODPROVES_MONO_HYP (Set.subset_insert _ H) h) hnp
  exact .mp hnp hp

/-- Propositional case analysis on `a` and `a → ⊥`: if `[S . H |~ a → p]` and
`[S . H |~ (a → ⊥) → p]`, then `[S . H |~ p]`. -/
theorem MLK_cases_bot {S : Form → Prop} {H : Set Form} {a p : Form}
    (h1 : ModProves S H (.imp a p)) (h2 : ModProves S H (.imp (.imp a .bot) p)) :
    ModProves S H p := by
  refine MLK_by_contradiction ?_
  rw [(MODPROVES_DEDUCTION_LEMMA)]
  have hnp : ModProves S (insert (.imp p .bot) H) (.imp p .bot) :=
    .hyp (Set.mem_insert _ H)
  have h1' : ModProves S (insert (.imp p .bot) H) (.imp a p) :=
    MODPROVES_MONO_HYP (Set.subset_insert _ H) h1
  have h2' : ModProves S (insert (.imp p .bot) H) (.imp (.imp a .bot) p) :=
    MODPROVES_MONO_HYP (Set.subset_insert _ H) h2
  exact .mp h2' (MLK_imp_trans h1' hnp)

/-- Bi-implication elimination left: if `[S . H |~ p ↔ q]`, then `[S . H |~ p → q]`
(`MLK_iff_imp1`). -/
theorem MLK_iff_imp1 {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.iff p q)) : ModProves S H (.imp p q) :=
  .mp (.kAxiom (.iff_imp1 p q)) h

/-- Bi-implication elimination right: if `[S . H |~ p ↔ q]`, then `[S . H |~ q → p]`
(`MLK_iff_imp2`). -/
theorem MLK_iff_imp2 {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.iff p q)) : ModProves S H (.imp q p) :=
  .mp (.kAxiom (.iff_imp2 p q)) h

/-- Bi-implication introduction: if `[S . H |~ p → q]` and `[S . H |~ q → p]`, then
`[S . H |~ p ↔ q]` (`MLK_iff_intro`). -/
theorem MLK_iff_intro {S : Form → Prop} {H : Set Form} {p q : Form}
    (hpq : ModProves S H (.imp p q)) (hqp : ModProves S H (.imp q p)) :
    ModProves S H (.iff p q) :=
  .mp (.mp (.kAxiom (.imp_iff p q)) hpq) hqp

/-- Modus ponens across a bi-implication (left-to-right): if `[S . H |~ p ↔ q]` and
`[S . H |~ p]`, then `[S . H |~ q]` (`MLK_iff_mp`). -/
theorem MLK_iff_mp {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.iff p q)) (hp : ModProves S H p) : ModProves S H q :=
  .mp (MLK_iff_imp1 h) hp

/-- Modus ponens across a bi-implication (right-to-left): if `[S . H |~ p ↔ q]` and
`[S . H |~ q]`, then `[S . H |~ p]` (`MLK_iff_mpr`). -/
theorem MLK_iff_mpr {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.iff p q)) (hq : ModProves S H q) : ModProves S H p :=
  .mp (MLK_iff_imp2 h) hq

/-- Transport of `litForm b` across a provable bi-implication `[S . H |~ p ↔ q]`. -/
theorem MLK_litForm_of_iff {S : Form → Prop} {H : Set Form} {p q : Form}
    (hiff : ModProves S H (.iff p q)) (b : Bool)
    (hq : ModProves S H (litForm b q)) : ModProves S H (litForm b p) := by
  cases b
  · exact MLK_imp_trans (MLK_iff_imp1 hiff) hq
  · exact MLK_iff_mpr hiff hq

/-- Provability of truth `[S . H |~ ⊤]` (`MLK_top`). -/
theorem MLK_top {S : Form → Prop} {H : Set Form} : ModProves S H .top :=
  MLK_iff_mpr (.kAxiom .top_def) (MLK_imp_refl .bot)

/-- Truth-table evaluation lemma for `.neg`: given `[S . H |~ litForm b q]`, we can derive
`[S . H |~ litForm (!b) (.neg q)]`. -/
theorem MLK_litForm_neg {S : Form → Prop} {H : Set Form} {q : Form} (b : Bool)
    (hq : ModProves S H (litForm b q)) : ModProves S H (litForm (!b) (.neg q)) := by
  cases b
  · exact MLK_iff_mpr (.kAxiom (.neg_def q)) hq
  · change ModProves S H (litForm false (.neg q))
    rw [litForm_false, MODPROVES_DEDUCTION_LEMMA]
    have hneg : ModProves S (insert (.neg q) H) (.neg q) := .hyp (Set.mem_insert _ H)
    have hq' : ModProves S (insert (.neg q) H) q :=
      MODPROVES_MONO_HYP (Set.subset_insert _ H) hq
    exact .mp (MLK_iff_mp (.kAxiom (.neg_def q)) hneg) hq'

/-- Truth-table evaluation lemma for `.imp`: given `[S . H |~ litForm b₁ p]` and
`[S . H |~ litForm b₂ q]`, we can derive `[S . H |~ litForm (!b₁ || b₂) (.imp p q)]`. -/
theorem MLK_litForm_imp {S : Form → Prop} {H : Set Form} {p q : Form} (b₁ b₂ : Bool)
    (hp : ModProves S H (litForm b₁ p)) (hq : ModProves S H (litForm b₂ q)) :
    ModProves S H (litForm (!b₁ || b₂) (.imp p q)) := by
  cases b₁ <;> cases b₂
  · exact MLK_imp_trans hp (MLK_ex_falso q)
  · exact MLK_add_assum p hq
  · rw [litForm_false] at hq
    change ModProves S H (litForm false (.imp p q))
    rw [litForm_false, MODPROVES_DEDUCTION_LEMMA]
    have hpq : ModProves S (insert (.imp p q) H) (.imp p q) := .hyp (Set.mem_insert _ H)
    have hp' : ModProves S (insert (.imp p q) H) p :=
      MODPROVES_MONO_HYP (Set.subset_insert _ H) hp
    have hq' : ModProves S (insert (.imp p q) H) (.imp q .bot) :=
      MODPROVES_MONO_HYP (Set.subset_insert _ H) hq
    exact .mp hq' (.mp hpq hp')
  · exact MLK_add_assum p hq

/-- Truth-table evaluation lemma for `.iff`: given `[S . H |~ litForm b₁ p]` and
`[S . H |~ litForm b₂ q]`, we can derive `[S . H |~ litForm (b₁ == b₂) (.iff p q)]`. -/
theorem MLK_litForm_iff {S : Form → Prop} {H : Set Form} {p q : Form} (b₁ b₂ : Bool)
    (hp : ModProves S H (litForm b₁ p)) (hq : ModProves S H (litForm b₂ q)) :
    ModProves S H (litForm (b₁ == b₂) (.iff p q)) := by
  cases b₁ <;> cases b₂
  · exact MLK_iff_intro (MLK_imp_trans hp (MLK_ex_falso q))
      (MLK_imp_trans hq (MLK_ex_falso p))
  · rw [litForm_false] at hp
    change ModProves S H (litForm false (.iff p q))
    rw [litForm_false, MODPROVES_DEDUCTION_LEMMA]
    have hiff : ModProves S (insert (.iff p q) H) (.iff p q) := .hyp (Set.mem_insert _ H)
    have hp' : ModProves S (insert (.iff p q) H) (.imp p .bot) :=
      MODPROVES_MONO_HYP (Set.subset_insert _ H) hp
    have hq' : ModProves S (insert (.iff p q) H) q :=
      MODPROVES_MONO_HYP (Set.subset_insert _ H) hq
    exact .mp hp' (MLK_iff_mpr hiff hq')
  · rw [litForm_false] at hq
    change ModProves S H (litForm false (.iff p q))
    rw [litForm_false, MODPROVES_DEDUCTION_LEMMA]
    have hiff : ModProves S (insert (.iff p q) H) (.iff p q) := .hyp (Set.mem_insert _ H)
    have hp' : ModProves S (insert (.iff p q) H) p :=
      MODPROVES_MONO_HYP (Set.subset_insert _ H) hp
    have hq' : ModProves S (insert (.iff p q) H) (.imp q .bot) :=
      MODPROVES_MONO_HYP (Set.subset_insert _ H) hq
    exact .mp hq' (MLK_iff_mp hiff hp')
  · exact MLK_iff_intro (MLK_add_assum p hq) (MLK_add_assum q hp)

/-- Truth-table evaluation lemma for `.and`: given `[S . H |~ litForm b₁ p]` and
`[S . H |~ litForm b₂ q]`, we can derive `[S . H |~ litForm (b₁ && b₂) (.and p q)]`. -/
theorem MLK_litForm_and {S : Form → Prop} {H : Set Form} {p q : Form} (b₁ b₂ : Bool)
    (hp : ModProves S H (litForm b₁ p)) (hq : ModProves S H (litForm b₂ q)) :
    ModProves S H (litForm (b₁ && b₂) (.and p q)) := by
  have h1 : ModProves S H (litForm (!b₂ || false) (.imp q .bot)) :=
    MLK_litForm_imp b₂ false hq (MLK_imp_refl .bot)
  have h2 : ModProves S H (litForm (!b₁ || (!b₂ || false)) (.imp p (.imp q .bot))) :=
    MLK_litForm_imp b₁ (!b₂ || false) hp h1
  have h3 : ModProves S H
      (litForm (!(!b₁ || (!b₂ || false)) || false) (.imp (.imp p (.imp q .bot)) .bot)) :=
    MLK_litForm_imp (!b₁ || (!b₂ || false)) false h2 (MLK_imp_refl .bot)
  have hbeq : (!(!b₁ || (!b₂ || false)) || false) = (b₁ && b₂) := by
    cases b₁ <;> cases b₂ <;> rfl
  rw [hbeq] at h3
  exact MLK_litForm_of_iff (.kAxiom (.and_def p q)) (b₁ && b₂) h3

/-- Truth-table evaluation lemma for `.or`: given `[S . H |~ litForm b₁ p]` and
`[S . H |~ litForm b₂ q]`, we can derive `[S . H |~ litForm (b₁ || b₂) (.or p q)]`. -/
theorem MLK_litForm_or {S : Form → Prop} {H : Set Form} {p q : Form} (b₁ b₂ : Bool)
    (hp : ModProves S H (litForm b₁ p)) (hq : ModProves S H (litForm b₂ q)) :
    ModProves S H (litForm (b₁ || b₂) (.or p q)) := by
  have h1 : ModProves S H (litForm (!b₁) (.neg p)) := MLK_litForm_neg b₁ hp
  have h2 : ModProves S H (litForm (!b₂) (.neg q)) := MLK_litForm_neg b₂ hq
  have h3 : ModProves S H (litForm (!b₁ && !b₂) (.and (.neg p) (.neg q))) :=
    MLK_litForm_and (!b₁) (!b₂) h1 h2
  have h4 : ModProves S H (litForm (!(!b₁ && !b₂)) (.neg (.and (.neg p) (.neg q)))) :=
    MLK_litForm_neg (!b₁ && !b₂) h3
  have hbeq : (!(!b₁ && !b₂)) = (b₁ || b₂) := by
    cases b₁ <;> cases b₂ <;> rfl
  rw [hbeq] at h4
  exact MLK_litForm_of_iff (.kAxiom (.or_def p q)) (b₁ || b₂) h4

/-- **Kalmár's Valuation Evaluation Lemma**:
If `H` proves `litForm (v r) r` for every atomic/boxed subformula `r ∈ propAtoms p`, then
`H` proves `litForm (evalProp v p) p`. -/
theorem MLK_litForm_evalProp {S : Form → Prop} {H : Set Form} (p : Form)
    (v : Form → Bool)
    (hv : ∀ r ∈ propAtoms p, ModProves S H (litForm (v r) r)) :
    ModProves S H (litForm (evalProp v p) p) := by
  induction p with
  | bot =>
    rw [evalProp_bot, litForm_false]
    exact MLK_imp_refl .bot
  | top =>
    rw [evalProp_top, litForm_true]
    exact MLK_top
  | atom a =>
    rw [evalProp_atom]
    exact hv (.atom a) (by simp only [propAtoms_atom, Finset.mem_singleton])
  | neg p ih =>
    rw [evalProp_neg]
    exact MLK_litForm_neg (evalProp v p) (ih hv)
  | and p q ihp ihq =>
    rw [evalProp_and]
    refine MLK_litForm_and (evalProp v p) (evalProp v q) (ihp ?_) (ihq ?_)
    · intro r hr
      exact hv r (by simp only [propAtoms_and, Finset.mem_union]; exact Or.inl hr)
    · intro r hr
      exact hv r (by simp only [propAtoms_and, Finset.mem_union]; exact Or.inr hr)
  | or p q ihp ihq =>
    rw [evalProp_or]
    refine MLK_litForm_or (evalProp v p) (evalProp v q) (ihp ?_) (ihq ?_)
    · intro r hr
      exact hv r (by simp only [propAtoms_or, Finset.mem_union]; exact Or.inl hr)
    · intro r hr
      exact hv r (by simp only [propAtoms_or, Finset.mem_union]; exact Or.inr hr)
  | imp p q ihp ihq =>
    rw [evalProp_imp]
    refine MLK_litForm_imp (evalProp v p) (evalProp v q) (ihp ?_) (ihq ?_)
    · intro r hr
      exact hv r (by simp only [propAtoms_imp, Finset.mem_union]; exact Or.inl hr)
    · intro r hr
      exact hv r (by simp only [propAtoms_imp, Finset.mem_union]; exact Or.inr hr)
  | iff p q ihp ihq =>
    rw [evalProp_iff]
    refine MLK_litForm_iff (evalProp v p) (evalProp v q) (ihp ?_) (ihq ?_)
    · intro r hr
      exact hv r (by simp only [propAtoms_iff, Finset.mem_union]; exact Or.inl hr)
    · intro r hr
      exact hv r (by simp only [propAtoms_iff, Finset.mem_union]; exact Or.inr hr)
  | box p =>
    rw [evalProp_box]
    exact hv (.box p) (by simp only [propAtoms_box, Finset.mem_singleton])

/-- Inductive elimination of truth assignments over a duplicate-free list `L` of formulas. -/
theorem MLK_elim_valuations {S : Form → Prop} {p : Form} (L : List Form)
    (hnodup : L.Nodup) {H : Set Form}
    (hL : ∀ (H' : Set Form) (v : Form → Bool),
      (∀ r ∈ L, ModProves S H' (litForm (v r) r)) → ModProves S H' p) :
    ModProves S H p := by
  induction L generalizing H with
  | nil =>
    exact hL H (fun _ => true) (by intro r hr; cases hr)
  | cons a L' ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨haL', hnodup'⟩
    refine ih hnodup' (fun H' v hv => ?_)
    refine MLK_cases_bot (a := a) ?_ ?_
    · rw [(MODPROVES_DEDUCTION_LEMMA)]
      refine hL (insert a H') (Function.update v a true) ?_
      intro r hr
      rw [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · simp only [Function.update_self, litForm_true]
        exact .hyp (Set.mem_insert _ H')
      · have hne : r ≠ a := fun h => haL' (h ▸ hr')
        simp only [Function.update_of_ne hne]
        exact MODPROVES_MONO_HYP (Set.subset_insert a H') (hv r hr')
    · rw [(MODPROVES_DEDUCTION_LEMMA)]
      refine hL (insert (.imp a .bot) H') (Function.update v a false) ?_
      intro r hr
      rw [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · simp only [Function.update_self, litForm_false]
        exact .hyp (Set.mem_insert _ H')
      · have hne : r ≠ a := fun h => haL' (h ▸ hr')
        simp only [Function.update_of_ne hne]
        exact MODPROVES_MONO_HYP (Set.subset_insert (.imp a .bot) H') (hv r hr')

/-- **Propositional Completeness of `ModProves` (`MODAL_TAUT`, Section 1.3 & Section 4.3.2,
Listing 4.6)**:
Every classical propositional tautology `p` (`IsPropTautology p`) is derivable in `ModProves S H`
for any axiom schema `S` and hypothesis set `H`. -/
theorem ModProves.of_isPropTautology {S : Form → Prop} {H : Set Form} {p : Form}
    (hp : IsPropTautology p) : ModProves S H p := by
  refine MLK_elim_valuations (propAtoms p).toList (Finset.nodup_toList _) ?_
  intro H' v hv
  have hval : ModProves S H' (litForm (evalProp v p) p) := by
    refine MLK_litForm_evalProp p v ?_
    intro r hr
    exact hv r (Finset.mem_toList.mpr hr)
  rw [hp v, litForm_true] at hval
  exact hval

/-- Every classical propositional tautology `p` is a theorem of any normal modal system `S`
(`Proves.of_isPropTautology`, Section 1.3). -/
theorem Proves.of_isPropTautology {S : Form → Prop} {p : Form}
    (hp : IsPropTautology p) : Proves S p :=
  ModProves.of_isPropTautology hp

/-! ### Core `MLK_*` Propositional Combinators -/

/-- Internalized implication transitivity `[S . H |~ (p → q) → ((q → r) → (p → r))]`
(`MLK_imp_trans_th`). -/
theorem MLK_imp_trans_th {S : Form → Prop} {H : Set Form} (p q r : Form) :
    ModProves S H (.imp (.imp p q) (.imp (.imp q r) (.imp p r))) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp]
  cases evalProp v p <;> cases evalProp v q <;> cases evalProp v r <;> rfl

/-- Swap of antecedents: if `[S . H |~ p → (q → r)]`, then `[S . H |~ q → (p → r)]`
(`MLK_imp_swap`). -/
theorem MLK_imp_swap {S : Form → Prop} {H : Set Form} {p q r : Form}
    (h : ModProves S H (.imp p (.imp q r))) : ModProves S H (.imp q (.imp p r)) := by
  have hth : ModProves S H (.imp (.imp p (.imp q r)) (.imp q (.imp p r))) := by
    apply ModProves.of_isPropTautology
    intro v
    simp only [evalProp_imp]
    cases evalProp v p <;> cases evalProp v q <;> cases evalProp v r <;> rfl
  exact .mp hth h

/-- Modus ponens combinator: if `[S . H |~ p]`, then `[S . H |~ (p → q) → q]` (`MLK_mp_imp`). -/
theorem MLK_mp_imp {S : Form → Prop} {H : Set Form} {p : Form} (q : Form)
    (hp : ModProves S H p) : ModProves S H (.imp (.imp p q) q) :=
  (MLK_imp_swap (MLK_imp_refl (.imp p q))).mp hp

/-- Negation elimination to implication `[S . H |~ ¬p → (p → ⊥)]` (`MLK_neg_imp_bot`). -/
theorem MLK_neg_imp_bot {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.imp (.neg p) (.imp p .bot)) :=
  MLK_iff_imp1 (.kAxiom (.neg_def p))

/-- Negation introduction from implication `[S . H |~ (p → ⊥) → ¬p]` (`MLK_imp_bot_neg`). -/
theorem MLK_imp_bot_neg {S : Form → Prop} {H : Set Form} (p : Form) :
    ModProves S H (.imp (.imp p .bot) (.neg p)) :=
  MLK_iff_imp2 (.kAxiom (.neg_def p))

/-- Provability of `[S . H |~ ¬⊥]` (`MLK_not_bot`). -/
theorem MLK_not_bot {S : Form → Prop} {H : Set Form} : ModProves S H (.neg .bot) :=
  .mp (MLK_imp_bot_neg .bot) (MLK_imp_refl .bot)

/-- Conjunction pairing theorem `[S . H |~ p → (q → (p ∧ q))]` (`MLK_and_pair_th`,
Listing 4.9). -/
theorem MLK_and_pair_th {S : Form → Prop} {H : Set Form} (p q : Form) :
    ModProves S H (.imp p (.imp q (.and p q))) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp, evalProp_and]
  cases evalProp v p <;> cases evalProp v q <;> rfl

/-- Conjunction introduction rule: if `[S . H |~ p]` and `[S . H |~ q]`, then
`[S . H |~ p ∧ q]` (`MLK_and_intro`, Listing 4.9). -/
theorem MLK_and_intro {S : Form → Prop} {H : Set Form} {p q : Form}
    (hp : ModProves S H p) (hq : ModProves S H q) : ModProves S H (.and p q) :=
  .mp (.mp (MLK_and_pair_th p q) hp) hq

/-- Left conjunction projection theorem `[S . H |~ (p ∧ q) → p]` (`MLK_and_left_th`,
Listing 4.9). -/
theorem MLK_and_left_th {S : Form → Prop} {H : Set Form} (p q : Form) :
    ModProves S H (.imp (.and p q) p) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp, evalProp_and]
  cases evalProp v p <;> cases evalProp v q <;> rfl

/-- Right conjunction projection theorem `[S . H |~ (p ∧ q) → q]` (`MLK_and_right_th`,
Listing 4.9). -/
theorem MLK_and_right_th {S : Form → Prop} {H : Set Form} (p q : Form) :
    ModProves S H (.imp (.and p q) q) := by
  apply ModProves.of_isPropTautology
  intro v
  simp only [evalProp_imp, evalProp_and]
  cases evalProp v p <;> cases evalProp v q <;> rfl

/-- Left conjunction elimination rule: if `[S . H |~ p ∧ q]`, then `[S . H |~ p]`
(`MLK_and_left`). -/
theorem MLK_and_left {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.and p q)) : ModProves S H p :=
  .mp (MLK_and_left_th p q) h

/-- Right conjunction elimination rule: if `[S . H |~ p ∧ q]`, then `[S . H |~ q]`
(`MLK_and_right`). -/
theorem MLK_and_right {S : Form → Prop} {H : Set Form} {p q : Form}
    (h : ModProves S H (.and p q)) : ModProves S H q :=
  .mp (MLK_and_right_th p q) h

end Papers.arxiv_2506_10048

end
