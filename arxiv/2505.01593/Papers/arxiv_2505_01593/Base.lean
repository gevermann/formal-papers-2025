module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Maria Osório,
   "Bilateral base-extension semantics", arXiv:2505.01593, https://arxiv.org/abs/2505.01593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01593.Syntax

import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Image

/-!
# Bilateral Atomic Bases, Atomic Deductions, and Atomic Duality

Bilateral atomic systems (bases), proof rules, refutation rules, and atomic axioms, natural
deduction trees for atomic proofs and refutations with discharged assumptions, atomic cut
(substitution/composition), finitary compactness, and atomic duality.

## Main declarations

- `Papers.arxiv_2505_01593.AtomicPremise`, `AtomicPremise.dual`: atomic rule premise specifying
  a target atom, polarity `Sign`, and discharged atomic proof and refutation assumption sets,
  together with its involutive dual.
- `Papers.arxiv_2505_01593.AtomicRule`, `AtomicRule.IsAxiom`, `AtomicRule.IsProofRule`,
  `AtomicRule.IsRefutRule`, `AtomicRule.dual`: bilateral atomic inference rules and involutive
  rule duality.
- `Papers.arxiv_2505_01593.Base`, `Base.dual`, `Base.dual_dual`, `Base.dual_subset_iff`:
  bilateral bases (`Set (AtomicRule At)`), base duality, and base inversion.
- `Papers.arxiv_2505_01593.AtomicTree`, `AtomicTree.concl`, `AtomicTree.conclSign`,
  `AtomicTree.proofAssumps`, `AtomicTree.refutAssumps`, `AtomicTree.IsDeductionIn`,
  `AtomicTree.dual`, `AtomicTree.isDeductionIn_dual_iff`: natural deduction derivation trees
  in bilateral atomic bases, open assumption tracking, and deduction duality.
- `Papers.arxiv_2505_01593.AtomicDerives`, `AtomicDerives.mono`, `AtomicDerives.assumePos`,
  `AtomicDerives.assumeNeg`, `AtomicDerives.ofRule`, `AtomicDerives.cut`,
  `AtomicDerives.dual_iff`, `AtomicDerives.exists_finset_subset`: bilateral atomic derivability
  $\Gamma; \Delta \vdash^s_{\mathcal{B}} p$, weakening, rule application, cut/composition,
  fundamental atomic duality, and finitary compactness.
- `Papers.arxiv_2505_01593.exampleBase`, `exampleBase_derives_neg_r`,
  `exampleBase_derives_pos_s`: formalization of the running 4-rule atomic base example over
  `Fin 4`.

## Source correspondence

- `sn-article.tex` §2.1 ("Basic definitions"):
  - `def:bilateralbase`: `AtomicPremise`, `AtomicRule`, `Base`.
  - `def:proofrulesrefutrulesandaxioms`: `AtomicRule.IsProofRule`, `AtomicRule.IsRefutRule`,
    `AtomicRule.IsAxiom`.
  - `def:exts2`: extension ordering `B ⊆ C` on `Base At`.
  - `def:deducatomicproofs`, `def:deducatomicrefs`, atomic proofs and atomic refutations:
    `AtomicTree`, `AtomicTree.IsDeductionIn`, `AtomicDerives`.
  - Running example (`sn-article.tex` lines 1201–1316): `exampleBase`, `exampleBase_derives_neg_r`,
    `exampleBase_derives_pos_s`.
- `sn-article.tex` §2.4 ("Semantic harmony"):
  - `def:dualrules`: `AtomicPremise.dual`, `AtomicRule.dual`.
  - `def:dualdeductions`: `AtomicTree.dual`.
  - `def:dualbases`: `Base.dual`.
  - `prop:dualsdeductionsaredeductions`: `AtomicTree.dual_concl`, `AtomicTree.dual_conclSign`,
    `AtomicTree.isDeductionIn_dual_iff`.
  - `lemma:fundamentalatomicdualitylemma`: `AtomicTree.dual_proofAssumps`,
    `AtomicTree.dual_refutAssumps`, `AtomicDerives.dual_iff`.
  - `remark`: `AtomicRule.dual_dual`, `AtomicTree.dual_dual`, `Base.dual_dual`.
  - `lemma:baseinversion`: `Base.dual_subset_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_01593

universe u

/-! ### Private List Helpers -/

private lemma forall₂_imp_mem_right {α β : Type*} {P Q : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    (himp : ∀ a b, b ∈ l₂ → P a b → Q a b) : List.Forall₂ Q l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (himp _ _ List.mem_cons_self hab)
      (ih fun a b hb hp ↦ himp a b (List.mem_cons_of_mem _ hb) hp)

private lemma forall₂_iff_of_mem {α β : Type*} {P Q : α → β → Prop}
    {l₁ : List α} {l₂ : List β}
    (hcongr : ∀ a b, a ∈ l₁ → b ∈ l₂ → (P a b ↔ Q a b)) :
    List.Forall₂ P l₁ l₂ ↔ List.Forall₂ Q l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.forall₂_cons]
      exact and_congr (hcongr a b List.mem_cons_self List.mem_cons_self)
        (ih fun x y hx hy ↦
          hcongr x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))

private lemma mem_zip_imp_forall₂ {α β : Type*} {P : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} {b : β} (hab : (a, b) ∈ l₁.zip l₂) : P a b := by
  induction h with
  | nil => simp at hab
  | cons hp _ ih =>
    simp only [List.zip_cons_cons, List.mem_cons] at hab
    rcases hab with hpair | hrest
    · cases hpair; exact hp
    · exact ih hrest

private lemma exists_mem_zip_of_forall₂ {α β : Type*} {P : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b, (a, b) ∈ l₁.zip l₂ ∧ P a b := by
  induction h with
  | nil => simp at ha
  | cons hp _ ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact ⟨_, List.mem_cons_self, hp⟩
    · obtain ⟨b, hmem, hb⟩ := ih hrest
      exact ⟨b, List.mem_cons_of_mem _ hmem, hb⟩

/-! ### Atomic Rule Premises -/

/-- Premise of a bilateral atomic rule (`def:bilateralbase`), carrying the premise atom, its
required assertoric polarity (`pos` = single line, `neg` = double line), and the sets of
discharged atomic proof and refutation assumptions. -/
@[ext]
structure AtomicPremise (At : Type u) : Type u where
  /-- Atomic proposition required at this premise. -/
  atom : At
  /-- Required assertoric polarity (`pos` for proof, `neg` for refutation). -/
  sign : Sign
  /-- Atomic proof assumptions discharged at this premise (`[\Gamma^i_{\mathrm{At}}]`). -/
  proofDischarged : Set At
  /-- Atomic refutation assumptions discharged at this premise
  (`\llbracket \Delta^i_{\mathrm{At}} \rrbracket`). -/
  refutDischarged : Set At

namespace AtomicPremise

variable {At : Type u}

/-- Dual of an atomic premise (`def:dualrules`), preserving the atom, flipping the polarity sign,
and swapping discharged proof and refutation assumption sets. -/
def dual (P : AtomicPremise At) : AtomicPremise At :=
  ⟨P.atom, P.sign.dual, P.refutDischarged, P.proofDischarged⟩

/-- Definitional unfolding of `AtomicPremise.dual`. -/
lemma dual_def (P : AtomicPremise At) :
    P.dual = ⟨P.atom, P.sign.dual, P.refutDischarged, P.proofDischarged⟩ := rfl
/-- Premise duality preserves `atom`. -/
@[simp, grind =] lemma dual_atom (P : AtomicPremise At) : P.dual.atom = P.atom := rfl
/-- Premise duality flips `sign`. -/
@[simp, grind =] lemma dual_sign (P : AtomicPremise At) : P.dual.sign = P.sign.dual := rfl
/-- Premise duality replaces `proofDischarged` with `refutDischarged`. -/
@[simp, grind =] lemma dual_proofDischarged (P : AtomicPremise At) :
    P.dual.proofDischarged = P.refutDischarged := rfl
/-- Premise duality replaces `refutDischarged` with `proofDischarged`. -/
@[simp, grind =] lemma dual_refutDischarged (P : AtomicPremise At) :
    P.dual.refutDischarged = P.proofDischarged := rfl

/-- Premise duality is involutive. -/
@[simp, grind =] theorem dual_dual (P : AtomicPremise At) : P.dual.dual = P := by
  apply AtomicPremise.ext <;> simp

/-- Premise duality is injective. -/
@[simp, grind =] lemma dual_inj {P Q : AtomicPremise At} : P.dual = Q.dual ↔ P = Q :=
  ⟨fun h ↦ by simpa using congrArg dual h, congrArg dual⟩

end AtomicPremise

/-! ### Bilateral Atomic Rules and Bases -/

/-- Bilateral atomic inference rule (`def:bilateralbase`): a finite list of `premises`, a
`conclusion` atom, and a conclusion polarity `sign` (`pos` = proof rule, `neg` = refutation
rule). -/
@[ext]
structure AtomicRule (At : Type u) : Type u where
  /-- Ordered list of premises with polarity and discharged assumptions. -/
  premises : List (AtomicPremise At)
  /-- Conclusion atom of the rule. -/
  conclusion : At
  /-- Conclusion polarity (`pos` = single line, `neg` = double line). -/
  sign : Sign

namespace AtomicRule

variable {At : Type u}

/-- An atomic rule is an atomic axiom if it has no premises (`def:bilateralbase`). -/
def IsAxiom (R : AtomicRule At) : Prop := R.premises = []
/-- Definitional unfolding of `AtomicRule.IsAxiom`. -/
lemma isAxiom_def (R : AtomicRule At) : R.IsAxiom = (R.premises = []) := rfl
/-- Characterization of `AtomicRule.IsAxiom`. -/
@[simp, grind =] lemma isAxiom_iff {R : AtomicRule At} : R.IsAxiom ↔ R.premises = [] := Iff.rfl

/-- An atomic rule is a proof rule if its conclusion polarity is `.pos`
(`def:proofrulesrefutrulesandaxioms`). -/
def IsProofRule (R : AtomicRule At) : Prop := R.sign = .pos
/-- Definitional unfolding of `AtomicRule.IsProofRule`. -/
lemma isProofRule_def (R : AtomicRule At) : R.IsProofRule = (R.sign = .pos) := rfl
/-- Characterization of `AtomicRule.IsProofRule`. -/
@[simp, grind =] lemma isProofRule_iff {R : AtomicRule At} :
    R.IsProofRule ↔ R.sign = .pos := Iff.rfl

/-- An atomic rule is a refutation rule if its conclusion polarity is `.neg`
(`def:proofrulesrefutrulesandaxioms`). -/
def IsRefutRule (R : AtomicRule At) : Prop := R.sign = .neg
/-- Definitional unfolding of `AtomicRule.IsRefutRule`. -/
lemma isRefutRule_def (R : AtomicRule At) : R.IsRefutRule = (R.sign = .neg) := rfl
/-- Characterization of `AtomicRule.IsRefutRule`. -/
@[simp, grind =] lemma isRefutRule_iff {R : AtomicRule At} :
    R.IsRefutRule ↔ R.sign = .neg := Iff.rfl

/-- Every atomic rule is either a proof rule or a refutation rule. -/
theorem isProofRule_or_isRefutRule (R : AtomicRule At) : R.IsProofRule ∨ R.IsRefutRule := by
  cases h : R.sign <;> simp [IsProofRule, IsRefutRule, h]

/-- Dual of an atomic rule (`def:dualrules`), dualizing every premise, preserving the
conclusion atom, and flipping the conclusion polarity. -/
def dual (R : AtomicRule At) : AtomicRule At :=
  ⟨R.premises.map AtomicPremise.dual, R.conclusion, R.sign.dual⟩

/-- Definitional unfolding of `AtomicRule.dual`. -/
lemma dual_def (R : AtomicRule At) :
    R.dual = ⟨R.premises.map AtomicPremise.dual, R.conclusion, R.sign.dual⟩ := rfl
/-- Dualizing a rule maps `AtomicPremise.dual` over its premises. -/
@[simp, grind =] lemma dual_premises (R : AtomicRule At) :
    R.dual.premises = R.premises.map AtomicPremise.dual := rfl
/-- Rule duality preserves `conclusion`. -/
@[simp, grind =] lemma dual_conclusion (R : AtomicRule At) :
    R.dual.conclusion = R.conclusion := rfl
/-- Rule duality flips `sign`. -/
@[simp, grind =] lemma dual_sign (R : AtomicRule At) : R.dual.sign = R.sign.dual := rfl

/-- Rule duality is involutive (`remark`). -/
@[simp, grind =] theorem dual_dual (R : AtomicRule At) : R.dual.dual = R := by
  apply AtomicRule.ext
  · simp [List.map_map, Function.comp_def]
  · rfl
  · simp

/-- Rule duality is injective. -/
@[simp, grind =] lemma dual_inj {R S : AtomicRule At} : R.dual = S.dual ↔ R = S :=
  ⟨fun h ↦ by simpa using congrArg dual h, congrArg dual⟩

/-- Dual of an axiom is an axiom. -/
lemma isAxiom_dual (R : AtomicRule At) : R.dual.IsAxiom ↔ R.IsAxiom := by
  simp [IsAxiom]
/-- Dual of a rule is a proof rule iff the original rule is a refutation rule. -/
lemma isProofRule_dual (R : AtomicRule At) :
    R.dual.IsProofRule ↔ R.IsRefutRule := by
  cases h : R.sign <;> simp [IsProofRule, IsRefutRule, h]
/-- Dual of a rule is a refutation rule iff the original rule is a proof rule. -/
lemma isRefutRule_dual (R : AtomicRule At) :
    R.dual.IsRefutRule ↔ R.IsProofRule := by
  cases h : R.sign <;> simp [IsProofRule, IsRefutRule, h]

end AtomicRule

/-- A bilateral atomic base (`def:bilateralbase`): a set of bilateral atomic rules. Base
extension (`def:exts2`) is set inclusion `B ⊆ C`. -/
abbrev Base (At : Type u) : Type u := Set (AtomicRule At)

namespace Base

variable {At : Type u}

/-- Dual of a bilateral base (`def:dualbases`): image of `B` under `AtomicRule.dual`. -/
def dual (B : Base At) : Base At := AtomicRule.dual '' B

/-- Definitional unfolding of `Base.dual`. -/
lemma dual_def (B : Base At) : B.dual = AtomicRule.dual '' B := rfl

/-- A rule belongs to `B.dual` iff its dual belongs to `B`. -/
@[simp, grind =] lemma mem_dual_iff {B : Base At} {R : AtomicRule At} :
    R ∈ B.dual ↔ R.dual ∈ B := by
  refine ⟨?_, fun h ↦ ⟨R.dual, h, AtomicRule.dual_dual R⟩⟩
  rintro ⟨S, hS, rfl⟩
  simpa using hS

/-- Base duality is involutive (`remark`). -/
@[simp, grind =] theorem dual_dual (B : Base At) : B.dual.dual = B := by
  ext R; simp

/-- Base duality is injective. -/
@[simp, grind =] lemma dual_inj {B C : Base At} : B.dual = C.dual ↔ B = C :=
  ⟨fun h ↦ by simpa using congrArg dual h, congrArg dual⟩

/-- Base duality is monotone with respect to base extension. -/
theorem dual_mono {B C : Base At} (h : B ⊆ C) : B.dual ⊆ C.dual := Set.image_mono h

/-- Base duality preserves extension ordering on both sides. -/
@[simp, grind =] theorem dual_subset_dual {B C : Base At} : B.dual ⊆ C.dual ↔ B ⊆ C :=
  ⟨fun h ↦ by simpa using dual_mono h, dual_mono⟩

/-- Base inversion (`lemma:baseinversion`): `B.dual ⊆ C ↔ B ⊆ C.dual`. -/
theorem dual_subset_iff {B C : Base At} : B.dual ⊆ C ↔ B ⊆ C.dual :=
  ⟨fun h ↦ by simpa using dual_mono h, fun h ↦ by simpa using dual_mono h⟩

/-- Dual of the empty base is empty. -/
@[simp, grind =] lemma dual_empty : dual (∅ : Base At) = ∅ := by simp [dual]
/-- Dual of a singleton base `{R}` is `{R.dual}`. -/
@[simp, grind =] lemma dual_singleton (R : AtomicRule At) :
    dual ({R} : Base At) = {R.dual} := by simp [dual]
/-- Dual of `insert R B` is `insert R.dual B.dual`. -/
@[simp, grind =] lemma dual_insert (R : AtomicRule At) (B : Base At) :
    dual (insert R B) = insert R.dual B.dual := by simp [dual, Set.image_insert_eq]
/-- Dual of `B ∪ C` is `B.dual ∪ C.dual`. -/
@[simp, grind =] lemma dual_union (B C : Base At) :
    dual (B ∪ C) = B.dual ∪ C.dual := by simp [dual, Set.image_union]

end Base

/-! ### Atomic Natural Deduction Trees -/

/-- Natural deduction derivation trees for bilateral atomic bases (`def:deducatomicproofs`,
`def:deducatomicrefs`), constructed from open proof/refutation assumptions and rule
applications. -/
inductive AtomicTree (At : Type u) : Type u where
  /-- Single occurrence of an atomic proof assumption `p ; \emptyset`. -/
  | assumePos (p : At) : AtomicTree At
  /-- Single occurrence of an atomic refutation assumption `\emptyset ; p`. -/
  | assumeNeg (p : At) : AtomicTree At
  /-- Application of an atomic rule `R` to subderivations `children`. -/
  | rule (R : AtomicRule At) (children : List (AtomicTree At)) : AtomicTree At

namespace AtomicTree

variable {At : Type u}

/-- Custom structural induction principle on `AtomicTree` exposing subtrees in `children`. -/
@[elab_as_elim]
theorem recOn' {motive : AtomicTree At → Prop}
    (assumePos : ∀ p, motive (assumePos p))
    (assumeNeg : ∀ p, motive (assumeNeg p))
    (rule : ∀ R children, (∀ ch ∈ children, motive ch) → motive (rule R children))
    (t : AtomicTree At) : motive t :=
  match t with
  | .assumePos p => assumePos p
  | .assumeNeg p => assumeNeg p
  | .rule R children =>
      rule R children fun ch _ ↦ recOn' assumePos assumeNeg rule ch
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp_all
  omega

/-- Conclusion atom of an atomic derivation tree. -/
def concl : AtomicTree At → At
  | assumePos p => p
  | assumeNeg p => p
  | rule R _ => R.conclusion

/-- Definitional unfolding of `AtomicTree.concl`. -/
lemma concl_def (t : AtomicTree At) :
    t.concl = match t with
      | assumePos p => p | assumeNeg p => p | rule R _ => R.conclusion := by
  cases t <;> rfl
/-- Conclusion of `assumePos p` is `p`. -/
@[simp, grind =] lemma concl_assumePos (p : At) : (assumePos p).concl = p := rfl
/-- Conclusion of `assumeNeg p` is `p`. -/
@[simp, grind =] lemma concl_assumeNeg (p : At) : (assumeNeg p).concl = p := rfl
/-- Conclusion of `rule R children` is `R.conclusion`. -/
@[simp, grind =] lemma concl_rule (R : AtomicRule At) (children : List (AtomicTree At)) :
    (rule R children).concl = R.conclusion := rfl

/-- Assertoric polarity of the conclusion of an atomic derivation tree. -/
def conclSign : AtomicTree At → Sign
  | assumePos _ => .pos
  | assumeNeg _ => .neg
  | rule R _ => R.sign

/-- Definitional unfolding of `AtomicTree.conclSign`. -/
lemma conclSign_def (t : AtomicTree At) :
    t.conclSign = match t with
      | assumePos _ => .pos | assumeNeg _ => .neg | rule R _ => R.sign := by
  cases t <;> rfl
/-- Polarity of `assumePos p` is `.pos`. -/
@[simp, grind =] lemma conclSign_assumePos (p : At) :
    (assumePos p).conclSign = .pos := rfl
/-- Polarity of `assumeNeg p` is `.neg`. -/
@[simp, grind =] lemma conclSign_assumeNeg (p : At) :
    (assumeNeg p).conclSign = .neg := rfl
/-- Polarity of `rule R children` is `R.sign`. -/
@[simp, grind =] lemma conclSign_rule (R : AtomicRule At) (children : List (AtomicTree At)) :
    (rule R children).conclSign = R.sign := rfl

/-- Open atomic proof assumptions remaining undischarged in a derivation tree. -/
def proofAssumps : AtomicTree At → Set At
  | assumePos p => {p}
  | assumeNeg _ => ∅
  | rule R children =>
      ⋃ x ∈ R.premises.zip children, x.2.proofAssumps \ x.1.proofDischarged
termination_by t => sizeOf t
decreasing_by
  have hmem : x.2 ∈ children := (List.of_mem_zip ‹_›).2
  have := List.sizeOf_lt_of_mem hmem
  simp_all
  omega

/-- Open proof assumptions of `assumePos p` are `{p}`. -/
@[simp, grind =] lemma proofAssumps_assumePos (p : At) :
    (assumePos p).proofAssumps = {p} := by rw [proofAssumps]
/-- Open proof assumptions of `assumeNeg p` are `∅`. -/
@[simp, grind =] lemma proofAssumps_assumeNeg (p : At) :
    (assumeNeg p).proofAssumps = ∅ := by rw [proofAssumps]
/-- Open proof assumptions of `rule R children`. -/
@[simp, grind =] lemma proofAssumps_rule (R : AtomicRule At) (children : List (AtomicTree At)) :
    (rule R children).proofAssumps =
      ⋃ x ∈ R.premises.zip children, x.2.proofAssumps \ x.1.proofDischarged := by
  rw [proofAssumps]
/-- Definitional unfolding of `AtomicTree.proofAssumps`. -/
lemma proofAssumps_def (t : AtomicTree At) :
    t.proofAssumps = match t with
      | assumePos p => {p}
      | assumeNeg _ => ∅
      | rule R children =>
          ⋃ x ∈ R.premises.zip children, x.2.proofAssumps \ x.1.proofDischarged := by
  cases t <;> simp

/-- Open atomic refutation assumptions remaining undischarged in a derivation tree. -/
def refutAssumps : AtomicTree At → Set At
  | assumePos _ => ∅
  | assumeNeg p => {p}
  | rule R children =>
      ⋃ x ∈ R.premises.zip children, x.2.refutAssumps \ x.1.refutDischarged
termination_by t => sizeOf t
decreasing_by
  have hmem : x.2 ∈ children := (List.of_mem_zip ‹_›).2
  have := List.sizeOf_lt_of_mem hmem
  simp_all
  omega

/-- Open refutation assumptions of `assumePos p` are `∅`. -/
@[simp, grind =] lemma refutAssumps_assumePos (p : At) :
    (assumePos p).refutAssumps = ∅ := by rw [refutAssumps]
/-- Open refutation assumptions of `assumeNeg p` are `{p}`. -/
@[simp, grind =] lemma refutAssumps_assumeNeg (p : At) :
    (assumeNeg p).refutAssumps = {p} := by rw [refutAssumps]
/-- Open refutation assumptions of `rule R children`. -/
@[simp, grind =] lemma refutAssumps_rule (R : AtomicRule At) (children : List (AtomicTree At)) :
    (rule R children).refutAssumps =
      ⋃ x ∈ R.premises.zip children, x.2.refutAssumps \ x.1.refutDischarged := by
  rw [refutAssumps]
/-- Definitional unfolding of `AtomicTree.refutAssumps`. -/
lemma refutAssumps_def (t : AtomicTree At) :
    t.refutAssumps = match t with
      | assumePos _ => ∅
      | assumeNeg p => {p}
      | rule R children =>
          ⋃ x ∈ R.premises.zip children, x.2.refutAssumps \ x.1.refutDischarged := by
  cases t <;> simp

/-- Every derivation tree has only finitely many open proof assumptions. -/
theorem proofAssumps_finite (t : AtomicTree At) : t.proofAssumps.Finite := by
  induction t using AtomicTree.recOn' with
  | assumePos p => simp
  | assumeNeg _ => simp
  | rule R children ih =>
    rw [proofAssumps_rule]
    refine (List.finite_toSet (R.premises.zip children)).biUnion fun x hx ↦ ?_
    exact (ih x.2 (List.of_mem_zip hx).2).sdiff

/-- Every derivation tree has only finitely many open refutation assumptions. -/
theorem refutAssumps_finite (t : AtomicTree At) : t.refutAssumps.Finite := by
  induction t using AtomicTree.recOn' with
  | assumePos _ => simp
  | assumeNeg p => simp
  | rule R children ih =>
    rw [refutAssumps_rule]
    refine (List.finite_toSet (R.premises.zip children)).biUnion fun x hx ↦ ?_
    exact (ih x.2 (List.of_mem_zip hx).2).sdiff

/-- Validity predicate asserting that `t` is a well-formed deduction using only rules of `B`,
matching every premise's conclusion atom and assertoric polarity. -/
def IsDeductionIn (B : Base At) : AtomicTree At → Prop
  | assumePos _ => True
  | assumeNeg _ => True
  | rule R children =>
      R ∈ B ∧ List.Forall₂
        (fun prem (ch : {c : AtomicTree At // c ∈ children}) ↦
          ch.1.IsDeductionIn B ∧ ch.1.concl = prem.atom ∧ ch.1.conclSign = prem.sign)
        R.premises children.attach
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ch.2
  simp_all
  omega

/-- Every `assumePos` leaf is a valid deduction in `B`. -/
@[simp, grind =] lemma isDeductionIn_assumePos (B : Base At) (p : At) :
    (assumePos p).IsDeductionIn B ↔ True := by rw [IsDeductionIn]
/-- Every `assumeNeg` leaf is a valid deduction in `B`. -/
@[simp, grind =] lemma isDeductionIn_assumeNeg (B : Base At) (p : At) :
    (assumeNeg p).IsDeductionIn B ↔ True := by rw [IsDeductionIn]
/-- Characterization of `IsDeductionIn` on a rule application `rule R children`. -/
@[simp, grind =] lemma isDeductionIn_rule (B : Base At) (R : AtomicRule At)
    (children : List (AtomicTree At)) :
    (rule R children).IsDeductionIn B ↔
      R ∈ B ∧ List.Forall₂
        (fun prem ch ↦ ch.IsDeductionIn B ∧ ch.concl = prem.atom ∧ ch.conclSign = prem.sign)
        R.premises children := by
  rw [IsDeductionIn]
  have hmap : children = children.attach.map Subtype.val := by simp
  conv_rhs => rhs; rhs; rw [hmap]
  rw [List.forall₂_map_right_iff]

/-- Definitional unfolding of `AtomicTree.IsDeductionIn`. -/
lemma isDeductionIn_def (B : Base At) (t : AtomicTree At) :
    t.IsDeductionIn B ↔ match t with
      | assumePos _ => True
      | assumeNeg _ => True
      | rule R children =>
          R ∈ B ∧ List.Forall₂
            (fun prem ch ↦ ch.IsDeductionIn B ∧ ch.concl = prem.atom ∧ ch.conclSign = prem.sign)
            R.premises children := by
  cases t <;> simp

/-- Monotonicity of valid atomic deductions under base extensions (`def:exts2`). -/
theorem IsDeductionIn.mono {B C : Base At} (hBC : B ⊆ C) {t : AtomicTree At}
    (ht : t.IsDeductionIn B) : t.IsDeductionIn C := by
  induction t using AtomicTree.recOn' with
  | assumePos _ | assumeNeg _ => simp
  | rule R children ih =>
    rw [isDeductionIn_rule] at ht ⊢
    exact ⟨hBC ht.1, forall₂_imp_mem_right ht.2 fun _ ch hmem h ↦ ⟨ih ch hmem h.1, h.2⟩⟩

/-- Dual of an atomic derivation tree (`def:dualdeductions`), swapping proof and refutation
assumptions and replacing every rule application by its dual rule. -/
def dual : AtomicTree At → AtomicTree At
  | assumePos p => assumeNeg p
  | assumeNeg p => assumePos p
  | rule R children => rule R.dual (children.map dual)

/-- Dual of `assumePos p` is `assumeNeg p`. -/
@[simp, grind =] lemma dual_assumePos (p : At) : (assumePos p).dual = assumeNeg p := by
  rw [dual]
/-- Dual of `assumeNeg p` is `assumePos p`. -/
@[simp, grind =] lemma dual_assumeNeg (p : At) : (assumeNeg p).dual = assumePos p := by
  rw [dual]
/-- Dual of `rule R children` is `rule R.dual (children.map dual)`. -/
@[simp, grind =] lemma dual_rule (R : AtomicRule At) (children : List (AtomicTree At)) :
    (rule R children).dual = rule R.dual (children.map dual) := by
  rw [dual]
/-- Definitional unfolding of `AtomicTree.dual`. -/
lemma dual_def (t : AtomicTree At) :
    t.dual = match t with
      | assumePos p => assumeNeg p
      | assumeNeg p => assumePos p
      | rule R children => rule R.dual (children.map dual) := by
  cases t <;> simp

/-- Dualizing a derivation tree preserves its conclusion atom
(`prop:dualsdeductionsaredeductions`). -/
@[simp, grind =] theorem dual_concl (t : AtomicTree At) : t.dual.concl = t.concl := by
  cases t <;> simp

/-- Dualizing a derivation tree flips its conclusion polarity
(`prop:dualsdeductionsaredeductions`). -/
@[simp, grind =] theorem dual_conclSign (t : AtomicTree At) :
    t.dual.conclSign = t.conclSign.dual := by
  cases t <;> simp

/-- Tree duality is involutive (`remark`). -/
@[simp, grind =] theorem dual_dual (t : AtomicTree At) : t.dual.dual = t := by
  induction t using AtomicTree.recOn' with
  | assumePos _ | assumeNeg _ => simp
  | rule R children ih =>
    simp only [dual_rule, AtomicRule.dual_dual, List.map_map]
    congr 1
    simpa [Function.comp_def] using List.map_congr_left ih

/-- Tree duality is injective. -/
@[simp, grind =] lemma dual_inj {t₁ t₂ : AtomicTree At} : t₁.dual = t₂.dual ↔ t₁ = t₂ :=
  ⟨fun h ↦ by simpa using congrArg dual h, congrArg dual⟩

/-- Open proof assumptions of `t.dual` equal the open refutation assumptions of `t`
(`lemma:fundamentalatomicdualitylemma`). -/
@[simp, grind =] theorem dual_proofAssumps (t : AtomicTree At) :
    t.dual.proofAssumps = t.refutAssumps := by
  induction t using AtomicTree.recOn' with
  | assumePos _ | assumeNeg _ => simp
  | rule R children ih =>
    simp only [dual_rule, proofAssumps_rule, AtomicRule.dual_premises, refutAssumps_rule,
      List.zip_map]
    ext a
    simp only [Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨x, ⟨⟨prem, ch⟩, hmem, rfl⟩, ha⟩
      refine ⟨(prem, ch), hmem, ?_⟩
      simpa [ih ch (List.of_mem_zip hmem).2] using ha
    · rintro ⟨⟨prem, ch⟩, hmem, ha⟩
      refine ⟨(prem.dual, ch.dual), ⟨(prem, ch), hmem, rfl⟩, ?_⟩
      simpa [ih ch (List.of_mem_zip hmem).2] using ha

/-- Open refutation assumptions of `t.dual` equal the open proof assumptions of `t`
(`lemma:fundamentalatomicdualitylemma`). -/
@[simp, grind =] theorem dual_refutAssumps (t : AtomicTree At) :
    t.dual.refutAssumps = t.proofAssumps := by
  simpa using (dual_proofAssumps t.dual).symm

/-- Dual of a deduction in `B` is a deduction in `B.dual` and conversely
(`prop:dualsdeductionsaredeductions`). -/
@[simp, grind =] theorem isDeductionIn_dual_iff (B : Base At) (t : AtomicTree At) :
    t.dual.IsDeductionIn B.dual ↔ t.IsDeductionIn B := by
  induction t using AtomicTree.recOn' with
  | assumePos _ | assumeNeg _ => simp
  | rule R children ih =>
    simp only [dual_rule, isDeductionIn_rule, Base.mem_dual_iff, AtomicRule.dual_dual,
      AtomicRule.dual_premises, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine and_congr Iff.rfl (forall₂_iff_of_mem fun prem ch _ hch ↦ ?_)
    simp [ih ch hch]

end AtomicTree

/-! ### Bilateral Atomic Derivability -/

/-- Bilateral atomic derivability $\Gamma; \Delta \vdash^s_{\mathcal{B}} p$
(`def:deducatomicproofs`, `def:deducatomicrefs`): there exists a valid deduction tree in `B` with
conclusion `p` and polarity `s` whose open proof and refutation assumptions lie in `Γ` and `Δ`. -/
def AtomicDerives {At : Type u} (B : Base At) (s : Sign) (Γ Δ : Set At) (p : At) : Prop :=
  ∃ t : AtomicTree At,
    t.IsDeductionIn B ∧ t.concl = p ∧ t.conclSign = s ∧
      t.proofAssumps ⊆ Γ ∧ t.refutAssumps ⊆ Δ

/-- Definitional unfolding of `AtomicDerives`. -/
lemma atomicDerives_def {At : Type u} (B : Base At) (s : Sign) (Γ Δ : Set At) (p : At) :
    AtomicDerives B s Γ Δ p =
      ∃ t : AtomicTree At,
        t.IsDeductionIn B ∧ t.concl = p ∧ t.conclSign = s ∧
          t.proofAssumps ⊆ Γ ∧ t.refutAssumps ⊆ Δ := rfl

/-- Characterization of `AtomicDerives`. -/
lemma atomicDerives_iff {At : Type u} {B : Base At} {s : Sign} {Γ Δ : Set At} {p : At} :
    AtomicDerives B s Γ Δ p ↔
      ∃ t : AtomicTree At,
        t.IsDeductionIn B ∧ t.concl = p ∧ t.conclSign = s ∧
          t.proofAssumps ⊆ Γ ∧ t.refutAssumps ⊆ Δ := Iff.rfl

namespace AtomicDerives

variable {At : Type u}

/-- Monotonicity (weakening) of atomic derivability under base extension (`def:exts2`) and
context enlargement. -/
theorem mono {B C : Base At} {s : Sign} {Γ Γ' Δ Δ' : Set At} {p : At}
    (hBC : B ⊆ C) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (h : AtomicDerives B s Γ Δ p) : AtomicDerives C s Γ' Δ' p := by
  obtain ⟨t, ht, hconcl, hsign, hp, hr⟩ := h
  exact ⟨t, ht.mono hBC, hconcl, hsign, hp.trans hΓ, hr.trans hΔ⟩

/-- Every open proof assumption `p ∈ Γ` yields an atomic proof deduction. -/
theorem assumePos {B : Base At} {Γ Δ : Set At} {p : At} (hp : p ∈ Γ) :
    AtomicDerives B .pos Γ Δ p :=
  ⟨.assumePos p, by simp, rfl, rfl, by simpa using hp, by simp⟩

/-- Every open refutation assumption `p ∈ Δ` yields an atomic refutation deduction. -/
theorem assumeNeg {B : Base At} {Γ Δ : Set At} {p : At} (hp : p ∈ Δ) :
    AtomicDerives B .neg Γ Δ p :=
  ⟨.assumeNeg p, by simp, rfl, rfl, by simp, by simpa using hp⟩

private lemma exists_children_of_premises {B : Base At} {Γ Δ : Set At}
    (l : List (AtomicPremise At))
    (h : ∀ prem ∈ l, AtomicDerives B prem.sign
      (Γ ∪ prem.proofDischarged) (Δ ∪ prem.refutDischarged) prem.atom) :
    ∃ children : List (AtomicTree At),
      List.Forall₂
        (fun prem ch ↦
          ch.IsDeductionIn B ∧ ch.concl = prem.atom ∧ ch.conclSign = prem.sign ∧
            ch.proofAssumps ⊆ Γ ∪ prem.proofDischarged ∧
            ch.refutAssumps ⊆ Δ ∪ prem.refutDischarged)
        l children := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons prem ps ih =>
    obtain ⟨ch, hch⟩ := h prem List.mem_cons_self
    obtain ⟨chs, hchs⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact ⟨ch :: chs, .cons hch hchs⟩

/-- Applying a rule `R ∈ B` given derivations of every premise (`∀ prem ∈ R.premises`),
discharging `prem.proofDischarged` and `prem.refutDischarged`. -/
theorem ofRule_mem {B : Base At} {Γ Δ : Set At} {R : AtomicRule At} (hR : R ∈ B)
    (hprem : ∀ prem ∈ R.premises, AtomicDerives B prem.sign
      (Γ ∪ prem.proofDischarged) (Δ ∪ prem.refutDischarged) prem.atom) :
    AtomicDerives B R.sign Γ Δ R.conclusion := by
  obtain ⟨children, hfor⟩ := exists_children_of_premises R.premises hprem
  refine ⟨.rule R children, ?_, rfl, rfl, ?_, ?_⟩
  · rw [AtomicTree.isDeductionIn_rule]
    exact ⟨hR, hfor.imp fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩⟩
  · intro a ha
    rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion] at ha
    obtain ⟨⟨prem, ch⟩, ha⟩ := ha
    rw [Set.mem_iUnion] at ha
    obtain ⟨hzip, ha⟩ := ha
    have hsub := (mem_zip_imp_forall₂ hfor hzip).2.2.2.1 ha.1
    exact hsub.resolve_right ha.2
  · intro a ha
    rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion] at ha
    obtain ⟨⟨prem, ch⟩, ha⟩ := ha
    rw [Set.mem_iUnion] at ha
    obtain ⟨hzip, ha⟩ := ha
    have hsub := (mem_zip_imp_forall₂ hfor hzip).2.2.2.2 ha.1
    exact hsub.resolve_right ha.2

/-- Applying a rule `R ∈ B` indexed by premise position `i < R.premises.length`, discharging
`R.premises[i].proofDischarged` and `R.premises[i].refutDischarged`. -/
theorem ofRule {B : Base At} {Γ Δ : Set At} {R : AtomicRule At} (hR : R ∈ B)
    (hprem : ∀ (i : ℕ) (hi : i < R.premises.length),
      AtomicDerives B R.premises[i].sign (Γ ∪ R.premises[i].proofDischarged)
        (Δ ∪ R.premises[i].refutDischarged) R.premises[i].atom) :
    AtomicDerives B R.sign Γ Δ R.conclusion :=
  ofRule_mem hR fun prem hmem ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact hprem i hi

/-- Applying an atomic axiom `R ∈ B` (`R.IsAxiom`). -/
theorem ofAxiom {B : Base At} {Γ Δ : Set At} {R : AtomicRule At}
    (hR : R ∈ B) (hax : R.IsAxiom) : AtomicDerives B R.sign Γ Δ R.conclusion :=
  ofRule_mem hR fun _ hmem ↦ by simp [R.isAxiom_iff.mp hax] at hmem

/-- Tree-level atomic cut (assumption substitution/composition): substituting derivations in `B`
for all open proof and refutation assumptions of `t` yields a derivation of `t.concl` with
polarity `t.conclSign`. -/
theorem cut_tree {B : Base At} {t : AtomicTree At} (ht : t.IsDeductionIn B)
    {Γ' Δ' : Set At}
    (hΓ : ∀ q ∈ t.proofAssumps, AtomicDerives B .pos Γ' Δ' q)
    (hΔ : ∀ r ∈ t.refutAssumps, AtomicDerives B .neg Γ' Δ' r) :
    AtomicDerives B t.conclSign Γ' Δ' t.concl := by
  induction t using AtomicTree.recOn' generalizing Γ' Δ' with
  | assumePos p => exact hΓ p (by simp)
  | assumeNeg p => exact hΔ p (by simp)
  | rule R children ih =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    refine ofRule_mem ht.1 fun prem hmem ↦ ?_
    obtain ⟨ch, hzip, hch, hconcl, hsign⟩ := exists_mem_zip_of_forall₂ ht.2 hmem
    have hch_mem : ch ∈ children := (List.of_mem_zip hzip).2
    have ihch := ih ch hch_mem hch
      (Γ' := Γ' ∪ prem.proofDischarged) (Δ' := Δ' ∪ prem.refutDischarged)
    rw [hconcl, hsign] at ihch
    refine ihch (fun q hq ↦ ?_) (fun r hr ↦ ?_)
    · classical
      by_cases hdis : q ∈ prem.proofDischarged
      · exact assumePos (Or.inr hdis)
      · have hopen : q ∈ (AtomicTree.rule R children).proofAssumps := by
          rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
          exact ⟨(prem, ch), Set.mem_iUnion.mpr ⟨hzip, hq, hdis⟩⟩
        exact (hΓ q hopen).mono Set.Subset.rfl Set.subset_union_left Set.subset_union_left
    · classical
      by_cases hdis : r ∈ prem.refutDischarged
      · exact assumeNeg (Or.inr hdis)
      · have hopen : r ∈ (AtomicTree.rule R children).refutAssumps := by
          rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
          exact ⟨(prem, ch), Set.mem_iUnion.mpr ⟨hzip, hr, hdis⟩⟩
        exact (hΔ r hopen).mono Set.Subset.rfl Set.subset_union_left Set.subset_union_left

/-- Atomic cut (composition) for `AtomicDerives`: if `Γ; Δ ⊢^s_B p`, every `q ∈ Γ` satisfies
`Γ'; Δ' ⊢^+_B q`, and every `r ∈ Δ` satisfies `Γ'; Δ' ⊢^-_B r`, then `Γ'; Δ' ⊢^s_B p`. -/
theorem cut {B : Base At} {s : Sign} {Γ Δ Γ' Δ' : Set At} {p : At}
    (h : AtomicDerives B s Γ Δ p)
    (hΓ : ∀ q ∈ Γ, AtomicDerives B .pos Γ' Δ' q)
    (hΔ : ∀ r ∈ Δ, AtomicDerives B .neg Γ' Δ' r) :
    AtomicDerives B s Γ' Δ' p := by
  obtain ⟨t, ht, rfl, rfl, hsubΓ, hsubΔ⟩ := h
  exact cut_tree ht (fun q hq ↦ hΓ q (hsubΓ hq)) (fun r hr ↦ hΔ r (hsubΔ hr))

/-- Eliminating auxiliary axiom rules: if a tree is a valid deduction in `C` where every rule of
`C` either belongs to `B`, is a proof axiom concluding in `Γ`, or is a refutation axiom concluding
in `Δ`, then `t.concl` is derivable in `B` from `(t.proofAssumps ∪ Γ)` and
`(t.refutAssumps ∪ Δ)`. -/
theorem elim_axioms_tree {B C : Base At} {Γ Δ : Set At} {t : AtomicTree At}
    (ht : t.IsDeductionIn C)
    (hC : ∀ R ∈ C, R ∈ B ∨ (R.IsAxiom ∧ R.IsProofRule ∧ R.conclusion ∈ Γ) ∨
      (R.IsAxiom ∧ R.IsRefutRule ∧ R.conclusion ∈ Δ)) :
    AtomicDerives B t.conclSign (t.proofAssumps ∪ Γ) (t.refutAssumps ∪ Δ) t.concl := by
  induction t using AtomicTree.recOn' with
  | assumePos p => exact assumePos (Or.inl (by simp))
  | assumeNeg p => exact assumeNeg (Or.inl (by simp))
  | rule R children ih =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    rcases hC R ht.1 with hRB | ⟨hax, hpos, hconcl⟩ | ⟨hax, hneg, hconcl⟩
    · refine ofRule_mem hRB fun prem hmem ↦ ?_
      obtain ⟨ch, hzip, hch, hconcl, hsign⟩ := exists_mem_zip_of_forall₂ ht.2 hmem
      have hch_mem : ch ∈ children := (List.of_mem_zip hzip).2
      have ihch := ih ch hch_mem hch
      rw [hconcl, hsign] at ihch
      refine ihch.mono Set.Subset.rfl ?_ ?_
      · intro q hq
        classical
        rcases hq with hq' | hq'
        · by_cases hdis : q ∈ prem.proofDischarged
          · exact Or.inr hdis
          · refine Or.inl (Or.inl ?_)
            rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
            exact ⟨(prem, ch), Set.mem_iUnion.mpr ⟨hzip, hq', hdis⟩⟩
        · exact Or.inl (Or.inr hq')
      · intro r hr
        classical
        rcases hr with hr' | hr'
        · by_cases hdis : r ∈ prem.refutDischarged
          · exact Or.inr hdis
          · refine Or.inl (Or.inl ?_)
            rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
            exact ⟨(prem, ch), Set.mem_iUnion.mpr ⟨hzip, hr', hdis⟩⟩
        · exact Or.inl (Or.inr hr')
    · rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, AtomicRule.isProofRule_iff.mp hpos]
      exact assumePos (Or.inr hconcl)
    · rw [AtomicTree.concl_rule, AtomicTree.conclSign_rule, AtomicRule.isRefutRule_iff.mp hneg]
      exact assumeNeg (Or.inr hconcl)

/-- Eliminating auxiliary axiom rules at the `AtomicDerives` level. -/
theorem elim_axioms {B C : Base At} {s : Sign} {Θ Δ₀ Γ Δ : Set At} {p : At}
    (h : AtomicDerives C s Θ Δ₀ p)
    (hC : ∀ R ∈ C, R ∈ B ∨ (R.IsAxiom ∧ R.IsProofRule ∧ R.conclusion ∈ Γ) ∨
      (R.IsAxiom ∧ R.IsRefutRule ∧ R.conclusion ∈ Δ)) :
    AtomicDerives B s (Θ ∪ Γ) (Δ₀ ∪ Δ) p := by
  obtain ⟨t, ht, rfl, rfl, hΘ, hΔ₀⟩ := h
  exact (elim_axioms_tree ht hC).mono Set.Subset.rfl
    (Set.union_subset_union_left Γ hΘ) (Set.union_subset_union_left Δ hΔ₀)

/-- Fundamental atomic duality (`lemma:fundamentalatomicdualitylemma`, forward direction). -/
theorem dual {B : Base At} {s : Sign} {Γ Δ : Set At} {p : At}
    (h : AtomicDerives B s Γ Δ p) : AtomicDerives B.dual s.dual Δ Γ p := by
  obtain ⟨t, ht, rfl, rfl, hΓ, hΔ⟩ := h
  exact ⟨t.dual, (AtomicTree.isDeductionIn_dual_iff B t).mpr ht,
    t.dual_concl, t.dual_conclSign, by simpa using hΔ, by simpa using hΓ⟩

/-- Fundamental atomic duality (`lemma:fundamentalatomicdualitylemma`):
`AtomicDerives B s Γ Δ p ↔ AtomicDerives B.dual s.dual Δ Γ p`. -/
theorem dual_iff {B : Base At} {s : Sign} {Γ Δ : Set At} {p : At} :
    AtomicDerives B s Γ Δ p ↔ AtomicDerives B.dual s.dual Δ Γ p :=
  ⟨AtomicDerives.dual, fun h ↦ by simpa using h.dual⟩

/-- Finitary compactness of atomic derivability: every atomic derivation uses only finite subsets
of `Γ` and `Δ`. -/
theorem exists_finset_subset {B : Base At} {s : Sign} {Γ Δ : Set At} {p : At}
    (h : AtomicDerives B s Γ Δ p) :
    ∃ Θ : Finset At, ∃ Δ₀ : Finset At,
      (Θ : Set At) ⊆ Γ ∧ (Δ₀ : Set At) ⊆ Δ ∧ AtomicDerives B s Θ Δ₀ p := by
  classical
  obtain ⟨t, ht, hconcl, hsign, hΓ, hΔ⟩ := h
  let Θ : Finset At := t.proofAssumps_finite.toFinset
  let Δ₀ : Finset At := t.refutAssumps_finite.toFinset
  refine ⟨Θ, Δ₀, ?_, ?_, t, ht, hconcl, hsign, ?_, ?_⟩
  · simpa [Θ] using hΓ
  · simpa [Δ₀] using hΔ
  · simp [Θ]
  · simp [Δ₀]

end AtomicDerives

/-! ### Running Example (`sn-article.tex` lines 1201–1316) -/

section RunningExample

/-- Rule `R1` of the running example over `Fin 4` (`p = 0`, `q = 1`, `r = 2`, `s = 3`):
derives proof of `r` from proof of `p` and refutation of `q`. -/
def exampleRule1 : AtomicRule (Fin 4) :=
  ⟨[⟨0, .pos, ∅, ∅⟩, ⟨1, .neg, ∅, ∅⟩], 2, .pos⟩

/-- Rule `R2` of the running example: derives refutation of `r` from proof of `p` and
refutation of `q`. -/
def exampleRule2 : AtomicRule (Fin 4) :=
  ⟨[⟨0, .pos, ∅, ∅⟩, ⟨1, .neg, ∅, ∅⟩], 2, .neg⟩

/-- Atomic proof axiom `R3` of the running example: proves `p` (`0`) with no premises. -/
def exampleRule3 : AtomicRule (Fin 4) := ⟨[], 0, .pos⟩

/-- Rule `R4` of the running example: derives proof of `s` (`3`) from proof of `r` (`2`) while
discharging refutation assumption `q` (`1`). -/
def exampleRule4 : AtomicRule (Fin 4) :=
  ⟨[⟨2, .pos, ∅, {1}⟩], 3, .pos⟩

/-- Four-rule bilateral base from `sn-article.tex` lines 1201–1316. -/
def exampleBase : Base (Fin 4) :=
  {exampleRule1, exampleRule2, exampleRule3, exampleRule4}

/-- First deduction in the running example: $\emptyset; \{q\} \vdash^-_{\mathcal{B}} r$. -/
theorem exampleBase_derives_neg_r : AtomicDerives exampleBase .neg ∅ {1} 2 := by
  have hR2 : exampleRule2 ∈ exampleBase := by simp [exampleBase]
  have hR3 : exampleRule3 ∈ exampleBase := by simp [exampleBase]
  have hp : AtomicDerives exampleBase .pos (∅ ∪ ∅) ({1} ∪ ∅) 0 :=
    AtomicDerives.ofAxiom hR3 rfl
  have hq : AtomicDerives exampleBase .neg (∅ ∪ ∅) ({1} ∪ ∅) 1 :=
    AtomicDerives.assumeNeg (Or.inl (Set.mem_singleton 1))
  refine AtomicDerives.ofRule hR2 fun i hi ↦ ?_
  match i with
  | 0 => exact hp
  | 1 => exact hq

/-- Second deduction in the running example: $\emptyset; \emptyset \vdash^+_{\mathcal{B}} s$. -/
theorem exampleBase_derives_pos_s : AtomicDerives exampleBase .pos ∅ ∅ 3 := by
  have hR1 : exampleRule1 ∈ exampleBase := by simp [exampleBase]
  have hR3 : exampleRule3 ∈ exampleBase := by simp [exampleBase]
  have hR4 : exampleRule4 ∈ exampleBase := by simp [exampleBase]
  have hp : AtomicDerives exampleBase .pos (∅ ∪ ∅) ({1} ∪ ∅) 0 :=
    AtomicDerives.ofAxiom hR3 rfl
  have hq : AtomicDerives exampleBase .neg (∅ ∪ ∅) ({1} ∪ ∅) 1 :=
    AtomicDerives.assumeNeg (Or.inl (Set.mem_singleton 1))
  have hr : AtomicDerives exampleBase .pos (∅ ∪ ∅) (∅ ∪ {1}) 2 := by
    refine AtomicDerives.ofRule hR1 fun i hi ↦ ?_
    match i with
    | 0 => exact hp.mono Set.Subset.rfl (by simp) (by simp)
    | 1 => exact hq.mono Set.Subset.rfl (by simp) (by simp)
  refine AtomicDerives.ofRule hR4 fun i hi ↦ ?_
  match i with
  | 0 => exact hr

/-- Sanity check on `exampleBase`: without the open refutation assumption `q` (`1`), `r` (`2`)
has no atomic refutation in `exampleBase`. -/
theorem not_exampleBase_derives_neg_r_empty :
    ¬ AtomicDerives exampleBase .neg ∅ ∅ 2 := by
  rintro ⟨t, ht, hconcl, hsign, _, hΔ⟩
  cases t with
  | assumePos _ => simp at hsign
  | assumeNeg p =>
    simp only [AtomicTree.concl_assumeNeg, AtomicTree.refutAssumps_assumeNeg,
      Set.singleton_subset_iff, Set.mem_empty_iff_false] at hconcl hΔ
  | rule R children =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    simp only [AtomicTree.concl_rule, AtomicTree.conclSign_rule] at hconcl hsign
    rcases ht.1 with rfl | rfl | rfl | rfl
    · simp [exampleRule1] at hsign
    · cases children with
      | nil => simp [exampleRule2] at ht
      | cons ch₀ cs =>
        cases cs with
        | nil => simp [exampleRule2] at ht
        | cons ch₁ chs =>
          have h2 : ch₁.IsDeductionIn exampleBase ∧ ch₁.concl = 1 ∧ ch₁.conclSign = .neg := by
            have hfor := ht.2
            simp only [exampleRule2, List.forall₂_cons] at hfor
            exact hfor.2.1
          have hq_empty : ch₁.refutAssumps ⊆ ∅ := by
            intro x hx
            have hx' : x ∈ (AtomicTree.rule exampleRule2 (ch₀ :: ch₁ :: chs)).refutAssumps := by
              rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
              refine ⟨(⟨1, .neg, ∅, ∅⟩, ch₁), Set.mem_iUnion.mpr ⟨?_, hx, Set.notMem_empty x⟩⟩
              simp [exampleRule2]
            exact hΔ hx'
          cases ch₁ with
          | assumePos _ => simp at h2
          | assumeNeg q => exact hq_empty (a := q) (by simp)
          | rule R' cs' =>
            rw [AtomicTree.isDeductionIn_rule] at h2
            rcases h2.1.1 with rfl | rfl | rfl | rfl <;>
              simp [exampleRule1, exampleRule2, exampleRule3, exampleRule4] at h2
    · simp [exampleRule3] at hconcl
    · simp [exampleRule4] at hconcl

end RunningExample

end Papers.arxiv_2505_01593
