module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, Wenjuan Chen, "The
   logic of quasi MV star algebras", arXiv:2503.14081, https://arxiv.org/abs/2503.14081v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, and Wenjuan Chen,
"The logic of quasi-MV* algebras", arXiv:2503.14081 (v1), https://arxiv.org/abs/2503.14081v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2503_14081/README.md.
-/

public import Papers.arxiv_2503_14081.Deduction

/-!
# Syntactic Metatheorems and Subformula Replacement in $\mathrm{q}\mathcal{L}^*$

This module formalizes the deductive metatheory and subformula replacement theorems of the logic
$\mathrm{q}\mathcal{L}^*$ associated with quasi-MV\* algebras in Section 5 of
Lei Cai, Yingying Jiang, and Wenjuan Chen, *"The logic of quasi-MV\* algebras"*
(`arXiv:2503.14081v1`), under standard Lean axioms, building on the Hilbert calculus in
`Papers.arxiv_2503_14081.Deduction`.

## Main declarations

- **Implicational metatheorems and congruence**: `QuasiMVStarLogic.derivable_imp_mp`,
  `QuasiMVStarLogic.derivable_imp_trans`, `QuasiMVStarLogic.provablyEquiv_zero_imp`,
  `QuasiMVStarLogic.ProvablyEquiv.neg`, `QuasiMVStarLogic.ProvablyEquiv.imp`,
  `QuasiMVStarLogic.ProvablyEquiv.trans`, `QuasiMVStarLogic.provablyEquiv_neg_imp`,
  `QuasiMVStarLogic.derivable_imp_self`, `QuasiMVStarLogic.isTheorem_imp_self`,
  `QuasiMVStarLogic.provablyEquiv_refl`, `QuasiMVStarLogic.ProvablyEquiv.refl`,
  `QuasiMVStarLogic.ProvablyEquiv.posPart`, `QuasiMVStarLogic.ProvablyEquiv.negPart`,
  `QuasiMVStarLogic.ProvablyEquiv.sup`.
- **Subformulas, contexts, and subformula replacement**: `QuasiMVStarLogic.IsSubformula`,
  `QuasiMVStarLogic.TermContext`, `QuasiMVStarLogic.TermContext.plug`,
  `QuasiMVStarLogic.isSubformula_iff_exists_context`, `QuasiMVStarLogic.IsSubformulaReplacement`,
  `QuasiMVStarLogic.replaceSubformula`, `QuasiMVStarLogic.provablyEquiv_of_subformulaReplacement`,
  `QuasiMVStarLogic.provablyEquiv_plug`,
  `QuasiMVStarLogic.IsSubformula.exists_plug_provablyEquiv`,
  `QuasiMVStarLogic.provablyEquiv_replaceSubformula`.
- **Negation, self-implication, and join identities**: `QuasiMVStarLogic.provablyEquiv_imp_self`,
  `QuasiMVStarLogic.provablyEquiv_neg_imp_self`,
  `QuasiMVStarLogic.provablyEquiv_neg_neg_imp_self`, `QuasiMVStarLogic.provablyEquiv_neg_neg`,
  `QuasiMVStarLogic.provablyEquiv_neg_imp_comm`, `QuasiMVStarLogic.provablyEquiv_neg_posPart`,
  `QuasiMVStarLogic.provablyEquiv_neg_negPart`, `QuasiMVStarLogic.provablyEquiv_sup_comm`.

## Source correspondence

Corresponds to Proposition 5.4 (`\label{QL1}`, `main.tex` lines 1362–1641, items `(1)`–`(12)`) of
`arXiv:2503.14081v1`:
- `(1)` `QuasiMVStarLogic.ProvablyEquiv.neg`.
- `(2)` `QuasiMVStarLogic.ProvablyEquiv.imp`.
- `(3)` `QuasiMVStarLogic.ProvablyEquiv.trans`, `QuasiMVStarLogic.derivable_imp_trans`.
- `(4)` `QuasiMVStarLogic.provablyEquiv_neg_imp`.
- `(5)` `QuasiMVStarLogic.provablyEquiv_refl`, `QuasiMVStarLogic.isTheorem_imp_self`.
- `(6)` `QuasiMVStarLogic.IsSubformula`, `QuasiMVStarLogic.TermContext`,
  `QuasiMVStarLogic.isSubformula_iff_exists_context`, `QuasiMVStarLogic.IsSubformulaReplacement`,
  `QuasiMVStarLogic.replaceSubformula`, `QuasiMVStarLogic.provablyEquiv_of_subformulaReplacement`,
  `QuasiMVStarLogic.provablyEquiv_plug`,
  `QuasiMVStarLogic.IsSubformula.exists_plug_provablyEquiv`,
  `QuasiMVStarLogic.provablyEquiv_replaceSubformula`.
- `(7)` `QuasiMVStarLogic.provablyEquiv_imp_self`.
- `(8)` `QuasiMVStarLogic.provablyEquiv_neg_neg_imp_self`,
  `QuasiMVStarLogic.provablyEquiv_neg_imp_self`.
- `(9)` `QuasiMVStarLogic.provablyEquiv_neg_neg`.
- `(10)` `QuasiMVStarLogic.provablyEquiv_neg_imp_comm`.
- `(11)` `QuasiMVStarLogic.provablyEquiv_neg_posPart`,
  `QuasiMVStarLogic.provablyEquiv_neg_negPart`.
- `(12)` `QuasiMVStarLogic.ProvablyEquiv.posPart`, `QuasiMVStarLogic.ProvablyEquiv.negPart`
  (together with derived join congruence `QuasiMVStarLogic.ProvablyEquiv.sup` and commutativity
  `QuasiMVStarLogic.provablyEquiv_sup_comm`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_14081

namespace QuasiMVStarLogic

/-! ### Syntactic Metatheorems and Subformula Replacement -/

section Metatheorems
variable {V : Type*} {Γ : Set (QuasiWajsbergStarTerm V)}

/-- Modus ponens into an implicational conclusion in $\mathrm{q}\mathcal{L}^*$: combining `(R1)`
and `(R2)` derives `a → b` from `p` and `p → (a → b)`. -/
theorem derivable_imp_mp {p a b : QuasiWajsbergStarTerm V} (hp : Derivable Γ p)
    (hpab : Derivable Γ (p.imp (a.imp b))) : Derivable Γ (a.imp b) :=
  .r2 (.r1 (r := .one) hp hpab)

/-- Hypothetical syllogism in $\mathrm{q}\mathcal{L}^*$: `Γ ⊢ p → q` and `Γ ⊢ q → r` imply
`Γ ⊢ p → r`. -/
theorem derivable_imp_trans {p q r : QuasiWajsbergStarTerm V}
    (hpq : Derivable Γ (p.imp q)) (hqr : Derivable Γ (q.imp r)) : Derivable Γ (p.imp r) :=
  derivable_imp_mp (.r3 hpq hqr) (.ax (.q3_rl (p.imp r) q))

/-- Left-neutrality of `1 → 1` up to provable equivalence: `⊢ ((1 → 1) → p) ↔ p`. -/
theorem provablyEquiv_zero_imp (p : QuasiWajsbergStarTerm V) :
    ProvablyEquiv (((QuasiWajsbergStarTerm.one : QuasiWajsbergStarTerm V).imp .one).imp p) p :=
  .of_isAxiom (.q3_rl p .one) (.q3_lr p .one)

/-- Congruence of `ProvablyEquiv` under negation: `⊢ p ↔ q` implies `⊢ ¬p ↔ ¬q`. -/
theorem ProvablyEquiv.neg {p q : QuasiWajsbergStarTerm V} (h : ProvablyEquiv p q) :
    ProvablyEquiv p.neg q.neg := by
  simp only [provablyEquiv_iff, isTheorem_iff] at h ⊢
  exact ⟨derivable_imp_mp h.2 (.ax (.q1_lr q p)), derivable_imp_mp h.1 (.ax (.q1_lr p q))⟩

/-- Congruence of `ProvablyEquiv` under implication: `⊢ p ↔ q` and `⊢ r ↔ t` imply
`⊢ (p → r) ↔ (q → t)`. -/
theorem ProvablyEquiv.imp {p q r t : QuasiWajsbergStarTerm V}
    (hpq : ProvablyEquiv p q) (hrt : ProvablyEquiv r t) : ProvablyEquiv (p.imp r) (q.imp t) := by
  simp only [provablyEquiv_iff, isTheorem_iff] at hpq hrt ⊢
  exact ⟨.r3 hpq.2 hrt.1, .r3 hpq.1 hrt.2⟩

/-- Transitivity of `ProvablyEquiv`: `⊢ p ↔ q` and `⊢ q ↔ r` imply `⊢ p ↔ r`. -/
theorem ProvablyEquiv.trans {p q r : QuasiWajsbergStarTerm V}
    (hpq : ProvablyEquiv p q) (hqr : ProvablyEquiv q r) : ProvablyEquiv p r := by
  simp only [provablyEquiv_iff, isTheorem_iff] at hpq hqr ⊢
  exact ⟨derivable_imp_trans hpq.1 hqr.1, derivable_imp_trans hqr.2 hpq.2⟩

/-- Negation distributes over implication as `⊢ ¬(p → q) ↔ (¬p → ¬q)`. -/
theorem provablyEquiv_neg_imp (p q : QuasiWajsbergStarTerm V) :
    ProvablyEquiv (p.imp q).neg (p.neg.imp q.neg) := by
  simp only [provablyEquiv_iff, isTheorem_iff]
  exact ⟨derivable_imp_trans (.ax (.q5_lr p q)) (.ax (.q1_lr q p)),
    derivable_imp_trans (.ax (.q1_rl q p)) (.ax (.q5_rl p q))⟩

/-- Self-implication `p → p` is derivable from any premise set `Γ`. -/
theorem derivable_imp_self (p : QuasiWajsbergStarTerm V) : Derivable Γ (p.imp p) :=
  derivable_imp_trans (.ax (.q3_lr p p)) (.ax (.q3_rl p p))
/-- Self-implication `p → p` is a theorem of $\mathrm{q}\mathcal{L}^*$. -/
theorem isTheorem_imp_self (p : QuasiWajsbergStarTerm V) : IsTheorem (p.imp p) :=
  (isTheorem_iff _).mpr (derivable_imp_self p)
/-- Reflexivity of `ProvablyEquiv`: `⊢ p ↔ p`. -/
theorem provablyEquiv_refl (p : QuasiWajsbergStarTerm V) : ProvablyEquiv p p :=
  (provablyEquiv_iff _ _).mpr ⟨isTheorem_imp_self p, isTheorem_imp_self p⟩
/-- Dot-notation reflexivity alias for `ProvablyEquiv`. -/
theorem ProvablyEquiv.refl (p : QuasiWajsbergStarTerm V) : ProvablyEquiv p p :=
  provablyEquiv_refl p

/-- Congruence of `ProvablyEquiv` under positive part: `⊢ p ↔ q` implies `⊢ p⁺ ↔ q⁺`. -/
theorem ProvablyEquiv.posPart {p q : QuasiWajsbergStarTerm V} (h : ProvablyEquiv p q) :
    ProvablyEquiv p.posPart q.posPart :=
  ((((provablyEquiv_zero_imp p.posPart).symm.trans
    (.of_isAxiom (.q11_pos_lr p) (.q11_pos_rl p))).trans
    ((h.imp (.refl .one)).imp (.refl .one))).trans
    (.of_isAxiom (.q11_pos_rl q) (.q11_pos_lr q))).trans (provablyEquiv_zero_imp q.posPart)

/-- Congruence of `ProvablyEquiv` under negative part: `⊢ p ↔ q` implies `⊢ p⁻ ↔ q⁻`. -/
theorem ProvablyEquiv.negPart {p q : QuasiWajsbergStarTerm V} (h : ProvablyEquiv p q) :
    ProvablyEquiv p.negPart q.negPart :=
  ((((provablyEquiv_zero_imp p.negPart).symm.trans
    (.of_isAxiom (.q11_neg_lr p) (.q11_neg_rl p))).trans
    ((h.imp (.refl _)).imp (.refl _))).trans
    (.of_isAxiom (.q11_neg_rl q) (.q11_neg_lr q))).trans (provablyEquiv_zero_imp q.negPart)

/-- Congruence of `ProvablyEquiv` under derived syntactic join `∨`. -/
theorem ProvablyEquiv.sup {p₁ p₂ q₁ q₂ : QuasiWajsbergStarTerm V}
    (hp : ProvablyEquiv p₁ p₂) (hq : ProvablyEquiv q₁ q₂) :
    ProvablyEquiv (p₁.sup q₁) (p₂.sup q₂) := by
  rw [qwsTerm_sup_def, qwsTerm_sup_def]
  exact ((hp.posPart.imp hq.posPart).posPart.imp hp.neg.negPart).imp
    ((hq.negPart.imp hp.negPart).negPart.imp hp.negPart)

/-- Inductive predicate `IsSubformula p₁ p` asserting that `p₁` occurs as a syntactic subformula
of `p` (including `p = p₁`). -/
inductive IsSubformula {V : Type*} (p₁ : QuasiWajsbergStarTerm V) :
    QuasiWajsbergStarTerm V → Prop
  /-- Every formula is a subformula of itself. -/ | refl : IsSubformula p₁ p₁
  /-- Subformula occurrence inside negation `¬u`. -/
  | neg {u : QuasiWajsbergStarTerm V} (h : IsSubformula p₁ u) : IsSubformula p₁ u.neg
  /-- Subformula occurrence inside positive part `u⁺`. -/
  | posPart {u : QuasiWajsbergStarTerm V} (h : IsSubformula p₁ u) : IsSubformula p₁ u.posPart
  /-- Subformula occurrence inside negative part `u⁻`. -/
  | negPart {u : QuasiWajsbergStarTerm V} (h : IsSubformula p₁ u) : IsSubformula p₁ u.negPart
  /-- Subformula occurrence in the antecedent of `u → q`. -/
  | impLeft {u : QuasiWajsbergStarTerm V} (q : QuasiWajsbergStarTerm V) (h : IsSubformula p₁ u) :
      IsSubformula p₁ (u.imp q)
  /-- Subformula occurrence in the consequent of `u → q`. -/
  | impRight (u : QuasiWajsbergStarTerm V) {q : QuasiWajsbergStarTerm V} (h : IsSubformula p₁ q) :
      IsSubformula p₁ (u.imp q)

/-- Every formula is a subformula of itself. -/
@[simp] theorem isSubformula_self (p : QuasiWajsbergStarTerm V) : IsSubformula p p := .refl

/-- Single-hole syntactic formula context over `QuasiWajsbergStarTerm V`, isolating a specific
subformula occurrence inside a composite formula. -/
inductive TermContext (V : Type*) : Type _
  /-- Empty context (`[·]`). -/ | hole : TermContext V
  /-- Negation context `¬C[·]`. -/ | neg (c : TermContext V) : TermContext V
  /-- Positive-part context `C[·]⁺`. -/ | posPart (c : TermContext V) : TermContext V
  /-- Negative-part context `C[·]⁻`. -/ | negPart (c : TermContext V) : TermContext V
  /-- Left-implication context `C[·] → q`. -/
  | impLeft (c : TermContext V) (q : QuasiWajsbergStarTerm V) : TermContext V
  /-- Right-implication context `p → C[·]`. -/
  | impRight (p : QuasiWajsbergStarTerm V) (c : TermContext V) : TermContext V

/-- Plug a formula `t` into the unique hole of a `TermContext V`. -/
def TermContext.plug : TermContext V → QuasiWajsbergStarTerm V → QuasiWajsbergStarTerm V
  | .hole, t => t | .neg c, t => (c.plug t).neg | .posPart c, t => (c.plug t).posPart
  | .negPart c, t => (c.plug t).negPart | .impLeft c q, t => (c.plug t).imp q
  | .impRight p c, t => p.imp (c.plug t)
theorem TermContext.plug_def (c : TermContext V) (t : QuasiWajsbergStarTerm V) :
    c.plug t = match c with
      | .hole => t | .neg c => (c.plug t).neg | .posPart c => (c.plug t).posPart
      | .negPart c => (c.plug t).negPart | .impLeft c q => (c.plug t).imp q
      | .impRight p c => p.imp (c.plug t) := by cases c <;> rfl

section PlugSimp
variable (c : TermContext V) (p q t : QuasiWajsbergStarTerm V)
@[simp, grind =] theorem TermContext.plug_hole : TermContext.hole.plug t = t := by rfl
@[simp, grind =] theorem TermContext.plug_neg :
    (TermContext.neg c).plug t = (c.plug t).neg := by rfl
@[simp, grind =] theorem TermContext.plug_posPart :
    (TermContext.posPart c).plug t = (c.plug t).posPart := by rfl
@[simp, grind =] theorem TermContext.plug_negPart :
    (TermContext.negPart c).plug t = (c.plug t).negPart := by rfl
@[simp, grind =] theorem TermContext.plug_impLeft :
    (TermContext.impLeft c q).plug t = (c.plug t).imp q := by rfl
@[simp, grind =] theorem TermContext.plug_impRight :
    (TermContext.impRight p c).plug t = p.imp (c.plug t) := by rfl
end PlugSimp

/-- Any formula plugged into the hole of a `TermContext` is a subformula of the resulting term. -/
theorem TermContext.isSubformula_plug (c : TermContext V) (p₁ : QuasiWajsbergStarTerm V) :
    IsSubformula p₁ (c.plug p₁) := by
  induction c with
  | hole => exact .refl | neg _ ih => exact .neg ih
  | posPart _ ih => exact .posPart ih | negPart _ ih => exact .negPart ih
  | impLeft _ q ih => exact .impLeft q ih | impRight u _ ih => exact .impRight u ih

/-- A formula `p₁` is a subformula of `p` if and only if `p = c.plug p₁` for some single-hole
context `c : TermContext V`. -/
theorem isSubformula_iff_exists_context {p₁ p : QuasiWajsbergStarTerm V} :
    IsSubformula p₁ p ↔ ∃ c : TermContext V, c.plug p₁ = p := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ c.isSubformula_plug p₁⟩
  induction h with
  | refl => exact ⟨.hole, rfl⟩
  | neg _ ih => rcases ih with ⟨c, rfl⟩; exact ⟨.neg c, rfl⟩
  | posPart _ ih => rcases ih with ⟨c, rfl⟩; exact ⟨.posPart c, rfl⟩
  | negPart _ ih => rcases ih with ⟨c, rfl⟩; exact ⟨.negPart c, rfl⟩
  | impLeft q _ ih => rcases ih with ⟨c, rfl⟩; exact ⟨.impLeft c q, rfl⟩
  | impRight u _ ih => rcases ih with ⟨c, rfl⟩; exact ⟨.impRight u c, rfl⟩

/-- Inductive relation witnessing that `r` is obtained from `p` by replacing zero, one, or more
occurrences of the subformula `p₁` with `r₁`. -/
inductive IsSubformulaReplacement {V : Type*} (p₁ r₁ : QuasiWajsbergStarTerm V) :
    QuasiWajsbergStarTerm V → QuasiWajsbergStarTerm V → Prop
  /-- Replace the subformula `p₁` with `r₁`. -/ | here : IsSubformulaReplacement p₁ r₁ p₁ r₁
  /-- Leave `t` unchanged. -/
  | refl (t : QuasiWajsbergStarTerm V) : IsSubformulaReplacement p₁ r₁ t t
  /-- Congruence under `neg`. -/
  | neg {u v} (h : IsSubformulaReplacement p₁ r₁ u v) : IsSubformulaReplacement p₁ r₁ u.neg v.neg
  /-- Congruence under `posPart`. -/
  | posPart {u v} (h : IsSubformulaReplacement p₁ r₁ u v) :
      IsSubformulaReplacement p₁ r₁ u.posPart v.posPart
  /-- Congruence under `negPart`. -/
  | negPart {u v} (h : IsSubformulaReplacement p₁ r₁ u v) :
      IsSubformulaReplacement p₁ r₁ u.negPart v.negPart
  /-- Congruence under `imp`. -/
  | imp {u₁ v₁ u₂ v₂} (h₁ : IsSubformulaReplacement p₁ r₁ u₁ v₁)
      (h₂ : IsSubformulaReplacement p₁ r₁ u₂ v₂) :
      IsSubformulaReplacement p₁ r₁ (u₁.imp u₂) (v₁.imp v₂)

/-- Plugging `p₁` and `r₁` into a `TermContext` yields an `IsSubformulaReplacement`. -/
theorem TermContext.isSubformulaReplacement_plug (c : TermContext V)
    (p₁ r₁ : QuasiWajsbergStarTerm V) :
    IsSubformulaReplacement p₁ r₁ (c.plug p₁) (c.plug r₁) := by
  induction c with
  | hole => exact .here | neg _ ih => exact .neg ih
  | posPart _ ih => exact .posPart ih | negPart _ ih => exact .negPart ih
  | impLeft _ q ih => exact .imp ih (.refl q) | impRight p _ ih => exact .imp (.refl p) ih

/-- Uniform syntactic replacement of all top-down occurrences of `p₁` by `r₁` in `p`. -/
noncomputable def replaceSubformula (p₁ r₁ : QuasiWajsbergStarTerm V) :
    QuasiWajsbergStarTerm V → QuasiWajsbergStarTerm V := by
  classical
  exact fun p ↦ if p = p₁ then r₁ else match p with
    | .var x => .var x | .one => .one | .neg u => .neg (replaceSubformula p₁ r₁ u)
    | .posPart u => .posPart (replaceSubformula p₁ r₁ u)
    | .negPart u => .negPart (replaceSubformula p₁ r₁ u)
    | .imp u q => .imp (replaceSubformula p₁ r₁ u) (replaceSubformula p₁ r₁ q)

section ReplaceSubformulaApi
variable (p₁ r₁ : QuasiWajsbergStarTerm V)
/-- Replacing `p₁` by `r₁` in `p₁` itself yields `r₁`. -/
@[simp, grind =] theorem replaceSubformula_self : replaceSubformula p₁ r₁ p₁ = r₁ := by
  unfold replaceSubformula; simp
/-- When `.var x ≠ p₁`, `replaceSubformula p₁ r₁ (.var x)` leaves `.var x` unchanged. -/
theorem replaceSubformula_var_of_ne {x : V} (h : .var x ≠ p₁) :
    replaceSubformula p₁ r₁ (.var x) = .var x := by unfold replaceSubformula; simp [h]
/-- When `.one ≠ p₁`, `replaceSubformula p₁ r₁ .one` leaves `.one` unchanged. -/
theorem replaceSubformula_one_of_ne (h : .one ≠ p₁) :
    replaceSubformula p₁ r₁ .one = .one := by unfold replaceSubformula; simp [h]
/-- When `u.neg ≠ p₁`, `replaceSubformula` recurses under negation. -/
theorem replaceSubformula_neg_of_ne {u : QuasiWajsbergStarTerm V} (h : u.neg ≠ p₁) :
    replaceSubformula p₁ r₁ u.neg = (replaceSubformula p₁ r₁ u).neg := by
  conv_lhs => unfold replaceSubformula
  simp [h]
/-- When `u.posPart ≠ p₁`, `replaceSubformula` recurses under `posPart`. -/
theorem replaceSubformula_posPart_of_ne {u : QuasiWajsbergStarTerm V} (h : u.posPart ≠ p₁) :
    replaceSubformula p₁ r₁ u.posPart = (replaceSubformula p₁ r₁ u).posPart := by
  conv_lhs => unfold replaceSubformula
  simp [h]
/-- When `u.negPart ≠ p₁`, `replaceSubformula` recurses under `negPart`. -/
theorem replaceSubformula_negPart_of_ne {u : QuasiWajsbergStarTerm V} (h : u.negPart ≠ p₁) :
    replaceSubformula p₁ r₁ u.negPart = (replaceSubformula p₁ r₁ u).negPart := by
  conv_lhs => unfold replaceSubformula
  simp [h]
/-- When `u.imp q ≠ p₁`, `replaceSubformula` recurses into both implication arguments. -/
theorem replaceSubformula_imp_of_ne {u q : QuasiWajsbergStarTerm V} (h : u.imp q ≠ p₁) :
    replaceSubformula p₁ r₁ (u.imp q) =
      (replaceSubformula p₁ r₁ u).imp (replaceSubformula p₁ r₁ q) := by
  conv_lhs => unfold replaceSubformula
  simp [h]
/-- If `p₁` does not occur as a subformula of `p`, `replaceSubformula p₁ r₁ p` equals `p`. -/
theorem replaceSubformula_eq_self_of_not_isSubformula {p : QuasiWajsbergStarTerm V}
    (h : ¬ IsSubformula p₁ p) : replaceSubformula p₁ r₁ p = p := by
  induction p with
  | var x => exact replaceSubformula_var_of_ne p₁ r₁ (fun hp ↦ h (hp ▸ .refl))
  | one => exact replaceSubformula_one_of_ne p₁ r₁ (fun hp ↦ h (hp ▸ .refl))
  | neg u ih =>
    rw [replaceSubformula_neg_of_ne p₁ r₁ (fun hp ↦ h (hp ▸ .refl)), ih (fun hu ↦ h (.neg hu))]
  | posPart u ih =>
    rw [replaceSubformula_posPart_of_ne p₁ r₁ (fun hp ↦ h (hp ▸ .refl)),
      ih (fun hu ↦ h (.posPart hu))]
  | negPart u ih =>
    rw [replaceSubformula_negPart_of_ne p₁ r₁ (fun hp ↦ h (hp ▸ .refl)),
      ih (fun hu ↦ h (.negPart hu))]
  | imp u q ih₁ ih₂ =>
    rw [replaceSubformula_imp_of_ne p₁ r₁ (fun hp ↦ h (hp ▸ .refl)),
      ih₁ (fun hu ↦ h (.impLeft q hu)), ih₂ (fun hq ↦ h (.impRight u hq))]
end ReplaceSubformulaApi

/-- Uniform replacement `replaceSubformula p₁ r₁ p` satisfies `IsSubformulaReplacement`. -/
theorem isSubformulaReplacement_replaceSubformula (p₁ r₁ p : QuasiWajsbergStarTerm V) :
    IsSubformulaReplacement p₁ r₁ p (replaceSubformula p₁ r₁ p) := by
  induction p with
  | var _ | one => unfold replaceSubformula; split_ifs with h; exacts [h ▸ .here, .refl _]
  | neg _ ih => unfold replaceSubformula; split_ifs with h; exacts [h ▸ .here, .neg ih]
  | posPart _ ih => unfold replaceSubformula; split_ifs with h; exacts [h ▸ .here, .posPart ih]
  | negPart _ ih => unfold replaceSubformula; split_ifs with h; exacts [h ▸ .here, .negPart ih]
  | imp _ _ ih₁ ih₂ =>
    unfold replaceSubformula; split_ifs with h; exacts [h ▸ .here, .imp ih₁ ih₂]

/-- **Subformula replacement**: if `⊢ p₁ ↔ r₁` and `r` is obtained by replacing `p₁` in `p` with
`r₁`, then `⊢ p ↔ r`. -/
theorem provablyEquiv_of_subformulaReplacement {p₁ r₁ p r : QuasiWajsbergStarTerm V}
    (h : ProvablyEquiv p₁ r₁) (hrep : IsSubformulaReplacement p₁ r₁ p r) : ProvablyEquiv p r := by
  induction hrep with
  | here => exact h | refl t => exact provablyEquiv_refl t
  | neg _ ih => exact ih.neg | posPart _ ih => exact ih.posPart | negPart _ ih => exact ih.negPart
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Single-occurrence subformula replacement via `TermContext.plug`. -/
theorem provablyEquiv_plug (c : TermContext V) {p₁ r₁ : QuasiWajsbergStarTerm V}
    (h : ProvablyEquiv p₁ r₁) : ProvablyEquiv (c.plug p₁) (c.plug r₁) :=
  provablyEquiv_of_subformulaReplacement h (c.isSubformulaReplacement_plug p₁ r₁)

/-- Subformula replacement combining `IsSubformula p₁ p` with `TermContext.plug`: whenever `p₁` is
a subformula of `p` and `⊢ p₁ ↔ r₁`, some context `c` satisfies `c.plug p₁ = p` and
`⊢ p ↔ c.plug r₁`. -/
theorem IsSubformula.exists_plug_provablyEquiv {p₁ r₁ p : QuasiWajsbergStarTerm V}
    (hsub : IsSubformula p₁ p) (h : ProvablyEquiv p₁ r₁) :
    ∃ c : TermContext V, c.plug p₁ = p ∧ ProvablyEquiv p (c.plug r₁) := by
  rcases isSubformula_iff_exists_context.mp hsub with ⟨c, rfl⟩
  exact ⟨c, rfl, provablyEquiv_plug c h⟩

/-- Uniform subformula replacement: if `⊢ p₁ ↔ r₁`, then `⊢ p ↔ replaceSubformula p₁ r₁ p`. -/
theorem provablyEquiv_replaceSubformula {p₁ r₁ : QuasiWajsbergStarTerm V}
    (h : ProvablyEquiv p₁ r₁) (p : QuasiWajsbergStarTerm V) :
    ProvablyEquiv p (replaceSubformula p₁ r₁ p) :=
  provablyEquiv_of_subformulaReplacement h (isSubformulaReplacement_replaceSubformula p₁ r₁ p)

/-- Any two self-implications are provably equivalent: `⊢ (p → p) ↔ (q → q)`. -/
theorem provablyEquiv_imp_self (p q : QuasiWajsbergStarTerm V) :
    ProvablyEquiv (p.imp p) (q.imp q) := by
  simp only [provablyEquiv_iff, isTheorem_iff]
  exact ⟨derivable_imp_mp (derivable_imp_self q) (.ax (.q3_lr (q.imp q) p)),
    derivable_imp_mp (derivable_imp_self p) (.ax (.q3_lr (p.imp p) q))⟩

/-- Self-implication is provably invariant under negation: `⊢ ¬(p → p) ↔ (p → p)`. -/
theorem provablyEquiv_neg_imp_self (p : QuasiWajsbergStarTerm V) :
    ProvablyEquiv (p.imp p).neg (p.imp p) := .of_isAxiom (.q5_lr p p) (.q5_rl p p)

/-- Self-implication is provably invariant under double negation: `⊢ ¬¬(p → p) ↔ (p → p)`. -/
theorem provablyEquiv_neg_neg_imp_self (p : QuasiWajsbergStarTerm V) :
    ProvablyEquiv (p.imp p).neg.neg (p.imp p) :=
  (provablyEquiv_neg_imp_self p).neg.trans (provablyEquiv_neg_imp_self p)

/-- Double negation law in $\mathrm{q}\mathcal{L}^*$: `⊢ p ↔ ¬¬p`. -/
theorem provablyEquiv_neg_neg (p : QuasiWajsbergStarTerm V) : ProvablyEquiv p p.neg.neg := by
  let z : QuasiWajsbergStarTerm V := .imp .one .one
  have s2 : ProvablyEquiv (z.imp p) (p.neg.imp z.neg) := .of_isAxiom (.q1_lr z p) (.q1_rl z p)
  have s3 : ProvablyEquiv (p.neg.imp z.neg) (z.neg.neg.imp p.neg.neg) :=
    .of_isAxiom (.q1_lr p.neg z.neg) (.q1_rl p.neg z.neg)
  exact ((((provablyEquiv_zero_imp p).symm.trans s2).trans s3).trans
    ((provablyEquiv_neg_neg_imp_self .one).imp (.refl p.neg.neg))).trans
    (provablyEquiv_zero_imp p.neg.neg)

/-- Negated-antecedent exchange in $\mathrm{q}\mathcal{L}^*$: `⊢ (¬p → q) ↔ (¬q → p)`. -/
theorem provablyEquiv_neg_imp_comm (p q : QuasiWajsbergStarTerm V) :
    ProvablyEquiv (p.neg.imp q) (q.neg.imp p) :=
  ProvablyEquiv.trans (.of_isAxiom (.q1_lr p.neg q) (.q1_rl p.neg q))
    ((ProvablyEquiv.refl q.neg).imp (provablyEquiv_neg_neg p).symm)

/-- Interaction of negation with positive part in $\mathrm{q}\mathcal{L}^*$: `⊢ (¬p)⁺ ↔ ¬p⁻`. -/
theorem provablyEquiv_neg_posPart (p : QuasiWajsbergStarTerm V) :
    ProvablyEquiv p.neg.posPart p.negPart.neg := by
  let z : QuasiWajsbergStarTerm V := .imp .one .one
  have h1 := (provablyEquiv_zero_imp p.neg.posPart).symm.trans
    (.of_isAxiom (.q11_pos_lr p.neg) (.q11_pos_rl p.neg))
  have h3 : ProvablyEquiv ((p.neg.imp .one).imp .one)
      (QuasiWajsbergStarTerm.imp .one (p.neg.imp .one)).neg :=
    .of_isAxiom (.q5_rl .one (p.neg.imp .one)) (.q5_lr .one (p.neg.imp .one))
  have h1nn := provablyEquiv_neg_neg (.one : QuasiWajsbergStarTerm V)
  have hinner : ProvablyEquiv (QuasiWajsbergStarTerm.imp .one (p.neg.imp .one))
      (z.imp p.negPart) := by
    have a1 :=
      ((ProvablyEquiv.refl p.neg).imp h1nn).trans (provablyEquiv_neg_imp p (.neg .one)).symm
    have a3 : ProvablyEquiv ((QuasiWajsbergStarTerm.neg (.neg .one)).imp (p.imp (.neg .one)).neg)
        ((p.imp (.neg .one)).imp (.neg .one)) :=
      .of_isAxiom (.q1_rl (p.imp (.neg .one)) (.neg .one))
        (.q1_lr (p.imp (.neg .one)) (.neg .one))
    exact ((h1nn.imp a1).trans a3).trans (.of_isAxiom (.q11_neg_rl p) (.q11_neg_lr p))
  exact ((((h1.trans h3).trans hinner.neg).trans (provablyEquiv_neg_imp z p.negPart)).trans
    ((provablyEquiv_neg_imp_self .one).imp (.refl p.negPart.neg))).trans
    (provablyEquiv_zero_imp p.negPart.neg)

/-- Interaction of negation with negative part in $\mathrm{q}\mathcal{L}^*$: `⊢ (¬p)⁻ ↔ ¬p⁺`. -/
theorem provablyEquiv_neg_negPart (p : QuasiWajsbergStarTerm V) :
    ProvablyEquiv p.neg.negPart p.posPart.neg :=
  (((provablyEquiv_neg_neg p).posPart.trans (provablyEquiv_neg_posPart p.neg)).neg.trans
    (provablyEquiv_neg_neg p.neg.negPart).symm).symm

/-- Commutativity of syntactic join in $\mathrm{q}\mathcal{L}^*$: `⊢ (p ∨ q) ↔ (q ∨ p)`. -/
theorem provablyEquiv_sup_comm (p q : QuasiWajsbergStarTerm V) :
    ProvablyEquiv (p.sup q) (q.sup p) :=
  (((provablyEquiv_zero_imp (p.sup q)).symm.trans
    (.of_isAxiom (.q7_lr (.imp .one .one) p q) (.q7_rl (.imp .one .one) p q))).trans
    ((provablyEquiv_zero_imp q).sup (provablyEquiv_zero_imp p)))
end Metatheorems

end QuasiMVStarLogic

end Papers.arxiv_2503_14081
