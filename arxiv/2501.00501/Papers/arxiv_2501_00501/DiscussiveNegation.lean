module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitoshi Omori, "The Disjunction-Free Fragment
   of D_2 is Three-Valued", arXiv:2501.00501v1, https://arxiv.org/abs/2501.00501v1 (EPTCS 415,
   2024, pp. 257-270, doi:10.4204/EPTCS.415.22). Original paper copyright (c) 2024 H. Omori,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2501_00501.Defs

import Mathlib.Order.Zorn

/-!
# Discussive Negation $\sim_d$ on the Disjunction-Free Language $\mathcal{L}_r^-$

Formalization of Section 5.3 ("Discussive negation") of Hitoshi Omori,
*The Disjunction-Free Fragment of $\mathbf{D}_2$ is Three-Valued* (`arXiv:2501.00501v1`).

Reinterpreting negation in $\mathcal{L}_r^-$ (`Papers.arxiv_2501_00501.Formula`) discussively via
$v(w, \sim_d A) = 1 \iff \exists x \in W,\, v(x, A) = 0$ induces the four-valued truth function
`FourVal.negD` ($\mathbf{1} \mapsto \mathbf{0}$, $\mathbf{i},\mathbf{j},\mathbf{0} \mapsto
\mathbf{1}$) and Sette-style three-valued truth function `ThreeVal.negD` ($\mathbf{1} \mapsto
\mathbf{0}$, $\mathbf{i},\mathbf{0} \mapsto \mathbf{1}$). On the proof-theoretic side, replacing
the double-negation biconditional `(Ax8)` of $\mathbf{D}_2^-$ by
$\sim_d A \to_d (\sim_d \sim_d A \to_d B)$ yields a Hilbert calculus (`DiscussiveNeg.Provable`)
for which $\Sigma \vdash \sim_d \sim_d A \iff \Sigma \not\vdash \sim_d A$ holds on maximally
non-trivial sets (`IsMaxNonTrivial.provable_neg_neg_iff`) and provability coincides with
three-valued, four-valued, and Kripke discussive consequence.

## Main declarations

- `Papers.arxiv_2501_00501.FourVal.negD`, `Papers.arxiv_2501_00501.ThreeVal.negD`: four- and
  three-valued truth tables for discussive negation $\sim_d$.
- `Papers.arxiv_2501_00501.Formula.eval4DN`, `Papers.arxiv_2501_00501.Formula.eval3DN`: four- and
  three-valued semantic evaluations of `Formula` with discussive negation $\sim_d$.
- `Papers.arxiv_2501_00501.D2Model.forcesDN`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.SemConsequenceD`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.SemConsequence4`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.SemConsequence3`,
  `Papers.arxiv_2501_00501.D2Model.exists_forcesDN_ofFourVal_iff`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.semConsequence4_of_semConsequenceD`: Kripke satisfaction
  with discussive negation, semantic consequence relations, and two-world Kripke bridge.
- `Papers.arxiv_2501_00501.DiscussiveNeg.IsAxiom`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.Provable`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.provable_insert_iff`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.IsAxiom.eval3DN_isDesignated`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.Provable.semConsequence3`: Hilbert calculus replacing
  `(Ax8)` by $\sim_d A \to_d (\sim_d \sim_d A \to_d B)$, deduction theorem, and three-valued
  soundness.
- `Papers.arxiv_2501_00501.DiscussiveNeg.IsMaxNonTrivial`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.exists_isMaxNonTrivial_superset`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.IsMaxNonTrivial.provable_neg_neg_iff`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.canonVal`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.IsMaxNonTrivial.eval3DN_canonVal_iff`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.provable_iff_semConsequence3`: Schumm maximally
  non-trivial sets, double-negation characterization on maximally non-trivial sets, canonical
  valuation, and strong three-valued completeness.
- `Papers.arxiv_2501_00501.DiscussiveNeg.semConsequence3_of_semConsequence4`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.IsAxiom.exists_forcesDN`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.Provable.semConsequenceD`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.semConsequence3_iff_semConsequenceD`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.semConsequence4_iff_semConsequenceD`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.semConsequence3_iff_semConsequence4`,
  `Papers.arxiv_2501_00501.DiscussiveNeg.provable_iff_semConsequenceD`: four-to-three reduction,
  Kripke soundness, and four-way equivalence of $\vdash$, $\models_3$, $\models_4^-$, and
  $\models_d$ for discussive negation.

## Source correspondence

Corresponds to Section 5.3 (`\label{subsec:discussive-negation}`, lines 545–615) of
`final_paper21_.tex` (`arXiv:2501.00501v1`):
- Kripke truth condition for $\sim_d$ (line 555): `D2Model.forcesDN`, `D2Model.forcesDN_neg`.
- Three- and four-valued truth tables for $\sim_d$ (lines 561–575): `ThreeVal.negD`,
  `FourVal.negD`, `Formula.eval3DN`, `Formula.eval4DN`.
- Replacement axiom $\sim_d A \to_d (\sim_d \sim_d A \to_d B)$ for `(Ax8)` (lines 578–579):
  `DiscussiveNeg.IsAxiom.ax8'`.
- Lemma 20 (`\label{lem:4Ciuciura}`, lines 582–584):
  `DiscussiveNeg.IsMaxNonTrivial.provable_neg_neg_iff`.
- Canonical valuation negation case and three-valued completeness (lines 590, 594–600):
  `DiscussiveNeg.IsMaxNonTrivial.eval3DN_canonVal_iff`,
  `DiscussiveNeg.provable_iff_semConsequence3`.
- Kripke soundness and four-to-three reduction (lines 591–592, 602–614):
  `DiscussiveNeg.Provable.semConsequenceD`, `DiscussiveNeg.semConsequence3_of_semConsequence4`,
  `DiscussiveNeg.semConsequence3_iff_semConsequenceD`,
  `DiscussiveNeg.semConsequence4_iff_semConsequenceD`,
  `DiscussiveNeg.provable_iff_semConsequenceD`.
-/

@[expose] public section

namespace Papers.arxiv_2501_00501

universe u v

/-! ### Four-Valued and Three-Valued Truth Functions for Discussive Negation $\sim_d$ -/

namespace FourVal

/-- Four-valued truth function for discussive negation `~_d`: maps `.one` to `.zero` and every
other value to `.one`. -/
def negD : FourVal → FourVal
  | .one => .zero
  | .i => .one
  | .j => .one
  | .zero => .one

/-- Definitional expansion of `FourVal.negD`. -/
lemma negD_def (a : FourVal) :
    a.negD = match a with | .one => .zero | .i => .one | .j => .one | .zero => .one := by
  cases a <;> rfl

@[simp] lemma negD_one : negD .one = .zero := rfl
@[simp] lemma negD_i : negD .i = .one := rfl
@[simp] lemma negD_j : negD .j = .one := rfl
@[simp] lemma negD_zero : negD .zero = .one := rfl

lemma negD_eq_one_iff {a : FourVal} : a.negD = .one ↔ a ≠ .one := by cases a <;> simp
lemma negD_eq_zero_iff {a : FourVal} : a.negD = .zero ↔ a = .one := by cases a <;> simp

end FourVal

namespace ThreeVal

/-- Three-valued truth function for discussive negation `~_d`: maps `.one` to `.zero` and both
`.i` and `.zero` to `.one`. -/
def negD : ThreeVal → ThreeVal
  | .one => .zero
  | .i => .one
  | .zero => .one

/-- Definitional expansion of `ThreeVal.negD`. -/
lemma negD_def (a : ThreeVal) :
    a.negD = match a with | .one => .zero | .i => .one | .zero => .one := by
  cases a <;> rfl

@[simp] lemma negD_one : negD .one = .zero := rfl
@[simp] lemma negD_i : negD .i = .one := rfl
@[simp] lemma negD_zero : negD .zero = .one := rfl

lemma negD_eq_one_iff {a : ThreeVal} : a.negD = .one ↔ a ≠ .one := by cases a <;> simp
lemma negD_ne_i (a : ThreeVal) : a.negD ≠ .i := by cases a <;> simp
lemma negD_eq_zero_iff {a : ThreeVal} : a.negD = .zero ↔ a = .one := by cases a <;> simp

end ThreeVal

namespace Formula

variable {α : Type u}

/-- Four-valued semantic evaluation of a formula in $\mathcal{L}_r^-$ with discussive negation
`~_d`. -/
def eval4DN (v : α → FourVal) : Formula α → FourVal
  | .var p => v p
  | .neg A => (A.eval4DN v).negD
  | .andR A B => (A.eval4DN v).andR (B.eval4DN v)
  | .imp A B => (A.eval4DN v).imp (B.eval4DN v)

/-- Definitional case-split equation for `Formula.eval4DN`. -/
lemma eval4DN_def (v : α → FourVal) (A : Formula α) :
    A.eval4DN v = match A with
      | .var p => v p
      | .neg B => (B.eval4DN v).negD
      | .andR B C => (B.eval4DN v).andR (C.eval4DN v)
      | .imp B C => (B.eval4DN v).imp (C.eval4DN v) := by
  cases A <;> rfl

@[simp, grind =] lemma eval4DN_var (v : α → FourVal) (p : α) : (var p).eval4DN v = v p := rfl
@[simp, grind =] lemma eval4DN_neg (v : α → FourVal) (A : Formula α) :
    (neg A).eval4DN v = (A.eval4DN v).negD := rfl
@[simp, grind =] lemma eval4DN_andR (v : α → FourVal) (A B : Formula α) :
    (andR A B).eval4DN v = (A.eval4DN v).andR (B.eval4DN v) := rfl
@[simp, grind =] lemma eval4DN_imp (v : α → FourVal) (A B : Formula α) :
    (imp A B).eval4DN v = (A.eval4DN v).imp (B.eval4DN v) := rfl
@[simp, grind =] lemma eval4DN_equiv (v : α → FourVal) (A B : Formula α) :
    (A.equiv B).eval4DN v =
      ((A.eval4DN v).imp (B.eval4DN v)).andR ((B.eval4DN v).imp (A.eval4DN v)) := by
  rw [equiv_def]; rfl

/-- Three-valued semantic evaluation of a formula in $\mathcal{L}_r^-$ with discussive negation
`~_d`. -/
def eval3DN (v : α → ThreeVal) : Formula α → ThreeVal
  | .var p => v p
  | .neg A => (A.eval3DN v).negD
  | .andR A B => (A.eval3DN v).andR (B.eval3DN v)
  | .imp A B => (A.eval3DN v).imp (B.eval3DN v)

/-- Definitional case-split equation for `Formula.eval3DN`. -/
lemma eval3DN_def (v : α → ThreeVal) (A : Formula α) :
    A.eval3DN v = match A with
      | .var p => v p
      | .neg B => (B.eval3DN v).negD
      | .andR B C => (B.eval3DN v).andR (C.eval3DN v)
      | .imp B C => (B.eval3DN v).imp (C.eval3DN v) := by
  cases A <;> rfl

@[simp, grind =] lemma eval3DN_var (v : α → ThreeVal) (p : α) : (var p).eval3DN v = v p := rfl
@[simp, grind =] lemma eval3DN_neg (v : α → ThreeVal) (A : Formula α) :
    (neg A).eval3DN v = (A.eval3DN v).negD := rfl
@[simp, grind =] lemma eval3DN_andR (v : α → ThreeVal) (A B : Formula α) :
    (andR A B).eval3DN v = (A.eval3DN v).andR (B.eval3DN v) := rfl
@[simp, grind =] lemma eval3DN_imp (v : α → ThreeVal) (A B : Formula α) :
    (imp A B).eval3DN v = (A.eval3DN v).imp (B.eval3DN v) := rfl
@[simp, grind =] lemma eval3DN_equiv (v : α → ThreeVal) (A B : Formula α) :
    (A.equiv B).eval3DN v =
      ((A.eval3DN v).imp (B.eval3DN v)).andR ((B.eval3DN v).imp (A.eval3DN v)) := by
  rw [equiv_def]; rfl

end Formula

/-! ### Kripke Semantics with Discussive Negation -/

namespace D2Model

variable {α : Type u}

/-- Kripke satisfaction in a $\mathbf{D}_2^-$-model `M` at world `w` with discussive negation
$v(w, \sim_d A) = 1 \iff \exists x \in W,\, v(x, A) = 0$. -/
def forcesDN (M : D2Model.{u, v} α) : M.W → Formula α → Prop
  | w, .var p => M.val w p = true
  | _, .neg A => ∃ x : M.W, ¬ M.forcesDN x A
  | w, .andR A B => M.forcesDN w A ∧ ∃ x : M.W, M.forcesDN x B
  | w, .imp A B => (∀ x : M.W, ¬ M.forcesDN x A) ∨ M.forcesDN w B

/-- Definitional case-split characterization of `D2Model.forcesDN`. -/
lemma forcesDN_def (M : D2Model.{u, v} α) (w : M.W) (A : Formula α) :
    M.forcesDN w A = match A with
      | .var p => M.val w p = true
      | .neg B => ∃ x : M.W, ¬ M.forcesDN x B
      | .andR B C => M.forcesDN w B ∧ ∃ x : M.W, M.forcesDN x C
      | .imp B C => (∀ x : M.W, ¬ M.forcesDN x B) ∨ M.forcesDN w C := by
  cases A <;> rfl

@[simp, grind =] lemma forcesDN_var (M : D2Model.{u, v} α) (w : M.W) (p : α) :
    M.forcesDN w (.var p) ↔ M.val w p = true := Iff.rfl

@[simp, grind =] lemma forcesDN_neg (M : D2Model.{u, v} α) (w : M.W) (A : Formula α) :
    M.forcesDN w (.neg A) ↔ ∃ x : M.W, ¬ M.forcesDN x A := Iff.rfl

@[simp, grind =] lemma forcesDN_andR (M : D2Model.{u, v} α) (w : M.W) (A B : Formula α) :
    M.forcesDN w (.andR A B) ↔ M.forcesDN w A ∧ ∃ x : M.W, M.forcesDN x B := Iff.rfl

@[simp, grind =] lemma forcesDN_imp (M : D2Model.{u, v} α) (w : M.W) (A B : Formula α) :
    M.forcesDN w (.imp A B) ↔ (∀ x : M.W, ¬ M.forcesDN x A) ∨ M.forcesDN w B := Iff.rfl

/-- Existential satisfaction of `~_d A` holds iff `A` fails at some world. -/
lemma exists_forcesDN_neg_iff (M : D2Model.{u, v} α) (A : Formula α) :
    (∃ w : M.W, M.forcesDN w (.neg A)) ↔ ∃ x : M.W, ¬ M.forcesDN x A := by
  simp only [forcesDN_neg]
  rcases M.nonempty with ⟨w₀⟩
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨w₀, hx⟩⟩

/-- Existential satisfaction of `A ∧_d^r B` under `forcesDN` factors into separate witnesses. -/
lemma exists_forcesDN_andR_iff (M : D2Model.{u, v} α) (A B : Formula α) :
    (∃ w : M.W, M.forcesDN w (.andR A B)) ↔
      (∃ w : M.W, M.forcesDN w A) ∧ (∃ w : M.W, M.forcesDN w B) := by
  simp only [forcesDN_andR]
  exact ⟨fun ⟨w, hwA, x, hxB⟩ ↦ ⟨⟨w, hwA⟩, ⟨x, hxB⟩⟩,
    fun ⟨⟨w, hwA⟩, ⟨x, hxB⟩⟩ ↦ ⟨w, hwA, x, hxB⟩⟩

/-- Existential satisfaction of `A →_d B` under `forcesDN` is classical implication of
existential satisfactions. -/
lemma exists_forcesDN_imp_iff (M : D2Model.{u, v} α) (A B : Formula α) :
    (∃ w : M.W, M.forcesDN w (.imp A B)) ↔
      ((∃ w : M.W, M.forcesDN w A) → (∃ w : M.W, M.forcesDN w B)) := by
  simp only [forcesDN_imp]
  constructor
  · rintro ⟨w, hnoA | hwB⟩ ⟨x, hxA⟩
    · exact False.elim (hnoA x hxA)
    · exact ⟨w, hwB⟩
  · intro h
    classical
    by_cases hA : ∃ w : M.W, M.forcesDN w A
    · rcases h hA with ⟨w, hwB⟩
      exact ⟨w, Or.inr hwB⟩
    · rcases M.nonempty with ⟨w₀⟩
      exact ⟨w₀, Or.inl fun x hx ↦ hA ⟨x, hx⟩⟩

/-- Existential satisfaction of `A ↔_d B` under `forcesDN` is equivalence of existential
satisfactions. -/
lemma exists_forcesDN_equiv_iff (M : D2Model.{u, v} α) (A B : Formula α) :
    (∃ w : M.W, M.forcesDN w (A.equiv B)) ↔
      ((∃ w : M.W, M.forcesDN w A) ↔ (∃ w : M.W, M.forcesDN w B)) := by
  rw [Formula.equiv_def, exists_forcesDN_andR_iff, exists_forcesDN_imp_iff,
    exists_forcesDN_imp_iff]
  exact iff_iff_implies_and_implies.symm

private lemma forcesDN_ofFourVal_neg (val4 : α → FourVal) (w : ULift.{v} Bool) (B : Formula α) :
    (ofFourVal.{u, v} val4).forcesDN w (.neg B) ↔
      ∃ x : ULift.{v} Bool, ¬ (ofFourVal.{u, v} val4).forcesDN x B := Iff.rfl

private lemma forcesDN_ofFourVal_andR (val4 : α → FourVal) (w : ULift.{v} Bool)
    (B C : Formula α) :
    (ofFourVal.{u, v} val4).forcesDN w (.andR B C) ↔
      (ofFourVal.{u, v} val4).forcesDN w B ∧
        ∃ x : ULift.{v} Bool, (ofFourVal.{u, v} val4).forcesDN x C := Iff.rfl

private lemma forcesDN_ofFourVal_imp (val4 : α → FourVal) (w : ULift.{v} Bool)
    (B C : Formula α) :
    (ofFourVal.{u, v} val4).forcesDN w (.imp B C) ↔
      (∀ x : ULift.{v} Bool, ¬ (ofFourVal.{u, v} val4).forcesDN x B) ∨
        (ofFourVal.{u, v} val4).forcesDN w C := Iff.rfl

private lemma forcesDN_ofFourVal_split (val4 : α → FourVal) (A : Formula α) :
    ((ofFourVal.{u, v} val4).forcesDN (.up true) A ↔
        A.eval4DN val4 = .one ∨ A.eval4DN val4 = .i) ∧
      ((ofFourVal.{u, v} val4).forcesDN (.up false) A ↔
        A.eval4DN val4 = .one ∨ A.eval4DN val4 = .j) := by
  induction A with
  | var p =>
    simp only [Formula.eval4DN_var]
    change ((val4 p == .one || val4 p == .i) = true ↔ _) ∧
      ((val4 p == .one || val4 p == .j) = true ↔ _)
    constructor <;> cases val4 p <;> simp
  | neg B ih =>
    simp only [forcesDN_ofFourVal_neg, Formula.eval4DN_neg]
    rcases ih with ⟨ih1, ih2⟩
    have hExNot : (∃ x : ULift.{v} Bool, ¬ (ofFourVal.{u, v} val4).forcesDN x B) ↔
        B.eval4DN val4 ≠ .one := by
      constructor
      · rintro ⟨⟨b⟩, hb⟩ h1
        cases b
        · exact hb (ih2.mpr (Or.inl h1))
        · exact hb (ih1.mpr (Or.inl h1))
      · intro hn1
        cases hB : B.eval4DN val4 with
        | one => exact False.elim (hn1 hB)
        | i => exact ⟨.up false, fun hb ↦ by rcases ih2.mp hb with h | h <;> simp_all⟩
        | j => exact ⟨.up true, fun hb ↦ by rcases ih1.mp hb with h | h <;> simp_all⟩
        | zero => exact ⟨.up true, fun hb ↦ by rcases ih1.mp hb with h | h <;> simp_all⟩
    rw [hExNot]
    cases B.eval4DN val4 <;> simp
  | andR B C ihB ihC =>
    simp only [forcesDN_ofFourVal_andR, Formula.eval4DN_andR]
    rcases ihB with ⟨ihB1, ihB2⟩
    rcases ihC with ⟨ihC1, ihC2⟩
    have hEx : (∃ x : ULift.{v} Bool, (ofFourVal.{u, v} val4).forcesDN x C) ↔
        C.eval4DN val4 ≠ .zero := by
      constructor
      · rintro ⟨⟨b⟩, hb⟩
        cases b
        · rcases ihC2.mp hb with h | h <;> simp [h]
        · rcases ihC1.mp hb with h | h <;> simp [h]
      · intro hnz
        cases hC : C.eval4DN val4 with
        | one => exact ⟨.up true, ihC1.mpr (Or.inl hC)⟩
        | i => exact ⟨.up true, ihC1.mpr (Or.inr hC)⟩
        | j => exact ⟨.up false, ihC2.mpr (Or.inr hC)⟩
        | zero => exact False.elim (hnz hC)
    rw [ihB1, ihB2, hEx]
    cases B.eval4DN val4 <;> cases C.eval4DN val4 <;> simp
  | imp B C ihB ihC =>
    simp only [forcesDN_ofFourVal_imp, Formula.eval4DN_imp]
    rcases ihB with ⟨ihB1, ihB2⟩
    rcases ihC with ⟨ihC1, ihC2⟩
    have hAll : (∀ x : ULift.{v} Bool, ¬ (ofFourVal.{u, v} val4).forcesDN x B) ↔
        B.eval4DN val4 = .zero := by
      constructor
      · intro h
        have h1 := mt ihB1.mpr (h (.up true))
        have h2 := mt ihB2.mpr (h (.up false))
        cases hB : B.eval4DN val4 with
        | one => exact False.elim (h1 (Or.inl hB))
        | i => exact False.elim (h1 (Or.inr hB))
        | j => exact False.elim (h2 (Or.inr hB))
        | zero => rfl
      · intro hz ⟨b⟩ hb
        cases b
        · rcases ihB2.mp hb with h | h <;> simp_all
        · rcases ihB1.mp hb with h | h <;> simp_all
    rw [hAll, ihC1, ihC2]
    cases B.eval4DN val4 <;> cases C.eval4DN val4 <;> simp

/-- Existential satisfaction under `forcesDN` in the two-world model `D2Model.ofFourVal`
coincides with four-valued designation under `eval4DN`. -/
lemma exists_forcesDN_ofFourVal_iff (val4 : α → FourVal) (A : Formula α) :
    (∃ x, (ofFourVal.{u, v} val4).forcesDN x A) ↔ (A.eval4DN val4).IsDesignated := by
  rcases forcesDN_ofFourVal_split.{u, v} val4 A with ⟨h1, h2⟩
  constructor
  · rintro ⟨⟨b⟩, hb⟩
    cases b
    · rcases h2.mp hb with h | h <;> simp [h]
    · rcases h1.mp hb with h | h <;> simp [h]
  · intro hd
    rw [FourVal.isDesignated_iff] at hd
    rcases hd with h | h | h
    · exact ⟨.up true, h1.mpr (Or.inl h)⟩
    · exact ⟨.up true, h1.mpr (Or.inr h)⟩
    · exact ⟨.up false, h2.mpr (Or.inr h)⟩

end D2Model

/-! ### Consequence Relations, Hilbert System, and Completeness for Discussive Negation -/

namespace DiscussiveNeg

/-- Discussive Kripke semantic consequence $\Gamma \models_d A$ with discussive negation
$\sim_d$. -/
def SemConsequenceD.{u', v'} {α : Type u'} (Γ : Set (Formula α)) (A : Formula α) : Prop :=
  ∀ M : D2Model.{u', v'} α,
    (∀ B ∈ Γ, ∃ x : M.W, M.forcesDN x B) → ∃ y : M.W, M.forcesDN y A

/-- Definitional expansion of `DiscussiveNeg.SemConsequenceD`. -/
lemma semConsequenceD_def {α : Type u} (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequenceD.{u, v} Γ A =
      (∀ M : D2Model.{u, v} α,
        (∀ B ∈ Γ, ∃ x : M.W, M.forcesDN x B) → ∃ y : M.W, M.forcesDN y A) := rfl

/-- Characterization of `DiscussiveNeg.SemConsequenceD`. -/
lemma semConsequenceD_iff {α : Type u} (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequenceD.{u, v} Γ A ↔
      ∀ M : D2Model.{u, v} α,
        (∀ B ∈ Γ, ∃ x : M.W, M.forcesDN x B) → ∃ y : M.W, M.forcesDN y A := Iff.rfl

/-- Four-valued semantic consequence $\Gamma \models_4^- A$ with discussive negation $\sim_d$. -/
def SemConsequence4 {α : Type u} (Γ : Set (Formula α)) (A : Formula α) : Prop :=
  ∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4DN v).IsDesignated) → (A.eval4DN v).IsDesignated

/-- Definitional expansion of `DiscussiveNeg.SemConsequence4`. -/
lemma semConsequence4_def {α : Type u} (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence4 Γ A =
      (∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4DN v).IsDesignated) → (A.eval4DN v).IsDesignated) :=
  rfl

/-- Characterization of `DiscussiveNeg.SemConsequence4`. -/
lemma semConsequence4_iff {α : Type u} (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence4 Γ A ↔
      ∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4DN v).IsDesignated) → (A.eval4DN v).IsDesignated :=
  Iff.rfl

/-- Three-valued semantic consequence $\Gamma \models_3 A$ with discussive negation $\sim_d$. -/
def SemConsequence3 {α : Type u} (Γ : Set (Formula α)) (A : Formula α) : Prop :=
  ∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3DN v).IsDesignated) → (A.eval3DN v).IsDesignated

/-- Definitional expansion of `DiscussiveNeg.SemConsequence3`. -/
lemma semConsequence3_def {α : Type u} (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence3 Γ A =
      (∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3DN v).IsDesignated) → (A.eval3DN v).IsDesignated) :=
  rfl

/-- Characterization of `DiscussiveNeg.SemConsequence3`. -/
lemma semConsequence3_iff {α : Type u} (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence3 Γ A ↔
      ∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3DN v).IsDesignated) → (A.eval3DN v).IsDesignated :=
  Iff.rfl

/-- Discussive Kripke consequence implies four-valued consequence for discussive negation. -/
theorem semConsequence4_of_semConsequenceD {α : Type u} {Γ : Set (Formula α)} {A : Formula α}
    (h : SemConsequenceD.{u, v} Γ A) : SemConsequence4 Γ A := by
  rw [semConsequence4_iff]
  intro val4 hΓ
  rw [← D2Model.exists_forcesDN_ofFourVal_iff.{u, v}]
  exact h (D2Model.ofFourVal.{u, v} val4) fun B hB ↦
    (D2Model.exists_forcesDN_ofFourVal_iff.{u, v} val4 B).mpr (hΓ B hB)

/-- Axiom schemata for the Hilbert calculus with discussive negation $\sim_d$, obtained from
$\mathbf{D}_2^-$ by replacing `(Ax8)` with $\sim_d A \to_d (\sim_d \sim_d A \to_d B)$. -/
inductive IsAxiom {α : Type u} : Formula α → Prop
  /-- `(Ax1)`: $A \to_d (B \to_d A)$. -/
  | ax1 (A B : Formula α) : IsAxiom (A.imp (B.imp A))
  /-- `(Ax2)`: $(A \to_d (B \to_d C)) \to_d ((A \to_d B) \to_d (A \to_d C))$. -/
  | ax2 (A B C : Formula α) : IsAxiom ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  /-- `(Ax3)` (Peirce's law): $((A \to_d B) \to_d A) \to_d A$. -/
  | ax3 (A B : Formula α) : IsAxiom (((A.imp B).imp A).imp A)
  /-- `(Ax4)`: $(A \land_d^r B) \to_d A$. -/
  | ax4 (A B : Formula α) : IsAxiom ((A.andR B).imp A)
  /-- `(Ax5)`: $(A \land_d^r B) \to_d B$. -/
  | ax5 (A B : Formula α) : IsAxiom ((A.andR B).imp B)
  /-- `(Ax6)`: $(C \to_d A) \to_d ((C \to_d B) \to_d (C \to_d (A \land_d^r B)))$. -/
  | ax6 (A B C : Formula α) : IsAxiom ((C.imp A).imp ((C.imp B).imp (C.imp (A.andR B))))
  /-- `(Ax7)`: $(\sim_d A \to_d A) \to_d A$. -/
  | ax7 (A : Formula α) : IsAxiom ((A.neg.imp A).imp A)
  /-- Replacement for `(Ax8)`: $\sim_d A \to_d (\sim_d \sim_d A \to_d B)$. -/
  | ax8' (A B : Formula α) : IsAxiom (A.neg.imp (A.neg.neg.imp B))
  /-- `(Ax9)`: $\sim_d (A \land_d^r B) \leftrightarrow_d (B \to_d \sim_d A)$. -/
  | ax9 (A B : Formula α) : IsAxiom ((A.andR B).neg.equiv (B.imp A.neg))
  /-- `(Ax10)`: $\sim_d (A \to_d B) \leftrightarrow_d (A \land_d^r \sim_d B)$. -/
  | ax10 (A B : Formula α) : IsAxiom ((A.imp B).neg.equiv (A.andR B.neg))

/-- Syntactic provability $\Gamma \vdash A$ in the discussive-negation Hilbert calculus. -/
inductive Provable {α : Type u} (Γ : Set (Formula α)) : Formula α → Prop
  /-- Hypothesis rule. -/
  | hyp {A : Formula α} : A ∈ Γ → Provable Γ A
  /-- Axiom rule. -/
  | ax {A : Formula α} : IsAxiom A → Provable Γ A
  /-- Modus ponens `(MP)`. -/
  | mp {A B : Formula α} : Provable Γ (A.imp B) → Provable Γ A → Provable Γ B

section Calculus

variable {α : Type u}

/-- Monotonicity (weakening) of provability in the discussive-negation calculus. -/
theorem Provable.mono {Γ₁ Γ₂ : Set (Formula α)} (hsub : Γ₁ ⊆ Γ₂) {A : Formula α}
    (h : Provable Γ₁ A) : Provable Γ₂ A := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Implication reflexivity $\Gamma \vdash A \to_d A$ in the discussive-negation calculus. -/
theorem Provable.id (Γ : Set (Formula α)) (A : Formula α) : Provable Γ (A.imp A) :=
  .mp (.mp (.ax (.ax2 A (A.imp A) A)) (.ax (.ax1 A (A.imp A)))) (.ax (.ax1 A A))

/-- Transitivity of implication in the discussive-negation calculus. -/
theorem Provable.imp_trans {Γ : Set (Formula α)} {A B C : Formula α}
    (hAB : Provable Γ (A.imp B)) (hBC : Provable Γ (B.imp C)) : Provable Γ (A.imp C) :=
  .mp (.mp (.ax (.ax2 A B C)) (.mp (.ax (.ax1 (B.imp C) A)) hBC)) hAB

/-- Deduction theorem for the discussive-negation calculus:
$\Gamma, A \vdash B$ iff $\Gamma \vdash A \to_d B$. -/
theorem provable_insert_iff (Γ : Set (Formula α)) (A B : Formula α) :
    Provable (insert A Γ) B ↔ Provable Γ (A.imp B) := by
  classical
  constructor
  · intro h
    induction h with
    | @hyp C hC =>
      by_cases hCA : C = A
      · subst hCA; exact .id Γ C
      · exact .mp (.ax (.ax1 C A)) (.hyp ((Set.mem_insert_iff.mp hC).resolve_left hCA))
    | ax hax => exact .mp (.ax (.ax1 _ A)) (.ax hax)
    | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ax (.ax2 A _ _)) ih₁) ih₂
  · intro h
    exact .mp (h.mono (Set.subset_insert A Γ)) (.hyp (Set.mem_insert A Γ))

/-- Provability of `A ∧_d^r B` is equivalent to provability of both conjuncts. -/
theorem Provable.provable_andR_iff {Γ : Set (Formula α)} {A B : Formula α} :
    Provable Γ (A.andR B) ↔ Provable Γ A ∧ Provable Γ B :=
  ⟨fun h ↦ ⟨.mp (.ax (.ax4 A B)) h, .mp (.ax (.ax5 A B)) h⟩,
    fun ⟨hA, hB⟩ ↦ .mp (.mp (.mp (.ax (.ax6 A B A)) (.id Γ A)) (.mp (.ax (.ax1 B A)) hB)) hA⟩

/-- Equivalence preservation for provability in the discussive-negation calculus. -/
theorem Provable.equiv_iff {Γ : Set (Formula α)} {A B : Formula α}
    (h : Provable Γ (A.equiv B)) : Provable Γ A ↔ Provable Γ B := by
  rw [Formula.equiv_def, Provable.provable_andR_iff] at h
  exact ⟨.mp h.1, .mp h.2⟩

/-- List-based syntactic compactness for the discussive-negation calculus. -/
theorem provable_iff_exists_list_subset (Γ : Set (Formula α)) (A : Formula α) :
    Provable Γ A ↔
      ∃ L : List (Formula α), (∀ B ∈ L, B ∈ Γ) ∧ Provable {B | B ∈ L} A := by
  constructor
  · intro h
    induction h with
    | @hyp B hmem =>
      exact ⟨[B], fun C hC ↦ (List.mem_singleton.mp hC) ▸ hmem, .hyp (by simp)⟩
    | ax hax => exact ⟨[], fun _ hC ↦ False.elim (List.not_mem_nil hC), .ax hax⟩
    | mp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨L₁, hs₁, hd₁⟩
      rcases ih₂ with ⟨L₂, hs₂, hd₂⟩
      refine ⟨L₁ ++ L₂, fun C hC ↦ ?_, .mp (hd₁.mono ?_) (hd₂.mono ?_)⟩
      · rcases List.mem_append.mp hC with h1 | h2
        · exact hs₁ C h1
        · exact hs₂ C h2
      · intro C hC; exact List.mem_append_left L₂ hC
      · intro C hC; exact List.mem_append_right L₁ hC
  · rintro ⟨L, hsub, hd⟩
    exact hd.mono (fun _ hB ↦ hsub _ hB)

/-- Every axiom schema of the discussive-negation calculus takes a designated value under
`Formula.eval3DN`. -/
theorem IsAxiom.eval3DN_isDesignated {A : Formula α} (h : IsAxiom A) (v : α → ThreeVal) :
    (A.eval3DN v).IsDesignated := by
  cases h with
  | ax1 A B => simp only [Formula.eval3DN_imp]; cases A.eval3DN v <;> cases B.eval3DN v <;> simp
  | ax2 A B C =>
    simp only [Formula.eval3DN_imp]
    cases A.eval3DN v <;> cases B.eval3DN v <;> cases C.eval3DN v <;> simp
  | ax3 A B => simp only [Formula.eval3DN_imp]; cases A.eval3DN v <;> cases B.eval3DN v <;> simp
  | ax4 A B =>
    simp only [Formula.eval3DN_imp, Formula.eval3DN_andR]
    cases A.eval3DN v <;> cases B.eval3DN v <;> simp
  | ax5 A B =>
    simp only [Formula.eval3DN_imp, Formula.eval3DN_andR]
    cases A.eval3DN v <;> cases B.eval3DN v <;> simp
  | ax6 A B C =>
    simp only [Formula.eval3DN_imp, Formula.eval3DN_andR]
    cases A.eval3DN v <;> cases B.eval3DN v <;> cases C.eval3DN v <;> simp
  | ax7 A => simp only [Formula.eval3DN_imp, Formula.eval3DN_neg]; cases A.eval3DN v <;> simp
  | ax8' A B =>
    simp only [Formula.eval3DN_imp, Formula.eval3DN_neg]
    cases A.eval3DN v <;> cases B.eval3DN v <;> simp
  | ax9 A B =>
    simp only [Formula.eval3DN_equiv, Formula.eval3DN_neg, Formula.eval3DN_andR,
      Formula.eval3DN_imp]
    cases A.eval3DN v <;> cases B.eval3DN v <;> simp
  | ax10 A B =>
    simp only [Formula.eval3DN_equiv, Formula.eval3DN_neg, Formula.eval3DN_imp,
      Formula.eval3DN_andR]
    cases A.eval3DN v <;> cases B.eval3DN v <;> simp

/-- Soundness of the discussive-negation calculus with respect to three-valued semantics. -/
theorem Provable.semConsequence3 {Γ : Set (Formula α)} {A : Formula α} (h : Provable Γ A) :
    SemConsequence3 Γ A := by
  rw [semConsequence3_iff]
  intro v hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.eval3DN_isDesignated v
  | @mp B C _ _ ih₁ ih₂ =>
    rw [Formula.eval3DN_imp, ThreeVal.isDesignated_def] at ih₁
    rw [ThreeVal.isDesignated_def] at ih₂ ⊢
    exact ThreeVal.isDesignated_mp ih₁ ih₂

/-- Maximally non-trivial sets of formulas for the discussive-negation calculus. -/
def IsMaxNonTrivial (S : Set (Formula α)) : Prop :=
  (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B

/-- Definitional expansion of `DiscussiveNeg.IsMaxNonTrivial`. -/
lemma isMaxNonTrivial_def (S : Set (Formula α)) :
    IsMaxNonTrivial S =
      ((∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B) := rfl

/-- Characterization of `DiscussiveNeg.IsMaxNonTrivial`. -/
lemma isMaxNonTrivial_iff (S : Set (Formula α)) :
    IsMaxNonTrivial S ↔
      (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B := Iff.rfl

/-- A maximally non-trivial set for the discussive-negation calculus is deductively closed. -/
theorem IsMaxNonTrivial.mem_iff_provable {S : Set (Formula α)} (hS : IsMaxNonTrivial S)
    {A : Formula α} : A ∈ S ↔ Provable S A := by
  refine ⟨Provable.hyp, fun hprov ↦ ?_⟩
  by_contra hnot
  rcases hS.1 with ⟨B, hB⟩
  exact hB (.mp ((provable_insert_iff S A B).mp (hS.2 A hnot B)) hprov)

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type u} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List β) (hL : ∀ x ∈ L, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ L, x ∈ U := by
  induction L with
  | nil =>
    rcases hne with ⟨U, hU⟩
    exact ⟨U, hU, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    rcases hL a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, hLU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    refine ⟨W, hW, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact hU₁W haU₁
    · exact hU₂W (hLU₂ x hxL)

/-- Schumm / Lindenbaum extension lemma for the discussive-negation calculus. -/
theorem exists_isMaxNonTrivial_superset {Γ : Set (Formula α)} {A : Formula α}
    (h : ¬ Provable Γ A) : ∃ Δ, Γ ⊆ Δ ∧ IsMaxNonTrivial Δ ∧ A ∉ Δ := by
  let fam : Set (Set (Formula α)) := {T | Γ ⊆ T ∧ ¬ Provable T A}
  have hchain : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩
      exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hprov
      rcases (provable_iff_exists_list_subset (⋃₀ c) A).mp hprov with ⟨L, hLsub, hLprov⟩
      rcases exists_mem_chain_of_list_subset_sUnion hch hne L hLsub with ⟨U, hUc, hLU⟩
      exact (hc hUc).2 (hLprov.mono fun x hx ↦ hLU x hx)
  rcases zorn_subset_nonempty fam hchain Γ ⟨Set.Subset.rfl, h⟩ with ⟨M, hΓM, hmax⟩
  have hM_sub : Γ ⊆ M := hmax.prop.1
  have hM_not_A : ¬ Provable M A := hmax.prop.2
  have himpA : ∀ {X : Formula α}, X ∉ M → Provable M (X.imp A) := by
    intro X hX
    rw [← provable_insert_iff]
    by_contra hnot
    have hle := hmax.le_of_ge ⟨hM_sub.trans (Set.subset_insert X M), hnot⟩ (Set.subset_insert X M)
    exact hX (hle (Set.mem_insert X M))
  refine ⟨M, hΓM, ⟨⟨A, hM_not_A⟩, fun C hC B ↦ ?_⟩, fun hA ↦ hM_not_A (.hyp hA)⟩
  by_contra hnotCB
  have hCB_not_mem : (C.imp B) ∉ M := fun hmem ↦
    hnotCB ((provable_insert_iff M C B).mpr (.hyp hmem))
  have hAB_imp_A : Provable M ((A.imp B).imp A) := by
    rw [← provable_insert_iff]
    have hCB' : Provable (insert (A.imp B) M) (C.imp B) :=
      ((himpA hC).mono (Set.subset_insert _ _)).imp_trans (.hyp (Set.mem_insert _ _))
    exact .mp ((himpA hCB_not_mem).mono (Set.subset_insert _ _)) hCB'
  exact hM_not_A (.mp (.ax (.ax3 A B)) hAB_imp_A)

/-- Implication characterization in a maximally non-trivial set for the discussive-negation
calculus. -/
theorem IsMaxNonTrivial.provable_imp_iff {S : Set (Formula α)} (hS : IsMaxNonTrivial S)
    (A B : Formula α) : Provable S (A.imp B) ↔ (¬ Provable S A ∨ Provable S B) := by
  classical
  constructor
  · intro himp
    by_cases hA : Provable S A
    · exact Or.inr (.mp himp hA)
    · exact Or.inl hA
  · rintro (hnA | hB)
    · exact (provable_insert_iff S A B).mp (hS.2 A (fun hmem ↦ hnA (.hyp hmem)) B)
    · exact .mp (.ax (.ax1 B A)) hB

private lemma IsMaxNonTrivial.provable_or_provable_neg {S : Set (Formula α)}
    (hS : IsMaxNonTrivial S) (A : Formula α) : Provable S A ∨ Provable S A.neg := by
  classical
  by_cases hn : Provable S A.neg
  · exact Or.inr hn
  · exact Or.inl (.mp (.ax (.ax7 A)) ((hS.provable_imp_iff A.neg A).mpr (Or.inl hn)))

/-- Double-negation characterization for discussive negation on maximally non-trivial sets:
if `S` is maximally non-trivial, then $S \vdash \sim_d \sim_d A \iff S \not\vdash \sim_d A$. -/
theorem IsMaxNonTrivial.provable_neg_neg_iff {S : Set (Formula α)} (hS : IsMaxNonTrivial S)
    (A : Formula α) : Provable S A.neg.neg ↔ ¬ Provable S A.neg := by
  constructor
  · intro hnn hn
    rcases hS.1 with ⟨B, hB⟩
    exact hB (.mp (.mp (.ax (.ax8' A B)) hn) hnn)
  · intro hn
    exact (hS.provable_or_provable_neg A.neg).resolve_left hn

/-- Canonical three-valued valuation associated with a maximally non-trivial set in the
discussive-negation calculus. -/
noncomputable def canonVal (S : Set (Formula α)) (p : α) : ThreeVal :=
  @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
    (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one)

/-- Definitional expansion of `DiscussiveNeg.canonVal`. -/
lemma canonVal_def (S : Set (Formula α)) (p : α) :
    canonVal S p =
      @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
        (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one) := rfl

/-- Canonical valuation lemma for the discussive-negation calculus. -/
theorem IsMaxNonTrivial.eval3DN_canonVal_iff {S : Set (Formula α)} (hS : IsMaxNonTrivial S)
    (B : Formula α) :
    (B.eval3DN (canonVal S) = .one ↔ ¬ Provable S B.neg) ∧
      (B.eval3DN (canonVal S) = .i ↔ Provable S B ∧ Provable S B.neg) ∧
      (B.eval3DN (canonVal S) = .zero ↔ ¬ Provable S B) := by
  classical
  induction B with
  | var p =>
    rw [Formula.eval3DN_var, canonVal_def]
    have hcov := hS.provable_or_provable_neg (.var p)
    by_cases hp : Provable S (.var p) <;> by_cases hnp : Provable S (.neg (.var p)) <;>
      simp [hp, hnp] at hcov ⊢
  | neg C ih =>
    rcases ih with ⟨ih1, _, _⟩
    rw [Formula.eval3DN_neg]
    refine ⟨?_, ?_, ?_⟩
    · rw [ThreeVal.negD_eq_one_iff, ne_eq, ih1, not_not, hS.provable_neg_neg_iff, not_not]
    · constructor
      · intro hi
        exact False.elim (ThreeVal.negD_ne_i _ hi)
      · rintro ⟨hn, hnn⟩
        exact False.elim (((hS.provable_neg_neg_iff C).mp hnn) hn)
    · rw [ThreeVal.negD_eq_zero_iff, ih1]
  | andR C D ihC ihD =>
    rcases ihC with ⟨ihC1, ihCi, ihC0⟩
    rcases ihD with ⟨_, _, ihD0⟩
    simp only [Formula.eval3DN_andR, ThreeVal.andR_eq_one_iff, ThreeVal.andR_eq_i_iff,
      ThreeVal.andR_eq_zero_iff, ne_eq, ihC1, ihCi, ihC0, ihD0,
      Provable.provable_andR_iff, Provable.equiv_iff (.ax (.ax9 C D)), hS.provable_imp_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun ⟨h1, h2⟩ h ↦ h.elim h2 h1,
        fun h ↦ ⟨fun h1 ↦ h (Or.inr h1), fun h2 ↦ h (Or.inl h2)⟩⟩
    · exact ⟨fun ⟨⟨hC, hCn⟩, hD⟩ ↦ ⟨⟨hC, not_not.mp hD⟩, Or.inr hCn⟩,
        fun ⟨⟨hC, hD⟩, h⟩ ↦ ⟨⟨hC, h.resolve_left (not_not.mpr hD)⟩, not_not.mpr hD⟩⟩
    · exact not_and_or.symm
  | imp C D ihC ihD =>
    rcases ihC with ⟨_, _, ihC0⟩
    rcases ihD with ⟨ihD1, ihDi, ihD0⟩
    simp only [Formula.eval3DN_imp, ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_i_iff,
      ThreeVal.imp_eq_zero_iff, ne_eq, ihC0, ihD1, ihDi, ihD0,
      hS.provable_imp_iff, Provable.equiv_iff (.ax (.ax10 C D)), Provable.provable_andR_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact not_and_or.symm
    · exact ⟨fun ⟨hC, hD, hDn⟩ ↦ ⟨Or.inr hD, not_not.mp hC, hDn⟩,
        fun ⟨himp, hC, hDn⟩ ↦ ⟨not_not.mpr hC, himp.resolve_left (not_not.mpr hC), hDn⟩⟩
    · exact ⟨fun ⟨hC, hD⟩ h ↦ h.elim hC hD,
        fun h ↦ ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩⟩

/-- A formula is designated under `eval3DN (canonVal S)` iff it is provable from `S`. -/
theorem IsMaxNonTrivial.eval3DN_canonVal_isDesignated_iff {S : Set (Formula α)}
    (hS : IsMaxNonTrivial S) (B : Formula α) :
    (B.eval3DN (canonVal S)).IsDesignated ↔ Provable S B := by
  rw [ThreeVal.isDesignated_def, ne_eq, (hS.eval3DN_canonVal_iff B).2.2, Classical.not_not]

/-- Strong completeness of the discussive-negation calculus with respect to three-valued
semantics. -/
theorem provable_of_semConsequence3 {Γ : Set (Formula α)} {A : Formula α}
    (h : SemConsequence3 Γ A) : Provable Γ A := by
  by_contra hnot
  rcases exists_isMaxNonTrivial_superset hnot with ⟨M, hΓM, hM, hA⟩
  rw [semConsequence3_iff] at h
  have hdes := h (canonVal M) fun B hB ↦
    (hM.eval3DN_canonVal_isDesignated_iff B).mpr (.hyp (hΓM hB))
  exact hA (hM.mem_iff_provable.mpr ((hM.eval3DN_canonVal_isDesignated_iff A).mp hdes))

/-- Soundness and completeness of the discussive-negation calculus for three-valued semantics. -/
theorem provable_iff_semConsequence3 (Γ : Set (Formula α)) (A : Formula α) :
    Provable Γ A ↔ SemConsequence3 Γ A :=
  ⟨Provable.semConsequence3, provable_of_semConsequence3⟩

private def embedThreeToFourDN : ThreeVal → FourVal
  | .one => .one
  | .i => .i
  | .zero => .zero

private lemma eval4DN_embedThreeToFour_iff (v₀ : α → ThreeVal) (A : Formula α) :
    (A.eval4DN (embedThreeToFourDN ∘ v₀) = .one ↔ A.eval3DN v₀ = .one) ∧
      (A.eval4DN (embedThreeToFourDN ∘ v₀) = .zero ↔ A.eval3DN v₀ = .zero) := by
  induction A with
  | var p =>
    simp only [Formula.eval4DN_var, Formula.eval3DN_var, Function.comp_apply]
    cases v₀ p <;> simp [embedThreeToFourDN]
  | neg B ih =>
    rcases ih with ⟨ih1, _⟩
    simp only [Formula.eval4DN_neg, Formula.eval3DN_neg,
      FourVal.negD_eq_one_iff, FourVal.negD_eq_zero_iff,
      ThreeVal.negD_eq_one_iff, ThreeVal.negD_eq_zero_iff]
    exact ⟨not_congr ih1, ih1⟩
  | andR B C ihB ihC =>
    rcases ihB with ⟨ihB1, ihB0⟩
    rcases ihC with ⟨_, ihC0⟩
    simp only [Formula.eval4DN_andR, Formula.eval3DN_andR,
      FourVal.andR_eq_one_iff, FourVal.andR_eq_zero_iff,
      ThreeVal.andR_eq_one_iff, ThreeVal.andR_eq_zero_iff]
    exact ⟨and_congr ihB1 (not_congr ihC0), or_congr ihB0 ihC0⟩
  | imp B C ihB ihC =>
    rcases ihB with ⟨_, ihB0⟩
    rcases ihC with ⟨ihC1, ihC0⟩
    simp only [Formula.eval4DN_imp, Formula.eval3DN_imp,
      FourVal.imp_eq_one_iff, FourVal.imp_eq_zero_iff,
      ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_zero_iff]
    exact ⟨or_congr ihB0 ihC1, and_congr (not_congr ihB0) ihC0⟩

/-- Four-valued semantic consequence implies three-valued semantic consequence for discussive
negation. -/
theorem semConsequence3_of_semConsequence4 {Γ : Set (Formula α)} {A : Formula α}
    (h : SemConsequence4 Γ A) : SemConsequence3 Γ A := by
  rw [semConsequence3_iff]
  intro v₀ hΓ
  rw [semConsequence4_iff] at h
  have h4 : (A.eval4DN (embedThreeToFourDN ∘ v₀)).IsDesignated := by
    refine h (embedThreeToFourDN ∘ v₀) fun B hB ↦ ?_
    rw [FourVal.isDesignated_def, ne_eq]
    have h3 := hΓ B hB
    rw [ThreeVal.isDesignated_def, ne_eq] at h3
    rwa [(eval4DN_embedThreeToFour_iff v₀ B).2]
  rw [FourVal.isDesignated_def, ne_eq] at h4
  rw [ThreeVal.isDesignated_def, ne_eq]
  rwa [← (eval4DN_embedThreeToFour_iff v₀ A).2]

/-- Every axiom schema of the discussive-negation calculus holds at some world in every
$\mathbf{D}_2^-$-model under `forcesDN`. -/
theorem IsAxiom.exists_forcesDN {A : Formula α} (M : D2Model.{u, v} α) (h : IsAxiom A) :
    ∃ w : M.W, M.forcesDN w A := by
  cases h with
  | ax1 A B => simp only [D2Model.exists_forcesDN_imp_iff]; intro hA _; exact hA
  | ax2 A B C =>
    simp only [D2Model.exists_forcesDN_imp_iff]; intro hABC hAB hA; exact hABC hA (hAB hA)
  | ax3 A B =>
    simp only [D2Model.exists_forcesDN_imp_iff]
    intro hABA
    classical
    by_contra hnA
    exact hnA (hABA fun hA ↦ False.elim (hnA hA))
  | ax4 A B =>
    rw [D2Model.exists_forcesDN_imp_iff, D2Model.exists_forcesDN_andR_iff]; exact And.left
  | ax5 A B =>
    rw [D2Model.exists_forcesDN_imp_iff, D2Model.exists_forcesDN_andR_iff]; exact And.right
  | ax6 A B C =>
    simp only [D2Model.exists_forcesDN_imp_iff, D2Model.exists_forcesDN_andR_iff]
    intro hCA hCB hC; exact ⟨hCA hC, hCB hC⟩
  | ax7 A =>
    simp only [D2Model.exists_forcesDN_imp_iff, D2Model.exists_forcesDN_neg_iff]
    intro hnAA
    classical
    by_contra hnA
    rcases M.nonempty with ⟨w₀⟩
    exact hnA (hnAA ⟨w₀, fun hw ↦ hnA ⟨w₀, hw⟩⟩)
  | ax8' A B =>
    simp only [D2Model.exists_forcesDN_imp_iff, D2Model.forcesDN_neg]
    rintro ⟨_, x, hx⟩ ⟨_, _, hnx⟩
    exact False.elim (hnx ⟨x, hx⟩)
  | ax9 A B =>
    rw [D2Model.exists_forcesDN_equiv_iff, D2Model.exists_forcesDN_imp_iff,
      D2Model.exists_forcesDN_neg_iff, D2Model.exists_forcesDN_neg_iff]
    simp only [D2Model.forcesDN_andR]
    constructor
    · rintro ⟨w, hw⟩ hB
      exact ⟨w, fun hwA ↦ hw ⟨hwA, hB⟩⟩
    · intro h
      classical
      by_cases hB : ∃ x : M.W, M.forcesDN x B
      · rcases h hB with ⟨w, hwA⟩
        exact ⟨w, fun ⟨h1, _⟩ ↦ hwA h1⟩
      · rcases M.nonempty with ⟨w₀⟩
        exact ⟨w₀, fun ⟨_, h2⟩ ↦ hB h2⟩
  | ax10 A B =>
    rw [D2Model.exists_forcesDN_equiv_iff, D2Model.exists_forcesDN_andR_iff,
      D2Model.exists_forcesDN_neg_iff, D2Model.exists_forcesDN_neg_iff]
    simp only [D2Model.forcesDN_imp]
    constructor
    · rintro ⟨w, hw⟩
      push Not at hw
      exact ⟨hw.1, w, hw.2⟩
    · rintro ⟨⟨x, hxA⟩, w, hwB⟩
      refine ⟨w, fun h ↦ ?_⟩
      rcases h with hnoA | hB
      · exact hnoA x hxA
      · exact hwB hB

/-- Soundness of the discussive-negation calculus with respect to Kripke discussive semantics. -/
theorem Provable.semConsequenceD {Γ : Set (Formula α)} {A : Formula α} (h : Provable Γ A) :
    SemConsequenceD.{u, v} Γ A := by
  rw [semConsequenceD_iff]
  intro M hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.exists_forcesDN M
  | @mp B C _ _ ih₁ ih₂ =>
    rw [D2Model.exists_forcesDN_imp_iff] at ih₁
    exact ih₁ ih₂

/-- Three-valued consequence coincides with discussive Kripke consequence for discussive
negation. -/
theorem semConsequence3_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence3 Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  ⟨fun h ↦ (provable_of_semConsequence3 h).semConsequenceD,
    fun h ↦ semConsequence3_of_semConsequence4 (semConsequence4_of_semConsequenceD h)⟩

/-- Four-valued consequence coincides with discussive Kripke consequence for discussive
negation. -/
theorem semConsequence4_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence4 Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  ⟨fun h ↦ (semConsequence3_iff_semConsequenceD.{u', v'} Γ A).mp
      (semConsequence3_of_semConsequence4 h),
    semConsequence4_of_semConsequenceD⟩

/-- Three-valued consequence coincides with four-valued consequence for discussive negation. -/
theorem semConsequence3_iff_semConsequence4 (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence3 Γ A ↔ SemConsequence4 Γ A :=
  (semConsequence3_iff_semConsequenceD.{u, 0} Γ A).trans
    (semConsequence4_iff_semConsequenceD.{u, 0} Γ A).symm

/-- Completeness of the discussive-negation calculus with respect to discussive Kripke
semantics. -/
theorem provable_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (Formula α)) (A : Formula α) :
    Provable Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  (provable_iff_semConsequence3 Γ A).trans (semConsequence3_iff_semConsequenceD.{u', v'} Γ A)

end Calculus

end DiscussiveNeg

end Papers.arxiv_2501_00501
