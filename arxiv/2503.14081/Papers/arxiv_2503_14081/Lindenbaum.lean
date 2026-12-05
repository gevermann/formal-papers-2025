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

public import PaperLib.Algebra.MVStarAlgebra.QuasiTermEquiv
public import Papers.arxiv_2503_14081.CartesianModels
public import Papers.arxiv_2503_14081.Metatheorems

import Mathlib.Tactic.NormNum

/-!
# Lindenbaum–Tarski Algebra, Filter Theorem, and Soundness of $\mathrm{q}\mathcal{L}^*$

This module formalizes the Lindenbaum–Tarski quotient algebra $[\mathbf{F}(\mathbf{V})]_\sim$, its
quasi-Wajsberg\*, quasi-MV\*, MV\*, and Wajsberg\* algebraic structures, the MV\*-filter theorem
for $\mathrm{q}\mathcal{L}^*$-theories, the comparison with Chang's logic $\mathcal{L}^*$ on
regular formulas $R(F(V))$, and $[-1, 1] \times [-1, 1]$ valuations, tautologies, and soundness in
Section 5 of Lei Cai, Yingying Jiang, and Wenjuan Chen, *"The logic of
quasi-MV\* algebras"* (`arXiv:2503.14081v1`), under standard Lean axioms.

## Main declarations

- **Congruence and Lindenbaum–Tarski quotient**: `QuasiMVStarLogic.lindenbaumSetoid`,
  `QuasiMVStarLogic.provablyEquiv_congruence`, `QuasiMVStarLogic.LindenbaumAlgebra`, and
  `LindenbaumAlgebra.{instQuasiWajsbergStarAlgebra, canonVal, instQuasiMVStarAlgebra,
  instMVStarAlgebra, msSub_mk, instWajsbergStarAlgebra}`.
- **Filter theorem and $\mathcal{L}^*$ comparison**: `QuasiMVStarLogic.theoryQuotientSet`,
  `QuasiMVStarLogic.isTheorem_zero_imp_posPart`,
  `QuasiMVStarLogic.isMVStarFilter_theoryQuotientSet`, `QuasiMVStarLogic.regularFormulaSet`,
  `QuasiMVStarLogic.mem_regularFormulaSet_iff_exists_imp`,
  `QuasiMVStarLogic.IsTheorem.changStarLogic_isTheorem`,
  `QuasiMVStarLogic.isTheorem_zero_imp_iff_changStarLogic_isTheorem`,
  `QuasiMVStarLogic.isTheorem_iff_changStarLogic_isTheorem`, and
  `QuasiMVStarLogic.isTheorem_toQuasiWajsbergStarTerm_iff`.
- **Valuations, tautologies, soundness, and benchmarks**: `QuasiMVStarLogic.IsValuation`,
  `QuasiMVStarLogic.isValuation_iff_real_coords`, `QuasiMVStarLogic.IsTautology`,
  `QuasiMVStarLogic.isValuation_eval_cartesianSquareQWS`,
  `QuasiMVStarLogic.isValuation_iff_exists_assign`,
  `QuasiMVStarLogic.Derivable.eval_nonneg_of_isValuation`,
  `QuasiMVStarLogic.isTautology_of_isTheorem`,
  `QuasiMVStarLogic.exists_modus_ponens_valuation_counterexample`,
  `QuasiMVStarLogic.LindenbaumAlgebra.instNontrivial`, and
  `QuasiMVStarLogic.LindenbaumAlgebra.not_isFlat`.

## Source correspondence

Corresponds to Section 5 (`\label{Sec-L}`, `main.tex` lines 1644–1772) of `arXiv:2503.14081v1`:
- Proposition 5.5 (`\label{QL2}`, lines 1644–1654): `lindenbaumSetoid`,
  `provablyEquiv_congruence`.
- Proposition 5.6 (`\label{QL3}`, lines 1656–1664), Corollary 5.7 (`\label{cor1}`, lines
  1666–1673), Proposition 5.8 (lines 1675–1688): `LindenbaumAlgebra` and its algebraic instances.
- Proposition 5.9 (lines 1706–1729): `theoryQuotientSet`, `isMVStarFilter_theoryQuotientSet`.
- Remark 5.10 (lines 1731–1733): `regularFormulaSet`, `isTheorem_iff_changStarLogic_isTheorem`.
- Definitions 5.11–5.12 and Proposition 5.13 (lines 1736–1771): `IsValuation`, `IsTautology`,
  `isTautology_of_isTheorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_14081
namespace QuasiMVStarLogic

/-! ### Lindenbaum–Tarski Algebra `[F(V)]_~`, MV*-Algebra Structure, and Filter Theorem -/

/-- Setoid of $\mathrm{q}\mathcal{L}^*$-formulas over `V` modulo `ProvablyEquiv` (`⊢ p ↔ q`). -/
def lindenbaumSetoid (V : Type*) : Setoid (QuasiWajsbergStarTerm V) where
  r := ProvablyEquiv
  iseqv := ⟨provablyEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Membership in `lindenbaumSetoid V` coincides with `ProvablyEquiv`. -/
@[simp] theorem lindenbaumSetoid_rel {V : Type*} (p q : QuasiWajsbergStarTerm V) :
    (lindenbaumSetoid V).r p q ↔ ProvablyEquiv p q := by rfl

/-- `ProvablyEquiv` is an equivalence relation compatible with `→`, `¬`, `⁺`, and `⁻`. -/
theorem provablyEquiv_congruence (V : Type*) :
    Equivalence (@ProvablyEquiv V) ∧
      (∀ ⦃p q r t : QuasiWajsbergStarTerm V⦄,
        ProvablyEquiv p q → ProvablyEquiv r t → ProvablyEquiv (p.imp r) (q.imp t)) ∧
      (∀ ⦃p q : QuasiWajsbergStarTerm V⦄, ProvablyEquiv p q → ProvablyEquiv p.neg q.neg) ∧
      (∀ ⦃p q : QuasiWajsbergStarTerm V⦄,
        ProvablyEquiv p q → ProvablyEquiv p.posPart q.posPart) ∧
      (∀ ⦃p q : QuasiWajsbergStarTerm V⦄,
        ProvablyEquiv p q → ProvablyEquiv p.negPart q.negPart) := by
  exact ⟨(lindenbaumSetoid V).iseqv, fun _ _ _ _ hp hq ↦ hp.imp hq, fun _ _ hp ↦ hp.neg,
    fun _ _ hp ↦ hp.posPart, fun _ _ hp ↦ hp.negPart⟩

/-- The Lindenbaum–Tarski quotient algebra `[F(V)]_~` of $\mathrm{q}\mathcal{L}^*$ over `V`. -/
@[expose] def LindenbaumAlgebra.{v} (V : Type v) : Type v := Quotient (lindenbaumSetoid V)

namespace LindenbaumAlgebra
open QuasiWajsbergStarAlgebra
open _root_.Quotient (inductionOn inductionOn₂ inductionOn₃)
section QuasiWajsbergStar
universe v
variable {V : Type v}

/-- Equivalence class `[p]_~` of a formula `p` in `LindenbaumAlgebra V`. -/
def mk (p : QuasiWajsbergStarTerm V) : LindenbaumAlgebra V := Quotient.mk (lindenbaumSetoid V) p
/-- Unfolding equation for `LindenbaumAlgebra.mk`. -/
theorem mk_def (p : QuasiWajsbergStarTerm V) : mk p = Quotient.mk (lindenbaumSetoid V) p := by rfl
/-- Equality of equivalence classes in `LindenbaumAlgebra V` characterizes `ProvablyEquiv`. -/
@[simp, grind =] theorem mk_eq_iff {p q : QuasiWajsbergStarTerm V} :
    mk p = mk q ↔ ProvablyEquiv p q := by
  exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
/-- Quotient induction principle for `LindenbaumAlgebra V`. -/
theorem ind {P : LindenbaumAlgebra V → Prop} (h : ∀ p, P (mk p)) : ∀ x, P x := by
  exact Quotient.ind h

/-- Canonical `QuasiWajsbergStarAlgebra` structure on `[F(V)]_~ = LindenbaumAlgebra V`. -/
instance instQuasiWajsbergStarAlgebra (V : Type v) :
    QuasiWajsbergStarAlgebra (LindenbaumAlgebra V) where
  qwsImp := @Quotient.lift₂ _ _ _ (lindenbaumSetoid V) (lindenbaumSetoid V)
    (fun p q ↦ mk (p.imp q)) (fun _ _ _ _ hp hq ↦ mk_eq_iff.mpr
      (ProvablyEquiv.imp ((lindenbaumSetoid_rel _ _).mp hp) ((lindenbaumSetoid_rel _ _).mp hq)))
  qwsNeg := @Quotient.lift _ _ (lindenbaumSetoid V) (fun p ↦ mk p.neg)
    (fun _ _ hp ↦ mk_eq_iff.mpr (ProvablyEquiv.neg ((lindenbaumSetoid_rel _ _).mp hp)))
  qwsPos := @Quotient.lift _ _ (lindenbaumSetoid V) (fun p ↦ mk p.posPart)
    (fun _ _ hp ↦ mk_eq_iff.mpr (ProvablyEquiv.posPart ((lindenbaumSetoid_rel _ _).mp hp)))
  qwsNegPart := @Quotient.lift _ _ (lindenbaumSetoid V) (fun p ↦ mk p.negPart)
    (fun _ _ hp ↦ mk_eq_iff.mpr (ProvablyEquiv.negPart ((lindenbaumSetoid_rel _ _).mp hp)))
  qwsOne := mk .one
  qwsImp_contrapose x y := by
    exact inductionOn₂ x y fun p q ↦ mk_eq_iff.mpr (.of_isAxiom (.q1_lr p q) (.q1_rl p q))
  qwsImp_qwsOne_swap x y z := by
    exact inductionOn₃ x y z fun p q r ↦ mk_eq_iff.mpr (.of_isAxiom (.q9 p q r) (.q9 q p r))
  qwsImp_qwsOne_left x := by
    exact inductionOn x fun p ↦ mk_eq_iff.mpr (.of_isAxiom (.q2_rl p) (.q2_lr p))
  qwsImp_self_qwsImp x y z := by
    exact inductionOn₃ x y z fun p q r ↦
      mk_eq_iff.mpr (.of_isAxiom (.q3_rl (p.imp q) r) (.q3_lr (p.imp q) r))
  qwsZero_qwsImp_qwsPos x := by
    exact inductionOn x fun p ↦ mk_eq_iff.mpr
      ((provablyEquiv_zero_imp p.posPart).trans (provablyEquiv_zero_imp p).posPart.symm)
  qwsPos_qwsZero_qwsImp_eq x := by
    exact inductionOn x fun p ↦ mk_eq_iff.mpr
      (((provablyEquiv_zero_imp p).posPart.trans (provablyEquiv_zero_imp p.posPart).symm).trans
        (.of_isAxiom (.q11_pos_lr p) (.q11_pos_rl p)))
  qwsZero_qwsImp_qwsNegPart x := by
    exact inductionOn x fun p ↦ mk_eq_iff.mpr
      ((provablyEquiv_zero_imp p.negPart).trans (provablyEquiv_zero_imp p).negPart.symm)
  qwsNegPart_qwsZero_qwsImp_eq x := by
    exact inductionOn x fun p ↦ mk_eq_iff.mpr
      (((provablyEquiv_zero_imp p).negPart.trans (provablyEquiv_zero_imp p.negPart).symm).trans
        (.of_isAxiom (.q11_neg_lr p) (.q11_neg_rl p)))
  qwsImp_decomp x y := by
    exact inductionOn₂ x y fun p q ↦ mk_eq_iff.mpr (.of_isAxiom (.q4_lr p q) (.q4_rl p q))
  qwsNeg_qwsImp x y := by
    exact inductionOn₂ x y fun p q ↦ mk_eq_iff.mpr (.of_isAxiom (.q5_lr p q) (.q5_rl p q))
  qwsNeg_qwsNeg x := by exact inductionOn x fun p ↦ mk_eq_iff.mpr (provablyEquiv_neg_neg p).symm
  qwsPos_qwsImp_qwsNeg x y := by
    exact inductionOn₂ x y fun p q ↦ mk_eq_iff.mpr (.of_isAxiom (.q6_lr p q) (.q6_rl p q))
  qwsSup_comm' x y := by
    exact inductionOn₂ x y fun p q ↦ mk_eq_iff.mpr (provablyEquiv_sup_comm p q)
  qwsSup_assoc' x y z := by
    exact inductionOn₃ x y z fun p q r ↦ mk_eq_iff.mpr (.of_isAxiom (.q8_lr p q r) (.q8_rl p q r))
  qwsImp_qwsSup' x y z := by
    exact inductionOn₃ x y z fun p q r ↦ mk_eq_iff.mpr
      (ProvablyEquiv.trans (.of_isAxiom (.q7_lr p q r) (.q7_rl p q r))
        (provablyEquiv_sup_comm (p.imp r) (p.imp q)))

section QWSSimp
variable (p q : QuasiWajsbergStarTerm V)
/-- Implication on equivalence classes `[p]_~ → [q]_~ = [p → q]_~`. -/
@[simp, grind =] theorem qwsImp_mk : qwsImp (mk p) (mk q) = mk (p.imp q) := by rfl
/-- Negation on equivalence classes `¬[p]_~ = [¬p]_~`. -/
@[simp, grind =] theorem qwsNeg_mk : qwsNeg (mk p) = mk p.neg := by rfl
/-- Positive part on equivalence classes `([p]_~)⁺ = [p⁺]_~`. -/
@[simp, grind =] theorem qwsPos_mk : qwsPos (mk p) = mk p.posPart := by rfl
/-- Negative part on equivalence classes `([p]_~)⁻ = [p⁻]_~`. -/
@[simp, grind =] theorem qwsNegPart_mk : qwsNegPart (mk p) = mk p.negPart := by rfl
/-- Unit element `1 = [1]_~` in `LindenbaumAlgebra V`. -/
@[simp] theorem qwsOne_eq_mk : (qwsOne : LindenbaumAlgebra V) = mk .one := by rfl
/-- Neutral element `0 = [0]_~` in `LindenbaumAlgebra V`. -/
@[simp] theorem qwsZero_eq_mk : (qwsZero : LindenbaumAlgebra V) = mk .zero := by rfl
/-- Derived join `[p]_~ ∨ [q]_~ = [p ∨ q]_~` in `LindenbaumAlgebra V`. -/
@[simp, grind =] theorem qwsSup_mk : qwsSup (mk p) (mk q) = mk (p.sup q) := by rfl
/-- In `LindenbaumAlgebra V`, `[0]_~ = [p → p]_~` for every formula `p`. -/
theorem qwsZero_eq_mk_imp_self : (qwsZero : LindenbaumAlgebra V) = mk (p.imp p) := by
  rw [← qwsImp_mk]; exact (qwsImp_self (mk p)).symm
end QWSSimp

/-- Canonical variable assignment `x ↦ [.var x]_~` into `LindenbaumAlgebra V`. -/
def canonVal (V : Type v) (x : V) : LindenbaumAlgebra V := mk (.var x)
/-- Unfolding equation for `LindenbaumAlgebra.canonVal`. -/
theorem canonVal_def (V : Type v) (x : V) : canonVal V x = mk (.var x) := by rfl
/-- Evaluating any formula `p` under `canonVal V` recovers its equivalence class `[p]_~`. -/
@[simp, grind =] theorem eval_canonVal (p : QuasiWajsbergStarTerm V) :
    QuasiWajsbergStarTerm.eval (canonVal V) p = mk p := by
  induction p with
  | var _ | one => rfl | neg _ ih | posPart _ ih | negPart _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
/-- Induced `QuasiMVStarAlgebra` structure on `[F(V)]_~` (`@[instance_reducible]` to prevent a
typeclass diamond with `instMVStarAlgebra`). -/
@[instance_reducible] def instQuasiMVStarAlgebra (V : Type v) :
    QuasiMVStarAlgebra (LindenbaumAlgebra V) := toQuasiMVStarAlgebra (LindenbaumAlgebra V)
/-- In `instQuasiMVStarAlgebra V`, `[0]_~ = [p → p]_~` for every formula `p`. -/
theorem qmvZero_eq_mk_imp_self (p : QuasiWajsbergStarTerm V) :
    @QuasiMVStarAlgebra.qmvZero (LindenbaumAlgebra V) (instQuasiMVStarAlgebra V) =
      mk (p.imp p) := by exact qwsZero_eq_mk_imp_self p
/-- Every element of `LindenbaumAlgebra V` is regular (`0 → x = x`). -/
theorem isRegularAlgebra (V : Type v) : IsRegularAlgebra (LindenbaumAlgebra V) := by
  intro x; induction x using ind with | h p =>
  rw [isRegular_def, qwsZero_eq_mk, qwsImp_mk, qwsTerm_zero_def, mk_eq_iff]
  exact provablyEquiv_zero_imp p
/-- Direct syntactic proof of `[q]_~ ⊕ [p → p]_~ = [q]_~` in `instQuasiMVStarAlgebra V`. -/
theorem qmvAdd_zero_mk (p q : QuasiWajsbergStarTerm V) :
    @QuasiMVStarAlgebra.qmvAdd (LindenbaumAlgebra V) (instQuasiMVStarAlgebra V)
      (mk q) (mk (p.imp p)) = mk q := by
  exact mk_eq_iff.mpr (((provablyEquiv_neg_imp_comm q (p.imp p)).trans
    ((provablyEquiv_neg_imp_self p).imp (.refl q))).trans (.of_isAxiom (.q3_rl q p) (.q3_lr q p)))
/-- Regularity of `instQuasiMVStarAlgebra V`: `[q]_~ ⊕ [0]_~ = [q]_~` for all `[q]_~`. -/
theorem isRegularAlgebra_quasiMVStar (V : Type v) :
    @QuasiMVStarAlgebra.IsRegularAlgebra (LindenbaumAlgebra V) (instQuasiMVStarAlgebra V) := by
  intro x; induction x using ind with | h q =>
  rw [@QuasiMVStarAlgebra.isRegular_def _ (instQuasiMVStarAlgebra V),
    qmvZero_eq_mk_imp_self (.one : QuasiWajsbergStarTerm V)]
  exact qmvAdd_zero_mk .one q
/-- Canonical `MVStarAlgebra` structure on `[F(V)]_~ = LindenbaumAlgebra V`. -/
instance instMVStarAlgebra (V : Type v) : MVStarAlgebra (LindenbaumAlgebra V) :=
  @QuasiMVStarAlgebra.toMVStarAlgebraOfIsRegularAlgebra (LindenbaumAlgebra V)
    (instQuasiMVStarAlgebra V) (isRegularAlgebra_quasiMVStar V)
/-- Agreement of `instQuasiMVStarAlgebra V` with `MVStarAlgebra.toQuasiMVStarAlgebra`. -/
theorem instQuasiMVStarAlgebra_eq (V : Type v) :
    instQuasiMVStarAlgebra V = MVStarAlgebra.toQuasiMVStarAlgebra (LindenbaumAlgebra V) := by
  exact (@QuasiMVStarAlgebra.toQuasiMVStarAlgebra_toMVStarAlgebraOfIsRegularAlgebra
    (LindenbaumAlgebra V) (instQuasiMVStarAlgebra V) (isRegularAlgebra_quasiMVStar V)).symm

section MVSimp
variable (p q : QuasiWajsbergStarTerm V)
/-- Addition `[p]_~ ⊕ [q]_~ = [¬p → q]_~` in the `MVStarAlgebra` `LindenbaumAlgebra V`. -/
@[simp, grind =] theorem msAdd_mk : MVStarAlgebra.msAdd (mk p) (mk q) = mk (p.neg.imp q) := by rfl
/-- Negation `-[p]_~ = [¬p]_~` in the `MVStarAlgebra` `LindenbaumAlgebra V`. -/
@[simp, grind =] theorem msNeg_mk : MVStarAlgebra.msNeg (mk p) = mk p.neg := by rfl
/-- Zero constant `[0]_~` in the `MVStarAlgebra` `LindenbaumAlgebra V`. -/
@[simp] theorem msZero_eq_mk : (MVStarAlgebra.msZero : LindenbaumAlgebra V) = mk .zero := by rfl
/-- Unit constant `[1]_~` in the `MVStarAlgebra` `LindenbaumAlgebra V`. -/
@[simp] theorem msOne_eq_mk : (MVStarAlgebra.msOne : LindenbaumAlgebra V) = mk .one := by rfl
/-- In the `MVStarAlgebra` `LindenbaumAlgebra V`, `[0]_~ = [p → p]_~` for any formula `p`. -/
theorem msZero_eq_mk_imp_self : (MVStarAlgebra.msZero : LindenbaumAlgebra V) = mk (p.imp p) := by
  exact qwsZero_eq_mk_imp_self p
/-- Positive part `([p]_~)⁺ = [p⁺]_~` in the `MVStarAlgebra` `LindenbaumAlgebra V`. -/
@[simp, grind =] theorem posPart_mk : MVStarAlgebra.posPart (mk p) = mk p.posPart := by
  exact (congrArg (fun i ↦ @QuasiMVStarAlgebra.qmvPos _ i (mk p))
    (instQuasiMVStarAlgebra_eq V)).symm
/-- Negative part `([p]_~)⁻ = [p⁻]_~` in the `MVStarAlgebra` `LindenbaumAlgebra V`. -/
@[simp, grind =] theorem negPart_mk : MVStarAlgebra.negPart (mk p) = mk p.negPart := by
  exact (congrArg (fun i ↦ @QuasiMVStarAlgebra.qmvNegPart _ i (mk p))
    (instQuasiMVStarAlgebra_eq V)).symm
/-- In `LindenbaumAlgebra V`, MV*-subtraction `[q]_~ ⊖ [p]_~` equals `[p → q]_~`. -/
@[simp, grind =] theorem msSub_mk : msSub (mk q) (mk p) = mk (p.imp q) := by
  rw [msSub_def, msNeg_mk, msAdd_mk]; exact Quotient.sound (.of_isAxiom (.q1_rl p q) (.q1_lr p q))
end MVSimp

/-- Canonical `WajsbergStarAlgebra` structure on `LindenbaumAlgebra V` (`@[instance_reducible]` to
prevent a `QuasiWajsbergStarAlgebra` diamond). -/
@[instance_reducible] def instWajsbergStarAlgebra (V : Type v) :
    WajsbergStarAlgebra (LindenbaumAlgebra V) :=
  toWajsbergStarAlgebraOfIsRegularAlgebra (isRegularAlgebra V)
/-- Agreement of `instWajsbergStarAlgebra V` with `MVStarAlgebra.toWajsbergStarAlgebra`. -/
theorem instWajsbergStarAlgebra_eq_toWajsbergStarAlgebra (V : Type v) :
    instWajsbergStarAlgebra V = MVStarAlgebra.toWajsbergStarAlgebra (LindenbaumAlgebra V) := by
  exact WajsbergStarAlgebra.ext_inst
    (fun x y ↦ by change qwsImp x y = qwsImp (qwsNeg (qwsNeg x)) y; rw [qwsNeg_qwsNeg])
    (fun _ ↦ rfl) rfl
/-- Converting `instWajsbergStarAlgebra V` to `QuasiWajsbergStarAlgebra` recovers the default. -/
theorem toQuasiWajsbergStarAlgebra_instWajsbergStarAlgebra (V : Type v) :
    @WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra (LindenbaumAlgebra V)
      (instWajsbergStarAlgebra V) = instQuasiWajsbergStarAlgebra V := by
  exact toQuasiWajsbergStarAlgebra_toWajsbergStarAlgebraOfIsRegularAlgebra (isRegularAlgebra V)
end QuasiWajsbergStar
end LindenbaumAlgebra

section FilterTheorem
variable {V : Type*} {Θ : Set (QuasiWajsbergStarTerm V)}

/-- For every formula `p`, `(1 → 1) → p⁺` is a theorem of $\mathrm{q}\mathcal{L}^*$. -/
theorem isTheorem_zero_imp_posPart (p : QuasiWajsbergStarTerm V) :
    IsTheorem (((QuasiWajsbergStarTerm.one : QuasiWajsbergStarTerm V).imp .one).imp p.posPart) :=
  (isTheorem_iff _).mpr <| .r1 (r := .one) (.ax (.q10 (p.imp .one)))
    (derivable_imp_trans (.ax (.q11_pos_rl p)) (.ax (.q3_rl p.posPart .one)))

/-- Quotient image `[Θ]_~ = {[p]_~ ∈ [F(V)]_~ | p ∈ Θ}` of `Θ` in `LindenbaumAlgebra V`. -/
def theoryQuotientSet (Θ : Set (QuasiWajsbergStarTerm V)) : Set (LindenbaumAlgebra V) :=
  LindenbaumAlgebra.mk '' Θ
/-- Unfolding equation for `theoryQuotientSet`. -/
theorem theoryQuotientSet_def (Θ : Set (QuasiWajsbergStarTerm V)) :
    theoryQuotientSet Θ = LindenbaumAlgebra.mk '' Θ := by rfl
/-- Membership characterization for `theoryQuotientSet Θ`. -/
@[simp, grind =] theorem mem_theoryQuotientSet_iff {x : LindenbaumAlgebra V} :
    x ∈ theoryQuotientSet Θ ↔ ∃ p ∈ Θ, LindenbaumAlgebra.mk p = x := by rfl

/-- For a $\mathrm{q}\mathcal{L}^*$-theory `Θ`, `[a → b]_~ ∈ [Θ]_~` implies `a → b ∈ Θ`. -/
theorem IsTheory.imp_mem_of_mk_mem (hΘ : IsTheory Θ) {a b : QuasiWajsbergStarTerm V}
    (hmem : LindenbaumAlgebra.mk (a.imp b) ∈ theoryQuotientSet Θ) : a.imp b ∈ Θ := by
  rcases hmem with ⟨s, hs, heq⟩
  exact hΘ.mem_of_derivable
    (derivable_imp_mp (.hyp hs) (LindenbaumAlgebra.mk_eq_iff.mp heq).imp_left.derivable)

/-- For a $\mathrm{q}\mathcal{L}^*$-theory `Θ`, `[p]_~ ∈ [Θ]_~` iff `(1 → 1) → p ∈ Θ`. -/
theorem IsTheory.mk_mem_theoryQuotientSet_iff (hΘ : IsTheory Θ) (p : QuasiWajsbergStarTerm V) :
    LindenbaumAlgebra.mk p ∈ theoryQuotientSet Θ ↔
      ((QuasiWajsbergStarTerm.one : QuasiWajsbergStarTerm V).imp .one).imp p ∈ Θ := by
  have heq : LindenbaumAlgebra.mk (((QuasiWajsbergStarTerm.one :
      QuasiWajsbergStarTerm V).imp .one).imp p) = LindenbaumAlgebra.mk p :=
    LindenbaumAlgebra.mk_eq_iff.mpr (provablyEquiv_zero_imp p)
  exact ⟨fun h ↦ hΘ.imp_mem_of_mk_mem (heq.symm ▸ h), fun h ↦ ⟨_, h, heq⟩⟩

/-- **Filter theorem for $\mathrm{q}\mathcal{L}^*$-theories**: for every
$\mathrm{q}\mathcal{L}^*$-theory `Θ`, `[Θ]_~` is an MV*-filter of `LindenbaumAlgebra V`. -/
theorem isMVStarFilter_theoryQuotientSet (hΘ : IsTheory Θ) :
    IsMVStarFilter (theoryQuotientSet Θ) := by
  rw [isMVStarFilter_iff]; refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; induction x using LindenbaumAlgebra.ind with | h p =>
    rw [LindenbaumAlgebra.posPart_mk, hΘ.mk_mem_theoryQuotientSet_iff]
    exact hΘ.mem_of_isTheorem (isTheorem_zero_imp_posPart p)
  · intro x y hx hyx
    induction x using LindenbaumAlgebra.ind with | h p =>
    induction y using LindenbaumAlgebra.ind with | h q =>
    rw [LindenbaumAlgebra.msSub_mk] at hyx
    have hzq := hΘ.mem_of_derivable (derivable_imp_mp (.hyp (hΘ.imp_mem_of_mk_mem hyx))
      (.r3 (.hyp ((hΘ.mk_mem_theoryQuotientSet_iff p).mp hx)) (derivable_imp_self q)))
    exact (hΘ.mk_mem_theoryQuotientSet_iff q).mpr hzq
  · intro x y t hxy
    induction x using LindenbaumAlgebra.ind with | h p =>
    induction y using LindenbaumAlgebra.ind with | h q =>
    induction t using LindenbaumAlgebra.ind with | h r =>
    rw [LindenbaumAlgebra.msAdd_mk] at hxy
    have hqr := hΘ.mem_of_derivable (.r3 (.hyp (hΘ.imp_mem_of_mk_mem hxy)) (derivable_imp_self r))
    have halg : MVStarAlgebra.msAdd (MVStarAlgebra.msAdd (LindenbaumAlgebra.mk p)
        (LindenbaumAlgebra.mk r)) (msSub (LindenbaumAlgebra.mk q) (LindenbaumAlgebra.mk r)) =
        LindenbaumAlgebra.mk ((q.imp r).imp (p.neg.imp r)) := by
      rw [MVStarAlgebra.msAdd_comm (MVStarAlgebra.msAdd _ _), LindenbaumAlgebra.msSub_mk,
        LindenbaumAlgebra.msAdd_mk, LindenbaumAlgebra.msAdd_mk, LindenbaumAlgebra.mk_eq_iff]
      exact ProvablyEquiv.imp (.of_isAxiom (.q5_lr r q) (.q5_rl r q)) (.refl _)
    rw [halg]; exact ⟨_, hqr, rfl⟩
end FilterTheorem

/-! ### Regular Formulas `R(F(V))` and Comparison with Chang's Logic $\mathcal{L}^*$ -/

private lemma isAxiom_isDesignated_wajsbergStar {V M : Type*} [WajsbergStarAlgebra M]
    (val : V → M) {φ : QuasiWajsbergStarTerm V} (h : IsAxiom φ) :
    WajsbergStarAlgebra.IsDesignated (WajsbergStarTerm.eval val (toWajsbergStarTerm φ)) := by
  open WajsbergStarAlgebra in
  rw [eval_toWajsbergStarTerm]
  have hself : ∀ {a b : M}, a = b → IsDesignated (wsImp a b) := fun hab ↦ by
    rw [hab, wsImp_self]; exact isDesignated_zero
  cases h with
  | q1_lr _ _ => exact hself (wsImp_contrapose _ _)
  | q1_rl _ _ => exact hself (wsImp_contrapose _ _).symm
  | q2_lr _ => exact hself (wsImp_wsOne_left _).symm | q2_rl _ => exact hself (wsImp_wsOne_left _)
  | q3_lr _ _ => exact hself (wsImp_self_wsImp _ _).symm
  | q3_rl _ _ => exact hself (wsImp_self_wsImp _ _)
  | q4_lr _ _ => exact hself (wsImp_decomp _ _) | q4_rl _ _ => exact hself (wsImp_decomp _ _).symm
  | q5_lr _ _ => exact hself (wsNeg_wsImp _ _) | q5_rl _ _ => exact hself (wsNeg_wsImp _ _).symm
  | q6_lr _ _ => exact hself (posPart_wsImp_wsNeg _ _)
  | q6_rl _ _ => exact hself (posPart_wsImp_wsNeg _ _).symm
  | q7_lr _ _ _ => exact hself ((wsImp_wsSup _ _ _).trans (wsSup_comm _ _))
  | q7_rl _ _ _ => exact hself ((wsSup_comm _ _).trans (wsImp_wsSup _ _ _).symm)
  | q8_lr _ _ _ => exact hself (wsSup_assoc _ _ _)
  | q8_rl _ _ _ => exact hself (wsSup_assoc _ _ _).symm
  | q9 _ _ _ => exact hself (wsImp_wsOne_swap _ _ _) | q10 _ => exact isDesignated_wsImp_one _
  | q11_pos_lr _ | q11_neg_lr _ => exact hself (wsImp_self_wsImp _ _)
  | q11_pos_rl _ | q11_neg_rl _ => exact hself (wsImp_self_wsImp _ _).symm

section ChangComparison
universe v
variable {V : Type v}

/-- Set `R(F(V)) = {p ∈ F(V) | (1 → 1) → p ⊢_{qL*} p}` of regular formulas. -/
def regularFormulaSet (V : Type v) : Set (QuasiWajsbergStarTerm V) :=
  {p | Derivable {((QuasiWajsbergStarTerm.one : QuasiWajsbergStarTerm V).imp .one).imp p} p}
/-- Unfolding equation for `regularFormulaSet`. -/
theorem regularFormulaSet_def (V : Type v) : regularFormulaSet V =
    {p | Derivable
      {((QuasiWajsbergStarTerm.one : QuasiWajsbergStarTerm V).imp .one).imp p} p} := by rfl
/-- Membership characterization for `regularFormulaSet V`. -/
@[simp, grind =] theorem mem_regularFormulaSet_iff (p : QuasiWajsbergStarTerm V) :
    p ∈ regularFormulaSet V ↔
      Derivable {((QuasiWajsbergStarTerm.one : QuasiWajsbergStarTerm V).imp .one).imp p} p := by
  rfl
/-- Syntactic characterization of `R(F(V))`: `p ∈ R(F(V))` iff `p` is an implication `a → b`. -/
theorem mem_regularFormulaSet_iff_exists_imp (p : QuasiWajsbergStarTerm V) :
    p ∈ regularFormulaSet V ↔ ∃ a b : QuasiWajsbergStarTerm V, p = a.imp b := by
  exact ⟨fun h ↦ Derivable.exists_imp_of_forall_imp (fun _ hm ↦ ⟨_, _, hm⟩) h,
    fun ⟨_, _, h⟩ ↦ h ▸ .r2 (r := .one) (.hyp (Set.mem_singleton _))⟩
/-- Every theorem of $\mathrm{q}\mathcal{L}^*$ translates to a theorem of $\mathcal{L}^*$. -/
theorem IsTheorem.changStarLogic_isTheorem {q : QuasiWajsbergStarTerm V} (hq : IsTheorem q) :
    ChangStarLogic.IsTheorem (toWajsbergStarTerm q) := by
  rw [isTheorem_iff] at hq
  rw [ChangStarLogic.isTheorem_iff_forall_isDesignated.{v}]; intro M _ val
  induction hq with
  | ax hax => exact isAxiom_isDesignated_wajsbergStar val hax | hyp hm => exact False.elim hm
  | r1 _ _ ihp ihpq =>
    simp only [toWajsbergStarTerm_imp, WajsbergStarTerm.eval_imp,
      WajsbergStarAlgebra.wsImp_self_wsImp] at ihpq ⊢; exact ihp.mp ihpq
  | r2 _ ih =>
    simpa only [toWajsbergStarTerm_imp, WajsbergStarTerm.eval_imp,
      WajsbergStarAlgebra.wsImp_self_wsImp] using ih
  | r3 _ _ ih₁ ih₂ =>
    simp only [toWajsbergStarTerm_imp, WajsbergStarTerm.eval_imp] at ih₁ ih₂ ⊢
    exact ih₁.trans ih₂
/-- General bridge between $\mathrm{q}\mathcal{L}^*$ and Chang's $\mathcal{L}^*$: for every
`q ∈ F(V)`, `⊢_{qL*} (1 → 1) → q` iff `⊢_{L*} toWajsbergStarTerm q`. -/
theorem isTheorem_zero_imp_iff_changStarLogic_isTheorem (q : QuasiWajsbergStarTerm V) :
    IsTheorem (((QuasiWajsbergStarTerm.one : QuasiWajsbergStarTerm V).imp .one).imp q) ↔
      ChangStarLogic.IsTheorem (toWajsbergStarTerm q) := by
  refine ⟨fun h ↦ ?_, fun hL ↦ ?_⟩
  · have h' := h.changStarLogic_isTheorem
    simp only [toWajsbergStarTerm_imp, toWajsbergStarTerm_one,
      ChangStarLogic.isTheorem_iff] at h' ⊢
    exact (ChangStarLogic.derivable_self_imp_imp_iff .one (toWajsbergStarTerm q)).mp h'
  · let instW := LindenbaumAlgebra.instWajsbergStarAlgebra V
    have hconv := LindenbaumAlgebra.toQuasiWajsbergStarAlgebra_instWajsbergStarAlgebra V
    have heval : @WajsbergStarTerm.eval V _ instW (LindenbaumAlgebra.canonVal V)
        (toWajsbergStarTerm q) = LindenbaumAlgebra.mk q := by
      rw [@eval_toWajsbergStarTerm V _ instW (LindenbaumAlgebra.canonVal V) q]
      exact (congrArg (fun i ↦ @QuasiWajsbergStarTerm.eval V _ i (LindenbaumAlgebra.canonVal V) q)
        hconv).trans (LindenbaumAlgebra.eval_canonVal q)
    have hdes : @WajsbergStarAlgebra.IsDesignated _ instW (LindenbaumAlgebra.mk q) := by
      let _ : WajsbergStarAlgebra (LindenbaumAlgebra V) := instW; rw [← heval]
      exact (ChangStarLogic.isTheorem_iff_forall_isDesignated.{v}.mp hL)
        (LindenbaumAlgebra V) (LindenbaumAlgebra.canonVal V)
    rw [@WajsbergStarAlgebra.isDesignated_iff _ instW] at hdes; rcases hdes with ⟨c, hc⟩
    induction c using LindenbaumAlgebra.ind with | h r =>
    have hpos : @WajsbergStarAlgebra.posPart _ instW (LindenbaumAlgebra.mk r) =
        LindenbaumAlgebra.mk r.posPart := by
      rw [← @WajsbergStarAlgebra.qwsPos_eq_posPart _ instW, ← LindenbaumAlgebra.qwsPos_mk]
      exact congrArg (fun i ↦ @QuasiWajsbergStarAlgebra.qwsPos _ i (LindenbaumAlgebra.mk r)) hconv
    rw [hpos, LindenbaumAlgebra.mk_eq_iff] at hc
    exact (isTheorem_iff _).mpr <| derivable_imp_trans
      ((isTheorem_iff _).mp (isTheorem_zero_imp_posPart r)) ((isTheorem_iff _).mp hc.imp_right)
/-- **Comparison with Chang's logic $\mathcal{L}^*$ on regular formulas**: for every
`q ∈ R(F(V))`, `⊢_{qL*} q` iff `⊢_{L*} toWajsbergStarTerm q`. -/
theorem isTheorem_iff_changStarLogic_isTheorem {q : QuasiWajsbergStarTerm V}
    (hq : q ∈ regularFormulaSet V) :
    IsTheorem q ↔ ChangStarLogic.IsTheorem (toWajsbergStarTerm q) := by
  exact ⟨IsTheorem.changStarLogic_isTheorem, fun hL ↦ (isTheorem_iff q).mpr <|
    Derivable.cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
      (isTheorem_iff _).mp ((isTheorem_zero_imp_iff_changStarLogic_isTheorem q).mpr hL)) hq⟩
/-- Specialization to `(→, ¬, 1)`-formulas `φ : WajsbergStarTerm V` in `regularFormulaSet V`. -/
theorem isTheorem_toQuasiWajsbergStarTerm_iff {φ : WajsbergStarTerm V}
    (hφ : toQuasiWajsbergStarTerm φ ∈ regularFormulaSet V) :
    IsTheorem (toQuasiWajsbergStarTerm φ) ↔ ChangStarLogic.IsTheorem φ := by
  rw [isTheorem_iff_changStarLogic_isTheorem hφ, toWajsbergStarTerm_toQuasiWajsbergStarTerm]
end ChangComparison

/-! ### Valuations, Tautologies, and Soundness on `[-1, 1] × [-1, 1]` -/

section Semantics
open WajsbergStarAlgebra
variable {V : Type*}

/-- A mapping `v : F(V) → [-1, 1] × [-1, 1]` is a *$\mathrm{q}\mathcal{L}^*$-valuation* if:
`(1)` `v(1) = ⟨1, 0⟩`, `(2)` `v(¬p) = ⟨-a, -b⟩`, `(3)` `v(p → q) = ⟨min(1, max(-1, c - a)), 0⟩`,
`(4)` `v(p⁺) = ⟨max(0, a), b⟩` and `v(p⁻) = ⟨min(0, a), b⟩` where `v(p) = ⟨a, b⟩`,
`v(q) = ⟨c, d⟩`. -/
def IsValuation (v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) : Prop :=
  v .one = (wsOne, wsZero) ∧ (∀ p, v p.neg = (wsNeg (v p).1, wsNeg (v p).2)) ∧
  (∀ p q, v (p.imp q) = (wsImp (v p).1 (v q).1, wsZero)) ∧
  (∀ p, v p.posPart = (posPart (v p).1, (v p).2) ∧ v p.negPart = (negPart (v p).1, (v p).2))
/-- Propositional unfolding equation for `IsValuation`. -/
theorem isValuation_def (v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    IsValuation v = (v .one = (wsOne, wsZero) ∧
      (∀ p, v p.neg = (wsNeg (v p).1, wsNeg (v p).2)) ∧
      (∀ p q, v (p.imp q) = (wsImp (v p).1 (v q).1, wsZero)) ∧
      (∀ p, v p.posPart = (posPart (v p).1, (v p).2) ∧
        v p.negPart = (negPart (v p).1, (v p).2))) := by rfl
/-- Characterization of `IsValuation` in terms of operations on `StandardWajsbergStar`. -/
@[simp] theorem isValuation_iff
    (v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    IsValuation v ↔ v .one = (wsOne, wsZero) ∧
      (∀ p, v p.neg = (wsNeg (v p).1, wsNeg (v p).2)) ∧
      (∀ p q, v (p.imp q) = (wsImp (v p).1 (v q).1, wsZero)) ∧
      (∀ p, v p.posPart = (posPart (v p).1, (v p).2) ∧
        v p.negPart = (negPart (v p).1, (v p).2)) := by rfl
/-- Real-coordinate characterization of `IsValuation`, matching `⟨1, 0⟩`, `⟨-a, -b⟩`,
`⟨min(1, max(-1, c - a)), 0⟩`, `⟨max(0, a), b⟩`, and `⟨min(0, a), b⟩` verbatim. -/
theorem isValuation_iff_real_coords
    (v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    IsValuation v ↔
      (((v .one).1 : ℝ) = 1 ∧ ((v .one).2 : ℝ) = 0) ∧
      (∀ p, ((v p.neg).1 : ℝ) = -((v p).1 : ℝ) ∧ ((v p.neg).2 : ℝ) = -((v p).2 : ℝ)) ∧
      (∀ p q, ((v (p.imp q)).1 : ℝ) = min 1 (max (-1) (((v q).1 : ℝ) - ((v p).1 : ℝ))) ∧
        ((v (p.imp q)).2 : ℝ) = 0) ∧
      (∀ p, (((v p.posPart).1 : ℝ) = max 0 ((v p).1 : ℝ) ∧
          ((v p.posPart).2 : ℝ) = ((v p).2 : ℝ)) ∧
        (((v p.negPart).1 : ℝ) = min 0 ((v p).1 : ℝ) ∧
          ((v p.negPart).2 : ℝ) = ((v p).2 : ℝ))) := by
  have himp_eq : ∀ x y : Set.Icc (-1 : ℝ) 1, ((wsImp x y : Set.Icc (-1 : ℝ) 1) : ℝ) =
      min 1 (max (-1) ((y : ℝ) - (x : ℝ))) := fun x y ↦ by
    simpa only [cartesianSquareQWS_qwsImp] using
      cartesianSquareQWS_qwsImp_fst_val (x, wsZero) (y, wsZero)
  simp only [isValuation_iff, Prod.ext_iff, Subtype.ext_iff, StandardWajsbergStar.val_wsOne,
    StandardWajsbergStar.val_wsZero, StandardWajsbergStar.val_wsNeg,
    StandardWajsbergStar.val_posPart, StandardWajsbergStar.val_negPart, himp_eq]
/-- Evaluating formulas in `cartesianSquareQWS` under any assignment yields a valuation. -/
theorem isValuation_eval_cartesianSquareQWS
    (α : V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    IsValuation (@QuasiWajsbergStarTerm.eval _ _ cartesianSquareQWS α) := by
  let _ := cartesianSquareQWS
  refine ⟨by rw [QuasiWajsbergStarTerm.eval_one, cartesianSquareQWS_qwsOne],
    fun _ ↦ by rw [QuasiWajsbergStarTerm.eval_neg, cartesianSquareQWS_qwsNeg],
    fun _ _ ↦ by rw [QuasiWajsbergStarTerm.eval_imp, cartesianSquareQWS_qwsImp], fun _ ↦
    ⟨by rw [QuasiWajsbergStarTerm.eval_posPart, cartesianSquareQWS_qwsPos],
      by rw [QuasiWajsbergStarTerm.eval_negPart, cartesianSquareQWS_qwsNegPart]⟩⟩
/-- A mapping `v` is a $\mathrm{q}\mathcal{L}^*$-valuation iff `v` is `QuasiWajsbergStarTerm.eval`
of an assignment into `cartesianSquareQWS`. -/
theorem isValuation_iff_exists_assign
    (v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    IsValuation v ↔ ∃ α : V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      v = @QuasiWajsbergStarTerm.eval _ _ cartesianSquareQWS α := by
  refine ⟨fun h ↦ ?_, fun ⟨α, h⟩ ↦ h ▸ isValuation_eval_cartesianSquareQWS α⟩
  rcases (isValuation_iff v).mp h with ⟨h1, hneg, himp, hpn⟩; let _ := cartesianSquareQWS
  exact ⟨fun x ↦ v (.var x), @eq_eval_of_map_ops V _ cartesianSquareQWS v
    (h1.trans cartesianSquareQWS_qwsOne.symm)
    (fun p ↦ (hneg p).trans (cartesianSquareQWS_qwsNeg (v p)).symm)
    (fun p ↦ (hpn p).1.trans (cartesianSquareQWS_qwsPos (v p)).symm)
    (fun p ↦ (hpn p).2.trans (cartesianSquareQWS_qwsNegPart (v p)).symm)
    (fun p q ↦ (himp p q).trans (cartesianSquareQWS_qwsImp (v p) (v q)).symm)⟩
/-- A formula `p` is a *tautology* (`⊨_{qL*} p`) if `v(p) ∈ [0, 1] × [0, 1]` for all `v`. -/
def IsTautology (p : QuasiWajsbergStarTerm V) : Prop :=
  ∀ v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
    IsValuation v → (0 : ℝ) ≤ ((v p).1 : ℝ) ∧ (0 : ℝ) ≤ ((v p).2 : ℝ)
/-- Propositional unfolding equation for `IsTautology`. -/
theorem isTautology_def (p : QuasiWajsbergStarTerm V) :
    IsTautology p = (∀ v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      IsValuation v → (0 : ℝ) ≤ ((v p).1 : ℝ) ∧ (0 : ℝ) ≤ ((v p).2 : ℝ)) := by rfl
/-- Characterization of `IsTautology` by nonnegativity of both coordinates under valuations. -/
@[simp] theorem isTautology_iff (p : QuasiWajsbergStarTerm V) :
    IsTautology p ↔ ∀ v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      IsValuation v → (0 : ℝ) ≤ ((v p).1 : ℝ) ∧ (0 : ℝ) ≤ ((v p).2 : ℝ) := by rfl
/-- Characterization of `IsTautology` via explicit membership `v(p) ∈ [0, 1] × [0, 1]`. -/
theorem isTautology_iff_mem_Icc (p : QuasiWajsbergStarTerm V) :
    IsTautology p ↔ ∀ v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      IsValuation v → ((v p).1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ ((v p).2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨fun h v hv ↦ ⟨⟨(h v hv).1, (v p).1.2.2⟩, ⟨(h v hv).2, (v p).2.2.2⟩⟩,
    fun h v hv ↦ ⟨(h v hv).1.1, (h v hv).2.1⟩⟩
/-- Characterization of `IsTautology` via evaluation in `cartesianSquareQWS`. -/
theorem isTautology_iff_eval_cartesianSquareQWS (p : QuasiWajsbergStarTerm V) :
    IsTautology p ↔ ∀ α : V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      (0 : ℝ) ≤ ((@QuasiWajsbergStarTerm.eval _ _ cartesianSquareQWS α p).1 : ℝ) ∧
      (0 : ℝ) ≤ ((@QuasiWajsbergStarTerm.eval _ _ cartesianSquareQWS α p).2 : ℝ) := by
  exact ⟨fun h α ↦ h _ (isValuation_eval_cartesianSquareQWS α),
    fun h v hv ↦ by rcases (isValuation_iff_exists_assign v).mp hv with ⟨α, rfl⟩; exact h α⟩

private lemma fst_eval_cartesianSquareQWS (α : V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1)
    (t : QuasiWajsbergStarTerm V) :
    (@QuasiWajsbergStarTerm.eval _ _ cartesianSquareQWS α t).1 =
      WajsbergStarTerm.eval (fun x ↦ (α x).1) (toWajsbergStarTerm t) := by
  let _ := cartesianSquareQWS
  induction t <;> simp [cartesianSquareQWS_qwsOne, cartesianSquareQWS_qwsNeg,
    cartesianSquareQWS_qwsPos, cartesianSquareQWS_qwsNegPart, cartesianSquareQWS_qwsImp, *]

/-- Strong semantic preservation: if `Γ ⊢_{qL*} p` and a valuation `v` maps every formula of `Γ`
into `[0, 1] × [0, 1]`, then `v(p) ∈ [0, 1] × [0, 1]`. -/
theorem Derivable.eval_nonneg_of_isValuation {Γ : Set (QuasiWajsbergStarTerm V)}
    {p : QuasiWajsbergStarTerm V} (hd : Derivable Γ p)
    {v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1} (hv : IsValuation v)
    (hΓ : ∀ ψ ∈ Γ, (0 : ℝ) ≤ ((v ψ).1 : ℝ) ∧ (0 : ℝ) ≤ ((v ψ).2 : ℝ)) :
    (0 : ℝ) ≤ ((v p).1 : ℝ) ∧ (0 : ℝ) ≤ ((v p).2 : ℝ) := by
  rcases (isValuation_iff_exists_assign v).mp hv with ⟨α, rfl⟩; let _ := cartesianSquareQWS
  have hsnd : ∀ a b : QuasiWajsbergStarTerm V,
      (0 : ℝ) ≤ ((@QuasiWajsbergStarTerm.eval V _ cartesianSquareQWS α (a.imp b)).2 : ℝ) :=
    fun _ _ ↦ by
      rw [QuasiWajsbergStarTerm.eval_imp]
      exact le_of_eq (cartesianSquareQWS_qwsImp_snd_val _ _).symm
  have hdes : ∀ {t : QuasiWajsbergStarTerm V},
      (0 : ℝ) ≤ ((@QuasiWajsbergStarTerm.eval V _ cartesianSquareQWS α t).1 : ℝ) ↔
        IsDesignated (WajsbergStarTerm.eval (fun x ↦ (α x).1) (toWajsbergStarTerm t)) := fun {t} ↦
    by rw [← StandardWajsbergStar.isDesignated_iff_nonneg, fst_eval_cartesianSquareQWS]
  induction hd with
  | hyp hmem => exact hΓ _ hmem
  | ax hax =>
    rcases hax.exists_imp with ⟨a, b, heq⟩
    exact ⟨hdes.mpr (isAxiom_isDesignated_wajsbergStar (fun x ↦ (α x).1) hax), heq ▸ hsnd a b⟩
  | @r1 a b r _ _ iha ihab =>
    refine ⟨hdes.mpr ?_, hsnd (r.imp r) b⟩; have ha := hdes.mp iha.1; have hab := hdes.mp ihab.1
    simp only [toWajsbergStarTerm_imp, WajsbergStarTerm.eval_imp, wsImp_self_wsImp] at hab ⊢
    exact ha.mp hab
  | @r2 a b r _ ih =>
    refine ⟨hdes.mpr ?_, hsnd a b⟩; have h1 := hdes.mp ih.1
    simpa only [toWajsbergStarTerm_imp, WajsbergStarTerm.eval_imp, wsImp_self_wsImp] using h1
  | @r3 a b r t _ _ ih₁ ih₂ =>
    refine ⟨hdes.mpr ?_, hsnd (b.imp r) (a.imp t)⟩
    have h₁ := hdes.mp ih₁.1; have h₂ := hdes.mp ih₂.1
    simp only [toWajsbergStarTerm_imp, WajsbergStarTerm.eval_imp] at h₁ h₂ ⊢; exact h₁.trans h₂
/-- **Soundness of $\mathrm{q}\mathcal{L}^*$**: every theorem of $\mathrm{q}\mathcal{L}^*$ is a
tautology (`⊢ p → ⊨_{qL*} p`). -/
theorem isTautology_of_isTheorem {p : QuasiWajsbergStarTerm V} (hp : IsTheorem p) :
    IsTautology p := fun _ hv ↦
  ((isTheorem_iff p).mp hp).eval_nonneg_of_isValuation hv fun _ hm ↦ False.elim hm

/-! ### Consistency, Non-Vacuity, and Nontriviality Benchmarks -/

private lemma not_isTautology_of_fst_neg {p : QuasiWajsbergStarTerm V}
    (α : V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1)
    (hneg : ((WajsbergStarTerm.eval (fun x ↦ (α x).1) (toWajsbergStarTerm p) :
      Set.Icc (-1 : ℝ) 1) : ℝ) < 0) : ¬ IsTautology p := fun ht ↦ by
  have h1 := ((isTautology_iff_eval_cartesianSquareQWS p).mp ht α).1
  rw [fst_eval_cartesianSquareQWS] at h1; exact not_le_of_gt hneg h1

/-- Positive benchmark: `1` is a tautology (`v(1) = ⟨1, 0⟩ ∈ [0, 1] × [0, 1]`). -/
theorem isTautology_one : IsTautology (.one : QuasiWajsbergStarTerm V) := by
  intro v hv; rw [isValuation_iff_real_coords] at hv; rw [hv.1.1, hv.1.2]
  exact ⟨zero_le_one, le_rfl⟩
/-- Negative benchmark: `¬1` is not a tautology (`v(¬1) = ⟨-1, 0⟩ ∉ [0, 1] × [0, 1]`). -/
theorem not_isTautology_neg_one : ¬ IsTautology (.neg (.one : QuasiWajsbergStarTerm V)) :=
  not_isTautology_of_fst_neg (fun _ ↦ (wsZero, wsZero))
    (by simp [StandardWajsbergStar.val_wsNeg, StandardWajsbergStar.val_wsOne])
/-- Negative benchmark: no bare propositional variable `x` is a tautology. -/
theorem not_isTautology_var (x : V) : ¬ IsTautology (.var x : QuasiWajsbergStarTerm V) :=
  not_isTautology_of_fst_neg (fun _ ↦ (wsNeg wsOne, wsZero))
    (by simp [StandardWajsbergStar.val_wsNeg, StandardWajsbergStar.val_wsOne])
/-- Negative benchmark on regular formulas: `1 → ¬1` is not a tautology. -/
theorem not_isTautology_one_imp_neg_one :
    ¬ IsTautology (QuasiWajsbergStarTerm.imp .one (.neg .one) : QuasiWajsbergStarTerm V) :=
  not_isTautology_of_fst_neg (fun _ ↦ (wsZero, wsZero))
    (by simp [StandardWajsbergStar.val_wsOne, StandardWajsbergStar.val_wsNeg])
/-- Consistency: `¬1` is not a theorem of $\mathrm{q}\mathcal{L}^*$. -/
theorem not_isTheorem_neg_one : ¬ IsTheorem (.neg (.one : QuasiWajsbergStarTerm V)) :=
  fun h ↦ not_isTautology_neg_one (isTautology_of_isTheorem h)
/-- Consistency: no bare propositional variable `x` is a theorem of $\mathrm{q}\mathcal{L}^*$. -/
theorem not_isTheorem_var (x : V) : ¬ IsTheorem (.var x : QuasiWajsbergStarTerm V) :=
  fun h ↦ not_isTautology_var x (isTautology_of_isTheorem h)
/-- Consistency on regular formulas: `1 → ¬1` is not a theorem of $\mathrm{q}\mathcal{L}^*$. -/
theorem not_isTheorem_one_imp_neg_one :
    ¬ IsTheorem (QuasiWajsbergStarTerm.imp .one (.neg .one) : QuasiWajsbergStarTerm V) :=
  fun h ↦ not_isTautology_one_imp_neg_one (isTautology_of_isTheorem h)
/-- Sharpness of `regularFormulaSet` in the comparison with $\mathcal{L}^*$: `1` is a tautology
and `⊢_{L*} 1`, yet `1 ∉ regularFormulaSet V` and `⊬_{qL*} 1`. -/
theorem not_isTheorem_one : ¬ IsTheorem (.one : QuasiWajsbergStarTerm V) := by
  intro h; rcases h.exists_imp with ⟨_, _, heq⟩; cases heq

/-- Semantic explanation for why `(R1)` concludes `(r → r) → q` rather than `q`: under
`x ↦ ⟨1, -1⟩`, both `1` and `1 → x` evaluate into `[0, 1] × [0, 1]`, whereas `x` does not. -/
theorem exists_modus_ponens_valuation_counterexample (x : V) :
    ∃ v : QuasiWajsbergStarTerm V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      IsValuation v ∧ ((0 : ℝ) ≤ ((v .one).1 : ℝ) ∧ (0 : ℝ) ≤ ((v .one).2 : ℝ)) ∧
      ((0 : ℝ) ≤ ((v (QuasiWajsbergStarTerm.imp .one (.var x))).1 : ℝ) ∧
        (0 : ℝ) ≤ ((v (QuasiWajsbergStarTerm.imp .one (.var x))).2 : ℝ)) ∧
      ¬ ((0 : ℝ) ≤ ((v (.var x)).1 : ℝ) ∧ (0 : ℝ) ≤ ((v (.var x)).2 : ℝ)) := by
  let _ := cartesianSquareQWS
  let α : V → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 := fun _ ↦ (wsOne, wsNeg wsOne)
  refine ⟨@QuasiWajsbergStarTerm.eval _ _ cartesianSquareQWS α,
    isValuation_eval_cartesianSquareQWS α, ?_, ?_, ?_⟩
  · simp [cartesianSquareQWS_qwsOne, StandardWajsbergStar.val_wsOne,
      StandardWajsbergStar.val_wsZero]
  · simp [cartesianSquareQWS_qwsImp, cartesianSquareQWS_qwsOne, α,
      StandardWajsbergStar.val_wsZero]
  · rintro ⟨_, h2⟩
    simp [α, StandardWajsbergStar.val_wsNeg, StandardWajsbergStar.val_wsOne] at h2
    norm_num at h2

/-- For every variable type `V`, `LindenbaumAlgebra V` is nontrivial (`[1]_~ ≠ [¬1]_~`). -/
instance LindenbaumAlgebra.instNontrivial (V : Type*) : Nontrivial (LindenbaumAlgebra V) :=
  ⟨⟨LindenbaumAlgebra.mk .one, LindenbaumAlgebra.mk (.neg .one), fun h ↦
    not_isTheorem_one_imp_neg_one (LindenbaumAlgebra.mk_eq_iff.mp h).imp_left⟩⟩
/-- `LindenbaumAlgebra V` is non-flat (`[0]_~ ≠ [1]_~`). -/
theorem LindenbaumAlgebra.not_isFlat (V : Type*) :
    ¬ QuasiWajsbergStarAlgebra.IsFlat (LindenbaumAlgebra V) := by
  rw [QuasiWajsbergStarAlgebra.isFlat_def, LindenbaumAlgebra.qwsZero_eq_mk,
    LindenbaumAlgebra.qwsOne_eq_mk, LindenbaumAlgebra.mk_eq_iff]; intro h
  exact not_isTautology_of_fst_neg (p := QuasiWajsbergStarTerm.imp .one .zero)
    (fun _ ↦ (wsZero, wsZero))
    (by simp [wsImp_wsZero, StandardWajsbergStar.val_wsNeg, StandardWajsbergStar.val_wsOne])
    (isTautology_of_isTheorem h.imp_right)
end Semantics

end QuasiMVStarLogic
end Papers.arxiv_2503_14081
