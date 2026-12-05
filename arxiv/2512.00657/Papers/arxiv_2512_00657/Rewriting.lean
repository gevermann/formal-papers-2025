module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, Tiago M. L. de Veras, Ruy
   J. G. B. de Queiroz, Anjolina G. de Oliveira, "Computational Paths Form a Weak ω-Groupoid",
   arXiv:2512.00657, https://arxiv.org/abs/2512.00657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2512_00657.Defs

/-!
# Rewrite Equivalence, Convergence, and Normal Forms for Computational Paths

Rewriting theory for computational paths (`arXiv:2512.00657`, Sections 2.5–2.6 and 3.5):

## Main definitions

* `Papers.arxiv_2512_00657.Path.eval`: Free-group semantics mapping each computational path to
  an element of `FreeGroup String`.
* `Papers.arxiv_2512_00657.Path.nf`: Canonical normal form `‖p‖` of a computational path
  (`main.tex:538-541`, Definition `def:normal-form`), represented as a right-associated reduced
  word of signed atomic steps.
* `Papers.arxiv_2512_00657.RwChain`: Explicit data-level forward rewrite chain
  `p = r_0 ⇝ r_1 ⇝ ... ⇝ r_k = q`, together with `normalizingChain` (`main.tex:561-572`).

## Main results

* `Papers.arxiv_2512_00657.rwEq_equivalence` and congruence lemmas (`main.tex:288-296`,
  Theorem: Properties of `RwEq`).
* `Papers.arxiv_2512_00657.rwEq_iff_eqvGen_basicStep`: Adding the Knuth-Bendix right-associated
  inverse cancellation rules preserves `RwEq` identically.
* `Papers.arxiv_2512_00657.nf_eq_of_rwEq` and `rwEq_iff_nf_eq`: Rewrite-equivalent paths share
  identical normal forms (`main.tex:543-546`, Lemma `lem:nf-equiv`).
* `Papers.arxiv_2512_00657.step_terminating`, `step_confluent`, `step_churchRosser`,
  `step_convergent`, and `unique_normal_form`: Full termination, confluence, convergence, and
  uniqueness of normal forms for `Step` via `Cslib.Foundations.Relation`.
* `Papers.arxiv_2512_00657.pathQuotLoopEquivFreeGroup` and `exists_not_rwEq_parallel`: The
  quotient of loops at any `a : A` modulo `RwEq` is equivalent to `FreeGroup String`, confirming
  that parallel paths need not be rewrite-equivalent (`main.tex:554-559`, Remark
  `rem:not-all-parallel`).
-/

namespace Papers.arxiv_2512_00657

public section

universe u v

/-! ### Section 2.6: Properties of `Rw` and `RwEq` (`main.tex:288-296`) -/

/-- Reflexivity of `RwEq` (`main.tex:291`). -/
theorem rwEq_refl {A : Type u} {a b : A} (p : Path a b) : RwEq p p :=
  Relation.EqvGen.refl p

/-- Symmetry of `RwEq` (`main.tex:292`). -/
theorem rwEq_symm {A : Type u} {a b : A} {p q : Path a b} (h : RwEq p q) : RwEq q p :=
  Relation.EqvGen.symm p q h

/-- Transitivity of `RwEq` (`main.tex:293`). -/
theorem rwEq_trans {A : Type u} {a b : A} {p q r : Path a b}
    (hpq : RwEq p q) (hqr : RwEq q r) : RwEq p r :=
  Relation.EqvGen.trans p q r hpq hqr

/-- `RwEq` is an equivalence relation on `Path a b` (`main.tex:288-293`). -/
theorem rwEq_equivalence {A : Type u} (a b : A) : Equivalence (@RwEq A a b) :=
  Relation.EqvGen.is_equivalence _

/-- Every `Step` induces an `Rw` witness. -/
theorem rw_of_step {A : Type u} {a b : A} {p q : Path a b} (h : Step p q) : Rw p q :=
  Relation.ReflTransGen.single h

/-- Every `Rw` witness induces an `RwEq` witness. -/
theorem rwEq_of_rw {A : Type u} {a b : A} {p q : Path a b} (h : Rw p q) : RwEq p q := by
  induction h with
  | refl => exact rwEq_refl _
  | tail _ hs ih => exact rwEq_trans ih (Relation.EqvGen.rel _ _ hs)

/-- Every `Step` induces an `RwEq` witness. -/
theorem rwEq_of_step {A : Type u} {a b : A} {p q : Path a b} (h : Step p q) : RwEq p q :=
  Relation.EqvGen.rel _ _ h

/-- Congruence of `Rw` under `Path.symm`. -/
theorem rw_symm_congr {A : Type u} {a b : A} {p q : Path a b} (h : Rw p q) :
    Rw (.symm p) (.symm q) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.symm_congr hs)

/-- Congruence of `Rw` on the left argument of `Path.trans`. -/
theorem rw_trans_congr_left {A : Type u} {a b c : A} {p₁ p₂ : Path a b} (q : Path b c)
    (h : Rw p₁ p₂) : Rw (.trans p₁ q) (.trans p₂ q) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.trans_congr_left q hs)

/-- Congruence of `Rw` on the right argument of `Path.trans`. -/
theorem rw_trans_congr_right {A : Type u} {a b c : A} (p : Path a b) {q₁ q₂ : Path b c}
    (h : Rw q₁ q₂) : Rw (.trans p q₁) (.trans p q₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.trans_congr_right p hs)

/-- Congruence of `RwEq` under `Path.symm` (`main.tex:294`). -/
theorem rwEq_symm_congr {A : Type u} {a b : A} {p q : Path a b} (h : RwEq p q) :
    RwEq (.symm p) (.symm q) := by
  induction h with
  | rel _ _ hs => exact rwEq_of_step (.symm_congr hs)
  | refl _ => exact rwEq_refl _
  | symm _ _ _ ih => exact rwEq_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact rwEq_trans ih₁ ih₂

/-- Congruence of `RwEq` on the left argument of `Path.trans` (`main.tex:294`). -/
theorem rwEq_trans_congr_left {A : Type u} {a b c : A} {p₁ p₂ : Path a b} (q : Path b c)
    (h : RwEq p₁ p₂) : RwEq (.trans p₁ q) (.trans p₂ q) := by
  induction h with
  | rel _ _ hs => exact rwEq_of_step (.trans_congr_left q hs)
  | refl _ => exact rwEq_refl _
  | symm _ _ _ ih => exact rwEq_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact rwEq_trans ih₁ ih₂

/-- Congruence of `RwEq` on the right argument of `Path.trans` (`main.tex:294`). -/
theorem rwEq_trans_congr_right {A : Type u} {a b c : A} (p : Path a b) {q₁ q₂ : Path b c}
    (h : RwEq q₁ q₂) : RwEq (.trans p q₁) (.trans p q₂) := by
  induction h with
  | rel _ _ hs => exact rwEq_of_step (.trans_congr_right p hs)
  | refl _ => exact rwEq_refl _
  | symm _ _ _ ih => exact rwEq_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact rwEq_trans ih₁ ih₂

/-- Simultaneous congruence of `RwEq` under `Path.trans` (`main.tex:294`, Theorem: Properties
of `RwEq`, item 4). -/
theorem rwEq_trans_congr {A : Type u} {a b c : A} {p₁ p₂ : Path a b} {q₁ q₂ : Path b c}
    (hp : RwEq p₁ p₂) (hq : RwEq q₁ q₂) : RwEq (.trans p₁ q₁) (.trans p₂ q₂) :=
  rwEq_trans (rwEq_trans_congr_left q₁ hp) (rwEq_trans_congr_right p₂ hq)

/-- Single-step rewrites are preserved by function congruence `μ_f` (`main.tex:294`). -/
theorem Step.congrArg {A : Type u} {B : Type v} (f : A → B) {a b : A} {p q : Path a b}
    (h : Step p q) : Step (Path.congrArg f p) (Path.congrArg f q) := by
  induction h with
  | symm_refl a => exact .symm_refl (f a)
  | symm_symm p => exact .symm_symm (Path.congrArg f p)
  | trans_symm p => exact .trans_symm (Path.congrArg f p)
  | symm_trans p => exact .symm_trans (Path.congrArg f p)
  | trans_refl_right p => exact .trans_refl_right (Path.congrArg f p)
  | trans_refl_left p => exact .trans_refl_left (Path.congrArg f p)
  | trans_assoc p q r =>
      exact .trans_assoc (Path.congrArg f p) (Path.congrArg f q) (Path.congrArg f r)
  | symm_trans_congr p q =>
      exact .symm_trans_congr (Path.congrArg f p) (Path.congrArg f q)
  | trans_symm_cancel p q =>
      exact .trans_symm_cancel (Path.congrArg f p) (Path.congrArg f q)
  | symm_trans_cancel p q =>
      exact .symm_trans_cancel (Path.congrArg f p) (Path.congrArg f q)
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr_left q _ ih => exact .trans_congr_left (Path.congrArg f q) ih
  | trans_congr_right p _ ih => exact .trans_congr_right (Path.congrArg f p) ih

/-- Rewrite equivalence is preserved by function congruence `μ_f` (`main.tex:294`). -/
theorem rwEq_congrArg {A : Type u} {B : Type v} (f : A → B) {a b : A} {p q : Path a b}
    (h : RwEq p q) : RwEq (Path.congrArg f p) (Path.congrArg f q) := by
  induction h with
  | rel _ _ hs => exact rwEq_of_step (hs.congrArg f)
  | refl _ => exact rwEq_refl _
  | symm _ _ _ ih => exact rwEq_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact rwEq_trans ih₁ ih₂

/-- Rewrite equivalence is preserved by application congruence `ν` (`main.tex:294`). -/
theorem rwEq_app {A : Type u} {B : Type v} {f g : A → B} {p q : Path f g}
    (h : RwEq p q) (x : A) : RwEq (p.app x) (q.app x) :=
  rwEq_congrArg (fun k : A → B ↦ k x) h

/-- Every 8-rule `BasicStep` is a `Step`. -/
theorem BasicStep.toStep {A : Type u} {a b : A} {p q : Path a b} (h : BasicStep p q) :
    Step p q := by
  induction h with
  | symm_refl a => exact .symm_refl a
  | symm_symm p => exact .symm_symm p
  | trans_symm p => exact .trans_symm p
  | symm_trans p => exact .symm_trans p
  | trans_refl_right p => exact .trans_refl_right p
  | trans_refl_left p => exact .trans_refl_left p
  | trans_assoc p q r => exact .trans_assoc p q r
  | symm_trans_congr p q => exact .symm_trans_congr p q
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr_left q _ ih => exact .trans_congr_left q ih
  | trans_congr_right p _ ih => exact .trans_congr_right p ih

private theorem eqvGen_basicStep_symm_congr {A : Type u} {a b : A} {p q : Path a b}
    (h : Relation.EqvGen BasicStep p q) : Relation.EqvGen BasicStep (.symm p) (.symm q) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (.symm_congr hs)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem eqvGen_basicStep_trans_congr_left {A : Type u} {a b c : A}
    {p₁ p₂ : Path a b} (q : Path b c) (h : Relation.EqvGen BasicStep p₁ p₂) :
    Relation.EqvGen BasicStep (.trans p₁ q) (.trans p₂ q) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (.trans_congr_left q hs)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem eqvGen_basicStep_trans_congr_right {A : Type u} {a b c : A}
    (p : Path a b) {q₁ q₂ : Path b c} (h : Relation.EqvGen BasicStep q₁ q₂) :
    Relation.EqvGen BasicStep (.trans p q₁) (.trans p q₂) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (.trans_congr_right p hs)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem step_to_eqvGen_basicStep {A : Type u} {a b : A} {p q : Path a b}
    (hs : Step p q) : Relation.EqvGen BasicStep p q := by
  induction hs with
  | symm_refl a' => exact .rel _ _ (.symm_refl a')
  | symm_symm p' => exact .rel _ _ (.symm_symm p')
  | trans_symm p' => exact .rel _ _ (.trans_symm p')
  | symm_trans p' => exact .rel _ _ (.symm_trans p')
  | trans_refl_right p' => exact .rel _ _ (.trans_refl_right p')
  | trans_refl_left p' => exact .rel _ _ (.trans_refl_left p')
  | trans_assoc p' q' r' => exact .rel _ _ (.trans_assoc p' q' r')
  | symm_trans_congr p' q' => exact .rel _ _ (.symm_trans_congr p' q')
  | trans_symm_cancel p' q' =>
    refine .trans _ _ _ (.symm _ _ (.rel _ _ (.trans_assoc p' (.symm p') q'))) ?_
    refine .trans _ _ _ (.rel _ _ (.trans_congr_left q' (.trans_symm p'))) ?_
    exact .rel _ _ (.trans_refl_left q')
  | symm_trans_cancel p' q' =>
    refine .trans _ _ _ (.symm _ _ (.rel _ _ (.trans_assoc (.symm p') p' q'))) ?_
    refine .trans _ _ _ (.rel _ _ (.trans_congr_left q' (.symm_trans p'))) ?_
    exact .rel _ _ (.trans_refl_left q')
  | symm_congr _ ih => exact eqvGen_basicStep_symm_congr ih
  | trans_congr_left q' _ ih => exact eqvGen_basicStep_trans_congr_left q' ih
  | trans_congr_right p' _ ih => exact eqvGen_basicStep_trans_congr_right p' ih

/-- Equivalence closure of the 10-rule convergent `Step` relation coincides identically with the
equivalence closure of the 8-rule `BasicStep` fragment (`main.tex:210-237`). -/
theorem rwEq_iff_eqvGen_basicStep {A : Type u} {a b : A} {p q : Path a b} :
    RwEq p q ↔ Relation.EqvGen BasicStep p q := by
  constructor
  · intro h
    induction h with
    | rel _ _ hs => exact step_to_eqvGen_basicStep hs
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    exact Relation.EqvGen.mono (fun _ _ hs ↦ hs.toStep) _ _ h

/-! ### Section 3.5: Free-Group Semantics and Canonical Normal Form `‖p‖` -/

namespace Path

/-- Free-group evaluation of a computational path into `FreeGroup String`. -/
@[expose]
def eval {A : Type u} : {a b : A} → Path a b → FreeGroup String
  | _, _, .atom l _ => FreeGroup.of l
  | _, _, .refl _ => 1
  | _, _, .symm p => (eval p)⁻¹
  | _, _, .trans p q => eval p * eval q

@[simp]
theorem eval_atom {A : Type u} {a b : A} (l : String) (h : a = b) :
    (Path.atom l h).eval = FreeGroup.of l :=
  rfl

@[simp]
theorem eval_refl {A : Type u} (a : A) : (Path.refl a).eval = 1 :=
  rfl

@[simp]
theorem eval_symm {A : Type u} {a b : A} (p : Path a b) : p.symm.eval = p.eval⁻¹ :=
  rfl

@[simp]
theorem eval_trans {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
    (Path.trans p q).eval = p.eval * q.eval :=
  rfl

/-- Convert a signed rule label `(l, b)` into an atomic loop at `a`. -/
@[expose]
def ofLit {A : Type u} (a : A) : String × Bool → Path a a
  | (l, true) => .atom l rfl
  | (l, false) => .symm (.atom l rfl)

/-- Convert a word of signed labels into a right-associated loop at `a`. -/
@[expose]
def ofWordLoop {A : Type u} (a : A) : List (String × Bool) → Path a a
  | [] => .refl a
  | [x] => ofLit a x
  | x :: y :: xs => .trans (ofLit a x) (ofWordLoop a (y :: xs))

/-- Transport a right-associated word loop along `h : a = b`. -/
@[expose]
def ofWord {A : Type u} {a b : A} (h : a = b) (w : List (String × Bool)) : Path a b :=
  h ▸ ofWordLoop a w

/-- Canonical normal form `‖p‖` of a computational path `p : Path a b`
(`main.tex:538-541`, Definition `def:normal-form`). -/
@[expose]
def nf {A : Type u} {a b : A} (p : Path a b) : Path a b :=
  ofWord p.toEq p.eval.toWord

theorem eval_ofLit {A : Type u} (a : A) (x : String × Bool) :
    (ofLit a x).eval = FreeGroup.mk [x] := by
  rcases x with ⟨l, _ | _⟩ <;> rfl

theorem eval_ofWordLoop {A : Type u} (a : A) (w : List (String × Bool)) :
    (ofWordLoop a w).eval = FreeGroup.mk w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact eval_ofLit a x
    | cons y ys =>
      simp only [ofWordLoop, eval_trans, eval_ofLit, ih]
      rfl

theorem eval_ofWord {A : Type u} {a b : A} (h : a = b) (w : List (String × Bool)) :
    (ofWord h w).eval = FreeGroup.mk w := by
  cases h
  exact eval_ofWordLoop a w

@[simp]
theorem eval_nf {A : Type u} {a b : A} (p : Path a b) : p.nf.eval = p.eval := by
  rw [nf, eval_ofWord, FreeGroup.mk_toWord]

@[simp]
theorem nf_idempotent {A : Type u} {a b : A} (p : Path a b) : p.nf.nf = p.nf := by
  simp only [nf, eval_ofWord, FreeGroup.mk_toWord]

end Path

/-- Single rewrite steps preserve `Path.eval`. -/
theorem step_eval_eq {A : Type u} {a b : A} {p q : Path a b} (h : Step p q) :
    p.eval = q.eval := by
  induction h with
  | symm_refl _ => simp
  | symm_symm _ => simp
  | trans_symm _ => simp
  | symm_trans _ => simp
  | trans_refl_right _ => simp
  | trans_refl_left _ => simp
  | trans_assoc _ _ _ => simp [mul_assoc]
  | symm_trans_congr _ _ => simp [mul_inv_rev]
  | trans_symm_cancel _ _ => simp
  | symm_trans_cancel _ _ => simp
  | symm_congr _ ih => simp [ih]
  | trans_congr_left _ _ ih => simp [ih]
  | trans_congr_right _ _ ih => simp [ih]

/-- Multi-step rewrites preserve `Path.eval`. -/
theorem rw_eval_eq {A : Type u} {a b : A} {p q : Path a b} (h : Rw p q) :
    p.eval = q.eval := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (step_eval_eq hs)

/-- Rewrite equivalence preserves `Path.eval`. -/
theorem rwEq_eval_eq {A : Type u} {a b : A} {p q : Path a b} (h : RwEq p q) :
    p.eval = q.eval := by
  induction h with
  | rel _ _ hs => exact step_eval_eq hs
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Rewrite-equivalent paths share identical normal forms (`main.tex:543-546`,
Lemma `lem:nf-equiv`). -/
theorem nf_eq_of_rwEq {A : Type u} {a b : A} {p q : Path a b} (h : RwEq p q) :
    p.nf = q.nf := by
  simp only [Path.nf, rwEq_eval_eq h]

/-! ### Explicit Forward Rewrite Chains and the Normalization Algorithm (`main.tex:561-572`) -/

/-- Explicit forward rewrite chain `p = r_0 ⇝ r_1 ⇝ ... ⇝ r_k = q` witnessing `Rw p q`
(`main.tex:565`, Definition `def:normalizing-deriv`). -/
inductive RwChain {A : Type u} {a b : A} : Path a b → Path a b → Type u where
  /-- Empty zero-step chain from `p` to `p`. -/
  | refl (p : Path a b) : RwChain p p
  /-- Prepend a single forward step `p ⇝ q` to a chain `q ⇝* r`. -/
  | head {p q r : Path a b} (s : Step p q) (rest : RwChain q r) : RwChain p r

namespace RwChain

/-- Single-step forward rewrite chain. -/
@[expose]
def single {A : Type u} {a b : A} {p q : Path a b} (s : Step p q) : RwChain p q :=
  .head s (.refl q)

/-- Concatenation of forward rewrite chains. -/
@[expose]
def trans {A : Type u} {a b : A} {p q r : Path a b} :
    RwChain p q → RwChain q r → RwChain p r
  | .refl _, c₂ => c₂
  | .head s rest, c₂ => .head s (rest.trans c₂)

/-- Lift a forward rewrite chain under `Path.symm`. -/
@[expose]
def symmCongr {A : Type u} {a b : A} {p q : Path a b} :
    RwChain p q → RwChain (.symm p) (.symm q)
  | .refl p => .refl (.symm p)
  | .head s rest => .head (.symm_congr s) rest.symmCongr

/-- Lift a forward rewrite chain on the left argument of `Path.trans`. -/
@[expose]
def transCongrLeft {A : Type u} {a b c : A} {p₁ p₂ : Path a b} (q : Path b c) :
    RwChain p₁ p₂ → RwChain (.trans p₁ q) (.trans p₂ q)
  | .refl p => .refl (.trans p q)
  | .head s rest => .head (.trans_congr_left q s) (rest.transCongrLeft q)

/-- Lift a forward rewrite chain on the right argument of `Path.trans`. -/
@[expose]
def transCongrRight {A : Type u} {a b c : A} (p : Path a b) {q₁ q₂ : Path b c} :
    RwChain q₁ q₂ → RwChain (.trans p q₁) (.trans p q₂)
  | .refl q => .refl (.trans p q)
  | .head s rest => .head (.trans_congr_right p s) (rest.transCongrRight p)

/-- Forgetful map from a forward rewrite chain to the propositional rewrite closure `Rw`. -/
theorem toRw {A : Type u} {a b : A} {p q : Path a b} (c : RwChain p q) : Rw p q := by
  induction c with
  | refl _ => exact .refl
  | head s _ ih => exact Relation.ReflTransGen.head s ih

end RwChain

/-- One-step cons reduction on a reduced word, matching `FreeGroup.reduce.cons`. -/
private def consReduced (x : String × Bool) : List (String × Bool) → List (String × Bool)
  | [] => [x]
  | hd :: tl => if x.1 = hd.1 ∧ x.2 = !hd.2 then tl else x :: hd :: tl

private theorem reduce_cons_of_reduced (x : String × Bool) {w : List (String × Bool)}
    (hw : FreeGroup.reduce w = w) :
    FreeGroup.reduce (x :: w) = consReduced x w := by
  rw [FreeGroup.reduce.cons, hw]
  cases w <;> rfl

/-- Forward rewrite chain prepending a literal `x` to a word loop `w`, reducing at the head. -/
private def consWordLoopChain {A : Type u} (a : A) (x : String × Bool) :
    (w : List (String × Bool)) →
    RwChain (.trans (Path.ofLit a x) (Path.ofWordLoop a w))
      (Path.ofWordLoop a (consReduced x w))
  | [] => .single (.trans_refl_right (Path.ofLit a x))
  | [hd] => by
    dsimp only [consReduced]
    split_ifs with h
    · rcases x with ⟨lx, bx⟩
      rcases hd with ⟨lh, bh⟩
      dsimp only at h
      rcases h with ⟨rfl, rfl⟩
      cases bh
      · exact .single (.trans_symm (.atom lx rfl))
      · exact .single (.symm_trans (.atom lx rfl))
    · exact .refl _
  | hd :: z :: zs => by
    dsimp only [consReduced]
    split_ifs with h
    · rcases x with ⟨lx, bx⟩
      rcases hd with ⟨lh, bh⟩
      dsimp only at h
      rcases h with ⟨rfl, rfl⟩
      cases bh
      · exact .single (.trans_symm_cancel (.atom lx rfl) (Path.ofWordLoop a (z :: zs)))
      · exact .single (.symm_trans_cancel (.atom lx rfl) (Path.ofWordLoop a (z :: zs)))
    · exact .refl _

private theorem consWordLoopChain_of_not_cancel
    (x hd : String × Bool) (tl : List (String × Bool))
    (h : ¬ (x.1 = hd.1 ∧ x.2 = !hd.2)) :
    consReduced x (hd :: tl) = x :: hd :: tl := by
  simp [consReduced, h]

/-- Forward rewrite chain reducing the concatenation of two word loops `w₁, w₂` (with `w₂`
already reduced) into `ofWordLoop a (FreeGroup.reduce (w₁ ++ w₂))`. -/
private def mulWordLoopChain {A : Type u} (a : A) :
    (w₁ w₂ : List (String × Bool)) → (hw₂ : FreeGroup.reduce w₂ = w₂) →
    RwChain (.trans (Path.ofWordLoop a w₁) (Path.ofWordLoop a w₂))
      (Path.ofWordLoop a (FreeGroup.reduce (w₁ ++ w₂)))
  | [], w₂, hw₂ => by
    rw [List.nil_append, hw₂]
    exact .single (.trans_refl_left (Path.ofWordLoop a w₂))
  | [x], w₂, hw₂ => by
    change RwChain (.trans (Path.ofLit a x) (Path.ofWordLoop a w₂))
      (Path.ofWordLoop a (FreeGroup.reduce (x :: w₂)))
    rw [reduce_cons_of_reduced x hw₂]
    exact consWordLoopChain a x w₂
  | x :: y :: xs, w₂, hw₂ => by
    change RwChain
      (.trans (.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs))) (Path.ofWordLoop a w₂))
      (Path.ofWordLoop a (FreeGroup.reduce (x :: ((y :: xs) ++ w₂))))
    have step1 :
        RwChain
          (.trans (.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs))) (Path.ofWordLoop a w₂))
          (.trans (Path.ofLit a x)
            (.trans (Path.ofWordLoop a (y :: xs)) (Path.ofWordLoop a w₂))) :=
      .single (.trans_assoc (Path.ofLit a x) (Path.ofWordLoop a (y :: xs)) (Path.ofWordLoop a w₂))
    have ih := mulWordLoopChain a (y :: xs) w₂ hw₂
    have step2 := ih.transCongrRight (Path.ofLit a x)
    have hred : FreeGroup.reduce (FreeGroup.reduce ((y :: xs) ++ w₂)) =
        FreeGroup.reduce ((y :: xs) ++ w₂) :=
      FreeGroup.reduce.idem
    have hEq : FreeGroup.reduce (x :: ((y :: xs) ++ w₂)) =
        consReduced x (FreeGroup.reduce ((y :: xs) ++ w₂)) := by
      rw [← FreeGroup.reduce_cons_reduce, reduce_cons_of_reduced x hred]
    rw [hEq]
    exact (step1.trans step2).trans (consWordLoopChain a x (FreeGroup.reduce ((y :: xs) ++ w₂)))

/-- Forward rewrite chain reducing `symm (ofLit a x)` to `ofLit a (x.1, !x.2)`. -/
private def invLitChain {A : Type u} (a : A) :
    (x : String × Bool) → RwChain (.symm (Path.ofLit a x)) (Path.ofLit a (x.1, !x.2))
  | (l, true) => .refl (.symm (.atom l rfl))
  | (l, false) => .single (.symm_symm (.atom l rfl))

private theorem invRev_cons_eq (x : String × Bool) (xs : List (String × Bool)) :
    FreeGroup.invRev (x :: xs) = FreeGroup.invRev xs ++ [(x.1, !x.2)] := by
  simp [FreeGroup.invRev]

/-- Forward rewrite chain reducing `symm (ofWordLoop a w)` to `ofWordLoop a (invRev w)` when
`w` is already reduced (`FreeGroup.reduce w = w`). -/
private def invWordLoopChain {A : Type u} (a : A) :
    (w : List (String × Bool)) → (hw : FreeGroup.reduce w = w) →
    RwChain (.symm (Path.ofWordLoop a w)) (Path.ofWordLoop a (FreeGroup.invRev w))
  | [], _ => .single (.symm_refl a)
  | [x], _ => invLitChain a x
  | x :: y :: xs, hw => by
    have htail : FreeGroup.reduce (y :: xs) = y :: xs := by
      have hIsRed : FreeGroup.IsReduced (x :: y :: xs) :=
        FreeGroup.isReduced_iff_reduce_eq.mpr hw
      have hSub : FreeGroup.IsReduced (y :: xs) := List.IsChain.tail hIsRed
      exact FreeGroup.isReduced_iff_reduce_eq.mp hSub
    have hInvRed : FreeGroup.reduce (FreeGroup.invRev (x :: y :: xs)) =
        FreeGroup.invRev (x :: y :: xs) := by
      rw [FreeGroup.reduce_invRev, hw]
    have hInvEq : FreeGroup.invRev (x :: y :: xs) =
        FreeGroup.reduce (FreeGroup.invRev (y :: xs) ++ [(x.1, !x.2)]) := by
      rw [← invRev_cons_eq x (y :: xs), hInvRed]
    rw [hInvEq]
    have step1 :
        RwChain (.symm (.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs))))
          (.trans (.symm (Path.ofWordLoop a (y :: xs))) (.symm (Path.ofLit a x))) :=
      .single (.symm_trans_congr (Path.ofLit a x) (Path.ofWordLoop a (y :: xs)))
    have ih := invWordLoopChain a (y :: xs) htail
    have step2 := ih.transCongrLeft (.symm (Path.ofLit a x))
    have step3 := (invLitChain a x).transCongrRight (Path.ofWordLoop a (FreeGroup.invRev (y :: xs)))
    have step4 := mulWordLoopChain a (FreeGroup.invRev (y :: xs)) [(x.1, !x.2)] rfl
    exact ((step1.trans step2).trans step3).trans step4

private def mulWordChain {A : Type u} :
    {a b c : A} → (h₁ : a = b) → (h₂ : b = c) →
    (w₁ w₂ : List (String × Bool)) → (hw₂ : FreeGroup.reduce w₂ = w₂) →
    RwChain (.trans (Path.ofWord h₁ w₁) (Path.ofWord h₂ w₂))
      (Path.ofWord (h₁.trans h₂) (FreeGroup.reduce (w₁ ++ w₂)))
  | a, _, _, rfl, rfl, w₁, w₂, hw₂ => mulWordLoopChain a w₁ w₂ hw₂

private def invWordChain {A : Type u} :
    {a b : A} → (h : a = b) →
    (w : List (String × Bool)) → (hw : FreeGroup.reduce w = w) →
    RwChain (.symm (Path.ofWord h w)) (Path.ofWord h.symm (FreeGroup.invRev w))
  | a, _, rfl, w, hw => invWordLoopChain a w hw

/-- Explicit normalizing forward rewrite chain `p ⇝* ‖p‖` (`main.tex:561-572`,
Definition `def:normalizing-deriv`). -/
def normalizingChain {A : Type u} : {a b : A} → (p : Path a b) → RwChain p p.nf
  | a, _, .atom l rfl => by
    change RwChain (.atom l rfl) (Path.ofWordLoop a (FreeGroup.of l).toWord)
    rw [FreeGroup.toWord_of]
    exact .refl _
  | a, _, .refl _ => by
    change RwChain (.refl a) (Path.ofWordLoop a (1 : FreeGroup String).toWord)
    rw [FreeGroup.toWord_one]
    exact .refl _
  | a, b, .symm p => by
    have step1 : RwChain (.symm p) (.symm p.nf) := (normalizingChain p).symmCongr
    have step2 : RwChain (.symm p.nf)
        (Path.ofWord p.toEq.symm (FreeGroup.invRev p.eval.toWord)) :=
      invWordChain p.toEq p.eval.toWord (FreeGroup.reduce_toWord p.eval)
    have hnf : (Path.symm p).nf = Path.ofWord p.toEq.symm (FreeGroup.invRev p.eval.toWord) := by
      simp only [Path.nf, Path.eval_symm, FreeGroup.toWord_inv]
    rw [hnf]
    exact step1.trans step2
  | a, c, .trans p q => by
    have step1 : RwChain (.trans p q) (.trans p.nf q) :=
      (normalizingChain p).transCongrLeft q
    have step2 : RwChain (.trans p.nf q) (.trans p.nf q.nf) :=
      (normalizingChain q).transCongrRight p.nf
    have step3 : RwChain (.trans p.nf q.nf)
        (Path.ofWord (p.toEq.trans q.toEq) (FreeGroup.reduce (p.eval.toWord ++ q.eval.toWord))) :=
      mulWordChain p.toEq q.toEq p.eval.toWord q.eval.toWord (FreeGroup.reduce_toWord q.eval)
    have hnf : (Path.trans p q).nf =
        Path.ofWord (p.toEq.trans q.toEq) (FreeGroup.reduce (p.eval.toWord ++ q.eval.toWord)) := by
      simp only [Path.nf, Path.eval_trans, FreeGroup.toWord_mul]
    rw [hnf]
    exact (step1.trans step2).trans step3

/-- Every computational path reduces in finitely many forward steps to its normal form `‖p‖`. -/
theorem rw_nf {A : Type u} {a b : A} (p : Path a b) : Rw p p.nf :=
  (normalizingChain p).toRw

/-- Every computational path is rewrite-equivalent to its normal form `‖p‖`. -/
theorem rwEq_nf {A : Type u} {a b : A} (p : Path a b) : RwEq p p.nf :=
  rwEq_of_rw (rw_nf p)

/-- Two parallel paths are rewrite-equivalent iff they have the same free-group evaluation. -/
theorem rwEq_iff_eval_eq {A : Type u} {a b : A} {p q : Path a b} :
    RwEq p q ↔ p.eval = q.eval := by
  constructor
  · exact rwEq_eval_eq
  · intro h
    have hnf : p.nf = q.nf := by simp only [Path.nf, h]
    exact rwEq_trans (rwEq_nf p) (hnf ▸ rwEq_symm (rwEq_nf q))

/-- Two parallel paths are rewrite-equivalent iff their normal forms coincide
(`main.tex:543-546`, strengthening Lemma `lem:nf-equiv` to a biconditional). -/
theorem rwEq_iff_nf_eq {A : Type u} {a b : A} {p q : Path a b} :
    RwEq p q ↔ p.nf = q.nf := by
  constructor
  · exact nf_eq_of_rwEq
  · intro h
    exact rwEq_trans (rwEq_nf p) (h ▸ rwEq_symm (rwEq_nf q))

/-! ### Irreducibility of Normal Forms, Termination, Confluence, and Convergence -/

private theorem normal_ofLit {A : Type u} (a : A) (x : String × Bool) :
    Relation.Normal (@Step A a a) (Path.ofLit a x) := by
  rintro ⟨q, h⟩
  rcases x with ⟨l, _ | _⟩
  · cases h with
    | symm_congr h' => cases h'
  · cases h

private theorem ofLit_ne_refl {A : Type u} (a : A) (x : String × Bool) :
    Path.ofLit a x ≠ .refl a := by
  rcases x with ⟨l, _ | _⟩ <;> intro h <;> cases h

private theorem ofLit_ne_trans {A : Type u} (a : A) (x : String × Bool)
    {c : A} (p : Path a c) (q : Path c a) :
    Path.ofLit a x ≠ .trans p q := by
  rcases x with ⟨l, _ | _⟩ <;> intro h <;> cases h

private theorem ofWordLoop_ne_refl {A : Type u} (a : A) (y : String × Bool)
    (ys : List (String × Bool)) :
    Path.ofWordLoop a (y :: ys) ≠ .refl a := by
  cases ys with
  | nil => exact ofLit_ne_refl a y
  | cons z zs => intro h; cases h

private theorem ofLit_eq_symm_ofLit_iff {A : Type u} (a : A) (x y : String × Bool) :
    Path.ofLit a y = .symm (Path.ofLit a x) ↔ x.1 = y.1 ∧ x.2 = true ∧ y.2 = false := by
  rcases x with ⟨lx, bx⟩
  rcases y with ⟨ly, by_⟩
  cases bx <;> cases by_ <;> simp [Path.ofLit, eq_comm]

private theorem ofLit_eq_symm_ofLit_rev_iff {A : Type u} (a : A) (x y : String × Bool) :
    Path.ofLit a x = .symm (Path.ofLit a y) ↔ x.1 = y.1 ∧ x.2 = false ∧ y.2 = true := by
  rcases x with ⟨lx, bx⟩
  rcases y with ⟨ly, by_⟩
  cases bx <;> cases by_ <;> simp [Path.ofLit, eq_comm]

private theorem not_cancel_of_isReduced_cons {x y : String × Bool} {xs : List (String × Bool)}
    (hw : FreeGroup.IsReduced (x :: y :: xs)) : ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
  rintro ⟨h1, h2⟩
  have hrel : x.2 = y.2 := List.IsChain.rel hw h1
  cases y.2 <;> simp_all

/-- Every reduced word loop is strictly irreducible under `Step`. -/
theorem normal_ofWordLoop {A : Type u} (a : A) :
    (w : List (String × Bool)) → FreeGroup.IsReduced w →
    Relation.Normal (@Step A a a) (Path.ofWordLoop a w)
  | [], _ => by
    rintro ⟨q, h⟩
    cases h
  | [x], _ => normal_ofLit a x
  | x :: y :: xs, hw => by
    rintro ⟨q, h⟩
    have hxy := not_cancel_of_isReduced_cons hw
    have htail : FreeGroup.IsReduced (y :: xs) := List.IsChain.tail hw
    change Step (.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs))) q at h
    generalize hlhs : Path.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs)) = lhs at h
    cases h with
    | symm_refl => cases hlhs
    | symm_symm => cases hlhs
    | symm_trans_congr => cases hlhs
    | symm_congr => cases hlhs
    | trans_symm p' =>
      injection hlhs with _ hb _ hL hR
      subst hb
      have hp : p' = Path.ofLit a x := (eq_of_heq hL).symm
      have hR' : Path.ofWordLoop a (y :: xs) = .symm (Path.ofLit a x) :=
        (eq_of_heq hR).trans (by rw [hp])
      cases xs with
      | nil =>
        rcases (ofLit_eq_symm_ofLit_iff a x y).mp hR' with ⟨h1, h2, h3⟩
        exact hxy ⟨h1, by simp [h2, h3]⟩
      | cons z zs => cases hR'
    | symm_trans p' =>
      injection hlhs with _ hb _ hL hR
      subst hb
      have hL' : Path.ofLit a x = .symm p' := eq_of_heq hL
      have hR' : Path.ofWordLoop a (y :: xs) = p' := eq_of_heq hR
      cases xs with
      | nil =>
        have hEq : Path.ofLit a x = .symm (Path.ofLit a y) := hL'.trans (by rw [← hR']; rfl)
        rcases (ofLit_eq_symm_ofLit_rev_iff a x y).mp hEq with ⟨h1, h2, h3⟩
        exact hxy ⟨h1, by simp [h2, h3]⟩
      | cons z zs =>
        have hEq : Path.ofLit a x = .symm (.trans (Path.ofLit a y) (Path.ofWordLoop a (z :: zs))) :=
          hL'.trans (by rw [← hR']; rfl)
        rcases x with ⟨lx, _ | _⟩ <;> cases hEq
    | trans_refl_right p' =>
      injection hlhs with _ _ _ _ hR
      exact ofWordLoop_ne_refl a y xs hR
    | trans_refl_left p' =>
      injection hlhs with _ _ _ hL _
      exact ofLit_ne_refl a x hL
    | trans_assoc p' q' r' =>
      injection hlhs with _ hb _ hL _
      subst hb
      exact ofLit_ne_trans a x p' q' (eq_of_heq hL)
    | trans_symm_cancel p' =>
      injection hlhs with _ hb _ hL hR
      subst hb
      have hp : p' = Path.ofLit a x := (eq_of_heq hL).symm
      have hR' : Path.ofWordLoop a (y :: xs) = .trans (.symm (Path.ofLit a x)) q :=
        (eq_of_heq hR).trans (by rw [hp])
      cases xs with
      | nil => exact ofLit_ne_trans a y _ _ hR'
      | cons z zs =>
        injection hR' with _ _ _ hRL _
        rcases (ofLit_eq_symm_ofLit_iff a x y).mp hRL with ⟨h1, h2, h3⟩
        exact hxy ⟨h1, by simp [h2, h3]⟩
    | symm_trans_cancel p' =>
      injection hlhs with _ hb _ hL hR
      subst hb
      have hL' : Path.ofLit a x = .symm p' := eq_of_heq hL
      have hR' : Path.ofWordLoop a (y :: xs) = .trans p' q := eq_of_heq hR
      cases xs with
      | nil => exact ofLit_ne_trans a y _ _ hR'
      | cons z zs =>
        injection hR' with _ _ _ hRL _
        have hEq : Path.ofLit a x = .symm (Path.ofLit a y) := hL'.trans (by rw [hRL])
        rcases (ofLit_eq_symm_ofLit_rev_iff a x y).mp hEq with ⟨h1, h2, h3⟩
        exact hxy ⟨h1, by simp [h2, h3]⟩
    | trans_congr_left q' hs =>
      injection hlhs with _ hb _ hL _
      subst hb
      have hEq : Path.ofLit a x = _ := eq_of_heq hL
      exact normal_ofLit a x ⟨_, hEq ▸ hs⟩
    | trans_congr_right p' hs =>
      injection hlhs with _ hb _ _ hR
      subst hb
      have hEq : Path.ofWordLoop a (y :: xs) = _ := eq_of_heq hR
      exact normal_ofWordLoop a (y :: xs) htail ⟨_, hEq ▸ hs⟩

/-- Every path's normal form `‖p‖` is irreducible (`Relation.Normal Step p.nf`). -/
theorem nf_normal {A : Type u} {a b : A} (p : Path a b) :
    Relation.Normal (@Step A a b) p.nf := by
  have h := p.toEq
  revert p
  cases h
  intro p
  exact normal_ofWordLoop a p.eval.toWord FreeGroup.isReduced_toWord

/-- Any path already in normal form equals its canonical normal form `‖p‖`. -/
theorem eq_nf_of_normal {A : Type u} {a b : A} {p : Path a b}
    (hp : Relation.Normal (@Step A a b) p) : p = p.nf :=
  Relation.Normal.reflTransGen_eq hp (rw_nf p)

/-- Weight measure strictly decreasing along every `Step` rule (`w(atom) = w(refl) = 2`,
`w(symm p) = 2 ^ w(p)`, `w(trans p q) = 2 * w(p) + w(q)`). -/
@[expose]
def Path.weight {A : Type u} : {a b : A} → Path a b → ℕ
  | _, _, .atom _ _ => 2
  | _, _, .refl _ => 2
  | _, _, .symm p => 2 ^ p.weight
  | _, _, .trans p q => 2 * p.weight + q.weight

private theorem two_le_weight {A : Type u} : {a b : A} → (p : Path a b) → 2 ≤ p.weight
  | _, _, .atom _ _ => le_rfl
  | _, _, .refl _ => le_rfl
  | _, _, .symm p => by
    have hp := two_le_weight p
    have h4 : 2 ^ 2 ≤ 2 ^ p.weight := Nat.pow_le_pow_right (by omega) hp
    exact le_trans (by decide) h4
  | _, _, .trans p q => by
    have hp := two_le_weight p
    have hq := two_le_weight q
    change 2 ≤ 2 * p.weight + q.weight
    omega

private theorem lt_two_pow (n : ℕ) : n < 2 ^ n :=
  Nat.lt_two_pow_self

private theorem symm_trans_weight_lt {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    2 * 2 ^ y + 2 ^ x < 2 ^ (2 * x + y) := by
  have h4x : 4 ≤ 2 ^ x := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hx)
  have h4y : 4 ≤ 2 ^ y := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hy)
  have hpow : 2 ^ (2 * x + y) = 2 ^ x * (2 ^ x * 2 ^ y) := by
    rw [Nat.pow_add, Nat.two_mul, Nat.pow_add, Nat.mul_assoc]
  rw [hpow]
  have h1 : 4 * (2 ^ x * 2 ^ y) ≤ 2 ^ x * (2 ^ x * 2 ^ y) :=
    Nat.mul_le_mul_right (2 ^ x * 2 ^ y) h4x
  have h3 : 2 * 2 ^ y < 2 * (2 ^ x * 2 ^ y) := by
    have : 2 ^ y < 2 ^ x * 2 ^ y := by
      calc 2 ^ y = 1 * 2 ^ y := (Nat.one_mul _).symm
        _ < 2 ^ x * 2 ^ y := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have h4 : 2 ^ x < 2 * (2 ^ x * 2 ^ y) := by
    have : 2 ^ x ≤ 2 ^ x * 2 ^ y := Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

/-- Every single rewrite step strictly decreases `Path.weight`. -/
theorem step_weight_lt {A : Type u} {a b : A} {p q : Path a b} (h : Step p q) :
    q.weight < p.weight := by
  induction h with
  | symm_refl _ =>
    change 2 < 2 ^ 2
    omega
  | symm_symm p =>
    change p.weight < 2 ^ (2 ^ p.weight)
    exact lt_trans (lt_two_pow p.weight) (lt_two_pow (2 ^ p.weight))
  | trans_symm p =>
    have hp := two_le_weight p
    change 2 < 2 * p.weight + 2 ^ p.weight
    have hpow : 1 ≤ 2 ^ p.weight := Nat.one_le_two_pow
    omega
  | symm_trans p =>
    have hp := two_le_weight p
    change 2 < 2 * 2 ^ p.weight + p.weight
    have hpow : 1 ≤ 2 ^ p.weight := Nat.one_le_two_pow
    omega
  | trans_refl_right p =>
    have hp := two_le_weight p
    change p.weight < 2 * p.weight + 2
    omega
  | trans_refl_left p =>
    change p.weight < 2 * 2 + p.weight
    omega
  | trans_assoc p q r =>
    have hp := two_le_weight p
    change 2 * p.weight + (2 * q.weight + r.weight) < 2 * (2 * p.weight + q.weight) + r.weight
    omega
  | symm_trans_congr p q =>
    exact symm_trans_weight_lt (two_le_weight p) (two_le_weight q)
  | trans_symm_cancel p q =>
    have hp := two_le_weight p
    change q.weight < 2 * p.weight + (2 * 2 ^ p.weight + q.weight)
    omega
  | symm_trans_cancel p q =>
    have hp := two_le_weight p
    change q.weight < 2 * 2 ^ p.weight + (2 * p.weight + q.weight)
    omega
  | symm_congr _ ih =>
    exact Nat.pow_lt_pow_right (by omega) ih
  | trans_congr_left q _ ih =>
    change 2 * _ + q.weight < 2 * _ + q.weight
    omega
  | trans_congr_right p _ ih =>
    change 2 * p.weight + _ < 2 * p.weight + _
    omega

/-- The LND_EQ-TRS `Step` relation is terminating (`Relation.Terminating Step`,
`main.tex:551, 611`). -/
theorem step_terminating {A : Type u} (a b : A) :
    Relation.Terminating (@Step A a b) :=
  Subrelation.wf (fun h ↦ step_weight_lt h) (InvImage.wf Path.weight Nat.lt_wfRel.wf)

/-- The LND_EQ-TRS `Step` relation is confluent (`Relation.Confluent Step`,
`main.tex:551, 613`). -/
theorem step_confluent {A : Type u} (a b : A) :
    Relation.Confluent (@Step A a b) := by
  intro p q₁ q₂ h₁ h₂
  refine ⟨p.nf, ?_, ?_⟩
  · have heq : q₁.nf = p.nf := by
      simp only [Path.nf, rw_eval_eq h₁]
    exact heq ▸ rw_nf q₁
  · have heq : q₂.nf = p.nf := by
      simp only [Path.nf, rw_eval_eq h₂]
    exact heq ▸ rw_nf q₂

/-- The LND_EQ-TRS `Step` relation has the Church–Rosser property. -/
theorem step_churchRosser {A : Type u} (a b : A) :
    Relation.ChurchRosser (@Step A a b) :=
  (Relation.confluent_iff_churchRosser (r := @Step A a b)).mp (step_confluent a b)

/-- The LND_EQ-TRS `Step` relation is convergent (both confluent and terminating). -/
theorem step_convergent {A : Type u} (a b : A) :
    Relation.Convergent (@Step A a b) :=
  ⟨step_confluent a b, step_terminating a b⟩

/-- Every computational path reduces to a unique normal form under `Step` (`main.tex:538-552`). -/
theorem unique_normal_form {A : Type u} {a b : A} (p : Path a b) :
    ∃! n : Path a b, Rw p n ∧ Relation.Normal (@Step A a b) n :=
  (step_convergent a b).unique_normal p

private theorem heq_trans_refl_left {A : Type u} {a b : A} {p q r : Path a b}
    (hpq : p = q) (c₁ : RwChain p q) (hc₁ : c₁ ≍ RwChain.refl p) (c₂ : RwChain q r) :
    c₁.trans c₂ ≍ c₂ := by
  subst hpq
  cases eq_of_heq hc₁
  rfl

private theorem heq_transCongrLeft_refl {A : Type u} {a b c : A} {p₁ p₂ : Path a b}
    (q : Path b c) (hp : p₁ = p₂) (ch : RwChain p₁ p₂) (hch : ch ≍ RwChain.refl p₁) :
    ch.transCongrLeft q ≍ RwChain.refl (Path.trans p₁ q) := by
  subst hp
  cases eq_of_heq hch
  rfl

private theorem heq_transCongrRight_refl {A : Type u} {a b c : A} (p : Path a b)
    {q₁ q₂ : Path b c} (hq : q₁ = q₂) (ch : RwChain q₁ q₂) (hch : ch ≍ RwChain.refl q₁) :
    ch.transCongrRight p ≍ RwChain.refl (Path.trans p q₁) := by
  subst hq
  cases eq_of_heq hch
  rfl

private theorem eqMpr_heq {α β : Sort u} (h : α = β) (x : β) : Eq.mpr h x ≍ x := by
  cases h
  exact HEq.rfl

private theorem consWordLoopChain_heq_refl {A : Type u} (a : A)
    (x y : String × Bool) (xs : List (String × Bool))
    (hxy : ¬ (x.1 = y.1 ∧ x.2 = !y.2)) :
    consWordLoopChain a x (y :: xs) ≍ RwChain.refl (Path.ofWordLoop a (x :: y :: xs)) := by
  cases xs with
  | nil =>
    simp only [consWordLoopChain, consReduced, hxy, ↓reduceDIte]
    exact eqMpr_heq _ _
  | cons z zs =>
    simp only [consWordLoopChain, consReduced, hxy, ↓reduceDIte]
    exact eqMpr_heq _ _

private theorem mulWordLoopChain_singleton_heq_refl {A : Type u} (a : A)
    (x y : String × Bool) (xs : List (String × Bool))
    (hxy : ¬ (x.1 = y.1 ∧ x.2 = !y.2)) (hred_t : FreeGroup.reduce (y :: xs) = y :: xs) :
    mulWordLoopChain a [x] (y :: xs) hred_t ≍
      RwChain.refl (Path.ofWordLoop a (x :: y :: xs)) := by
  dsimp only [mulWordLoopChain]
  exact HEq.trans (eqMpr_heq _ _) (consWordLoopChain_heq_refl a x y xs hxy)

private theorem normalizingChain_ofLit_heq {A : Type u} (a : A) (x : String × Bool) :
    normalizingChain (Path.ofLit a x) ≍ RwChain.refl (Path.ofLit a x) := by
  rcases x with ⟨l, _ | _⟩
  · exact HEq.rfl
  · exact HEq.rfl

private theorem mulWordChain_heq {A : Type u} {a : A}
    (w₁ w₂ : List (String × Bool)) (hw₂ : FreeGroup.reduce w₂ = w₂)
    {w₁' w₂' : List (String × Bool)} (h₁ : w₁ = w₁') (h₂ : w₂ = w₂')
    (hw₂' : FreeGroup.reduce w₂' = w₂') :
    mulWordChain (rfl : a = a) (rfl : a = a) w₁ w₂ hw₂ ≍
      mulWordLoopChain a w₁' w₂' hw₂' := by
  subst h₁
  subst h₂
  exact HEq.rfl

private theorem eq_of_heq_eqRec {α : Type u} {P : α → Type v} {x y : α}
    (h : x = y) {u : P y} {v : P x} (hv : u ≍ v) : u = h ▸ v := by
  cases h
  exact eq_of_heq hv

/-- If `w` is reduced, `normalizingChain (ofWordLoop a w)` is `HEq` to `RwChain.refl`. -/
private theorem normalizingChain_ofWordLoop_heq {A : Type u} (a : A) :
    (w : List (String × Bool)) → (hw : FreeGroup.IsReduced w) →
    normalizingChain (Path.ofWordLoop a w) ≍ RwChain.refl (Path.ofWordLoop a w)
  | [], _ => HEq.rfl
  | [x], _ => normalizingChain_ofLit_heq a x
  | x :: y :: xs, hw => by
    have hxy := not_cancel_of_isReduced_cons hw
    have htail : FreeGroup.IsReduced (y :: xs) := List.IsChain.tail hw
    have ih := normalizingChain_ofWordLoop_heq a (y :: xs) htail
    have hred_t : FreeGroup.reduce (y :: xs) = y :: xs :=
      FreeGroup.isReduced_iff_reduce_eq.mp htail
    have hnf_l : Path.ofLit a x = (Path.ofLit a x).nf := by
      simp only [Path.nf, Path.eval_ofLit, FreeGroup.toWord_mk,
        FreeGroup.reduce_singleton, Path.ofWord, Path.ofWordLoop]
    have hnf_t : Path.ofWordLoop a (y :: xs) = (Path.ofWordLoop a (y :: xs)).nf := by
      simp only [Path.nf, Path.eval_ofWordLoop, FreeGroup.toWord_mk, hred_t, Path.ofWord]
    have hstep1 :
        (normalizingChain (Path.ofLit a x)).transCongrLeft (Path.ofWordLoop a (y :: xs)) ≍
          RwChain.refl (Path.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs))) :=
      heq_transCongrLeft_refl _ hnf_l _ (normalizingChain_ofLit_heq a x)
    have hstep2 :
        (normalizingChain (Path.ofWordLoop a (y :: xs))).transCongrRight (Path.ofLit a x).nf ≍
          RwChain.refl (Path.trans (Path.ofLit a x).nf (Path.ofWordLoop a (y :: xs))) :=
      heq_transCongrRight_refl _ hnf_t _ ih
    have hw1 : (Path.ofLit a x).eval.toWord = [x] := by
      rw [Path.eval_ofLit, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
    have hw2 : (Path.ofWordLoop a (y :: xs)).eval.toWord = y :: xs := by
      rw [Path.eval_ofWordLoop, FreeGroup.toWord_mk, hred_t]
    have hmul_heq :
        mulWordChain (Path.ofLit a x).toEq (Path.ofWordLoop a (y :: xs)).toEq
          (Path.ofLit a x).eval.toWord (Path.ofWordLoop a (y :: xs)).eval.toWord
          (FreeGroup.reduce_toWord _) ≍
          RwChain.refl (Path.ofWordLoop a (x :: y :: xs)) :=
      HEq.trans (mulWordChain_heq _ _ _ hw1 hw2 hred_t)
        (mulWordLoopChain_singleton_heq_refl a x y xs hxy hred_t)
    dsimp only [Path.ofWordLoop, normalizingChain]
    have hcomb1 :
        ((normalizingChain (Path.ofLit a x)).transCongrLeft (Path.ofWordLoop a (y :: xs))).trans
          ((normalizingChain (Path.ofWordLoop a (y :: xs))).transCongrRight (Path.ofLit a x).nf) ≍
          RwChain.refl (Path.trans (Path.ofLit a x).nf (Path.ofWordLoop a (y :: xs))) := by
      have ht1 := heq_trans_refl_left
        (_root_.congrArg (fun p ↦ Path.trans p (Path.ofWordLoop a (y :: xs))) hnf_l)
        ((normalizingChain (Path.ofLit a x)).transCongrLeft (Path.ofWordLoop a (y :: xs)))
        hstep1
        ((normalizingChain (Path.ofWordLoop a (y :: xs))).transCongrRight (Path.ofLit a x).nf)
      exact HEq.trans ht1 hstep2
    have hcomb2 :
        (((normalizingChain (Path.ofLit a x)).transCongrLeft (Path.ofWordLoop a (y :: xs))).trans
          ((normalizingChain (Path.ofWordLoop a (y :: xs))).transCongrRight
            (Path.ofLit a x).nf)).trans
          (mulWordChain (Path.ofLit a x).toEq (Path.ofWordLoop a (y :: xs)).toEq
            (Path.ofLit a x).eval.toWord (Path.ofWordLoop a (y :: xs)).eval.toWord
            (FreeGroup.reduce_toWord _)) ≍
          RwChain.refl (Path.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs))) := by
      have hp12 : Path.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs)) =
          Path.trans (Path.ofLit a x).nf (Path.ofWordLoop a (y :: xs)).nf := by
        rw [← hnf_l, ← hnf_t]
      have hcomb1' :
          ((normalizingChain (Path.ofLit a x)).transCongrLeft (Path.ofWordLoop a (y :: xs))).trans
            ((normalizingChain (Path.ofWordLoop a (y :: xs))).transCongrRight (Path.ofLit a x).nf) ≍
            RwChain.refl (Path.trans (Path.ofLit a x) (Path.ofWordLoop a (y :: xs))) := by
        refine HEq.trans hcomb1 ?_
        rw [← hnf_l]
      have ht2 := heq_trans_refl_left hp12 _ hcomb1'
        (mulWordChain (Path.ofLit a x).toEq (Path.ofWordLoop a (y :: xs)).toEq
          (Path.ofLit a x).eval.toWord (Path.ofWordLoop a (y :: xs)).eval.toWord
          (FreeGroup.reduce_toWord _))
      exact HEq.trans ht2 hmul_heq
    exact HEq.trans (eqMpr_heq _ _) hcomb2

/-- On any path already in normal form (`Relation.Normal Step p`), `normalizingChain p` is the
empty reflexivity chain (up to the equality `p = p.nf`) (`main.tex:571`). -/
theorem normalizingChain_eq_refl_of_normal {A : Type u} {a b : A} {p : Path a b}
    (hp : Relation.Normal (@Step A a b) p) :
    normalizingChain p = (eq_nf_of_normal hp ▸ RwChain.refl p) := by
  have heq : p = p.nf := eq_nf_of_normal hp
  have hheq : normalizingChain p ≍ RwChain.refl p := by
    have hab : a = b := p.toEq
    revert p hp heq
    cases hab
    intro p _ heq
    have h1 : normalizingChain p.nf ≍ RwChain.refl p.nf :=
      normalizingChain_ofWordLoop_heq a p.eval.toWord FreeGroup.isReduced_toWord
    rw [heq]
    exact h1
  exact eq_of_heq_eqRec (P := RwChain p) (eq_nf_of_normal hp) hheq

/-! ### Non-Indiscreteness: Loop Quotient Equivalence with `FreeGroup String` -/

/-- Equivalence between `PathQuot a a` (loops at `a` modulo `RwEq`) and `FreeGroup String`,
demonstrating that hom-sets carry rich non-trivial structure (`main.tex:554-559`,
Remark `rem:not-all-parallel`). -/
@[expose]
def pathQuotLoopEquivFreeGroup {A : Type u} (a : A) :
    PathQuot a a ≃ FreeGroup String where
  toFun := Quotient.lift (fun p ↦ p.eval) fun _ _ h ↦ rwEq_eval_eq h
  invFun := fun x ↦ ⟦Path.ofWordLoop a x.toWord⟧
  left_inv := by
    intro q
    induction q using Quotient.ind with
    | _ p =>
      apply Quotient.sound
      exact rwEq_symm (rwEq_nf p)
  right_inv := by
    intro x
    change (Path.ofWordLoop a x.toWord).eval = x
    rw [Path.eval_ofWordLoop, FreeGroup.mk_toWord]

/-- Parallel paths need not be rewrite-equivalent (`main.tex:554-559`, Remark
`rem:not-all-parallel`): for any `a : A`, distinct atomic loops `"r1"` and `"r2"` at `a` are not
`RwEq`-equivalent. -/
theorem exists_not_rwEq_parallel {A : Type u} (a : A) :
    ∃ p q : Path a a, ¬ RwEq p q := by
  refine ⟨.atom "r1" rfl, .atom "r2" rfl, fun h ↦ ?_⟩
  have heval : FreeGroup.of "r1" = FreeGroup.of "r2" := rwEq_eval_eq h
  have hword := _root_.congrArg FreeGroup.toWord heval
  simp only [FreeGroup.toWord_of] at hword
  injection hword with hhead _
  injection hhead with hstr _
  exact absurd hstr (by decide)

/-- Rewrite equivalence `RwEq` is strictly coarser than syntactic path equality `=` on
`Path a a`: `τ(ρ_a, ρ_a) ~ ρ_a` while `τ(ρ_a, ρ_a) ≠ ρ_a`. -/
theorem rwEq_strictly_coarser_than_path_eq {A : Type u} (a : A) :
    ∃ p q : Path a a, RwEq p q ∧ p ≠ q :=
  ⟨.trans (.refl a) (.refl a), .refl a, rwEq_of_step (.trans_refl_left (.refl a)),
    fun h ↦ by cases h⟩

end

end Papers.arxiv_2512_00657
