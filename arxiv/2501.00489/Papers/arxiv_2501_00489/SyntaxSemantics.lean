module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import Papers.arxiv_2501_00489.Syntax

/-!
# Many-Valued Modal Logic: Kripke Semantics and Frame Classes

Many-valued Kripke models, modal evaluation, world/model/theory satisfaction, semantic
entailment, universe lifting, frame classes for `mv-K`, `mv-D`, `mv-T`, `mv-K4`, `mv-S4`,
`mv-B`, and `mv-S5`, and canonical benchmark witnesses for Karniel and Kaminski's many-valued
modal logics, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00489.KripkeModel`, `Papers.arxiv_2501_00489.KripkeModel.succ`,
  `Papers.arxiv_2501_00489.KripkeModel.eval`,
  `Papers.arxiv_2501_00489.KripkeModel.SatisfiesLabelled`,
  `Papers.arxiv_2501_00489.KripkeModel.SatisfiesSequent`,
  `Papers.arxiv_2501_00489.KripkeModel.ModelsSequent`,
  `Papers.arxiv_2501_00489.KripkeModel.ModelsTheory`,
  `Papers.arxiv_2501_00489.SemanticallyEntails`, `Papers.arxiv_2501_00489.KripkeModel.ulift`,
  `Papers.arxiv_2501_00489.KripkeModel.ofEquiv`: many-valued Kripke models, modal evaluation,
  world/model/theory satisfaction, semantic entailment, universe lifting, and model transport.
- `Papers.arxiv_2501_00489.KripkeModel.IsFinite`,
  `Papers.arxiv_2501_00489.KripkeModel.IsSerial`,
  `Papers.arxiv_2501_00489.KripkeModel.IsReflexive`,
  `Papers.arxiv_2501_00489.KripkeModel.IsTransitive`,
  `Papers.arxiv_2501_00489.KripkeModel.IsSymmetric`,
  `Papers.arxiv_2501_00489.KripkeModel.IsEuclidean`,
  `Papers.arxiv_2501_00489.KripkeModel.IsPreordered`,
  `Papers.arxiv_2501_00489.KripkeModel.IsEquivalence`,
  `Papers.arxiv_2501_00489.LogicKind`, `Papers.arxiv_2501_00489.KripkeModel.InClass`,
  `Papers.arxiv_2501_00489.SemanticallyEntailsIn`: frame classes and semantic entailment for
  `mv-K`, `mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, and `mv-S5`.

## Source correspondence

- Section 2: many-valued Kripke models $M = \langle W, R, I \rangle$,
  successor sets $S(u)$, modal valuation $I(u, \varphi)$, satisfaction and entailment $\models$,
  and cross-set invariant for $\Gamma^\times$.
- Section 4: Definitions 17–18 and
  model classes $\mathbf{C}_L$ for `mv-K`, `mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, and `mv-S5`.
- Section 5: `KripkeModel.IsFinite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uW uW' uV uC uP

section KripkeSemantics

/-- A many-valued Kripke model $M = \langle W, R, I \rangle$ over a propositional signature `S`,
propositional variables `P`, and truth values `V`. -/
structure KripkeModel.{uW0, uV0, uC0, uP0} {V : Type uV0} (S : PropSignature.{uC0, uV0} V)
    (P : Type uP0) : Type (max (uW0 + 1) uC0 uP0 uV0) where
  /-- Nonempty set $W$ of possible worlds. -/
  World : Type uW0
  /-- Witness that $W$ is nonempty. -/
  world_nonempty : Nonempty World
  /-- Accessibility relation $R \subseteq W \times W$. -/
  rel : SetRel World World
  /-- Atomic valuation $I : W \times \mathcal{P} \to \mathbf{V}$. -/
  val : World → P → V

namespace KripkeModel

instance instNonemptyWorld {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (M : KripkeModel.{uW} S P) : Nonempty M.World :=
  M.world_nonempty

section Successors

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- The successor set $S(u) = \{v \in W \mid u R v\}$ of a world $u$ in a Kripke model $M$. -/
def succ (M : KripkeModel.{uW} S P) (u : M.World) : Set M.World :=
  M.rel.succ u

@[simp, grind =]
theorem mem_succ_iff {M : KripkeModel.{uW} S P} {u v : M.World} :
    v ∈ M.succ u ↔ (u, v) ∈ M.rel := Iff.rfl

end Successors

section Evaluation

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Recursive valuation $I(u, \varphi) \in \mathbf{V}$ of a modal formula $\varphi$ at a world
$u$ of a Kripke model $M$. -/
noncomputable def eval (M : KripkeModel.{uW} S P) : Formula S P → M.World → V
  | .var p, u => M.val u p
  | .conn c args, u => S.table c (fun i ↦ M.eval (args i) u)
  | .box φ, u => finInf ((fun v ↦ M.eval φ v) '' M.succ u)
  | .dia φ, u => finSup ((fun v ↦ M.eval φ v) '' M.succ u)

lemma eval_def (M : KripkeModel.{uW} S P) (φ : Formula S P) (u : M.World) :
    M.eval φ u = match φ with
      | .var p => M.val u p
      | .conn c args => S.table c (fun i ↦ M.eval (args i) u)
      | .box ψ => finInf ((fun v ↦ M.eval ψ v) '' M.succ u)
      | .dia ψ => finSup ((fun v ↦ M.eval ψ v) '' M.succ u) := by
  cases φ <;> rfl

@[simp, grind =] theorem eval_var (M : KripkeModel.{uW} S P) (p : P) (u : M.World) :
    M.eval (.var p) u = M.val u p := rfl
@[simp, grind =] theorem eval_conn (M : KripkeModel.{uW} S P) (c : S.Conn)
    (args : Fin (S.arity c) → Formula S P) (u : M.World) :
    M.eval (.conn c args) u = S.table c (fun i ↦ M.eval (args i) u) := rfl
@[simp, grind =] theorem eval_box (M : KripkeModel.{uW} S P) (φ : Formula S P) (u : M.World) :
    M.eval (.box φ) u = finInf ((fun v ↦ M.eval φ v) '' M.succ u) := rfl
@[simp, grind =] theorem eval_dia (M : KripkeModel.{uW} S P) (φ : Formula S P) (u : M.World) :
    M.eval (.dia φ) u = finSup ((fun v ↦ M.eval φ v) '' M.succ u) := rfl

theorem eval_box_of_succ_empty {M : KripkeModel.{uW} S P} {u : M.World}
    (h : M.succ u = ∅) (φ : Formula S P) : M.eval (.box φ) u = ⊤ := by
  simp [h]

theorem eval_dia_of_succ_empty {M : KripkeModel.{uW} S P} {u : M.World}
    (h : M.succ u = ∅) (φ : Formula S P) : M.eval (.dia φ) u = ⊥ := by
  simp [h]

theorem le_eval_box_iff {M : KripkeModel.{uW} S P} {u : M.World} {φ : Formula S P} {k : V} :
    k ≤ M.eval (.box φ) u ↔ ∀ v ∈ M.succ u, k ≤ M.eval φ v := by
  simp [le_finInf_iff]

theorem eval_dia_le_iff {M : KripkeModel.{uW} S P} {u : M.World} {φ : Formula S P} {k : V} :
    M.eval (.dia φ) u ≤ k ↔ ∀ v ∈ M.succ u, M.eval φ v ≤ k := by
  simp [finSup_le_iff]

theorem eval_box_le_of_mem_succ {M : KripkeModel.{uW} S P} {u v : M.World}
    (hv : v ∈ M.succ u) (φ : Formula S P) : M.eval (.box φ) u ≤ M.eval φ v :=
  le_eval_box_iff.mp le_rfl v hv

theorem le_eval_dia_of_mem_succ {M : KripkeModel.{uW} S P} {u v : M.World}
    (hv : v ∈ M.succ u) (φ : Formula S P) : M.eval φ v ≤ M.eval (.dia φ) u :=
  eval_dia_le_iff.mp le_rfl v hv

theorem eval_box_le_eval_dia_of_nonempty {M : KripkeModel.{uW} S P} {u : M.World}
    (hne : (M.succ u).Nonempty) (φ : Formula S P) :
    M.eval (.box φ) u ≤ M.eval (.dia φ) u :=
  let ⟨_, hv⟩ := hne
  (eval_box_le_of_mem_succ hv φ).trans (le_eval_dia_of_mem_succ hv φ)

theorem exists_mem_succ_eval_eq_of_eval_box_ne_top {M : KripkeModel.{uW} S P} {u : M.World}
    {φ : Formula S P} (h : M.eval (.box φ) u ≠ ⊤) :
    ∃ v ∈ M.succ u, M.eval φ v = M.eval (.box φ) u := by
  have hmem := (finInf_eq_iff.mp rfl).2 h
  simpa using hmem

theorem exists_mem_succ_eval_eq_of_eval_dia_ne_bot {M : KripkeModel.{uW} S P} {u : M.World}
    {φ : Formula S P} (h : M.eval (.dia φ) u ≠ ⊥) :
    ∃ v ∈ M.succ u, M.eval φ v = M.eval (.dia φ) u := by
  have hmem := (finSup_eq_iff.mp rfl).2 h
  simpa using hmem

theorem isLeast_image_succ_eval_box {M : KripkeModel.{uW} S P} {u : M.World}
    (hne : (M.succ u).Nonempty) (φ : Formula S P) :
    IsLeast ((fun v ↦ M.eval φ v) '' M.succ u) (M.eval (.box φ) u) :=
  isLeast_finInf_of_nonempty (hne.image _)

theorem isGreatest_image_succ_eval_dia {M : KripkeModel.{uW} S P} {u : M.World}
    (hne : (M.succ u).Nonempty) (φ : Formula S P) :
    IsGreatest ((fun v ↦ M.eval φ v) '' M.succ u) (M.eval (.dia φ) u) :=
  isGreatest_finSup_of_nonempty (hne.image _)

theorem eval_box_eq_top_iff {M : KripkeModel.{uW} S P} {u : M.World} {φ : Formula S P} :
    M.eval (.box φ) u = ⊤ ↔ ∀ v ∈ M.succ u, M.eval φ v = ⊤ := by
  simp [finInf_eq_top_iff]

theorem eval_dia_eq_bot_iff {M : KripkeModel.{uW} S P} {u : M.World} {φ : Formula S P} :
    M.eval (.dia φ) u = ⊥ ↔ ∀ v ∈ M.succ u, M.eval φ v = ⊥ := by
  simp [finSup_eq_bot_iff]

/-- Satisfaction of a labelled formula $M, u \models (\varphi, k)$, meaning $I(u, \varphi) = k$. -/
def SatisfiesLabelled (M : KripkeModel.{uW} S P) (u : M.World) (lf : LabelledFormula S P) :
    Prop :=
  M.eval lf.1 u = lf.2

@[simp, grind =]
theorem satisfiesLabelled_iff {M : KripkeModel.{uW} S P} {u : M.World}
    {lf : LabelledFormula S P} :
    M.SatisfiesLabelled u lf ↔ M.eval lf.1 u = lf.2 := Iff.rfl

/-- Fundamental cross-set invariant: if $u R v$ and $u$ satisfies every labelled formula in
$\Gamma$, then $v$ satisfies no element of $\Gamma^\times$. -/
theorem not_satisfiesLabelled_mem_crossSet {M : KripkeModel.{uW} S P} {u v : M.World}
    {Γ : Set (LabelledFormula S P)} (huv : (u, v) ∈ M.rel)
    (hΓ : ∀ lf ∈ Γ, M.SatisfiesLabelled u lf) {lf : LabelledFormula S P}
    (hlf : lf ∈ crossSet Γ) : ¬ M.SatisfiesLabelled v lf := by
  rcases hlf with ⟨i, j, hi, hj, hk⟩
  have hbox : M.eval (.box lf.1) u = i := hΓ (.box lf.1, i) hi
  have hdia : M.eval (.dia lf.1) u = j := hΓ (.dia lf.1, j) hj
  have hle : i ≤ M.eval lf.1 v := hbox ▸ eval_box_le_of_mem_succ huv lf.1
  have hge : M.eval lf.1 v ≤ j := hdia ▸ le_eval_dia_of_mem_succ huv lf.1
  intro hsat
  rw [satisfiesLabelled_iff] at hsat
  rw [hsat] at hle hge
  exact hk ⟨hle, hge⟩

/-- World satisfaction of a sequent $M, u \models \Gamma \rightarrow \Delta$. -/
def SatisfiesSequent (M : KripkeModel.{uW} S P) (u : M.World) (s : Sequent S P) : Prop :=
  (∀ lf ∈ s.antecedent, M.SatisfiesLabelled u lf) →
    ∃ lf ∈ s.succedent, M.SatisfiesLabelled u lf

@[simp, grind =]
theorem satisfiesSequent_iff {M : KripkeModel.{uW} S P} {u : M.World} {s : Sequent S P} :
    M.SatisfiesSequent u s ↔
      ((∀ lf ∈ s.antecedent, M.SatisfiesLabelled u lf) →
        ∃ lf ∈ s.succedent, M.SatisfiesLabelled u lf) := Iff.rfl

/-- Model satisfaction of a sequent $M \models \Gamma \rightarrow \Delta$. -/
def ModelsSequent (M : KripkeModel.{uW} S P) (s : Sequent S P) : Prop :=
  ∀ u : M.World, M.SatisfiesSequent u s

@[simp, grind =]
theorem modelsSequent_iff {M : KripkeModel.{uW} S P} {s : Sequent S P} :
    M.ModelsSequent s ↔ ∀ u : M.World, M.SatisfiesSequent u s := Iff.rfl

/-- Model satisfaction of a set of sequents $M \models \Sigma$. -/
def ModelsTheory (M : KripkeModel.{uW} S P) (Th : Set (Sequent S P)) : Prop :=
  ∀ s ∈ Th, M.ModelsSequent s

@[simp, grind =]
theorem modelsTheory_iff {M : KripkeModel.{uW} S P} {Th : Set (Sequent S P)} :
    M.ModelsTheory Th ↔ ∀ s ∈ Th, M.ModelsSequent s := Iff.rfl

end Evaluation

section TransportAndLift

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Transport a Kripke model along a bijection `e : M.World ≃ W'`. -/
def ofEquiv (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    KripkeModel.{uW'} S P where
  World := W'
  world_nonempty := ⟨e M.world_nonempty.some⟩
  rel := {p : W' × W' | (e.symm p.1, e.symm p.2) ∈ M.rel}
  val w p := M.val (e.symm w) p

@[simp, grind =]
theorem mem_rel_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W')
    {u v : W'} :
    (u, v) ∈ (M.ofEquiv e).rel ↔ (e.symm u, e.symm v) ∈ M.rel := Iff.rfl

@[simp]
theorem succ_ofEquiv (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') (u : W') :
    (M.ofEquiv e).succ u = e '' M.succ (e.symm u) := by
  ext v
  refine ⟨fun h ↦ ⟨e.symm v, h, e.apply_symm_apply v⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  change (e.symm u, e.symm (e x)) ∈ M.rel
  simpa using hx

@[simp]
theorem eval_ofEquiv [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W')
    (φ : Formula S P) (u : W') :
    (M.ofEquiv e).eval φ u = M.eval φ (e.symm u) := by
  induction φ generalizing u with
  | var p => rfl
  | conn c args ih =>
    change S.table c (fun i ↦ (M.ofEquiv e).eval (args i) u) =
      S.table c (fun i ↦ M.eval (args i) (e.symm u))
    exact congrArg (S.table c) (funext fun i ↦ ih i u)
  | box φ ih =>
    have himg : (fun v : (M.ofEquiv e).World ↦ (M.ofEquiv e).eval φ v) '' (M.ofEquiv e).succ u =
        (fun x ↦ M.eval φ x) '' M.succ (e.symm u) := by
      ext k
      simp only [Set.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨e.symm v, hv, (ih v).symm⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨e x, ?_, (ih (e x)).trans (by rw [e.symm_apply_apply])⟩
        change (e.symm u, e.symm (e x)) ∈ M.rel
        simpa using hx
    change finInf ((fun v ↦ (M.ofEquiv e).eval φ v) '' (M.ofEquiv e).succ u) =
      finInf ((fun x ↦ M.eval φ x) '' M.succ (e.symm u))
    rw [himg]
  | dia φ ih =>
    have himg : (fun v : (M.ofEquiv e).World ↦ (M.ofEquiv e).eval φ v) '' (M.ofEquiv e).succ u =
        (fun x ↦ M.eval φ x) '' M.succ (e.symm u) := by
      ext k
      simp only [Set.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨e.symm v, hv, (ih v).symm⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨e x, ?_, (ih (e x)).trans (by rw [e.symm_apply_apply])⟩
        change (e.symm u, e.symm (e x)) ∈ M.rel
        simpa using hx
    change finSup ((fun v ↦ (M.ofEquiv e).eval φ v) '' (M.ofEquiv e).succ u) =
      finSup ((fun x ↦ M.eval φ x) '' M.succ (e.symm u))
    rw [himg]

@[simp]
theorem satisfiesLabelled_ofEquiv_iff [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W')
    (u : W') (lf : LabelledFormula S P) :
    (M.ofEquiv e).SatisfiesLabelled u lf ↔ M.SatisfiesLabelled (e.symm u) lf := by
  simp [SatisfiesLabelled]

@[simp]
theorem satisfiesSequent_ofEquiv_iff [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W')
    (u : W') (s : Sequent S P) :
    (M.ofEquiv e).SatisfiesSequent u s ↔ M.SatisfiesSequent (e.symm u) s := by
  simp [SatisfiesSequent]

theorem modelsSequent_ofEquiv_iff [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') (s : Sequent S P) :
    (M.ofEquiv e).ModelsSequent s ↔ M.ModelsSequent s := by
  constructor
  · intro h u
    have h' := h (e u)
    rw [satisfiesSequent_ofEquiv_iff, e.symm_apply_apply] at h'
    exact h'
  · intro h (u' : W')
    exact (satisfiesSequent_ofEquiv_iff M e u' s).mpr (h (e.symm u'))

theorem modelsTheory_ofEquiv_iff [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W')
    (Th : Set (Sequent S P)) :
    (M.ofEquiv e).ModelsTheory Th ↔ M.ModelsTheory Th := by
  simp only [ModelsTheory]
  exact forall₂_congr fun s _ ↦ modelsSequent_ofEquiv_iff M e s

/-- Universe-lifting of a Kripke model `M` from `Type uW` to `Type (max uW uW')`. -/
def ulift (M : KripkeModel.{uW} S P) : KripkeModel.{max uW uW'} S P :=
  M.ofEquiv Equiv.ulift.symm

@[simp]
theorem eval_ulift [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) (φ : Formula S P) (u : ULift.{uW'} M.World) :
    (ulift.{uW, uW'} M).eval φ u = M.eval φ u.down :=
  M.eval_ofEquiv Equiv.ulift.symm φ u

@[simp]
theorem satisfiesLabelled_ulift_iff [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) (u : ULift.{uW'} M.World) (lf : LabelledFormula S P) :
    (ulift.{uW, uW'} M).SatisfiesLabelled u lf ↔ M.SatisfiesLabelled u.down lf :=
  M.satisfiesLabelled_ofEquiv_iff Equiv.ulift.symm u lf

@[simp]
theorem satisfiesSequent_ulift_iff [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) (u : ULift.{uW'} M.World) (s : Sequent S P) :
    (ulift.{uW, uW'} M).SatisfiesSequent u s ↔ M.SatisfiesSequent u.down s :=
  M.satisfiesSequent_ofEquiv_iff Equiv.ulift.symm u s

theorem modelsSequent_ulift_iff [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) (s : Sequent S P) :
    (ulift.{uW, uW'} M).ModelsSequent s ↔ M.ModelsSequent s :=
  M.modelsSequent_ofEquiv_iff Equiv.ulift.symm s

theorem modelsTheory_ulift_iff [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) (Th : Set (Sequent S P)) :
    (ulift.{uW, uW'} M).ModelsTheory Th ↔ M.ModelsTheory Th :=
  M.modelsTheory_ofEquiv_iff Equiv.ulift.symm Th

end TransportAndLift

end KripkeModel

/-- Semantic entailment $\Sigma \models \Gamma \rightarrow \Delta$ over all Kripke models whose
world carrier lives in `Type uW`. -/
def SemanticallyEntails {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    (Th : Set (Sequent S P)) (s : Sequent S P) : Prop :=
  ∀ M : KripkeModel.{uW} S P, M.ModelsTheory Th → M.ModelsSequent s

lemma semanticallyEntails_def {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    (Th : Set (Sequent S P)) (s : Sequent S P) :
    SemanticallyEntails.{uW, uV, uC, uP} Th s =
      ∀ M : KripkeModel.{uW} S P, M.ModelsTheory Th → M.ModelsSequent s := rfl

@[simp, grind =]
theorem semanticallyEntails_iff {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Th : Set (Sequent S P)} {s : Sequent S P} :
    SemanticallyEntails.{uW, uV, uC, uP} Th s ↔
      ∀ M : KripkeModel.{uW} S P, M.ModelsTheory Th → M.ModelsSequent s := Iff.rfl

end KripkeSemantics

section FramePropertiesAndClasses

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

namespace KripkeModel

/-- A Kripke model is *finite* if its world carrier is finite. -/
def IsFinite (M : KripkeModel.{uW} S P) : Prop :=
  Finite M.World

@[simp, grind =]
theorem isFinite_iff {M : KripkeModel.{uW} S P} : M.IsFinite ↔ Finite M.World := Iff.rfl

theorem isFinite_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).IsFinite ↔ M.IsFinite :=
  ⟨fun (_ : Finite W') ↦ Finite.of_equiv W' e.symm,
   fun (_ : Finite M.World) ↦ Finite.of_equiv M.World e⟩

theorem isFinite_ulift_iff (M : KripkeModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsFinite ↔ M.IsFinite :=
  M.isFinite_ofEquiv_iff Equiv.ulift.symm

/-- A Kripke model is *serial* if every world has an accessible successor. -/
def IsSerial (M : KripkeModel.{uW} S P) : Prop :=
  M.rel.IsSerial

@[simp, grind =]
theorem isSerial_iff {M : KripkeModel.{uW} S P} :
    M.IsSerial ↔ ∀ u : M.World, ∃ v : M.World, (u, v) ∈ M.rel := Iff.rfl

theorem isSerial_iff_succ_nonempty {M : KripkeModel.{uW} S P} :
    M.IsSerial ↔ ∀ u : M.World, (M.succ u).Nonempty := Iff.rfl

/-- A Kripke model is *reflexive* if its accessibility relation is reflexive. -/
def IsReflexive (M : KripkeModel.{uW} S P) : Prop :=
  M.rel.IsRefl

@[simp, grind =]
theorem isReflexive_iff {M : KripkeModel.{uW} S P} :
    M.IsReflexive ↔ ∀ u : M.World, (u, u) ∈ M.rel :=
  ⟨fun h u ↦ @SetRel.refl _ M.rel h u, fun h ↦ ⟨h⟩⟩

theorem IsReflexive.isSerial {M : KripkeModel.{uW} S P} (h : M.IsReflexive) : M.IsSerial :=
  fun u ↦ ⟨u, @SetRel.refl _ M.rel h u⟩

/-- A Kripke model is *transitive* if its accessibility relation is transitive. -/
def IsTransitive (M : KripkeModel.{uW} S P) : Prop :=
  M.rel.IsTrans

@[simp, grind =]
theorem isTransitive_iff {M : KripkeModel.{uW} S P} :
    M.IsTransitive ↔ ∀ ⦃u v w : M.World⦄, (u, v) ∈ M.rel → (v, w) ∈ M.rel → (u, w) ∈ M.rel :=
  ⟨fun h _ _ _ huv hvw ↦ @SetRel.trans _ M.rel _ _ _ h huv hvw,
   fun h ↦ ⟨fun _ _ _ huv hvw ↦ h huv hvw⟩⟩

/-- A Kripke model is *symmetric* if its accessibility relation is symmetric. -/
def IsSymmetric (M : KripkeModel.{uW} S P) : Prop :=
  M.rel.IsSymm

@[simp, grind =]
theorem isSymmetric_iff {M : KripkeModel.{uW} S P} :
    M.IsSymmetric ↔ ∀ ⦃u v : M.World⦄, (u, v) ∈ M.rel → (v, u) ∈ M.rel :=
  ⟨fun h _ _ huv ↦ @SetRel.symm _ M.rel _ _ h huv, fun h ↦ ⟨fun _ _ huv ↦ h huv⟩⟩

/-- A Kripke model is *Euclidean* if $(u, v), (u, w) \in R \implies (v, w) \in R$. -/
def IsEuclidean (M : KripkeModel.{uW} S P) : Prop :=
  M.rel.IsEuclidean

@[simp, grind =]
theorem isEuclidean_iff {M : KripkeModel.{uW} S P} :
    M.IsEuclidean ↔ ∀ ⦃u v w : M.World⦄, (u, v) ∈ M.rel → (u, w) ∈ M.rel → (v, w) ∈ M.rel :=
  Iff.rfl

/-- A Kripke model is *preordered* if its accessibility relation is reflexive and transitive. -/
def IsPreordered (M : KripkeModel.{uW} S P) : Prop :=
  M.IsReflexive ∧ M.IsTransitive

@[simp, grind =]
theorem isPreordered_iff {M : KripkeModel.{uW} S P} :
    M.IsPreordered ↔ M.IsReflexive ∧ M.IsTransitive := Iff.rfl

/-- A Kripke model is an *equivalence* model if its accessibility relation is reflexive and
Euclidean. -/
def IsEquivalence (M : KripkeModel.{uW} S P) : Prop :=
  M.IsReflexive ∧ M.IsEuclidean

@[simp, grind =]
theorem isEquivalence_iff {M : KripkeModel.{uW} S P} :
    M.IsEquivalence ↔ M.IsReflexive ∧ M.IsEuclidean := Iff.rfl

theorem isEquivalence_iff_isReflexive_isTransitive_isSymmetric {M : KripkeModel.{uW} S P} :
    M.IsEquivalence ↔ M.IsReflexive ∧ M.IsTransitive ∧ M.IsSymmetric := by
  rw [isEquivalence_iff, isReflexive_iff, isTransitive_iff, isSymmetric_iff, isEuclidean_iff]
  constructor
  · rintro ⟨hrefl, heuc⟩
    have hsymm : ∀ ⦃u v : M.World⦄, (u, v) ∈ M.rel → (v, u) ∈ M.rel :=
      fun _ _ huv ↦ heuc huv (hrefl _)
    exact ⟨hrefl, fun _ _ _ huv hvw ↦ heuc (hsymm huv) hvw, hsymm⟩
  · rintro ⟨hrefl, htrans, hsymm⟩
    exact ⟨hrefl, fun _ _ _ huv huw ↦ htrans (hsymm huv) huw⟩

theorem isSerial_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).IsSerial ↔ M.IsSerial := by
  refine ⟨fun h u ↦ ?_, fun h u' ↦ ?_⟩
  · obtain ⟨v', hv'⟩ := h (e u)
    refine ⟨e.symm v', ?_⟩
    change (e.symm (e u), e.symm v') ∈ M.rel at hv'
    simpa using hv'
  · obtain ⟨v, hv⟩ := h (e.symm u')
    refine ⟨e v, ?_⟩
    change (e.symm u', e.symm (e v)) ∈ M.rel
    simpa using hv

theorem isReflexive_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).IsReflexive ↔ M.IsReflexive := by
  simp only [isReflexive_iff]
  refine ⟨fun h u ↦ ?_, fun h u' ↦ h (e.symm u')⟩
  have h' := h (e u)
  change (e.symm (e u), e.symm (e u)) ∈ M.rel at h'
  simpa using h'

theorem isTransitive_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).IsTransitive ↔ M.IsTransitive := by
  simp only [isTransitive_iff]
  refine ⟨fun h u v w huv hvw ↦ ?_, fun h u' v' w' huv hvw ↦ h huv hvw⟩
  have huv' : (e u, e v) ∈ (M.ofEquiv e).rel := by
    change (e.symm (e u), e.symm (e v)) ∈ M.rel
    simpa using huv
  have hvw' : (e v, e w) ∈ (M.ofEquiv e).rel := by
    change (e.symm (e v), e.symm (e w)) ∈ M.rel
    simpa using hvw
  have huw' := h huv' hvw'
  change (e.symm (e u), e.symm (e w)) ∈ M.rel at huw'
  simpa using huw'

theorem isSymmetric_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).IsSymmetric ↔ M.IsSymmetric := by
  simp only [isSymmetric_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h u' v' huv ↦ h huv⟩
  have huv' : (e u, e v) ∈ (M.ofEquiv e).rel := by
    change (e.symm (e u), e.symm (e v)) ∈ M.rel
    simpa using huv
  have hvu' := h huv'
  change (e.symm (e v), e.symm (e u)) ∈ M.rel at hvu'
  simpa using hvu'

theorem isEuclidean_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).IsEuclidean ↔ M.IsEuclidean := by
  simp only [isEuclidean_iff]
  refine ⟨fun h u v w huv huw ↦ ?_, fun h u' v' w' huv huw ↦ h huv huw⟩
  have huv' : (e u, e v) ∈ (M.ofEquiv e).rel := by
    change (e.symm (e u), e.symm (e v)) ∈ M.rel
    simpa using huv
  have huw' : (e u, e w) ∈ (M.ofEquiv e).rel := by
    change (e.symm (e u), e.symm (e w)) ∈ M.rel
    simpa using huw
  have hvw' := h huv' huw'
  change (e.symm (e v), e.symm (e w)) ∈ M.rel at hvw'
  simpa using hvw'

theorem isPreordered_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).IsPreordered ↔ M.IsPreordered :=
  and_congr (isReflexive_ofEquiv_iff M e) (isTransitive_ofEquiv_iff M e)

theorem isEquivalence_ofEquiv_iff (M : KripkeModel.{uW} S P) {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).IsEquivalence ↔ M.IsEquivalence :=
  and_congr (isReflexive_ofEquiv_iff M e) (isEuclidean_ofEquiv_iff M e)

theorem isSerial_ulift_iff (M : KripkeModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsSerial ↔ M.IsSerial :=
  M.isSerial_ofEquiv_iff Equiv.ulift.symm

theorem isReflexive_ulift_iff (M : KripkeModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsReflexive ↔ M.IsReflexive :=
  M.isReflexive_ofEquiv_iff Equiv.ulift.symm

theorem isTransitive_ulift_iff (M : KripkeModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsTransitive ↔ M.IsTransitive :=
  M.isTransitive_ofEquiv_iff Equiv.ulift.symm

theorem isSymmetric_ulift_iff (M : KripkeModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsSymmetric ↔ M.IsSymmetric :=
  M.isSymmetric_ofEquiv_iff Equiv.ulift.symm

theorem isEuclidean_ulift_iff (M : KripkeModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsEuclidean ↔ M.IsEuclidean :=
  M.isEuclidean_ofEquiv_iff Equiv.ulift.symm

theorem isPreordered_ulift_iff (M : KripkeModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsPreordered ↔ M.IsPreordered :=
  M.isPreordered_ofEquiv_iff Equiv.ulift.symm

theorem isEquivalence_ulift_iff (M : KripkeModel.{uW} S P) :
    (ulift.{uW, uW'} M).IsEquivalence ↔ M.IsEquivalence :=
  M.isEquivalence_ofEquiv_iff Equiv.ulift.symm

end KripkeModel

/-- The seven many-valued modal logics studied in the paper: `mv-K`, `mv-D`, `mv-T`, `mv-K4`,
`mv-S4`, `mv-B`, and `mv-S5`. -/
inductive LogicKind : Type
  | mvk | mvd | mvt | mvk4 | mvs4 | mvb | mvs5
  deriving DecidableEq, Repr

/-- Membership of a Kripke model `M` in the characteristic model class $\mathbf{C}_L$ of logic
`L : LogicKind`. -/
def KripkeModel.InClass (L : LogicKind) (M : KripkeModel.{uW} S P) : Prop :=
  match L with
  | .mvk => True | .mvd => M.IsSerial | .mvt => M.IsReflexive | .mvk4 => M.IsTransitive
  | .mvs4 => M.IsPreordered | .mvb => M.IsSymmetric | .mvs5 => M.IsEquivalence

lemma KripkeModel.inClass_def (L : LogicKind) (M : KripkeModel.{uW} S P) :
    M.InClass L = match L with
      | .mvk => True | .mvd => M.IsSerial | .mvt => M.IsReflexive
      | .mvk4 => M.IsTransitive | .mvs4 => M.IsPreordered
      | .mvb => M.IsSymmetric | .mvs5 => M.IsEquivalence := by
  cases L <;> rfl

@[simp] theorem KripkeModel.inClass_mvk (M : KripkeModel.{uW} S P) : M.InClass .mvk := trivial
@[simp] theorem KripkeModel.inClass_mvd_iff (M : KripkeModel.{uW} S P) :
    M.InClass .mvd ↔ M.IsSerial := Iff.rfl
@[simp] theorem KripkeModel.inClass_mvt_iff (M : KripkeModel.{uW} S P) :
    M.InClass .mvt ↔ M.IsReflexive := Iff.rfl
@[simp] theorem KripkeModel.inClass_mvk4_iff (M : KripkeModel.{uW} S P) :
    M.InClass .mvk4 ↔ M.IsTransitive := Iff.rfl
@[simp] theorem KripkeModel.inClass_mvs4_iff (M : KripkeModel.{uW} S P) :
    M.InClass .mvs4 ↔ M.IsPreordered := Iff.rfl
@[simp] theorem KripkeModel.inClass_mvb_iff (M : KripkeModel.{uW} S P) :
    M.InClass .mvb ↔ M.IsSymmetric := Iff.rfl
@[simp] theorem KripkeModel.inClass_mvs5_iff (M : KripkeModel.{uW} S P) :
    M.InClass .mvs5 ↔ M.IsEquivalence := Iff.rfl

@[simp]
theorem KripkeModel.inClass_ofEquiv_iff (L : LogicKind) (M : KripkeModel.{uW} S P)
    {W' : Type uW'} (e : M.World ≃ W') :
    (M.ofEquiv e).InClass L ↔ M.InClass L := by
  cases L
  · exact Iff.rfl
  · exact M.isSerial_ofEquiv_iff e
  · exact M.isReflexive_ofEquiv_iff e
  · exact M.isTransitive_ofEquiv_iff e
  · exact M.isPreordered_ofEquiv_iff e
  · exact M.isSymmetric_ofEquiv_iff e
  · exact M.isEquivalence_ofEquiv_iff e

@[simp]
theorem KripkeModel.inClass_ulift_iff (L : LogicKind) (M : KripkeModel.{uW} S P) :
    (KripkeModel.ulift.{uW, uW'} M).InClass L ↔ M.InClass L :=
  M.inClass_ofEquiv_iff L Equiv.ulift.symm

/-- Semantic entailment $\Sigma \models_{\mathbf{C}_L} \Gamma \rightarrow \Delta$ over all Kripke
models in `M.InClass L` with world carrier in `Type uW`. -/
def SemanticallyEntailsIn {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    (L : LogicKind) (Th : Set (Sequent S P)) (s : Sequent S P) : Prop :=
  ∀ M : KripkeModel.{uW} S P, M.InClass L → M.ModelsTheory Th → M.ModelsSequent s

lemma semanticallyEntailsIn_def {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    (L : LogicKind) (Th : Set (Sequent S P)) (s : Sequent S P) :
    SemanticallyEntailsIn.{uW, uV, uC, uP} L Th s =
      ∀ M : KripkeModel.{uW} S P, M.InClass L → M.ModelsTheory Th → M.ModelsSequent s :=
  rfl

@[simp, grind =]
theorem semanticallyEntailsIn_iff {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {L : LogicKind} {Th : Set (Sequent S P)} {s : Sequent S P} :
    SemanticallyEntailsIn.{uW, uV, uC, uP} L Th s ↔
      ∀ M : KripkeModel.{uW} S P, M.InClass L → M.ModelsTheory Th → M.ModelsSequent s :=
  Iff.rfl

theorem semanticallyEntailsIn_mvk_iff {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Th : Set (Sequent S P)} {s : Sequent S P} :
    SemanticallyEntailsIn.{uW, uV, uC, uP} .mvk Th s ↔
      SemanticallyEntails.{uW, uV, uC, uP} Th s := by
  simp [SemanticallyEntailsIn, SemanticallyEntails]

theorem semanticallyEntailsIn_of_ulift {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {L : LogicKind} {Th : Set (Sequent S P)} {s : Sequent S P}
    (h : SemanticallyEntailsIn.{max uW uW', uV, uC, uP} L Th s) :
    SemanticallyEntailsIn.{uW, uV, uC, uP} L Th s := by
  intro M hL hTh
  have hM := h (KripkeModel.ulift.{uW, uW'} M) ((M.inClass_ulift_iff L).mpr hL)
    ((M.modelsTheory_ulift_iff Th).mpr hTh)
  exact (M.modelsSequent_ulift_iff s).mp hM

theorem semanticallyEntails_of_ulift {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
    {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Th : Set (Sequent S P)} {s : Sequent S P}
    (h : SemanticallyEntails.{max uW uW', uV, uC, uP} Th s) :
    SemanticallyEntails.{uW, uV, uC, uP} Th s :=
  semanticallyEntailsIn_mvk_iff.mp
    (semanticallyEntailsIn_of_ulift (semanticallyEntailsIn_mvk_iff.mpr h))

end FramePropertiesAndClasses

section CanonicalBenchmarks

/-- Verification that for every $n \ge 2$, the canonical truth-value carrier `Fin n` carries
`LinearOrder`, `Fintype`, `BoundedOrder`, and `Nontrivial` instances with `(⊥ : Fin n) < ⊤`. -/
theorem fin_truthValue_benchmark (n : ℕ) (hn : 2 ≤ n) :
    ∃ (instNZ : NeZero n),
      let _ := instNZ
      (⊥ : Fin n) < ⊤ ∧ finInf (Set.univ : Set (Fin n)) = ⊥ ∧
        finSup (Set.univ : Set (Fin n)) = ⊤ := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨inferInstance, bot_lt_top, ?_, ?_⟩
  · refine finInf_eq_iff.mpr ⟨fun _ _ ↦ bot_le, fun _ ↦ Set.mem_univ _⟩
  · refine finSup_eq_iff.mpr ⟨fun _ _ ↦ le_top, fun _ ↦ Set.mem_univ _⟩

/-- Three-valued Łukasiewicz implication connective over `Fin 3` (with `0 < 1 < 2` representing
$\mathbf{v}_1 < \mathbf{v}_2 < \mathbf{v}_3$). -/
def lukasiewicz3Signature : PropSignature.{0, 0} (Fin 3) where
  Conn := Unit
  arity _ := 2
  table _ args :=
    if args 0 ≤ args 1 then 2
    else if args 0 = 2 ∧ args 1 = 1 then 1
    else if args 0 = 2 ∧ args 1 = 0 then 0
    else 1

/-- Non-vacuity benchmark: every logic class `L : LogicKind` is inhabited by a nontrivial Kripke
model over `lukasiewicz3Signature` whose worlds are `ℤ` (using universal accessibility). -/
theorem exists_nontrivial_kripkeModel_inClass (L : LogicKind) :
    ∃ (M : KripkeModel.{0} lukasiewicz3Signature Bool) (u : M.World),
      Nontrivial M.World ∧ M.InClass L ∧
        M.eval (.conn () (fun i : Fin 2 ↦ if i = 0 then .var false else .var true)) u =
          (2 : Fin 3) := by
  let M : KripkeModel.{0} lukasiewicz3Signature Bool :=
    { World := ℤ
      world_nonempty := ⟨0⟩
      rel := Set.univ
      val := fun z b ↦ if b then (if z % 2 = 0 then 2 else 1) else 0 }
  refine ⟨M, (0 : ℤ), inferInstance, ?_, ?_⟩
  · cases L
    · trivial
    · exact fun _ ↦ ⟨0, trivial⟩
    · exact ⟨fun _ ↦ trivial⟩
    · exact ⟨fun _ _ _ _ _ ↦ trivial⟩
    · exact ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩⟩
    · exact ⟨fun _ _ _ ↦ trivial⟩
    · exact ⟨⟨fun _ ↦ trivial⟩, fun _ _ _ _ _ ↦ trivial⟩
  · simp [M, lukasiewicz3Signature]

/-- Non-tautology benchmark: a nontrivial Kripke model on `ℤ` with empty accessibility relation
is not serial and gives $\Box p = \top$ and $\Diamond p = \bot$. -/
theorem exists_nontrivial_kripkeModel_not_serial_and_modal_extremes :
    ∃ (M : KripkeModel.{0} lukasiewicz3Signature Bool) (u : M.World),
      Nontrivial M.World ∧ ¬ M.InClass .mvd ∧
        M.eval (.box (.var true)) u = 2 ∧
        M.eval (.dia (.var true)) u = 0 := by
  let M : KripkeModel.{0} lukasiewicz3Signature Bool :=
    { World := ℤ
      world_nonempty := ⟨0⟩
      rel := ∅
      val := fun _ _ ↦ 1 }
  refine ⟨M, (0 : ℤ), inferInstance, ?_, ?_, ?_⟩
  · simp only [KripkeModel.inClass_mvd_iff, KripkeModel.isSerial_iff, not_forall, not_exists]
    exact ⟨0, fun _ h ↦ h⟩
  · exact KripkeModel.eval_box_of_succ_empty rfl _
  · exact KripkeModel.eval_dia_of_succ_empty rfl _

end CanonicalBenchmarks

end Papers.arxiv_2501_00489
