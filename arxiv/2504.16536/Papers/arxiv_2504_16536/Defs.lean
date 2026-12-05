module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Hozzová, Nikolaj Bjørner, "Synthesiz3
   This: an SMT-Based Approach for Synthesis with Uncomputable Symbols", arXiv:2504.16536,
   https://arxiv.org/abs/2504.16536. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics

import Mathlib.Data.Finset.Basic

/-!
# Core Definitions for SMT-Based Function Synthesis with Uncomputable Symbols

This module formalizes the foundational definitions of Hozzová and Bjørner (*Synthesiz3 This: an
SMT-Based Approach for Synthesis with Uncomputable Symbols*, arXiv:2504.16536), Sections 2–4:

* Computable/uncomputable signature splits via `FirstOrder.Language.sum` (`L_c.sum L_u`), with
  second-order universal quantification over uncomputable symbols modeled directly by
  quantifying over all `L_u.Structure` expansions of a computable structure `CompModel L_c`.
* Guarded `case ... default ...` programs (`CaseProgram`) and their semantics.
* **Total Function Synthesis** (Section 3.1) and **Partial Function Synthesis** (Definition 2,
  Section 3.3, conditions (3) and (4)).
* **Existential Model-Based Projection** (`IsEMBP`) and **with Realizer** (`IsEMBPR`, Section 4.1).
* Literals, conjunctions, disjunctions, and **unsat cores** (`IsUnsatCore`, Section 2).

## Main definitions

* `Papers.arxiv_2504_16536.CompModel` — a nonempty structure for the computable signature `L_c`.
* `Papers.arxiv_2504_16536.ModelClass` — a class of admissible computable structures (encoding
  the background theory such as EUF, infinite-domain EUF, LIA, or LRA).
* `Papers.arxiv_2504_16536.CaseProgram` — list of guarded computable terms
  `C₁ → r₁ | … | Cₙ → rₙ` interpreted as `case C₁ : r₁; …; default : rₙ`.
* `Papers.arxiv_2504_16536.SynthProblem` — synthesis task `⟨Φ[y], u, y⟩`.
* `Papers.arxiv_2504_16536.IsTotalRealizer` — total function synthesis solution.
* `Papers.arxiv_2504_16536.IsPartialSolution` — maximal partial function synthesis solution
  satisfying conditions (3) and (4).
* `Papers.arxiv_2504_16536.IsEMBP` and `Papers.arxiv_2504_16536.IsEMBPR` — existential
  model-based projection without and with realizer.
* `Papers.arxiv_2504_16536.Literal` and `Papers.arxiv_2504_16536.IsUnsatCore` — literals over
  a first-order language and unsatisfiable cores.

## References

* Petra Hozzová, Nikolaj Bjørner, *Synthesiz3 This: an SMT-Based Approach for Synthesis with
  Uncomputable Symbols*, arXiv:2504.16536 (2025).
-/

public section

namespace Papers.arxiv_2504_16536

open FirstOrder FirstOrder.Language

universe u v u' v' w

/-! ### Structures, Model Classes, and Semantic Validity -/

/-- A nonempty structure interpreting the computable signature `L_c`. -/
structure CompModel (L_c : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- The underlying domain of the structure. -/
  carrier : Type w
  /-- The domain is nonempty. -/
  [nonempty : Nonempty carrier]
  /-- The interpretation of computable function and relation symbols. -/
  [struc : L_c.Structure carrier]

instance instCompModelNonempty {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c) :
    Nonempty M.carrier := M.nonempty

instance instCompModelStruc {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c) :
    L_c.Structure M.carrier := M.struc

/-- A class of admissible structures over the computable signature `L_c`, representing the
background SMT theory (e.g., all models for EUF, infinite models, or models of a first-order
theory `T`). -/
abbrev ModelClass (L_c : Language.{u, v}) := Set (CompModel.{u, v, w} L_c)

/-- All nonempty structures over `L_c` (pure EUF without cardinality restrictions). -/
def allModels (L_c : Language.{u, v}) : ModelClass.{u, v, w} L_c := Set.univ

/-- All infinite structures over `L_c` (infinite-domain EUF, standard for EUF MBP). -/
def infiniteModels (L_c : Language.{u, v}) : ModelClass.{u, v, w} L_c :=
  {M | Infinite M.carrier}

/-- All nonempty structures over `L_c` satisfying a first-order theory `T`. -/
def theoryModels {L_c : Language.{u, v}} (T : L_c.Theory) : ModelClass.{u, v, w} L_c :=
  {M | M.carrier ⊨ T}

@[simp]
theorem mem_allModels {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c) :
    M ∈ allModels L_c := by
  trivial

theorem mem_infiniteModels_iff {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c) :
    M ∈ infiniteModels L_c ↔ Infinite M.carrier := by
  rfl

theorem mem_theoryModels_iff {L_c : Language.{u, v}} (T : L_c.Theory)
    (M : CompModel.{u, v, w} L_c) :
    M ∈ theoryModels T ↔ M.carrier ⊨ T := by
  rfl

/-- A sentence over `L_c` holds in a computable model `M`. -/
def CompModel.ModelsSentence {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (φ : L_c.Sentence) : Prop :=
  M.carrier ⊨ φ

theorem CompModel.modelsSentence_iff {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (φ : L_c.Sentence) :
    M.ModelsSentence φ ↔ M.carrier ⊨ φ := by
  rfl

@[simp]
theorem CompModel.modelsSentence_bot {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c) :
    M.ModelsSentence ⊥ ↔ False := by
  simp [CompModel.ModelsSentence, Sentence.Realize]

@[simp]
theorem CompModel.modelsSentence_top {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c) :
    M.ModelsSentence ⊤ ↔ True := by
  simp [CompModel.ModelsSentence, Sentence.Realize]

@[simp]
theorem CompModel.modelsSentence_not {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (φ : L_c.Sentence) :
    M.ModelsSentence φ.not ↔ ¬ M.ModelsSentence φ := by
  simp [CompModel.ModelsSentence, Sentence.Realize]

theorem CompModel.modelsSentence_sup {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (φ ψ : L_c.Sentence) :
    M.ModelsSentence (φ ⊔ ψ) ↔ M.ModelsSentence φ ∨ M.ModelsSentence ψ := by
  simp [CompModel.ModelsSentence, Sentence.Realize]

theorem CompModel.modelsSentence_inf {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (φ ψ : L_c.Sentence) :
    M.ModelsSentence (φ ⊓ ψ) ↔ M.ModelsSentence φ ∧ M.ModelsSentence ψ := by
  simp [CompModel.ModelsSentence, Sentence.Realize]

/-- A formula `φ[y]` over `L_c` holds in `M` at `y = a`. -/
def CompModel.ModelsAt {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (φ : L_c.Formula Unit) (a : M.carrier) : Prop :=
  φ.Realize (fun _ : Unit => a)

theorem CompModel.modelsAt_iff {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (φ : L_c.Formula Unit) (a : M.carrier) :
    M.ModelsAt φ a ↔ φ.Realize (fun _ : Unit => a) := by
  rfl

/-- Semantic evaluation of a closed computable term `r : L_c.Term Empty` in `M`. -/
noncomputable def CompModel.evalTerm {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (r : L_c.Term Empty) : M.carrier :=
  r.realize Empty.elim

theorem CompModel.evalTerm_eq {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (r : L_c.Term Empty) :
    M.evalTerm r = r.realize Empty.elim := by
  rfl

/-- A sentence over `L_c` is satisfiable in `ℳ`. -/
def IsSatSentence {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (φ : L_c.Sentence) : Prop :=
  ∃ M ∈ ℳ, M.ModelsSentence φ

theorem isSatSentence_iff {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (φ : L_c.Sentence) :
    IsSatSentence ℳ φ ↔ ∃ M ∈ ℳ, M.ModelsSentence φ := by
  rfl

/-- A sentence over `L_c` is valid in `ℳ`. -/
def IsValidSentence {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (φ : L_c.Sentence) : Prop :=
  ∀ M ∈ ℳ, M.ModelsSentence φ

theorem isValidSentence_iff {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (φ : L_c.Sentence) :
    IsValidSentence ℳ φ ↔ ∀ M ∈ ℳ, M.ModelsSentence φ := by
  rfl

/-- A formula `φ[y]` over `L_c` is satisfiable in `ℳ`. -/
def IsSatFormulaY {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (φ : L_c.Formula Unit) : Prop :=
  ∃ M ∈ ℳ, ∃ a : M.carrier, M.ModelsAt φ a

theorem isSatFormulaY_iff {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (φ : L_c.Formula Unit) :
    IsSatFormulaY ℳ φ ↔ ∃ M ∈ ℳ, ∃ a : M.carrier, M.ModelsAt φ a := by
  rfl

/-- In a computable model `M` with an interpretation `su` of the uncomputable symbols `L_u`,
the specification `Φ[y]` holds at `y = a`. -/
def HoldsWithUncomp {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (su : L_u.Structure M.carrier)
    (Φ : (L_c.sum L_u).Formula Unit) (a : M.carrier) : Prop :=
  let _ : L_u.Structure M.carrier := su
  Φ.Realize (fun _ : Unit => a)

theorem holdsWithUncomp_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (su : L_u.Structure M.carrier)
    (Φ : (L_c.sum L_u).Formula Unit) (a : M.carrier) :
    HoldsWithUncomp M su Φ a ↔
      (let _ : L_u.Structure M.carrier := su; Φ.Realize (fun _ : Unit => a)) := by
  rfl

/-- Second-order universal quantification `∀ u, Φ[a]`: for every interpretation of the
uncomputable symbols `L_u` on `M.carrier`, `Φ` holds at `y = a`. -/
def HoldsForallUncomp {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (Φ : (L_c.sum L_u).Formula Unit) (a : M.carrier) : Prop :=
  ∀ su : L_u.Structure M.carrier, HoldsWithUncomp M su Φ a

theorem holdsForallUncomp_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (Φ : (L_c.sum L_u).Formula Unit) (a : M.carrier) :
    HoldsForallUncomp M Φ a ↔ ∀ su : L_u.Structure M.carrier, HoldsWithUncomp M su Φ a := by
  rfl

/-- Syntactic substitution `φ[r/y]` of a closed computable term `r` for `y` in
`φ : L_c.Formula Unit`. -/
def substYComp {L_c : Language.{u, v}} (φ : L_c.Formula Unit) (r : L_c.Term Empty) :
    L_c.Sentence :=
  φ.subst (fun _ : Unit => r)

/-- Syntactic substitution `Φ[r/y]` of a closed computable term `r` into a specification `Φ`. -/
def substYFull {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (Φ : (L_c.sum L_u).Formula Unit) (r : L_c.Term Empty) : (L_c.sum L_u).Sentence :=
  Φ.subst (fun _ : Unit => (LHom.sumInl : L_c →ᴸ L_c.sum L_u).onTerm r)

/-- Embedding a computable sentence `C : L_c.Sentence` into `(L_c.sum L_u).Formula Unit`
(ignoring `y` and all uncomputable symbols). -/
def liftCompSentence {L_c : Language.{u, v}} {L_u : Language.{u', v'}} (C : L_c.Sentence) :
    (L_c.sum L_u).Formula Unit :=
  ((LHom.sumInl : L_c →ᴸ L_c.sum L_u).onSentence C).relabel (Empty.elim : Empty → Unit)

/-- Embedding a computable formula `φ[y]` into `(L_c.sum L_u).Formula Unit`. -/
def liftCompFormulaY {L_c : Language.{u, v}} {L_u : Language.{u', v'}} (φ : L_c.Formula Unit) :
    (L_c.sum L_u).Formula Unit :=
  (LHom.sumInl : L_c →ᴸ L_c.sum L_u).onFormula φ

theorem isQF_onBoundedFormula {L : Language.{u, v}} {L' : Language.{u', v'}} {α : Type*} {n : ℕ}
    (φ : L →ᴸ L') {ψ : L.BoundedFormula α n} (hψ : ψ.IsQF) :
    (φ.onBoundedFormula ψ).IsQF := by
  induction hψ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
      cases h with
      | equal t₁ t₂ => exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)
      | rel R ts => exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.rel _ _)
  | imp _ _ ih₁ ih₂ => exact BoundedFormula.IsQF.imp ih₁ ih₂

theorem isQF_liftCompSentence {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {C : L_c.Sentence} (hC : C.IsQF) :
    (liftCompSentence (L_u := L_u) C).IsQF := by
  exact (isQF_onBoundedFormula (LHom.sumInl : L_c →ᴸ L_c.sum L_u) hC).relabel _

theorem isQF_subst {L : Language.{u, v}} {α β : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (tf : α → L.Term β) :
    (φ.subst tf).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
      cases h with
      | equal t₁ t₂ => exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)
      | rel R ts => exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.rel R _)
  | imp _ _ ih₁ ih₂ => exact BoundedFormula.IsQF.imp ih₁ ih₂

theorem isQF_substYComp {L_c : Language.{u, v}} {φ : L_c.Formula Unit} (hφ : φ.IsQF)
    (r : L_c.Term Empty) :
    (substYComp φ r).IsQF := by
  exact isQF_subst hφ _

theorem modelsSentence_substYComp_iff {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (φ : L_c.Formula Unit) (r : L_c.Term Empty) :
    M.ModelsSentence (substYComp φ r) ↔ M.ModelsAt φ (M.evalTerm r) := by
  simp only [CompModel.ModelsSentence, CompModel.ModelsAt, CompModel.evalTerm, substYComp,
    Sentence.Realize, Formula.Realize]
  rw [BoundedFormula.realize_subst]
  have hr : r.realize (default : Empty → M.carrier) = r.realize Empty.elim := by
    congr 1
    funext e
    exact Empty.elim e
  simp [hr]

theorem realize_substYFull_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (su : L_u.Structure M.carrier)
    (Φ : (L_c.sum L_u).Formula Unit) (r : L_c.Term Empty) :
    (let _ : L_u.Structure M.carrier := su; M.carrier ⊨ substYFull Φ r) ↔
      HoldsWithUncomp M su Φ (M.evalTerm r) := by
  let _ : L_u.Structure M.carrier := su
  change BoundedFormula.Realize
    (Φ.subst (fun _ : Unit => (LHom.sumInl : L_c →ᴸ L_c.sum L_u).onTerm r))
    (default : Empty → M.carrier) (default : Fin 0 → M.carrier) ↔
    BoundedFormula.Realize Φ (fun _ : Unit => r.realize Empty.elim) (default : Fin 0 → M.carrier)
  rw [BoundedFormula.realize_subst]
  have hterm :
      ((LHom.sumInl : L_c →ᴸ L_c.sum L_u).onTerm r).realize (default : Empty → M.carrier) =
        r.realize Empty.elim := by
    rw [LHom.realize_onTerm]
    congr 1
    funext e
    exact Empty.elim e
  simp [hterm]

theorem holdsWithUncomp_liftCompSentence_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (su : L_u.Structure M.carrier)
    (C : L_c.Sentence) (a : M.carrier) :
    HoldsWithUncomp M su (liftCompSentence (L_u := L_u) C) a ↔ M.ModelsSentence C := by
  let _ : L_u.Structure M.carrier := su
  change (((LHom.sumInl : L_c →ᴸ L_c.sum L_u).onSentence C).relabel Empty.elim).Realize
    (fun _ : Unit => a) ↔ M.carrier ⊨ C
  rw [Formula.realize_relabel]
  have hfun : (fun _ : Unit => a) ∘ (Empty.elim : Empty → Unit) = default := by
    funext e
    exact Empty.elim e
  rw [hfun]
  exact LHom.realize_onSentence (M := M.carrier) (LHom.sumInl : L_c →ᴸ L_c.sum L_u) C

theorem holdsWithUncomp_liftCompFormulaY_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (su : L_u.Structure M.carrier)
    (φ : L_c.Formula Unit) (a : M.carrier) :
    HoldsWithUncomp M su (liftCompFormulaY (L_u := L_u) φ) a ↔ M.ModelsAt φ a := by
  let _ : L_u.Structure M.carrier := su
  exact LHom.realize_onFormula (LHom.sumInl : L_c →ᴸ L_c.sum L_u) φ

theorem holdsWithUncomp_inf_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (su : L_u.Structure M.carrier)
    (Φ Ψ : (L_c.sum L_u).Formula Unit) (a : M.carrier) :
    HoldsWithUncomp M su (Φ ⊓ Ψ) a ↔ HoldsWithUncomp M su Φ a ∧ HoldsWithUncomp M su Ψ a := by
  let _ : L_u.Structure M.carrier := su
  exact BoundedFormula.realize_inf

theorem holdsForallUncomp_inf_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (Φ Ψ : (L_c.sum L_u).Formula Unit) (a : M.carrier) :
    HoldsForallUncomp M (Φ ⊓ Ψ) a ↔
      HoldsForallUncomp M Φ a ∧ HoldsForallUncomp M Ψ a := by
  constructor
  · intro h
    exact ⟨fun su => (holdsWithUncomp_inf_iff M su Φ Ψ a).mp (h su) |>.1,
      fun su => (holdsWithUncomp_inf_iff M su Φ Ψ a).mp (h su) |>.2⟩
  · rintro ⟨h1, h2⟩ su
    exact (holdsWithUncomp_inf_iff M su Φ Ψ a).mpr ⟨h1 su, h2 su⟩

theorem holdsForallUncomp_liftCompSentence_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) [Nonempty (L_u.Structure M.carrier)]
    (C : L_c.Sentence) (a : M.carrier) :
    HoldsForallUncomp M (liftCompSentence (L_u := L_u) C) a ↔ M.ModelsSentence C := by
  constructor
  · intro h
    obtain ⟨su⟩ := ‹Nonempty (L_u.Structure M.carrier)›
    exact (holdsWithUncomp_liftCompSentence_iff M su C a).mp (h su)
  · intro h su
    exact (holdsWithUncomp_liftCompSentence_iff M su C a).mpr h

/-- Every nonempty carrier admits at least one structure for any language `L_u`. -/
theorem nonempty_structure (L_u : Language.{u', v'}) (M : Type w) [Nonempty M] :
    Nonempty (L_u.Structure M) := by
  let _ : Inhabited M := Classical.inhabited_of_nonempty ‹Nonempty M›
  exact ⟨Inhabited.trivialStructure L_u⟩

/-! ### Case Programs (Realizers) -/

/-- A guarded case program `C₁ → r₁ | … | Cₙ → rₙ` over the computable signature `L_c`,
interpreted as `case C₁ : r₁; …; case Cₙ₋₁ : rₙ₋₁; default : rₙ` (Section 2). -/
abbrev CaseProgram (L_c : Language.{u, v}) := List (L_c.Sentence × L_c.Term Empty)

/-- All condition guards in a case program are quantifier-free. -/
def CaseProgram.IsQF {L_c : Language.{u, v}} (R : CaseProgram L_c) : Prop :=
  ∀ p ∈ R, p.1.IsQF

/-- Single-term realizer represented as a one-branch default program `⊤ → r`. -/
def CaseProgram.single {L_c : Language.{u, v}} (r : L_c.Term Empty) : CaseProgram L_c :=
  [(⊤, r)]

/-- Disjunction of all guards `C₁ ∨ … ∨ Cₙ` of a case program. -/
def CaseProgram.guardDisj {L_c : Language.{u, v}} (R : CaseProgram L_c) : L_c.Sentence :=
  (R.map Prod.fst).foldr (· ⊔ ·) ⊥

/-- Evaluation of `case C₁ : r₁; …; case Cₙ₋₁ : rₙ₋₁; default : rₙ` in `M`, with fallback `d`
used only when `R` is empty (in which case the domain condition `C` is `⊥`). -/
noncomputable def CaseProgram.eval {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c) :
    CaseProgram L_c → M.carrier → M.carrier
  | [], d => d
  | [(_, r)], _ => M.evalTerm r
  | (c, r) :: rest, d =>
      have _ := Classical.dec (M.ModelsSentence c)
      if M.ModelsSentence c then M.evalTerm r else CaseProgram.eval M rest d

@[simp]
theorem CaseProgram.eval_nil {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (d : M.carrier) :
    CaseProgram.eval M [] d = d := by
  rfl

@[simp]
theorem CaseProgram.eval_single {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (r : L_c.Term Empty) (d : M.carrier) :
    CaseProgram.eval M (CaseProgram.single r) d = M.evalTerm r := by
  rfl

theorem CaseProgram.eval_two {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (c₁ c₂ : L_c.Sentence) (r₁ r₂ : L_c.Term Empty) (d : M.carrier) :
    CaseProgram.eval M [(c₁, r₁), (c₂, r₂)] d =
      (have _ := Classical.dec (M.ModelsSentence c₁);
        if M.ModelsSentence c₁ then M.evalTerm r₁ else M.evalTerm r₂) := by
  rfl

theorem CaseProgram.isQF_iff {L_c : Language.{u, v}} (R : CaseProgram L_c) :
    R.IsQF ↔ ∀ p ∈ R, p.1.IsQF := by
  rfl

theorem CaseProgram.isQF_single {L_c : Language.{u, v}} (r : L_c.Term Empty) :
    CaseProgram.IsQF (CaseProgram.single r) := by
  intro p hp
  simp only [CaseProgram.single, List.mem_singleton] at hp
  rw [hp]
  exact BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum

theorem CaseProgram.isQF_nil {L_c : Language.{u, v}} :
    CaseProgram.IsQF ([] : CaseProgram L_c) := by
  intro _ h
  cases h

theorem CaseProgram.isQF_append {L_c : Language.{u, v}} {R₁ R₂ : CaseProgram L_c}
    (h₁ : R₁.IsQF) (h₂ : R₂.IsQF) : (R₁ ++ R₂).IsQF := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h₁ p hp
  · exact h₂ p hp

theorem CaseProgram.eval_eq_of_ne_nil {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (R : CaseProgram L_c) (hR : R ≠ []) (d₁ d₂ : M.carrier) :
    CaseProgram.eval M R d₁ = CaseProgram.eval M R d₂ := by
  induction R with
  | nil => exact absurd rfl hR
  | cons hd tl ih =>
      cases tl with
      | nil => rfl
      | cons hd' tl' =>
          simp only [CaseProgram.eval]
          split_ifs
          · rfl
          · exact ih (List.cons_ne_nil _ _)

theorem CaseProgram.eval_mem_terms {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c)
    (R : CaseProgram L_c) (hR : R ≠ []) (d : M.carrier) :
    ∃ p ∈ R, CaseProgram.eval M R d = M.evalTerm p.2 := by
  induction R with
  | nil => exact absurd rfl hR
  | cons hd tl ih =>
      cases tl with
      | nil => exact ⟨hd, List.mem_singleton_self _, rfl⟩
      | cons hd' tl' =>
          simp only [CaseProgram.eval]
          split_ifs
          · exact ⟨hd, List.mem_cons_self, rfl⟩
          · obtain ⟨p, hp, hval⟩ := ih (List.cons_ne_nil _ _)
            exact ⟨p, List.mem_cons_of_mem _ hp, hval⟩

theorem CaseProgram.eval_satisfies_of_guards {L_c : Language.{u, v}}
    (M : CompModel.{u, v, w} L_c) (R : CaseProgram L_c) (P : M.carrier → Prop)
    (hbranches : ∀ p ∈ R, M.ModelsSentence p.1 → P (M.evalTerm p.2))
    (hcov : ∃ p ∈ R, M.ModelsSentence p.1) (d : M.carrier) :
    P (CaseProgram.eval M R d) := by
  induction R with
  | nil =>
      obtain ⟨_, hp, _⟩ := hcov
      cases hp
  | cons hd tl ih =>
      cases tl with
      | nil =>
          obtain ⟨p, hp, hMp⟩ := hcov
          rw [List.mem_singleton] at hp
          subst hp
          exact hbranches p (List.mem_singleton_self _) hMp
      | cons hd' tl' =>
          simp only [CaseProgram.eval]
          split_ifs with hhd
          · exact hbranches hd List.mem_cons_self hhd
          · apply ih (fun p hp => hbranches p (List.mem_cons_of_mem _ hp))
            obtain ⟨p, hp, hMp⟩ := hcov
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact absurd hMp hhd
            · exact ⟨p, hp', hMp⟩

theorem CaseProgram.models_guardDisj_iff {L_c : Language.{u, v}}
    (M : CompModel.{u, v, w} L_c) (R : CaseProgram L_c) :
    M.ModelsSentence R.guardDisj ↔ ∃ p ∈ R, M.ModelsSentence p.1 := by
  simp only [CompModel.ModelsSentence, CaseProgram.guardDisj, Sentence.Realize, Formula.Realize]
  rw [BoundedFormula.realize_foldr_sup]
  constructor
  · rintro ⟨φ, hφ, hreal⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
    exact ⟨p, hp, hreal⟩
  · rintro ⟨p, hp, hreal⟩
    exact ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hreal⟩

/-- `R` satisfies `∀ u, Φ[R]` in `M` (for all default fallbacks when `R = []`, and uniquely
independent of the fallback whenever `R ≠ []`). -/
def ProgramRealizesSpec {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (Φ : (L_c.sum L_u).Formula Unit) (R : CaseProgram L_c) :
    Prop :=
  ∀ d : M.carrier, HoldsForallUncomp M Φ (CaseProgram.eval M R d)

theorem programRealizesSpec_single_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (Φ : (L_c.sum L_u).Formula Unit) (r : L_c.Term Empty) :
    ProgramRealizesSpec M Φ (CaseProgram.single r) ↔
      HoldsForallUncomp M Φ (M.evalTerm r) := by
  constructor
  · intro h
    obtain ⟨d⟩ := M.nonempty
    simpa [ProgramRealizesSpec] using h d
  · intro h d
    simpa [ProgramRealizesSpec] using h

/-! ### Total and Partial Function Synthesis (Definitions 1 & 2) -/

/-- A function synthesis problem `⟨Φ[y], u, y⟩` (Section 3.1 / Definition 1 and Section 3.3 /
Definition 2): `Φ` is a quantifier-free formula over `L_c.sum L_u` with free variable `y : Unit`. -/
structure SynthProblem (L_c : Language.{u, v}) (L_u : Language.{u', v'}) where
  /-- The synthesis specification `Φ[y]`. -/
  spec : (L_c.sum L_u).Formula Unit
  /-- The specification is quantifier-free. -/
  isQF : spec.IsQF

/-- **Definition 1 (Total Function Synthesis, Section 3.1)**:
a nonempty quantifier-free computable case program `R` is a total realizer for `P` over `ℳ`
if `Φ[R/y]` holds in every admissible model `M ∈ ℳ` under every interpretation of `L_u`. -/
def IsTotalRealizer {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u) (R : CaseProgram L_c) : Prop :=
  R ≠ [] ∧ R.IsQF ∧ ∀ M ∈ ℳ, ProgramRealizesSpec M P.spec R

/-- **Sufficient condition (3) of Partial Function Synthesis (Definition 2, Section 3.3)**:
`C` is a quantifier-free computable formula, `R` is a quantifier-free computable program, and
`C → ∀ u, Φ[R]` holds in every admissible model `M ∈ ℳ`. -/
def SatisfiesSufficientCond {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u)
    (C : L_c.Sentence) (R : CaseProgram L_c) : Prop :=
  C.IsQF ∧ R.IsQF ∧ ∀ M ∈ ℳ, M.ModelsSentence C → ProgramRealizesSpec M P.spec R

/-- **Maximal condition (4) of Partial Function Synthesis (Definition 2, Section 3.3)**:
`(∃ y, ∀ u, Φ[y]) → C` holds in every admissible model `M ∈ ℳ`. -/
def SatisfiesMaximalCond {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u) (C : L_c.Sentence) : Prop :=
  ∀ M ∈ ℳ, (∃ a : M.carrier, HoldsForallUncomp M P.spec a) → M.ModelsSentence C

/-- **Definition 2 (Partial Function Synthesis, Section 3.3)**:
`⟨C, R⟩` is a maximal solution for the partial synthesis problem `P` over `ℳ` iff it satisfies
both the sufficient condition (3) and the maximal condition (4). -/
def IsPartialSolution {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u)
    (C : L_c.Sentence) (R : CaseProgram L_c) : Prop :=
  SatisfiesSufficientCond ℳ P C R ∧ SatisfiesMaximalCond ℳ P C

theorem programRealizesSpec_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (Φ : (L_c.sum L_u).Formula Unit) (R : CaseProgram L_c) :
    ProgramRealizesSpec M Φ R ↔
      ∀ d : M.carrier, HoldsForallUncomp M Φ (CaseProgram.eval M R d) := by
  rfl

theorem isTotalRealizer_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u) (R : CaseProgram L_c) :
    IsTotalRealizer ℳ P R ↔ R ≠ [] ∧ R.IsQF ∧ ∀ M ∈ ℳ, ProgramRealizesSpec M P.spec R := by
  rfl

theorem satisfiesSufficientCond_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u)
    (C : L_c.Sentence) (R : CaseProgram L_c) :
    SatisfiesSufficientCond ℳ P C R ↔
      C.IsQF ∧ R.IsQF ∧ ∀ M ∈ ℳ, M.ModelsSentence C → ProgramRealizesSpec M P.spec R := by
  rfl

theorem satisfiesMaximalCond_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u) (C : L_c.Sentence) :
    SatisfiesMaximalCond ℳ P C ↔
      ∀ M ∈ ℳ, (∃ a : M.carrier, HoldsForallUncomp M P.spec a) → M.ModelsSentence C := by
  rfl

theorem isPartialSolution_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u)
    (C : L_c.Sentence) (R : CaseProgram L_c) :
    IsPartialSolution ℳ P C R ↔
      SatisfiesSufficientCond ℳ P C R ∧ SatisfiesMaximalCond ℳ P C := by
  rfl

theorem isTotalRealizer_of_partialSolution_valid {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {C : L_c.Sentence} {R : CaseProgram L_c}
    (hsol : IsPartialSolution ℳ P C R) (hRne : R ≠ []) (hC : IsValidSentence ℳ C) :
    IsTotalRealizer ℳ P R :=
  ⟨hRne, hsol.1.2.1, fun M hM => hsol.1.2.2 M hM (hC M hM)⟩

theorem isPartialSolution_top_of_total {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u} {R : CaseProgram L_c}
    (htot : IsTotalRealizer ℳ P R) :
    IsPartialSolution ℳ P ⊤ R := by
  refine ⟨⟨BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum,
    htot.2.1, fun M hM _ => htot.2.2 M hM⟩, fun M _ _ => ?_⟩
  simp [CompModel.ModelsSentence, Sentence.Realize]

/-! ### Existential Model-Based Projection (`∃MBP` and `∃MBPR`, Section 4.1) -/

/-- **Definition 3a (`∃MBP` for projecting the variable `y`, Section 4.1)**:
given a quantifier-free formula `Φ[y]` over `L_c` and `M ∈ ℳ` with `M ⊨ Φ[a]`, a quantifier-free
sentence `π : L_c.Sentence` is an existential model-based projection if `M ⊨ π` and
`π → ∃ y, Φ[y]` is valid over `ℳ`. -/
def IsEMBPY {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (M : CompModel.{u, v, w} L_c) (Φ : L_c.Formula Unit) (π : L_c.Sentence) : Prop :=
  π.IsQF ∧ M.ModelsSentence π ∧
    ∀ N ∈ ℳ, N.ModelsSentence π → ∃ b : N.carrier, N.ModelsAt Φ b

/-- **Definition 3a (`∃MBP` for projecting uncomputable symbols `L_u`, Section 4.1 / 4.2)**:
given a quantifier-free formula `Φ[y]` over `L_c.sum L_u` and a model `(M, su, a)` satisfying `Φ`,
a quantifier-free formula `π : L_c.Formula Unit` (free of `L_u`) is an existential model-based
projection if `M ⊨ π[a]` and `π[y] → ∃ u, Φ[y]` is valid over `ℳ`. -/
def IsEMBPUncomp {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (Φ : (L_c.sum L_u).Formula Unit) (π : L_c.Formula Unit) : Prop :=
  π.IsQF ∧ M.ModelsAt π a ∧
    ∀ N ∈ ℳ, ∀ b : N.carrier, N.ModelsAt π b →
      ∃ su : L_u.Structure N.carrier, HoldsWithUncomp N su Φ b

/-- **Definition 3b (`∃MBPR` — Model-Based Projection with Realizer, Section 4.1)**:
given a quantifier-free formula `Φ[y]` over `L_c`, a pair `⟨π, r⟩` with `π : L_c.Sentence` and
`r : L_c.Term Empty` (neither containing `y`) is an `∃MBPR` if `π` is quantifier-free,
satisfiable in `ℳ`, and `π → Φ[r/y]` is valid over `ℳ`. -/
def IsEMBPR {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (Φ : L_c.Formula Unit) (π : L_c.Sentence) (r : L_c.Term Empty) : Prop :=
  π.IsQF ∧ IsSatSentence ℳ π ∧
    ∀ N ∈ ℳ, N.ModelsSentence π → N.ModelsAt Φ (N.evalTerm r)

theorem isEMBPY_iff {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (M : CompModel.{u, v, w} L_c) (Φ : L_c.Formula Unit) (π : L_c.Sentence) :
    IsEMBPY ℳ M Φ π ↔
      π.IsQF ∧ M.ModelsSentence π ∧
        ∀ N ∈ ℳ, N.ModelsSentence π → ∃ b : N.carrier, N.ModelsAt Φ b := by
  rfl

theorem isEMBPUncomp_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (Φ : (L_c.sum L_u).Formula Unit) (π : L_c.Formula Unit) :
    IsEMBPUncomp ℳ M a Φ π ↔
      π.IsQF ∧ M.ModelsAt π a ∧
        ∀ N ∈ ℳ, ∀ b : N.carrier, N.ModelsAt π b →
          ∃ su : L_u.Structure N.carrier, HoldsWithUncomp N su Φ b := by
  rfl

theorem isEMBPR_iff {L_c : Language.{u, v}} (ℳ : ModelClass.{u, v, w} L_c)
    (Φ : L_c.Formula Unit) (π : L_c.Sentence) (r : L_c.Term Empty) :
    IsEMBPR ℳ Φ π r ↔
      π.IsQF ∧ IsSatSentence ℳ π ∧
        ∀ N ∈ ℳ, N.ModelsSentence π → N.ModelsAt Φ (N.evalTerm r) := by
  rfl

theorem isEMBPR_exists_iff_exists_sat_subst {L_c : Language.{u, v}}
    (ℳ : ModelClass.{u, v, w} L_c) {Φ : L_c.Formula Unit} (hΦ : Φ.IsQF) :
    (∃ π r, IsEMBPR ℳ Φ π r) ↔
      ∃ r : L_c.Term Empty, IsSatSentence ℳ (substYComp Φ r) := by
  constructor
  · rintro ⟨π, r, _, ⟨N, hN, hNπ⟩, himp⟩
    exact ⟨r, N, hN, (modelsSentence_substYComp_iff N Φ r).mpr (himp N hN hNπ)⟩
  · rintro ⟨r, hsat⟩
    refine ⟨substYComp Φ r, r, isQF_subst hΦ _, hsat, fun N _ hN => ?_⟩
    exact (modelsSentence_substYComp_iff N Φ r).mp hN

/-! ### Literals and Unsat Cores (Section 2) -/

/-- A first-order literal (positive or negated atomic formula) over language `L` and
variables `α`. -/
inductive Literal (L : Language.{u, v}) (α : Type*) : Type max u v _
  /-- Positive equality `t₁ ≃ t₂`. -/
  | eq (t₁ t₂ : L.Term α) : Literal L α
  /-- Negative equality (disequality) `t₁ ≄ t₂`. -/
  | neq (t₁ t₂ : L.Term α) : Literal L α
  /-- Positive relational atom `R(ts)`. -/
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term α) : Literal L α
  /-- Negative relational atom `¬R(ts)`. -/
  | nrel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term α) : Literal L α

/-- The complement `ℓ̄` of a literal `ℓ` (Section 2). -/
def Literal.compl {L : Language.{u, v}} {α : Type*} : Literal L α → Literal L α
  | .eq t₁ t₂ => .neq t₁ t₂
  | .neq t₁ t₂ => .eq t₁ t₂
  | .rel R ts => .nrel R ts
  | .nrel R ts => .rel R ts

@[simp]
theorem Literal.compl_eq {L : Language.{u, v}} {α : Type*} (t₁ t₂ : L.Term α) :
    (Literal.eq t₁ t₂).compl = Literal.neq t₁ t₂ := by
  rfl

@[simp]
theorem Literal.compl_neq {L : Language.{u, v}} {α : Type*} (t₁ t₂ : L.Term α) :
    (Literal.neq t₁ t₂).compl = Literal.eq t₁ t₂ := by
  rfl

@[simp]
theorem Literal.compl_rel {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term α) :
    (Literal.rel R ts).compl = Literal.nrel R ts := by
  rfl

@[simp]
theorem Literal.compl_nrel {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term α) :
    (Literal.nrel R ts).compl = Literal.rel R ts := by
  rfl

@[simp]
theorem Literal.compl_compl {L : Language.{u, v}} {α : Type*} (ℓ : Literal L α) :
    ℓ.compl.compl = ℓ := by
  cases ℓ <;> rfl

theorem Literal.compl_ne_self {L : Language.{u, v}} {α : Type*} (ℓ : Literal L α) :
    ℓ.compl ≠ ℓ := by
  cases ℓ <;> intro h <;> cases h

/-- Conversion of a literal into a quantifier-free `FirstOrder.Language.Formula`. -/
def Literal.toFormula {L : Language.{u, v}} {α : Type*} : Literal L α → L.Formula α
  | .eq t₁ t₂ => t₁.equal t₂
  | .neq t₁ t₂ => (t₁.equal t₂).not
  | .rel R ts => R.formula ts
  | .nrel R ts => (R.formula ts).not

theorem Literal.isQF_toFormula {L : Language.{u, v}} {α : Type*} (ℓ : Literal L α) :
    ℓ.toFormula.IsQF := by
  cases ℓ with
  | eq _ _ => exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)
  | neq _ _ =>
      exact BoundedFormula.IsQF.imp
        (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
        BoundedFormula.IsQF.falsum
  | rel R ts => exact Relations.isQF R _
  | nrel R ts => exact BoundedFormula.IsQF.imp (Relations.isQF R _) BoundedFormula.IsQF.falsum

theorem Literal.realize_compl {L : Language.{u, v}} {α : Type*} {M : Type w}
    [L.Structure M] (ℓ : Literal L α) (v : α → M) :
    ℓ.compl.toFormula.Realize v ↔ ¬ ℓ.toFormula.Realize v := by
  cases ℓ <;> simp [Literal.compl, Literal.toFormula]

theorem Literal.realize_eq_iff {L : Language.{u, v}} {α : Type*} {M : Type w}
    [L.Structure M] (t₁ t₂ : L.Term α) (v : α → M) :
    (Literal.eq t₁ t₂).toFormula.Realize v ↔ t₁.realize v = t₂.realize v := by
  simp [Literal.toFormula, Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual,
    Term.realize_relabel, Sum.elim_comp_inl]

theorem Literal.realize_neq_iff {L : Language.{u, v}} {α : Type*} {M : Type w}
    [L.Structure M] (t₁ t₂ : L.Term α) (v : α → M) :
    (Literal.neq t₁ t₂).toFormula.Realize v ↔ t₁.realize v ≠ t₂.realize v := by
  simp [Literal.toFormula, Formula.Realize, Term.equal, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl]

theorem Literal.realize_rel_iff {L : Language.{u, v}} {α : Type*} {M : Type w}
    [L.Structure M] {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term α) (v : α → M) :
    (Literal.rel R ts).toFormula.Realize v ↔
      Structure.RelMap R (fun i => (ts i).realize v) := by
  simp [Literal.toFormula, Formula.Realize, Relations.formula, BoundedFormula.realize_rel,
    Term.realize_relabel, Sum.elim_comp_inl]

theorem Literal.realize_nrel_iff {L : Language.{u, v}} {α : Type*} {M : Type w}
    [L.Structure M] {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term α) (v : α → M) :
    (Literal.nrel R ts).toFormula.Realize v ↔
      ¬ Structure.RelMap R (fun i => (ts i).realize v) := by
  simp [Literal.toFormula, Formula.Realize, Relations.formula, BoundedFormula.realize_not,
    BoundedFormula.realize_rel, Term.realize_relabel, Sum.elim_comp_inl]

/-- Conjunction of a list of literals as a formula. -/
def conjLiterals {L : Language.{u, v}} {α : Type*} (ls : List (Literal L α)) : L.Formula α :=
  (ls.map Literal.toFormula).foldr (· ⊓ ·) ⊤

/-- Disjunction of a list of literals as a formula. -/
def disjLiterals {L : Language.{u, v}} {α : Type*} (ls : List (Literal L α)) : L.Formula α :=
  (ls.map Literal.toFormula).foldr (· ⊔ ·) ⊥

theorem isQF_conjLiterals {L : Language.{u, v}} {α : Type*} (ls : List (Literal L α)) :
    (conjLiterals ls).IsQF := by
  induction ls with
  | nil => exact BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum
  | cons ℓ rest ih => exact BoundedFormula.IsQF.inf ℓ.isQF_toFormula ih

theorem isQF_disjLiterals {L : Language.{u, v}} {α : Type*} (ls : List (Literal L α)) :
    (disjLiterals ls).IsQF := by
  induction ls with
  | nil => exact BoundedFormula.IsQF.falsum
  | cons ℓ rest ih => exact BoundedFormula.IsQF.sup ℓ.isQF_toFormula ih

theorem realize_conjLiterals_iff {L : Language.{u, v}} {α : Type*} {M : Type w}
    [L.Structure M] (ls : List (Literal L α)) (v : α → M) :
    (conjLiterals ls).Realize v ↔ ∀ ℓ ∈ ls, ℓ.toFormula.Realize v := by
  simp only [conjLiterals, Formula.Realize]
  rw [BoundedFormula.realize_foldr_inf]
  constructor
  · intro h ℓ hℓ
    exact h ℓ.toFormula (List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩)
  · intro h φ hφ
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hφ
    exact h ℓ hℓ

theorem realize_disjLiterals_iff {L : Language.{u, v}} {α : Type*} {M : Type w}
    [L.Structure M] (ls : List (Literal L α)) (v : α → M) :
    (disjLiterals ls).Realize v ↔ ∃ ℓ ∈ ls, ℓ.toFormula.Realize v := by
  simp only [disjLiterals, Formula.Realize]
  rw [BoundedFormula.realize_foldr_sup]
  constructor
  · rintro ⟨φ, hφ, hreal⟩
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hφ
    exact ⟨ℓ, hℓ, hreal⟩
  · rintro ⟨ℓ, hℓ, hreal⟩
    exact ⟨ℓ.toFormula, List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩, hreal⟩

/-- **Unsat Core** `Core(L, F)` (Section 2): when `L ∧ F` is unsatisfiable over `ℳ`, a subset
`C ⊆ L` such that `C ∧ F` is unsatisfiable over `ℳ`. -/
def IsUnsatCore {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (ls core : List (Literal (L_c.sum L_u) Unit)) (F : (L_c.sum L_u).Formula Unit) : Prop :=
  (∀ ℓ ∈ core, ℓ ∈ ls) ∧
    ∀ M ∈ ℳ, ∀ (su : L_u.Structure M.carrier) (a : M.carrier),
      ¬ (HoldsWithUncomp M su (conjLiterals core) a ∧ HoldsWithUncomp M su F a)

theorem isUnsatCore_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (ls core : List (Literal (L_c.sum L_u) Unit)) (F : (L_c.sum L_u).Formula Unit) :
    IsUnsatCore ℳ ls core F ↔
      (∀ ℓ ∈ core, ℓ ∈ ls) ∧
        ∀ M ∈ ℳ, ∀ (su : L_u.Structure M.carrier) (a : M.carrier),
          ¬ (HoldsWithUncomp M su (conjLiterals core) a ∧ HoldsWithUncomp M su F a) := by
  rfl

theorem isUnsatCore_self {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {ls : List (Literal (L_c.sum L_u) Unit)}
    {F : (L_c.sum L_u).Formula Unit}
    (hunsat : ∀ M ∈ ℳ, ∀ (su : L_u.Structure M.carrier) (a : M.carrier),
      ¬ (HoldsWithUncomp M su (conjLiterals ls) a ∧ HoldsWithUncomp M su F a)) :
    IsUnsatCore ℳ ls ls F :=
  ⟨fun _ h => h, hunsat⟩

/-- Lifting a computable literal over `L_c` into `L_c.sum L_u`. -/
def Literal.liftComp {L_c : Language.{u, v}} {L_u : Language.{u', v'}} {α : Type*} :
    Literal L_c α → Literal (L_c.sum L_u) α
  | .eq t₁ t₂ => .eq (LHom.sumInl.onTerm t₁) (LHom.sumInl.onTerm t₂)
  | .neq t₁ t₂ => .neq (LHom.sumInl.onTerm t₁) (LHom.sumInl.onTerm t₂)
  | .rel R ts => .rel (LHom.sumInl.onRelation R) (fun i => LHom.sumInl.onTerm (ts i))
  | .nrel R ts => .nrel (LHom.sumInl.onRelation R) (fun i => LHom.sumInl.onTerm (ts i))

theorem Literal.liftComp_compl {L_c : Language.{u, v}} {L_u : Language.{u', v'}} {α : Type*}
    (ℓ : Literal L_c α) :
    (ℓ.compl).liftComp (L_u := L_u) = (ℓ.liftComp (L_u := L_u)).compl := by
  cases ℓ <;> rfl

theorem Literal.realize_liftComp {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (su : L_u.Structure M.carrier)
    (ℓ : Literal L_c Unit) (a : M.carrier) :
    HoldsWithUncomp M su (ℓ.liftComp (L_u := L_u)).toFormula a ↔ M.ModelsAt ℓ.toFormula a := by
  let _ : L_u.Structure M.carrier := su
  have hterm : ∀ t : L_c.Term Unit,
      Term.realize (Sum.elim (fun _ : Unit => a) (default : Fin 0 → M.carrier))
        (Term.relabel Sum.inl ((LHom.sumInl : L_c →ᴸ L_c.sum L_u).onTerm t)) =
      Term.realize (Sum.elim (fun _ : Unit => a) (default : Fin 0 → M.carrier))
        (Term.relabel Sum.inl t) := by
    intro t
    rw [Term.realize_relabel, Term.realize_relabel, Sum.elim_comp_inl,
      LHom.realize_onTerm]
  cases ℓ with
  | eq t₁ t₂ =>
      simp only [HoldsWithUncomp, CompModel.ModelsAt, Literal.liftComp, Literal.toFormula,
        Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual, hterm]
  | neq t₁ t₂ =>
      simp only [HoldsWithUncomp, CompModel.ModelsAt, Literal.liftComp, Literal.toFormula,
        Formula.Realize, Term.equal, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        hterm]
  | rel R ts =>
      simp only [HoldsWithUncomp, CompModel.ModelsAt, Literal.liftComp, Literal.toFormula,
        Formula.Realize, Relations.formula, BoundedFormula.realize_rel, LHom.map_onRelation,
        hterm]
  | nrel R ts =>
      simp only [HoldsWithUncomp, CompModel.ModelsAt, Literal.liftComp, Literal.toFormula,
        Formula.Realize, Relations.formula, BoundedFormula.realize_not, BoundedFormula.realize_rel,
        LHom.map_onRelation, hterm]

theorem realize_conjLiterals_liftComp {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (su : L_u.Structure M.carrier)
    (ls : List (Literal L_c Unit)) (a : M.carrier) :
    HoldsWithUncomp M su (conjLiterals (ls.map (Literal.liftComp (L_u := L_u)))) a ↔
      M.ModelsAt (conjLiterals ls) a := by
  let _ : L_u.Structure M.carrier := su
  simp only [HoldsWithUncomp, CompModel.ModelsAt, realize_conjLiterals_iff]
  constructor
  · intro h ℓ hℓ
    exact (Literal.realize_liftComp M su ℓ a).mp (h _ (List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩))
  · intro h ℓ' hℓ'
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hℓ'
    exact (Literal.realize_liftComp M su ℓ a).mpr (h ℓ hℓ)

end Papers.arxiv_2504_16536
