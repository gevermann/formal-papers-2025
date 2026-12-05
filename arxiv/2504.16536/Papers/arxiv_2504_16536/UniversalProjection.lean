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

public import Papers.arxiv_2504_16536.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Universal Model-Based Projection Using Cores and Correction Sets (Section 4.2)

This module formalizes the theory and algorithm of Section 4.2 of Hozzová and Bjørner
(arXiv:2504.16536):

* **Core-projection equivalence chain** (lines 677–694): equivalence of `∀ u, Φ` with
  `(∀ u, Φ) ∧ ⋀ ¬ Cᵢ'`, sufficient core sets, and early-termination implicants.
* **Negation Normal Form (`NNFFormula`) and Claim 1 of Remark `remark:umbp`** (lines 762–775):
  both directions of propositional NNF polarity sufficiency for enumerating conflicts with `Φ`
  and `¬Φ`.
* **Algorithm 3** (`alg:universal-project-loop`, lines 716–741): state-transition semantics
  `UProjState`, `UProjStep`, `UProjReturn`, and `UProjExec`.
* **Proposition 3** (`prop:uproject-correct`, lines 743–753): every non-`⊥` output `π^∀` of
  Algorithm 3 is quantifier-free over `c ∪ {y}`, satisfiable, and entails `∀ u, Φ`.
* **Remark 2** (`remark:umbp`, lines 756–785): loop invariants for projection clauses `O` and
  correction sets `S`, no-false-`⊥` guarantee when `O` (or `L_c`) covers an implicant, and finite
  termination and completeness when Step-4 projections range over a finite literal pool.

Examples 8 and 9 (`ex:fu_is_a` and `ex:workshop-umbp`) are formalized in
`Papers.arxiv_2504_16536.UniversalProjectionExamples`.

## Main definitions

* `Papers.arxiv_2504_16536.NNFFormula`
* `Papers.arxiv_2504_16536.UProjState`
* `Papers.arxiv_2504_16536.UProjStep`
* `Papers.arxiv_2504_16536.UProjReturn`
* `Papers.arxiv_2504_16536.UProjExec`

## Main results

* `Papers.arxiv_2504_16536.core_projection_equiv_chain` — lines 677–683 equivalence chain.
* `Papers.arxiv_2504_16536.remark_2_nnf_polarity_sufficiency` — Claim 1 of Remark 2.
* `Papers.arxiv_2504_16536.proposition_3_uproject_correct` — Proposition 3.
* `Papers.arxiv_2504_16536.uproj_projClauses_sound` — projection-clause loop invariant.
* `Papers.arxiv_2504_16536.uproj_corrSets_preserve_implicant` — correction-set loop invariant.
* `Papers.arxiv_2504_16536.remark_2_termination_and_completeness` — finite termination and
  completeness of Algorithm 3 under a finite projection literal pool.

## References

* Petra Hozzová, Nikolaj Bjørner, *Synthesiz3 This: an SMT-Based Approach for Synthesis with
  Uncomputable Symbols*, arXiv:2504.16536 (2025).
-/

public section

namespace Papers.arxiv_2504_16536

open FirstOrder FirstOrder.Language

universe u v u' v' w

/-! ### Core-Projection Equivalence Chain (lines 677–694) -/

/-- **Core-projection equivalence chain (lines 677–683)**:
given `Φ` and pairs `(Cᵢ, Cᵢ')` such that each core `Cᵢ` is inconsistent with `Φ` and each
projection `Cᵢ'` satisfies `Cᵢ' → ∃ u, Cᵢ` (equivalently `(∀ u, ¬Cᵢ) → ¬Cᵢ'`), the following
four conditions are equivalent at every `(M, a)` with `M ∈ ℳ`:
1. `∀ u, Φ`;
2. `∀ u, Φ ∧ ⋀ᵢ ¬Cᵢ`;
3. `(∀ u, Φ) ∧ ⋀ᵢ (∀ u, ¬Cᵢ)`;
4. `(∀ u, Φ) ∧ ⋀ᵢ ¬Cᵢ'`. -/
theorem core_projection_equiv_chain
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (Φ : (L_c.sum L_u).Formula Unit)
    (pairs : List ((L_c.sum L_u).Formula Unit × L_c.Formula Unit))
    (hcore : ∀ p ∈ pairs, ∀ M ∈ ℳ, ∀ (S_u : L_u.Structure M.carrier) (a : M.carrier),
      ¬ (HoldsWithUncomp M S_u p.1 a ∧ HoldsWithUncomp M S_u Φ a))
    (hproj : ∀ p ∈ pairs, ∀ M ∈ ℳ, ∀ a : M.carrier,
      M.ModelsAt p.2 a → ∃ S_u : L_u.Structure M.carrier, HoldsWithUncomp M S_u p.1 a)
    {M : CompModel.{u, v, w} L_c} (hM : M ∈ ℳ) (a : M.carrier) :
    (HoldsForallUncomp M Φ a ↔
      ∀ S_u : L_u.Structure M.carrier,
        HoldsWithUncomp M S_u Φ a ∧ ∀ p ∈ pairs, ¬ HoldsWithUncomp M S_u p.1 a) ∧
    ((∀ S_u : L_u.Structure M.carrier,
        HoldsWithUncomp M S_u Φ a ∧ ∀ p ∈ pairs, ¬ HoldsWithUncomp M S_u p.1 a) ↔
      HoldsForallUncomp M Φ a ∧ ∀ p ∈ pairs, ∀ S_u, ¬ HoldsWithUncomp M S_u p.1 a) ∧
    ((HoldsForallUncomp M Φ a ∧ ∀ p ∈ pairs, ∀ S_u, ¬ HoldsWithUncomp M S_u p.1 a) ↔
      HoldsForallUncomp M Φ a ∧ ∀ p ∈ pairs, ¬ M.ModelsAt p.2 a) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hΦ S_u
      have hS := (holdsForallUncomp_iff M Φ a).mp hΦ S_u
      exact ⟨hS, fun p hp hC => hcore p hp M hM S_u a ⟨hC, hS⟩⟩
    · intro h
      exact (holdsForallUncomp_iff M Φ a).mpr (fun S_u => (h S_u).1)
  · constructor
    · intro h
      exact ⟨(holdsForallUncomp_iff M Φ a).mpr (fun S_u => (h S_u).1),
        fun p hp S_u => (h S_u).2 p hp⟩
    · rintro ⟨hΦ, hC⟩ S_u
      exact ⟨(holdsForallUncomp_iff M Φ a).mp hΦ S_u, fun p hp => hC p hp S_u⟩
  · constructor
    · rintro ⟨hΦ, hC⟩
      refine ⟨hΦ, fun p hp hC' => ?_⟩
      obtain ⟨S_u, hSu⟩ := hproj p hp M hM a hC'
      exact hC p hp S_u hSu
    · rintro ⟨hΦ, _⟩
      refine ⟨hΦ, fun p hp S_u hC => ?_⟩
      exact hcore p hp M hM S_u a ⟨hC, (holdsForallUncomp_iff M Φ a).mp hΦ S_u⟩

/-- **Sufficient set of projected cores (lines 684–688)**:
if `(⋀ᵢ ¬Cᵢ') ∧ ¬(∀ u, Φ)` is unsatisfiable over `ℳ`, then `⋀ᵢ ¬Cᵢ'` is equivalent to `∀ u, Φ`. -/
theorem sufficient_cores_equiv
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (Φ : (L_c.sum L_u).Formula Unit)
    (pairs : List ((L_c.sum L_u).Formula Unit × L_c.Formula Unit))
    (hcore : ∀ p ∈ pairs, ∀ M ∈ ℳ, ∀ (S_u : L_u.Structure M.carrier) (a : M.carrier),
      ¬ (HoldsWithUncomp M S_u p.1 a ∧ HoldsWithUncomp M S_u Φ a))
    (hproj : ∀ p ∈ pairs, ∀ M ∈ ℳ, ∀ a : M.carrier,
      M.ModelsAt p.2 a → ∃ S_u : L_u.Structure M.carrier, HoldsWithUncomp M S_u p.1 a)
    (hunsat : ∀ M ∈ ℳ, ∀ a : M.carrier,
      ¬ ((∀ p ∈ pairs, ¬ M.ModelsAt p.2 a) ∧ ¬ HoldsForallUncomp M Φ a))
    {M : CompModel.{u, v, w} L_c} (hM : M ∈ ℳ) (a : M.carrier) :
    (∀ p ∈ pairs, ¬ M.ModelsAt p.2 a) ↔ HoldsForallUncomp M Φ a := by
  have hchain := core_projection_equiv_chain ℳ Φ pairs hcore hproj hM a
  constructor
  · intro hneg
    by_contra hnot
    exact hunsat M hM a ⟨hneg, hnot⟩
  · intro hΦ
    exact (hchain.2.2.mp (hchain.2.1.mp (hchain.1.mp hΦ))).2

/-! ### Negation Normal Form and Remark 2 Claim 1 (lines 762–775) -/

/-- A quantifier-free formula in negation normal form (NNF) built from literals over `L`. -/
inductive NNFFormula (L : Language.{u, v}) (α : Type w) where
  | top : NNFFormula L α
  | bot : NNFFormula L α
  | lit (ℓ : Literal L α) : NNFFormula L α
  | and (φ ψ : NNFFormula L α) : NNFFormula L α
  | or (φ ψ : NNFFormula L α) : NNFFormula L α

/-- De Morgan negation of an NNF formula, pushing negation down to literals. -/
def NNFFormula.neg {L : Language.{u, v}} {α : Type w} : NNFFormula L α → NNFFormula L α
  | .top => .bot
  | .bot => .top
  | .lit ℓ => .lit ℓ.compl
  | .and φ ψ => .or φ.neg ψ.neg
  | .or φ ψ => .and φ.neg ψ.neg

/-- List of literals occurring in an NNF formula. -/
def NNFFormula.lits {L : Language.{u, v}} {α : Type w} : NNFFormula L α → List (Literal L α)
  | .top => []
  | .bot => []
  | .lit ℓ => [ℓ]
  | .and φ ψ => φ.lits ++ ψ.lits
  | .or φ ψ => φ.lits ++ ψ.lits

/-- Convert an NNF formula into a Mathlib `FirstOrder.Language.Formula`. -/
def NNFFormula.toFormula {L : Language.{u, v}} {α : Type w} : NNFFormula L α → L.Formula α
  | .top => ⊤
  | .bot => ⊥
  | .lit ℓ => ℓ.toFormula
  | .and φ ψ => φ.toFormula ⊓ ψ.toFormula
  | .or φ ψ => φ.toFormula ⊔ ψ.toFormula

theorem NNFFormula.isQF_toFormula {L : Language.{u, v}} {α : Type w} (φ : NNFFormula L α) :
    φ.toFormula.IsQF := by
  induction φ with
  | top => exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
  | bot => exact BoundedFormula.IsQF.falsum
  | lit ℓ => exact Literal.isQF_toFormula ℓ
  | and _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.sup ih₂

/-- Propositional evaluation of an NNF formula under a literal valuation `v`. -/
def NNFFormula.propEval {L : Language.{u, v}} {α : Type w}
    (v : Literal L α → Prop) : NNFFormula L α → Prop
  | .top => True
  | .bot => False
  | .lit ℓ => v ℓ
  | .and φ ψ => φ.propEval v ∧ ψ.propEval v
  | .or φ ψ => φ.propEval v ∨ ψ.propEval v

/-- Semantic realization of `φ.toFormula` agrees with `propEval` on the literal realization. -/
theorem NNFFormula.realize_toFormula_iff {L : Language.{u, v}} {α : Type w}
    {M : Type*} [L.Structure M] (φ : NNFFormula L α) (v : α → M) :
    φ.toFormula.Realize v ↔ φ.propEval (fun ℓ => ℓ.toFormula.Realize v) := by
  induction φ with
  | top => simp [toFormula, propEval]
  | bot => simp [toFormula, propEval]
  | lit ℓ => rfl
  | and φ ψ ih₁ ih₂ => simp [toFormula, propEval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [toFormula, propEval, ih₁, ih₂]

/-- A propositional valuation `v : Literal L α → Prop` is complementary (boolean) if `v ℓ.compl ↔
¬ v ℓ` for every literal `ℓ`. -/
def IsBoolLitVal {L : Language.{u, v}} {α : Type w} (v : Literal L α → Prop) : Prop :=
  ∀ ℓ : Literal L α, v ℓ.compl ↔ ¬ v ℓ

theorem NNFFormula.propEval_neg_iff {L : Language.{u, v}} {α : Type w}
    {v : Literal L α → Prop} (hv : IsBoolLitVal v) (φ : NNFFormula L α) :
    φ.neg.propEval v ↔ ¬ φ.propEval v := by
  induction φ with
  | top => simp [neg, propEval]
  | bot => simp [neg, propEval]
  | lit ℓ => exact hv ℓ
  | and φ ψ ih₁ ih₂ =>
      simp only [neg, propEval, ih₁, ih₂]
      tauto
  | or φ ψ ih₁ ih₂ =>
      simp only [neg, propEval, ih₁, ih₂]
      tauto

theorem NNFFormula.propEval_mono {L : Language.{u, v}} {α : Type w}
    {v₁ v₂ : Literal L α → Prop} (φ : NNFFormula L α)
    (h : ∀ ℓ ∈ φ.lits, v₁ ℓ → v₂ ℓ) :
    φ.propEval v₁ → φ.propEval v₂ := by
  induction φ with
  | top => intro _; trivial
  | bot => intro h'; exact h'
  | lit ℓ => exact h ℓ (List.mem_singleton_self ℓ)
  | and φ ψ ih₁ ih₂ =>
      rintro ⟨h1, h2⟩
      exact ⟨ih₁ (fun ℓ hℓ => h ℓ (List.mem_append_left _ hℓ)) h1,
        ih₂ (fun ℓ hℓ => h ℓ (List.mem_append_right _ hℓ)) h2⟩
  | or φ ψ ih₁ ih₂ =>
      rintro (h1 | h2)
      · exact Or.inl (ih₁ (fun ℓ hℓ => h ℓ (List.mem_append_left _ hℓ)) h1)
      · exact Or.inr (ih₂ (fun ℓ hℓ => h ℓ (List.mem_append_right _ hℓ)) h2)

/-- A set of literals `L` is propositionally consistent if it does not contain both `ℓ` and
`ℓ.compl`. -/
def IsPropConsistent {L : Language.{u, v}} {α : Type w} (S : Set (Literal L α)) : Prop :=
  ∀ ℓ : Literal L α, ¬ (ℓ ∈ S ∧ ℓ.compl ∈ S)

/-- `S ∧ φ` is propositionally unsatisfiable if no complementary boolean literal valuation
satisfies both all literals of `S` and `φ`. -/
def IsPropUnsat {L : Language.{u, v}} {α : Type w}
    (S : Set (Literal L α)) (φ : NNFFormula L α) : Prop :=
  ∀ v : Literal L α → Prop, IsBoolLitVal v → (∀ ℓ ∈ S, v ℓ) → ¬ φ.propEval v

private theorem nnf_drop_pure_neg_preserves_unsat {L : Language.{u, v}} {α : Type w}
    (φ : NNFFormula L α) (S : Set (Literal L α))
    (hcons : IsPropConsistent S) (hunsat : IsPropUnsat S φ) :
    IsPropUnsat {ℓ ∈ S | ¬ (ℓ ∉ φ.neg.lits ∧ ℓ.compl ∈ φ.neg.lits)} φ := by
  classical
  intro v hv hS' hφ
  -- Flip `v` on dropped literals `D := { ℓ ∈ S | ℓ ∉ φ.neg.lits ∧ ℓ.compl ∈ φ.neg.lits }`:
  -- set `v'` true on `D` and false on `D.compl`, preserving `v` elsewhere.
  let D : Set (Literal L α) := {ℓ | ℓ ∈ S ∧ ℓ ∉ φ.neg.lits ∧ ℓ.compl ∈ φ.neg.lits}
  let v' : Literal L α → Prop := fun ℓ =>
    if ℓ ∈ D then True
    else if ℓ.compl ∈ D then False
    else v ℓ
  -- Helper: `D` and `D.compl` are disjoint (since `S` is consistent).
  have hD_disj : ∀ ℓ, ¬ (ℓ ∈ D ∧ ℓ.compl ∈ D) := fun ℓ ⟨h1, h2⟩ => hcons ℓ ⟨h1.1, h2.1⟩
  have hv' : IsBoolLitVal v' := by
    intro ℓ
    simp only [v', Literal.compl_compl]
    by_cases h1 : ℓ.compl ∈ D
    · have h2 : ℓ ∉ D := fun h => hD_disj ℓ ⟨h, h1⟩
      simp [h1, h2]
    · by_cases h2 : ℓ ∈ D
      · simp [h1, h2]
      · simp [h1, h2, hv ℓ]
  have hS : ∀ ℓ ∈ S, v' ℓ := by
    intro ℓ hℓ
    simp only [v']
    by_cases h1 : ℓ ∈ D
    · simp [h1]
    · have h2 : ℓ.compl ∉ D := fun hc => hcons ℓ ⟨hℓ, hc.1⟩
      simp only [h1, h2, ↓reduceIte]
      apply hS' ℓ
      refine ⟨hℓ, fun hbad => h1 ⟨hℓ, hbad⟩⟩
  -- For every literal `m ∈ φ.lits`, `m.compl ∈ φ.neg.lits`; hence `m.compl ∉ D` (Wait: `m ∈ D`
  -- requires `m ∉ φ.neg.lits`, and `m.compl ∈ D` requires `m.compl ∉ φ.neg.lits`!).
  -- Since `m ∈ φ.lits ↔ m.compl ∈ φ.neg.lits`, we have `m.compl ∉ D` for every `m ∈ φ.lits`!
  have hlits_neg : ∀ (ψ : NNFFormula L α) (m : Literal L α),
      m ∈ ψ.lits → m.compl ∈ ψ.neg.lits := by
    intro ψ
    induction ψ with
    | top | bot => intro m hm; cases hm
    | lit ℓ =>
        intro m hm
        rw [NNFFormula.lits, List.mem_singleton] at hm
        subst hm
        exact List.mem_singleton_self _
    | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ =>
        intro m hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_append_left _ (ih₁ m h1)
        · exact List.mem_append_right _ (ih₂ m h2)
  have hφ' : φ.propEval v' := by
    apply φ.propEval_mono _ hφ
    intro m hm hvm
    have hmc : m.compl ∈ φ.neg.lits := hlits_neg φ m hm
    have hnot_mc : m.compl ∉ D := fun h => h.2.1 hmc
    simp only [v']
    by_cases h1 : m ∈ D
    · simp [h1]
    · simp [h1, hnot_mc, hvm]
  exact hunsat v' hv' hS hφ'

theorem NNFFormula.neg_neg {L : Language.{u, v}} {α : Type w} (φ : NNFFormula L α) :
    φ.neg.neg = φ := by
  induction φ with
  | top | bot => rfl
  | lit ℓ => simp [neg, Literal.compl_compl]
  | and _ _ ih₁ ih₂ => simp [neg, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [neg, ih₁, ih₂]

/-- **Claim 1 of Remark `remark:umbp` (NNF polarity sufficiency, lines 762–775)**:
for any NNF formula `Φ` and propositionally consistent literal set `S`:
1. If `S ∧ Φ` is propositionally unsatisfiable, then dropping all `ℓ ∈ S` such that
   `ℓ ∉ NNF(¬Φ)` and `ℓ̄ ∈ NNF(¬Φ)` still leaves `S' ∧ Φ` propositionally unsatisfiable.
2. Symmetrically, if `S ∧ ¬Φ` is propositionally unsatisfiable, then dropping all `ℓ ∈ S` such that
   `ℓ ∉ NNF(Φ)` and `ℓ̄ ∈ NNF(Φ)` still leaves `S' ∧ ¬Φ` propositionally unsatisfiable. -/
theorem remark_2_nnf_polarity_sufficiency {L : Language.{u, v}} {α : Type w}
    (Φ : NNFFormula L α) (S : Set (Literal L α)) (hcons : IsPropConsistent S) :
    (IsPropUnsat S Φ →
      IsPropUnsat {ℓ ∈ S | ¬ (ℓ ∉ Φ.neg.lits ∧ ℓ.compl ∈ Φ.neg.lits)} Φ) ∧
    (IsPropUnsat S Φ.neg →
      IsPropUnsat {ℓ ∈ S | ¬ (ℓ ∉ Φ.lits ∧ ℓ.compl ∈ Φ.lits)} Φ.neg) := by
  refine ⟨nnf_drop_pure_neg_preserves_unsat Φ S hcons, ?_⟩
  intro hunsat
  have h := nnf_drop_pure_neg_preserves_unsat Φ.neg S hcons hunsat
  rwa [NNFFormula.neg_neg] at h

/-! ### Algorithm 3 (`alg:universal-project-loop`) and Proposition 3 (`prop:uproject-correct`) -/

/-- State of Algorithm 3 (`alg:universal-project-loop`, lines 716–741) at Step 2. -/
structure UProjState (L_c : Language.{u, v}) (L_u : Language.{u', v'}) where
  /-- Input formula `Φ` over `c ∪ u ∪ {y}`. -/
  spec : (L_c.sum L_u).Formula Unit
  /-- Projection clauses `O` (conjunction of disjunctions of computable literals over `c ∪ {y}`). -/
  projClauses : List (List (Literal L_c Unit))
  /-- Correction sets `S` (conjunction of disjunctions of literals over `c ∪ u ∪ {y}`). -/
  corrSets : List (List (Literal (L_c.sum L_u) Unit))
  /-- Uncomputable literals `L_u` extracted from `NNF(¬Φ)`. -/
  uncompLits : List (Literal (L_c.sum L_u) Unit)
  /-- Computable literals `L_c` (initialized from `NNF(Φ)` and extended in Step 4(a)). -/
  compLits : List (Literal L_c Unit)

/-- Step 1 of Algorithm 3: initialize `O := ⊤`, `S := ⊤` with initial literal sets `L_u`, `L_c`. -/
def UProjState.init {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit)) : UProjState L_c L_u where
  spec := spec
  projClauses := []
  corrSets := []
  uncompLits := uncompLits
  compLits := compLits

@[simp]
theorem UProjState.init_spec {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit)) :
    (UProjState.init spec uncompLits compLits).spec = spec := by rfl

@[simp]
theorem UProjState.init_projClauses {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit)) :
    (UProjState.init spec uncompLits compLits).projClauses = [] := by rfl

@[simp]
theorem UProjState.init_corrSets {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit)) :
    (UProjState.init spec uncompLits compLits).corrSets = [] := by rfl

@[simp]
theorem UProjState.init_uncompLits {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit)) :
    (UProjState.init spec uncompLits compLits).uncompLits = uncompLits := by rfl

@[simp]
theorem UProjState.init_compLits {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit)) :
    (UProjState.init spec uncompLits compLits).compLits = compLits := by rfl

/-- Semantics of the projection clauses `O` in a computable model `(M, a)`. -/
def HoldsProjClauses {L_c : Language.{u, v}}
    (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (O : List (List (Literal L_c Unit))) : Prop :=
  ∀ cl ∈ O, ∃ ℓ ∈ cl, ℓ.toFormula.Realize (fun _ => a)

theorem holdsProjClauses_iff {L_c : Language.{u, v}}
    (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (O : List (List (Literal L_c Unit))) :
    HoldsProjClauses M a O ↔ ∀ cl ∈ O, ∃ ℓ ∈ cl, ℓ.toFormula.Realize (fun _ => a) := by
  rfl

/-- Semantics of the correction sets `S` in an expanded model `(M, S_u, a)`. -/
def HoldsCorrSets {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (S_u : L_u.Structure M.carrier) (a : M.carrier)
    (S : List (List (Literal (L_c.sum L_u) Unit))) : Prop :=
  ∀ cl ∈ S, ∃ ℓ ∈ cl, HoldsWithUncomp M S_u ℓ.toFormula a

theorem holdsCorrSets_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (M : CompModel.{u, v, w} L_c) (S_u : L_u.Structure M.carrier) (a : M.carrier)
    (S : List (List (Literal (L_c.sum L_u) Unit))) :
    HoldsCorrSets M S_u a S ↔
      ∀ cl ∈ S, ∃ ℓ ∈ cl, HoldsWithUncomp M S_u ℓ.toFormula a := by
  rfl

/-- Combined pool `L_u ∪ L_c` lifted to `L_c.sum L_u`. -/
def UProjState.allLits {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (s : UProjState L_c L_u) : List (Literal (L_c.sum L_u) Unit) :=
  s.uncompLits ++ s.compLits.map Literal.liftComp

theorem UProjState.mem_allLits_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (s : UProjState L_c L_u) (ℓ : Literal (L_c.sum L_u) Unit) :
    ℓ ∈ s.allLits ↔ ℓ ∈ s.uncompLits ∨ ∃ c ∈ s.compLits, c.liftComp = ℓ := by
  simp only [UProjState.allLits, List.mem_append, List.mem_map]

/-- Computable literals in `s.compLits` that hold in `(M, a)` (Step 6: `L_c^⊤`). -/
noncomputable def UProjState.trueCompLits {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (s : UProjState L_c L_u) (M : CompModel.{u, v, w} L_c) (a : M.carrier) :
    List (Literal L_c Unit) := by
  classical
  exact s.compLits.filter (fun ℓ => decide (ℓ.toFormula.Realize (fun _ => a)))

theorem mem_trueCompLits_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (s : UProjState L_c L_u) (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (ℓ : Literal L_c Unit) :
    ℓ ∈ s.trueCompLits M a ↔ ℓ ∈ s.compLits ∧ ℓ.toFormula.Realize (fun _ => a) := by
  classical
  simp only [UProjState.trueCompLits, List.mem_filter, decide_eq_true_eq]

/-- All literals in `L_u ∪ L_c` that are false in `(M, S_u, a)` (Step 8: `L^⊥`). -/
noncomputable def UProjState.falseAllLits {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (s : UProjState L_c L_u) (M : CompModel.{u, v, w} L_c)
    (S_u : L_u.Structure M.carrier) (a : M.carrier) :
    List (Literal (L_c.sum L_u) Unit) := by
  classical
  exact s.allLits.filter (fun ℓ => decide (¬ HoldsWithUncomp M S_u ℓ.toFormula a))

theorem mem_falseAllLits_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (s : UProjState L_c L_u) (M : CompModel.{u, v, w} L_c)
    (S_u : L_u.Structure M.carrier) (a : M.carrier)
    (ℓ : Literal (L_c.sum L_u) Unit) :
    ℓ ∈ s.falseAllLits M S_u a ↔
      ℓ ∈ s.allLits ∧ ¬ HoldsWithUncomp M S_u ℓ.toFormula a := by
  classical
  simp only [UProjState.falseAllLits, List.mem_filter, decide_eq_true_eq]

/-- Return value of Algorithm 3 (`alg:universal-project-loop`). -/
inductive UProjResult (L_c : Language.{u, v}) where
  | bot : UProjResult L_c
  | proj (π : L_c.Formula Unit) : UProjResult L_c

/-- One looping iteration (Step 4 or Step 8) of Algorithm 3 (`alg:universal-project-loop`). -/
inductive UProjStep {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) : UProjState L_c L_u → UProjState L_c L_u → Prop
  /-- Steps 3 & 4: `U ⊆ L_u ∪ L_c` is satisfiable with model `(M, S_u, a)` and implies `O ∧ S`,
  `U ∧ Φ` is unsat, `C := Core(U, Φ)`, `C_proj := ∃MBP(M, u, C)`, `C̄ := {ℓ̄ | ℓ ∈ C_proj}`,
  add `C̄` to `O`, weaken every `cl ∈ S` by `C̄ \ L_c`, and set `L_c := L_c ∪ C̄`. -/
  | stepCore (s : UProjState L_c L_u)
      (U : List (Literal (L_c.sum L_u) Unit))
      (hU_sub : ∀ ℓ ∈ U, ℓ ∈ s.allLits)
      (M : CompModel.{u, v, w} L_c) (hM : M ∈ ℳ)
      (S_u : L_u.Structure M.carrier) (a : M.carrier)
      (hMU : HoldsWithUncomp M S_u (conjLiterals U) a)
      (hU_imp : ∀ N ∈ ℳ, ∀ (T_u : L_u.Structure N.carrier) (b : N.carrier),
        HoldsWithUncomp N T_u (conjLiterals U) b →
          HoldsProjClauses N b s.projClauses ∧ HoldsCorrSets N T_u b s.corrSets)
      (hUΦ_unsat : ∀ N ∈ ℳ, ∀ (T_u : L_u.Structure N.carrier) (b : N.carrier),
        ¬ (HoldsWithUncomp N T_u (conjLiterals U) b ∧ HoldsWithUncomp N T_u s.spec b))
      (C : List (Literal (L_c.sum L_u) Unit))
      (hC_core : IsUnsatCore ℳ U C s.spec)
      (C_proj : List (Literal L_c Unit))
      (hC_proj_embp : IsEMBPUncomp ℳ M a (conjLiterals C) (conjLiterals C_proj))
      (newLits : List (Literal L_c Unit))
      (hnew : ∀ ℓ, ℓ ∈ newLits ↔ ℓ ∈ C_proj.map Literal.compl ∧ ℓ ∉ s.compLits) :
      UProjStep ℳ s
        { spec := s.spec
          projClauses := (C_proj.map Literal.compl) :: s.projClauses
          corrSets := s.corrSets.map (fun cl => cl ++ newLits.map Literal.liftComp)
          uncompLits := s.uncompLits
          compLits := s.compLits ++ C_proj.map Literal.compl }
  /-- Steps 3, 5, 6, 8: `U ⊆ L_u ∪ L_c` implies `O ∧ S`, `M' ⊨ U ∧ Φ`, `L_c^⊤ ∧ ¬Φ` is
  satisfiable, so add `L^⊥ := {ℓ ∈ L_c ∪ L_u | M'(ℓ) = ⊥}` to `S`. -/
  | stepCorr (s : UProjState L_c L_u)
      (U : List (Literal (L_c.sum L_u) Unit))
      (hU_sub : ∀ ℓ ∈ U, ℓ ∈ s.allLits)
      (M' : CompModel.{u, v, w} L_c) (hM' : M' ∈ ℳ)
      (S_u' : L_u.Structure M'.carrier) (a' : M'.carrier)
      (hM'U : HoldsWithUncomp M' S_u' (conjLiterals U) a')
      (hM'Φ : HoldsWithUncomp M' S_u' s.spec a')
      (hU_imp : ∀ N ∈ ℳ, ∀ (T_u : L_u.Structure N.carrier) (b : N.carrier),
        HoldsWithUncomp N T_u (conjLiterals U) b →
          HoldsProjClauses N b s.projClauses ∧ HoldsCorrSets N T_u b s.corrSets)
      (hnot_imp : ∃ N ∈ ℳ, ∃ (T_u : L_u.Structure N.carrier) (b : N.carrier),
        N.ModelsAt (conjLiterals (s.trueCompLits M' a')) b ∧ ¬ HoldsWithUncomp N T_u s.spec b) :
      UProjStep ℳ s
        { spec := s.spec
          projClauses := s.projClauses
          corrSets := s.falseAllLits M' S_u' a' :: s.corrSets
          uncompLits := s.uncompLits
          compLits := s.compLits }

/-- Terminal step (Step 2 returning `⊥` or Step 7 returning `π^∀`) of Algorithm 3. -/
inductive UProjReturn {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) : UProjState L_c L_u → UProjResult L_c → Prop
  /-- Step 2: `O ∧ S` is unsatisfiable over `ℳ`, so return `⊥`. -/
  | retBot (s : UProjState L_c L_u)
      (hunsat : ∀ M ∈ ℳ, ∀ (S_u : L_u.Structure M.carrier) (a : M.carrier),
        ¬ (HoldsProjClauses M a s.projClauses ∧ HoldsCorrSets M S_u a s.corrSets)) :
      UProjReturn ℳ s .bot
  /-- Steps 3, 5, 6, 7: `M' ⊨ U ∧ Φ`, `L_c^⊤ ∧ ¬Φ` is unsat, and return `π^∀ := Core(L_c^⊤, ¬Φ)`. -/
  | retProj (s : UProjState L_c L_u)
      (U : List (Literal (L_c.sum L_u) Unit))
      (hU_sub : ∀ ℓ ∈ U, ℓ ∈ s.allLits)
      (M' : CompModel.{u, v, w} L_c) (hM' : M' ∈ ℳ)
      (S_u' : L_u.Structure M'.carrier) (a' : M'.carrier)
      (hM'U : HoldsWithUncomp M' S_u' (conjLiterals U) a')
      (hM'Φ : HoldsWithUncomp M' S_u' s.spec a')
      (hU_imp : ∀ N ∈ ℳ, ∀ (T_u : L_u.Structure N.carrier) (b : N.carrier),
        HoldsWithUncomp N T_u (conjLiterals U) b →
          HoldsProjClauses N b s.projClauses ∧ HoldsCorrSets N T_u b s.corrSets)
      (core : List (Literal L_c Unit))
      (hcore_sub : ∀ ℓ ∈ core, ℓ ∈ s.trueCompLits M' a')
      (hcore_unsat : ∀ N ∈ ℳ, ∀ (T_u : L_u.Structure N.carrier) (b : N.carrier),
        ¬ (N.ModelsAt (conjLiterals core) b ∧ ¬ HoldsWithUncomp N T_u s.spec b)) :
      UProjReturn ℳ s (.proj (conjLiterals core))

/-- Multi-step execution of Algorithm 3 (`alg:universal-project-loop`). -/
def UProjExec {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (s₀ : UProjState L_c L_u) (res : UProjResult L_c) : Prop :=
  ∃ s, Relation.ReflTransGen (UProjStep ℳ) s₀ s ∧ UProjReturn ℳ s res

theorem uprojExec_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (s₀ : UProjState L_c L_u) (res : UProjResult L_c) :
    UProjExec ℳ s₀ res ↔
      ∃ s, Relation.ReflTransGen (UProjStep ℳ) s₀ s ∧ UProjReturn ℳ s res := by
  rfl

private theorem uprojStep_spec_eq {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {s₁ s₂ : UProjState L_c L_u}
    (h : UProjStep ℳ s₁ s₂) : s₂.spec = s₁.spec := by
  cases h <;> rfl

private theorem uprojRun_spec_eq {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {s₁ s₂ : UProjState L_c L_u}
    (h : Relation.ReflTransGen (UProjStep ℳ) s₁ s₂) : s₂.spec = s₁.spec := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (uprojStep_spec_eq hstep).trans ih

/-- **Proposition 3 (Correctness of Algorithm 3, `prop:uproject-correct`, lines 743–753)**:
if Algorithm 3 returns a non-`⊥` formula `π^∀`, then `π^∀` is quantifier-free over `c ∪ {y}`,
satisfiable over `ℳ`, and entails `∀ u, Φ`. -/
theorem proposition_3_uproject_correct
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (s₀ : UProjState L_c L_u)
    (π : L_c.Formula Unit) (hexec : UProjExec ℳ s₀ (.proj π)) :
    π.IsQF ∧ IsSatFormulaY ℳ π ∧
      ∀ M ∈ ℳ, ∀ a : M.carrier, M.ModelsAt π a → HoldsForallUncomp M s₀.spec a := by
  obtain ⟨s, hrun, hret⟩ := hexec
  have hspec : s.spec = s₀.spec := uprojRun_spec_eq hrun
  cases hret with
  | retProj U _ M' hM' S_u' a' _ _ _ core hcore_sub hcore_unsat =>
      refine ⟨isQF_conjLiterals core, ?_, ?_⟩
      · rw [isSatFormulaY_iff]
        refine ⟨M', hM', a', ?_⟩
        rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
        intro ℓ hℓ
        exact ((mem_trueCompLits_iff s M' a' ℓ).mp (hcore_sub ℓ hℓ)).2
      · intro N hN b hb
        rw [holdsForallUncomp_iff, ← hspec]
        intro T_u
        by_contra hnotΦ
        exact hcore_unsat N hN T_u b ⟨hb, hnotΦ⟩

/-! ### Loop Invariants and Completeness (Remark 2, `remark:umbp`, lines 756–785) -/

/-- **Loop Invariant 1 (Soundness of `O`)**: along every run from `UProjState.init`, every `(M, a)`
satisfying `∀ u, Φ` satisfies all projection clauses `O`. -/
theorem uproj_projClauses_sound
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit))
    {s : UProjState L_c L_u}
    (hrun : Relation.ReflTransGen (UProjStep ℳ) (UProjState.init spec uncompLits compLits) s) :
    ∀ M ∈ ℳ, ∀ a : M.carrier,
      HoldsForallUncomp M spec a → HoldsProjClauses M a s.projClauses := by
  induction hrun with
  | refl =>
      intro M _ a _ cl hcl
      cases hcl
  | @tail s₁ s₂ hrun₁ hstep ih =>
      have hspec₁ : s₁.spec = spec := uprojRun_spec_eq hrun₁
      cases hstep with
      | stepCore U _ M₀ _ S₀ a₀ _ _ _ C hC_core C_proj hC_embp newLits _ =>
          intro N hN b hΦ cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl_old
          · by_contra hnone
            push Not at hnone
            have hCproj_holds : N.ModelsAt (conjLiterals C_proj) b := by
              rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
              intro ℓ hℓ
              have hnotc := hnone ℓ.compl (List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩)
              rw [Literal.realize_compl] at hnotc
              exact Classical.not_not.mp hnotc
            have hExC : ∃ T_u : L_u.Structure N.carrier,
                HoldsWithUncomp N T_u (conjLiterals C) b :=
              (isEMBPUncomp_iff ℳ M₀ a₀ (conjLiterals C) (conjLiterals C_proj)).mp hC_embp |>.2.2
                N hN b hCproj_holds
            obtain ⟨T_u, hTC⟩ := hExC
            have hΦT : HoldsWithUncomp N T_u s₁.spec b := by
              rw [hspec₁]
              exact (holdsForallUncomp_iff N spec b).mp hΦ T_u
            exact ((isUnsatCore_iff ℳ U C s₁.spec).mp hC_core).2 N hN T_u b ⟨hTC, hΦT⟩
          · exact ih N hN b hΦ cl hcl_old
      | stepCorr U _ M' _ S_u' a' _ _ _ _ =>
          exact ih

/-- **Loop Invariant 2 (Preservation of Computable Implicants by `S`)**: along every run from
`UProjState.init`, if a model `(M, a)` has its true computable literals `s.trueCompLits M a`
entailing `Φ`, then `(M, S_u, a)` satisfies every correction clause in `s.corrSets` for every
uncomputable interpretation `S_u`. -/
theorem uproj_corrSets_preserve_implicant
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit))
    {s : UProjState L_c L_u}
    (hrun : Relation.ReflTransGen (UProjStep ℳ) (UProjState.init spec uncompLits compLits) s) :
    ∀ M ∈ ℳ, ∀ (S_u : L_u.Structure M.carrier) (a : M.carrier),
      (∀ N ∈ ℳ, ∀ (T_u : L_u.Structure N.carrier) (b : N.carrier),
        N.ModelsAt (conjLiterals (s.trueCompLits M a)) b → HoldsWithUncomp N T_u spec b) →
      HoldsCorrSets M S_u a s.corrSets := by
  induction hrun with
  | refl =>
      intro M _ S_u a _ cl hcl
      cases hcl
  | @tail s₁ s₂ hrun₁ hstep ih =>
      have hspec₁ : s₁.spec = spec := uprojRun_spec_eq hrun₁
      cases hstep with
      | stepCore U _ M₀ _ S₀ a₀ _ _ _ C _ C_proj _ newLits hnew =>
          intro M hM S_u a himp cl hcl
          obtain ⟨cl₀, hcl₀, rfl⟩ := List.mem_map.mp hcl
          by_cases hnew_sat : ∃ ℓ ∈ newLits, ℓ.toFormula.Realize (fun _ => a)
          · obtain ⟨ℓ, hℓ_mem, hℓ_true⟩ := hnew_sat
            refine ⟨ℓ.liftComp, List.mem_append_right _ (List.mem_map.mpr ⟨ℓ, hℓ_mem, rfl⟩), ?_⟩
            exact (Literal.realize_liftComp M S_u ℓ a).mpr
              ((CompModel.modelsAt_iff M ℓ.toFormula a).mpr hℓ_true)
          · push Not at hnew_sat
            have himp₁ : ∀ N ∈ ℳ, ∀ (T_u : L_u.Structure N.carrier) (b : N.carrier),
                N.ModelsAt (conjLiterals (s₁.trueCompLits M a)) b →
                  HoldsWithUncomp N T_u spec b := by
              intro N hN T_u b hb
              apply himp N hN T_u b
              rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hb ⊢
              intro ℓ hℓ
              have hℓ' := (mem_trueCompLits_iff _ M a ℓ).mp hℓ
              rcases List.mem_append.mp hℓ'.1 with h_old | h_cproj
              · exact hb ℓ ((mem_trueCompLits_iff s₁ M a ℓ).mpr ⟨h_old, hℓ'.2⟩)
              · by_cases hin : ℓ ∈ s₁.compLits
                · exact hb ℓ ((mem_trueCompLits_iff s₁ M a ℓ).mpr ⟨hin, hℓ'.2⟩)
                · exact absurd hℓ'.2 (hnew_sat ℓ ((hnew ℓ).mpr ⟨h_cproj, hin⟩))
            obtain ⟨ℓ, hℓ_mem, hℓ_true⟩ := ih M hM S_u a himp₁ cl₀ hcl₀
            exact ⟨ℓ, List.mem_append_left _ hℓ_mem, hℓ_true⟩
      | stepCorr U _ M' hM' S_u' a' _ _ _ hnot_imp =>
          intro M hM S_u a himp cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl_old
          · by_contra hnone
            push Not at hnone
            obtain ⟨N, hN, T_u, b, hb_M', hnotΦ⟩ := hnot_imp
            have hb_M : N.ModelsAt (conjLiterals (s₁.trueCompLits M a)) b := by
              rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hb_M' ⊢
              intro ℓ hℓ
              obtain ⟨hℓ_comp, hℓ_M⟩ := (mem_trueCompLits_iff s₁ M a ℓ).mp hℓ
              have hℓ_M' : ℓ.toFormula.Realize (fun _ => a') := by
                by_contra hfalse
                have hmem_false : ℓ.liftComp ∈ s₁.falseAllLits M' S_u' a' := by
                  rw [mem_falseAllLits_iff]
                  refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨ℓ, hℓ_comp, rfl⟩), ?_⟩
                  intro hholds
                  exact hfalse ((CompModel.modelsAt_iff M' ℓ.toFormula a').mp
                    ((Literal.realize_liftComp M' S_u' ℓ a').mp hholds))
                have hM_not := hnone ℓ.liftComp hmem_false
                exact hM_not ((Literal.realize_liftComp M S_u ℓ a).mpr
                  ((CompModel.modelsAt_iff M ℓ.toFormula a).mpr hℓ_M))
              exact hb_M' ℓ ((mem_trueCompLits_iff s₁ M' a' ℓ).mpr ⟨hℓ_comp, hℓ_M'⟩)
            rw [hspec₁] at hnotΦ
            exact hnotΦ (himp N hN T_u b hb_M)
          · exact ih M hM S_u a himp cl hcl_old

/-- **No false `⊥` when `L_c` covers an implicant**: if a reachable state `s` has a model `(M, a)`
whose `s.trueCompLits M a` entails `Φ`, then `O ∧ S` is satisfiable (so Step 2 cannot return
`⊥`). -/
theorem uproj_not_bot_of_compLit_implicant
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit))
    {s : UProjState L_c L_u}
    (hrun : Relation.ReflTransGen (UProjStep ℳ) (UProjState.init spec uncompLits compLits) s)
    (M : CompModel.{u, v, w} L_c) (hM : M ∈ ℳ) (a : M.carrier)
    (himp : ∀ N ∈ ℳ, ∀ (T_u : L_u.Structure N.carrier) (b : N.carrier),
      N.ModelsAt (conjLiterals (s.trueCompLits M a)) b → HoldsWithUncomp N T_u spec b) :
    ¬ UProjReturn ℳ s .bot := by
  intro hret
  cases hret with
  | retBot hunsat =>
      have _ : Nonempty M.carrier := M.nonempty
      obtain ⟨S_u⟩ := nonempty_structure L_u M.carrier
      have hM_true : M.ModelsAt (conjLiterals (s.trueCompLits M a)) a := by
        rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
        intro ℓ hℓ
        exact ((mem_trueCompLits_iff s M a ℓ).mp hℓ).2
      have hΦ : HoldsForallUncomp M spec a :=
        (holdsForallUncomp_iff M spec a).mpr (fun T_u => himp M hM T_u a hM_true)
      exact hunsat M hM S_u a
        ⟨uproj_projClauses_sound ℳ spec uncompLits compLits hrun M hM a hΦ,
         uproj_corrSets_preserve_implicant ℳ spec uncompLits compLits hrun M hM S_u a himp⟩

/-- Every literal occurring in `s.projClauses` lies in `s.compLits` (invariant from init). -/
private theorem uproj_projClauses_subset_compLits
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit))
    {s : UProjState L_c L_u}
    (hrun : Relation.ReflTransGen (UProjStep ℳ) (UProjState.init spec uncompLits compLits) s) :
    ∀ cl ∈ s.projClauses, ∀ ℓ ∈ cl, ℓ ∈ s.compLits := by
  induction hrun with
  | refl => intro cl hcl; cases hcl
  | @tail s₁ s₂ _ hstep ih =>
      cases hstep with
      | stepCore _ _ _ _ _ _ _ _ _ _ _ C_proj _ _ _ =>
          intro cl hcl ℓ hℓ
          rcases List.mem_cons.mp hcl with rfl | hcl_old
          · exact List.mem_append_right _ hℓ
          · exact List.mem_append_left _ (ih cl hcl_old ℓ hℓ)
      | stepCorr => exact ih

/-- **Completeness corollary**: whenever `O` entails `∀ u, Φ` and `∀ u, Φ` is satisfiable in
`(M, a)`, Step 2 CANNOT return `⊥` (every model of `∀ u, Φ` satisfies both `O` and `S`). -/
theorem uproj_not_bot_of_projClauses_entails
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit))
    {s : UProjState L_c L_u}
    (hrun : Relation.ReflTransGen (UProjStep ℳ) (UProjState.init spec uncompLits compLits) s)
    (hO_entails : ∀ N ∈ ℳ, ∀ b : N.carrier,
      HoldsProjClauses N b s.projClauses → HoldsForallUncomp N spec b)
    (M : CompModel.{u, v, w} L_c) (hM : M ∈ ℳ) (a : M.carrier)
    (hΦ : HoldsForallUncomp M spec a) :
    ¬ UProjReturn ℳ s .bot := by
  apply uproj_not_bot_of_compLit_implicant ℳ spec uncompLits compLits hrun M hM a
  intro N hN T_u b hb
  have hO_M : HoldsProjClauses M a s.projClauses :=
    uproj_projClauses_sound ℳ spec uncompLits compLits hrun M hM a hΦ
  have hO_N : HoldsProjClauses N b s.projClauses := by
    intro cl hcl
    obtain ⟨ℓ, hℓ_cl, hℓ_M⟩ := hO_M cl hcl
    have hℓ_comp : ℓ ∈ s.compLits :=
      uproj_projClauses_subset_compLits ℳ spec uncompLits compLits hrun cl hcl ℓ hℓ_cl
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hb
    exact ⟨ℓ, hℓ_cl, hb ℓ ((mem_trueCompLits_iff s M a ℓ).mpr ⟨hℓ_comp, hℓ_M⟩)⟩
  exact (holdsForallUncomp_iff N spec b).mp (hO_entails N hN b hO_N) T_u

/-- A finite pool `F` of computable literals bounding all literals ever introduced by `s.compLits`
and Step-4 projections, used to establish finite termination (Remark 2, lines 784–785). -/
def UProjPoolStep {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (F : Finset (Literal L_c Unit))
    (s₁ s₂ : UProjState L_c L_u) : Prop :=
  UProjStep ℳ s₁ s₂ ∧ (∀ ℓ ∈ s₁.compLits, ℓ ∈ F) ∧ (∀ ℓ ∈ s₂.compLits, ℓ ∈ F)

/-- Number of unused literals in the finite pool `F \ s.compLits`. -/
private noncomputable def uprojUnusedPool {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (F : Finset (Literal L_c Unit)) (s : UProjState L_c L_u) : ℕ := by
  classical
  exact (F.filter (fun ℓ => ℓ ∉ s.compLits)).card

/-- Number of boolean truth assignments on `P := F ∪ L_u` that satisfy both `s.projClauses` and
`s.corrSets` (used as the secondary termination measure when `s.compLits` does not grow). -/
private noncomputable def uprojSurvivingVals {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (F : Finset (Literal L_c Unit)) (s : UProjState L_c L_u) : ℕ := by
  classical
  let P : Finset (Literal (L_c.sum L_u) Unit) :=
    s.uncompLits.toFinset ∪ F.image Literal.liftComp
  exact (Finset.univ.filter (fun v : P → Bool =>
    (∀ cl ∈ s.projClauses, ∃ ℓ ∈ cl, ∃ h : ℓ.liftComp ∈ P, v ⟨ℓ.liftComp, h⟩ = true) ∧
    (∀ cl ∈ s.corrSets, ∃ ℓ ∈ cl, ∃ h : ℓ ∈ P, v ⟨ℓ, h⟩ = true))).card

/-- Invariant: every literal appearing in `s.projClauses` or `s.corrSets` lies in
`s.uncompLits ∪ F.image liftComp`. -/
private def ClausesInPool {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (F : Finset (Literal L_c Unit)) (s : UProjState L_c L_u) : Prop :=
  (∀ cl ∈ s.projClauses, ∀ ℓ ∈ cl, ℓ ∈ F) ∧
  (∀ cl ∈ s.corrSets, ∀ ℓ ∈ cl, ℓ ∈ s.uncompLits ∨ ∃ c ∈ F, c.liftComp = ℓ)

private theorem clausesInPool_step {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {F : Finset (Literal L_c Unit)}
    {s₁ s₂ : UProjState L_c L_u}
    (hstep : UProjPoolStep ℳ F s₁ s₂) (hpool : ClausesInPool F s₁) :
    ClausesInPool F s₂ := by
  obtain ⟨hs, hF₁, hF₂⟩ := hstep
  cases hs with
  | stepCore _ _ _ _ _ _ _ _ _ _ _ C_proj _ newLits hnew =>
      refine ⟨?_, ?_⟩
      · intro cl hcl ℓ hℓ
        rcases List.mem_cons.mp hcl with rfl | hcl_old
        · exact hF₂ ℓ (List.mem_append_right _ hℓ)
        · exact hpool.1 cl hcl_old ℓ hℓ
      · intro cl hcl ℓ hℓ
        obtain ⟨cl₀, hcl₀, rfl⟩ := List.mem_map.mp hcl
        rcases List.mem_append.mp hℓ with h_old | h_new
        · exact hpool.2 cl₀ hcl₀ ℓ h_old
        · obtain ⟨c, hc_new, rfl⟩ := List.mem_map.mp h_new
          exact Or.inr ⟨c, hF₂ c (List.mem_append_right _ ((hnew c).mp hc_new).1), rfl⟩
  | stepCorr _ _ M' _ S_u' a' _ _ _ _ =>
      refine ⟨hpool.1, ?_⟩
      intro cl hcl ℓ hℓ
      rcases List.mem_cons.mp hcl with rfl | hcl_old
      · have hmem := ((mem_falseAllLits_iff s₁ M' S_u' a' ℓ).mp hℓ).1
        rcases List.mem_append.mp hmem with hu | hc
        · exact Or.inl hu
        · obtain ⟨c, hc_comp, rfl⟩ := List.mem_map.mp hc
          exact Or.inr ⟨c, hF₁ c hc_comp, rfl⟩
      · exact hpool.2 cl hcl_old ℓ hℓ

/-- Strict lexicographic decrease of `(uprojUnusedPool F s, uprojSurvivingVals F s)` at every
pool-bounded step of Algorithm 3! -/
private theorem uprojPoolStep_measure_lt
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {F : Finset (Literal L_c Unit)}
    {s₁ s₂ : UProjState L_c L_u}
    (hstep : UProjPoolStep ℳ F s₁ s₂) (hpool : ClausesInPool F s₁) :
    uprojUnusedPool F s₂ < uprojUnusedPool F s₁ ∨
      (uprojUnusedPool F s₂ = uprojUnusedPool F s₁ ∧
        uprojSurvivingVals F s₂ < uprojSurvivingVals F s₁) := by
  classical
  obtain ⟨hs, hF₁, hF₂⟩ := hstep
  cases hs with
  | stepCore U _ M hM S_u a hMU hU_imp _ C _ C_proj hC_embp newLits hnew =>
      by_cases hgrow : ∃ ℓ ∈ C_proj.map Literal.compl, ℓ ∉ s₁.compLits
      · left
        obtain ⟨ℓ₀, hℓ₀_c, hℓ₀_not⟩ := hgrow
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, fun h => hx.2 (List.mem_append_left _ h)⟩
        · intro hEq
          have hmem : ℓ₀ ∈ F.filter (fun ℓ => ℓ ∉ s₁.compLits) :=
            Finset.mem_filter.mpr ⟨hF₂ ℓ₀ (List.mem_append_right _ hℓ₀_c), hℓ₀_not⟩
          rw [← hEq, Finset.mem_filter] at hmem
          exact hmem.2 (List.mem_append_right _ hℓ₀_c)
      · right
        push Not at hgrow
        have hnew_nil : newLits = [] := by
          cases hn : newLits with
          | nil => rfl
          | cons x xs =>
              have hx := (hnew x).mp (by rw [hn]; exact List.mem_cons_self)
              exact absurd (hgrow x hx.1) hx.2
        have hunused_eq : uprojUnusedPool F s₁ =
            uprojUnusedPool F
              { spec := s₁.spec
                projClauses := (C_proj.map Literal.compl) :: s₁.projClauses
                corrSets := s₁.corrSets.map (fun cl => cl ++ newLits.map Literal.liftComp)
                uncompLits := s₁.uncompLits
                compLits := s₁.compLits ++ C_proj.map Literal.compl } := by
          simp only [uprojUnusedPool]
          congr 1
          ext x
          simp only [Finset.mem_filter, List.mem_append, not_or]
          exact ⟨fun ⟨hxF, hx⟩ => ⟨hxF, hx, fun hc => hx (hgrow x hc)⟩,
            fun ⟨hxF, hx, _⟩ => ⟨hxF, hx⟩⟩
        refine ⟨hunused_eq.symm, ?_⟩
        -- Since `newLits = []`, `s₂.corrSets = s₁.corrSets`, while `s₂.projClauses` adds `C̄`,
        -- which is falsified by `(M, S_u, a)`!
        let P : Finset (Literal (L_c.sum L_u) Unit) :=
          s₁.uncompLits.toFinset ∪ F.image Literal.liftComp
        let vM : P → Bool := fun p => decide (HoldsWithUncomp M S_u p.1.toFormula a)
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          refine ⟨fun cl hcl => hv.1 cl (List.mem_cons_of_mem _ hcl), fun cl hcl => ?_⟩
          have hmem_map : cl ++ newLits.map Literal.liftComp ∈
              s₁.corrSets.map (fun cl => cl ++ newLits.map Literal.liftComp) :=
            List.mem_map.mpr ⟨cl, hcl, rfl⟩
          simpa [hnew_nil] using hv.2 (cl ++ newLits.map Literal.liftComp) hmem_map
        · intro hEq
          have hvM_in : vM ∈ Finset.univ.filter (fun v : P → Bool =>
              (∀ cl ∈ s₁.projClauses, ∃ ℓ ∈ cl, ∃ h : ℓ.liftComp ∈ P, v ⟨ℓ.liftComp, h⟩ = true) ∧
              (∀ cl ∈ s₁.corrSets, ∃ ℓ ∈ cl, ∃ h : ℓ ∈ P, v ⟨ℓ, h⟩ = true)) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hOS := hU_imp M hM S_u a hMU
            refine ⟨fun cl hcl => ?_, fun cl hcl => ?_⟩
            · obtain ⟨ℓ, hℓ_cl, hℓ_true⟩ := hOS.1 cl hcl
              have hℓ_P : ℓ.liftComp ∈ P :=
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ℓ, hpool.1 cl hcl ℓ hℓ_cl, rfl⟩)
              refine ⟨ℓ, hℓ_cl, hℓ_P, ?_⟩
              simp only [vM, decide_eq_true_eq]
              exact (Literal.realize_liftComp M S_u ℓ a).mpr
                ((CompModel.modelsAt_iff M ℓ.toFormula a).mpr hℓ_true)
            · obtain ⟨ℓ, hℓ_cl, hℓ_true⟩ := hOS.2 cl hcl
              have hℓ_P : ℓ ∈ P := by
                rcases hpool.2 cl hcl ℓ hℓ_cl with hu | ⟨c, hcF, rfl⟩
                · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hu)
                · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hcF, rfl⟩)
              refine ⟨ℓ, hℓ_cl, hℓ_P, ?_⟩
              simp only [vM, decide_eq_true_eq]
              exact hℓ_true
          rw [← hEq, Finset.mem_filter] at hvM_in
          obtain ⟨ℓ, hℓ_mem, hℓ_P, hℓ_true⟩ := hvM_in.2.1 _ List.mem_cons_self
          obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hℓ_mem
          simp only [vM, decide_eq_true_eq] at hℓ_true
          have hc_compl : c.compl.toFormula.Realize (fun _ => a) :=
            (CompModel.modelsAt_iff M c.compl.toFormula a).mp
              ((Literal.realize_liftComp M S_u c.compl a).mp hℓ_true)
          rw [Literal.realize_compl] at hc_compl
          have hC_M := ((isEMBPUncomp_iff ℳ M a (conjLiterals C)
            (conjLiterals C_proj)).mp hC_embp).2.1
          rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hC_M
          exact hc_compl (hC_M c hc_mem)
  | stepCorr U _ M' hM' S_u' a' hM'U _ hU_imp _ =>
      right
      refine ⟨rfl, ?_⟩
      let P : Finset (Literal (L_c.sum L_u) Unit) :=
        s₁.uncompLits.toFinset ∪ F.image Literal.liftComp
      let vM' : P → Bool := fun p => decide (HoldsWithUncomp M' S_u' p.1.toFormula a')
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv.1, fun cl hcl => hv.2 cl (List.mem_cons_of_mem _ hcl)⟩
      · intro hEq
        have hvM'_in : vM' ∈ Finset.univ.filter (fun v : P → Bool =>
            (∀ cl ∈ s₁.projClauses, ∃ ℓ ∈ cl, ∃ h : ℓ.liftComp ∈ P, v ⟨ℓ.liftComp, h⟩ = true) ∧
            (∀ cl ∈ s₁.corrSets, ∃ ℓ ∈ cl, ∃ h : ℓ ∈ P, v ⟨ℓ, h⟩ = true)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hOS := hU_imp M' hM' S_u' a' hM'U
          refine ⟨fun cl hcl => ?_, fun cl hcl => ?_⟩
          · obtain ⟨ℓ, hℓ_cl, hℓ_true⟩ := hOS.1 cl hcl
            have hℓ_P : ℓ.liftComp ∈ P :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ℓ, hpool.1 cl hcl ℓ hℓ_cl, rfl⟩)
            refine ⟨ℓ, hℓ_cl, hℓ_P, ?_⟩
            simp only [vM', decide_eq_true_eq]
            exact (Literal.realize_liftComp M' S_u' ℓ a').mpr
              ((CompModel.modelsAt_iff M' ℓ.toFormula a').mpr hℓ_true)
          · obtain ⟨ℓ, hℓ_cl, hℓ_true⟩ := hOS.2 cl hcl
            have hℓ_P : ℓ ∈ P := by
              rcases hpool.2 cl hcl ℓ hℓ_cl with hu | ⟨c, hcF, rfl⟩
              · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hu)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hcF, rfl⟩)
            refine ⟨ℓ, hℓ_cl, hℓ_P, ?_⟩
            simp only [vM', decide_eq_true_eq]
            exact hℓ_true
        rw [← hEq, Finset.mem_filter] at hvM'_in
        obtain ⟨ℓ, hℓ_mem, hℓ_P, hℓ_true⟩ := hvM'_in.2.2 _ List.mem_cons_self
        simp only [vM', decide_eq_true_eq] at hℓ_true
        exact ((mem_falseAllLits_iff s₁ M' S_u' a' ℓ).mp hℓ_mem).2 hℓ_true

/-- **Remark 2 (`remark:umbp`, lines 756–785): Finite Termination and Completeness**:
when all computable literals produced by Step-4 quantifier elimination lie in a finite pool `F`:
1. **(Termination)** No infinite chain of `UProjPoolStep` iterations exists starting from
   `UProjState.init`.
2. **(Completeness)** Along any reachable state whose projection clauses `O` entail `∀ u, Φ`, if
   `∀ u, Φ` is satisfiable over `ℳ`, Step 2 cannot return `⊥`; hence any maximal execution must
   terminate at Step 7 with a valid quantifier-free implicant `π^∀ → ∀ u, Φ`. -/
theorem remark_2_termination_and_completeness
    {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c)
    (spec : (L_c.sum L_u).Formula Unit)
    (uncompLits : List (Literal (L_c.sum L_u) Unit))
    (compLits : List (Literal L_c Unit))
    (F : Finset (Literal L_c Unit)) :
    (∀ seq : ℕ → UProjState L_c L_u,
      seq 0 = UProjState.init spec uncompLits compLits →
      ¬ ∀ n, UProjPoolStep ℳ F (seq n) (seq (n + 1))) ∧
    (∀ (s : UProjState L_c L_u),
      Relation.ReflTransGen (UProjStep ℳ) (UProjState.init spec uncompLits compLits) s →
      (∀ N ∈ ℳ, ∀ b : N.carrier,
        HoldsProjClauses N b s.projClauses → HoldsForallUncomp N spec b) →
      (∃ M ∈ ℳ, ∃ a : M.carrier, HoldsForallUncomp M spec a) →
      ¬ UProjReturn ℳ s .bot) := by
  refine ⟨?_, ?_⟩
  · intro seq h0 hchain
    have hpool : ∀ n, ClausesInPool F (seq n) := by
      intro n
      induction n with
      | zero =>
          rw [h0]
          exact ⟨fun _ h => by simp [UProjState.init] at h,
            fun _ h => by simp [UProjState.init] at h⟩
      | succ k ih =>
          exact clausesInPool_step (hchain k) ih
    have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
      WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
    let f : ℕ → ℕ × ℕ := fun n => (uprojUnusedPool F (seq n), uprojSurvivingVals F (seq n))
    have hdesc : ∀ n, Prod.Lex (· < ·) (· < ·) (f (n + 1)) (f n) := by
      intro n
      rcases uprojPoolStep_measure_lt (hchain n) (hpool n) with h1 | ⟨hEq, h2⟩
      · exact Prod.Lex.left _ _ h1
      · simp only [f, hEq]
        exact Prod.Lex.right _ h2
    have hno : ∀ x : ℕ × ℕ, ∀ n, f n = x → False := by
      intro x
      refine hwf.induction (C := fun x => ∀ n, f n = x → False) x ?_
      intro x ih n hn
      exact ih (f (n + 1)) (hn ▸ hdesc n) (n + 1) rfl
    exact hno (f 0) 0 rfl
  · rintro s hrun hO ⟨M, hM, a, hΦ⟩
    exact uproj_not_bot_of_projClauses_entails ℳ spec uncompLits compLits hrun hO M hM a hΦ

end Papers.arxiv_2504_16536
