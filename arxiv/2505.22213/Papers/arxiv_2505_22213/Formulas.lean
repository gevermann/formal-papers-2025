module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22213.Order

import TauCeti.ModelTheory.Term.Substitution

/-!
# Redundancy Structures `T_R(Σ)`, Redundancy Formulas, and Partial Clauses

This module formalizes Section 3 (Definition 1 and formula abbreviations, `main.tex:257-274`)
and the partial grounding `S^⊛` (`main.tex:352-354`) of *Partial Redundancy in Saturation*
(`arXiv:2505.22213`).

## Main definitions

- `RedundancyStructure`: extended term algebra `T_R(Σ)` carrying a simplification order predicate.
- `RedundancyFormula`: arbitrary first-order formula `L.Formula V` over `T_R(Σ)`.
- `RedundancyStructure.SubstModels`: `σ ⊨ R`, holding when every ground instance of `Rσ` holds in
  `T_R(Σ)`.
- `eqFormula`, `neFormula`, `RedundancyStructure.gtFormula`, `RedundancyStructure.geFormula`,
  `RedundancyStructure.litGtFormula`, `RedundancyStructure.litGeFormula`,
  `RedundancyStructure.clauseGtFormula`, `RedundancyStructure.clauseGeFormula`, `existsVars`:
  paper formula abbreviations.
- `PartialClause`: a partial clause `C \ R` with all free variables of `R` occurring in `C`.
- `PartialClause.partialGroundInstances`: non-redundant ground instances `(C \ R)^⊛`.

## Main results

- `RedundancyStructure.substModels_sup_iff_of_ground`: disjunctive splitting for grounding
  substitutions.
- `RedundancyStructure.groundModels_existsVars`: semantics of existential quantification over
  finite variable lists.
- `PartialClause.mem_partialGroundInstances_iff`: characterization of `(C \ R)^⊛`.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Extended term algebra `T_R(Σ)` and free-variable predicates -/

/-- An extended term algebra `T_R(Σ)` (Section 3 of `arXiv:2505.22213`):
the ground-term algebra over `L` extended by fixed interpretations of predicate symbols in
`L.Relations`, including a binary predicate `gtRel` interpreted as a simplification order `ord`. -/
structure RedundancyStructure (L : Language.{u, v}) where
  /-- The `L`-structure on `GroundTerm L`. -/
  struct : L.Structure (GroundTerm L)
  /-- Every function symbol is interpreted syntactically as term construction. -/
  isTermAlgebra : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → GroundTerm L),
    struct.funMap f ts = Term.func f ts
  /-- The underlying simplification order `≻` on ground terms. -/
  ord : SimplificationOrder L
  /-- The binary predicate symbol representing `≻` in redundancy formulas. -/
  gtRel : L.Relations 2
  /-- `gtRel` is interpreted as `ord.gt` in `T_R(Σ)`. -/
  relMap_gtRel : ∀ s t : GroundTerm L, struct.RelMap gtRel ![s, t] ↔ ord.gt s t

/-- A redundancy formula over `T_R(Σ)` is an arbitrary first-order formula `L.Formula V`
(Definition 1 of `arXiv:2505.22213`). -/
abbrev RedundancyFormula (L : Language.{u, v}) (V : Type w) : Type max u v w :=
  L.Formula V

/-- Variable-occurrence predicate for terms (avoids `[DecidableEq]` in data structures). -/
@[expose] def HasFreeVarTerm {L : Language.{u, v}} {α : Type w} (x : α) : L.Term α → Prop
  | .var y => x = y
  | .func _ ts => ∃ i, HasFreeVarTerm x (ts i)

/-- Free-variable occurrence predicate for `L.BoundedFormula α n`. -/
@[expose] def HasFreeVar {L : Language.{u, v}} {α : Type w} (x : α) :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | _, .falsum => False
  | _, .equal t₁ t₂ => HasFreeVarTerm (Sum.inl x) t₁ ∨ HasFreeVarTerm (Sum.inl x) t₂
  | _, .rel _ ts => ∃ i, HasFreeVarTerm (Sum.inl x) (ts i)
  | _, .imp φ ψ => HasFreeVar x φ ∨ HasFreeVar x ψ
  | _, .all φ => HasFreeVar x φ

@[simp] theorem hasFreeVarTerm_var_iff {L : Language.{u, v}} {α : Type w} (x y : α) :
    HasFreeVarTerm (L := L) x (.var y) ↔ x = y := Iff.rfl

theorem hasFreeVarTerm_func_iff {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (x : α) (f : L.Functions n) (ts : Fin n → L.Term α) :
    HasFreeVarTerm x (.func f ts) ↔ ∃ i, HasFreeVarTerm x (ts i) := Iff.rfl

@[simp] theorem hasFreeVar_falsum_iff {L : Language.{u, v}} {α : Type w} {n : ℕ} (x : α) :
    HasFreeVar (L := L) x (.falsum : L.BoundedFormula α n) ↔ False := Iff.rfl

theorem hasFreeVar_equal_iff {L : Language.{u, v}} {α : Type w} {n : ℕ} (x : α)
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    HasFreeVar x (BoundedFormula.equal t₁ t₂) ↔
      HasFreeVarTerm (Sum.inl x) t₁ ∨ HasFreeVarTerm (Sum.inl x) t₂ := Iff.rfl

theorem hasFreeVar_rel_iff {L : Language.{u, v}} {α : Type w} {n k : ℕ} (x : α)
    (r : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
    HasFreeVar x (BoundedFormula.rel r ts) ↔ ∃ i, HasFreeVarTerm (Sum.inl x) (ts i) := Iff.rfl

theorem hasFreeVar_imp_iff {L : Language.{u, v}} {α : Type w} {n : ℕ} (x : α)
    (φ ψ : L.BoundedFormula α n) :
    HasFreeVar x (φ.imp ψ) ↔ HasFreeVar x φ ∨ HasFreeVar x ψ := Iff.rfl

theorem hasFreeVar_all_iff {L : Language.{u, v}} {α : Type w} {n : ℕ} (x : α)
    (φ : L.BoundedFormula α (n + 1)) :
    HasFreeVar x φ.all ↔ HasFreeVar x φ := Iff.rfl

theorem hasFreeVarTerm_iff_mem_varFinset {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (x : α) (t : L.Term α) : HasFreeVarTerm x t ↔ x ∈ t.varFinset := by
  induction t with
  | var y => simp [HasFreeVarTerm, Term.varFinset]
  | func f ts ih =>
    simp only [HasFreeVarTerm, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, ih]

private lemma hasFreeVarTerm_inl_iff {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    {m : ℕ} (x : α) (t : L.Term (α ⊕ Fin m)) :
    HasFreeVarTerm (Sum.inl x) t ↔ x ∈ t.varFinsetLeft := by
  induction t with
  | var z => cases z <;> simp [HasFreeVarTerm, Term.varFinsetLeft]
  | func f ts ih =>
    simp only [HasFreeVarTerm, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and, ih]

theorem hasFreeVar_iff_mem_freeVarFinset {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (x : α) {n : ℕ} (φ : L.BoundedFormula α n) :
    HasFreeVar x φ ↔ x ∈ φ.freeVarFinset := by
  induction φ with
  | falsum => simp [HasFreeVar, BoundedFormula.freeVarFinset]
  | equal t₁ t₂ =>
    simp [HasFreeVar, BoundedFormula.freeVarFinset, hasFreeVarTerm_inl_iff]
  | rel R ts =>
    simp [HasFreeVar, BoundedFormula.freeVarFinset, hasFreeVarTerm_inl_iff]
  | imp φ ψ ih₁ ih₂ =>
    simp [HasFreeVar, BoundedFormula.freeVarFinset, ih₁, ih₂]
  | all φ ih =>
    simp [HasFreeVar, BoundedFormula.freeVarFinset, ih]

/-- Variable occurrence in a clause (`Prop`-valued, avoiding `[DecidableEq]` in types). -/
@[expose] def ClauseHasVar {L : Language.{u, v}} {α : Type w} (x : α) (C : Clause L α) : Prop :=
  ∃ lit ∈ C, ∃ t ∈ lit.terms, HasFreeVarTerm x t

theorem clauseHasVar_iff_mem_varFinset {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (x : α) (C : Clause L α) : ClauseHasVar x C ↔ x ∈ Clause.varFinset C := by
  rw [ClauseHasVar, Clause.mem_varFinset_iff]
  apply exists_congr
  intro lit
  apply and_congr_right
  intro _
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  change (∃ u ∈ s(s, t), HasFreeVarTerm x u) ↔ x ∈ (Literal.mkPol pol s t).varFinset
  rw [Literal.varFinset_mkPol, Finset.mem_union]
  simp only [Sym2.mem_iff, hasFreeVarTerm_iff_mem_varFinset]
  constructor
  · rintro ⟨u, rfl | rfl, hu⟩
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (hs | ht)
    · exact ⟨s, Or.inl rfl, hs⟩
    · exact ⟨t, Or.inr rfl, ht⟩

/-- `s = t` as a redundancy formula. -/
@[expose] def eqFormula {L : Language.{u, v}} {V : Type w} (s t : L.Term V) :
    RedundancyFormula L V :=
  Term.equal s t

/-- `s ≠ t` as `¬(s = t)`. -/
@[expose] def neFormula {L : Language.{u, v}} {V : Type w} (s t : L.Term V) :
    RedundancyFormula L V :=
  (Term.equal s t).not

/-- Existentially quantify a single free variable `y` in a redundancy formula `φ`. -/
noncomputable def existsVar {L : Language.{u, v}} {V : Type w} (y : V)
    (φ : RedundancyFormula L V) : RedundancyFormula L V :=
  (BoundedFormula.relabel (n := 1)
    (fun x : V ↦ @ite _ (x = y) (Classical.propDecidable _) (Sum.inr (0 : Fin 1)) (Sum.inl x))
    φ).ex

/-- Existentially quantify a finite list of free variables `ys` in `φ` (`∃ ȳ. φ`). -/
noncomputable def existsVars {L : Language.{u, v}} {V : Type w} (ys : List V)
    (φ : RedundancyFormula L V) : RedundancyFormula L V :=
  ys.foldr (existsVar (L := L)) φ

namespace RedundancyStructure

variable {L : Language.{u, v}} (T : RedundancyStructure L)

/-- Evaluating a term in `T_R(Σ)` under `v : α → GroundTerm L` is literally term substitution. -/
theorem term_realize_eq_subst {α : Type w} (v : α → GroundTerm L) (t : L.Term α) :
    @Term.realize L (GroundTerm L) T.struct α v t = t.subst v := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    change T.struct.funMap f (fun i ↦ @Term.realize L (GroundTerm L) T.struct α v (ts i)) =
      Term.func f (fun i ↦ (ts i).subst v)
    rw [T.isTermAlgebra]
    congr 1
    funext i
    exact ih i

/-- Satisfaction of a redundancy formula `R` under ground assignment `ρ` in `T_R(Σ)`. -/
@[expose] def GroundModels {V : Type w} (ρ : V → GroundTerm L)
    (R : RedundancyFormula L V) : Prop :=
  @Formula.Realize L (GroundTerm L) T.struct V R ρ

/-- Satisfaction `σ ⊨ R` of a redundancy formula `R` by a substitution `σ`:
every ground instance of `Rσ` holds in `T_R(Σ)` (Definition 1 of `arXiv:2505.22213`). -/
def SubstModels {V : Type w} (σ : Subst L V) (R : RedundancyFormula L V) : Prop :=
  ∀ ρ : V → GroundTerm L, T.GroundModels ρ (R.subst σ)

theorem groundModels_eq_of_eq_on_freeVars {V : Type w} {n : ℕ} (φ : L.BoundedFormula V n)
    {v₁ v₂ : V → GroundTerm L} {xs : Fin n → GroundTerm L}
    (h : ∀ x, HasFreeVar x φ → v₁ x = v₂ x) :
    @BoundedFormula.Realize L (GroundTerm L) T.struct V n φ v₁ xs ↔
      @BoundedFormula.Realize L (GroundTerm L) T.struct V n φ v₂ xs := by
  have hterm : ∀ {m : ℕ} (ys : Fin m → GroundTerm L) (t : L.Term (V ⊕ Fin m)),
      (∀ x, HasFreeVarTerm (Sum.inl x) t → v₁ x = v₂ x) →
      @Term.realize L (GroundTerm L) T.struct _ (Sum.elim v₁ ys) t =
        @Term.realize L (GroundTerm L) T.struct _ (Sum.elim v₂ ys) t := by
    intro m ys t ht
    induction t with
    | var z =>
      cases z with
      | inl x => exact ht x rfl
      | inr i => rfl
    | func f ts ih =>
      simp only [Term.realize]
      congr 1
      funext i
      exact ih i fun x hx ↦ ht x ⟨i, hx⟩
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize]
    rw [hterm xs t₁ (fun x hx ↦ h x (Or.inl hx)), hterm xs t₂ (fun x hx ↦ h x (Or.inr hx))]
  | rel R ts =>
    simp only [BoundedFormula.Realize]
    have harg : (fun i ↦ @Term.realize L (GroundTerm L) T.struct _ (Sum.elim v₁ xs) (ts i)) =
        fun i ↦ @Term.realize L (GroundTerm L) T.struct _ (Sum.elim v₂ xs) (ts i) := by
      funext i
      exact hterm xs (ts i) fun x hx ↦ h x ⟨i, hx⟩
    rw [harg]
  | imp φ ψ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize]
    exact imp_congr (ih₁ (xs := xs) (fun x hx ↦ h x (Or.inl hx)))
      (ih₂ (xs := xs) (fun x hx ↦ h x (Or.inr hx)))
  | all φ ih =>
    simp only [BoundedFormula.Realize]
    exact forall_congr' fun a ↦ ih (xs := Fin.snoc xs a) (fun x hx ↦ h x hx)

theorem substModels_iff_groundModels {V : Type w} (σ : Subst L V) (R : RedundancyFormula L V) :
    T.SubstModels σ R ↔ ∀ ρ : V → GroundTerm L, T.GroundModels (fun x ↦ (σ x).subst ρ) R := by
  simp only [SubstModels, GroundModels]
  apply forall_congr'
  intro ρ
  let _ : L.Structure (GroundTerm L) := T.struct
  change Formula.Realize (R.subst σ) ρ ↔ Formula.Realize R (fun x ↦ (σ x).subst ρ)
  rw [Formula.Realize, BoundedFormula.realize_subst]
  have hfun : (fun a ↦ Term.realize ρ (σ a)) = fun x ↦ (σ x).subst ρ := by
    funext a
    exact T.term_realize_eq_subst ρ (σ a)
  rw [hfun]
  rfl

theorem substModels_comp {V : Type w} {σ τ : Subst L V} {R : RedundancyFormula L V}
    (h : T.SubstModels σ R) : T.SubstModels (σ.comp τ) R := by
  rw [substModels_iff_groundModels] at h ⊢
  intro ρ
  have hfun : (fun x ↦ ((σ.comp τ) x).subst ρ) = fun x ↦ (σ x).subst (fun y ↦ (τ y).subst ρ) := by
    funext x
    rw [Subst.comp_apply, Term.subst_subst]
  rw [hfun]
  exact h (fun y ↦ (τ y).subst ρ)

theorem not_substModels_bot {V : Type w} [Nonempty L.Constants] (σ : Subst L V) :
    ¬ T.SubstModels σ (⊥ : RedundancyFormula L V) := by
  intro h
  rw [substModels_iff_groundModels] at h
  have h0 := h (fun _ ↦ (Classical.arbitrary L.Constants).term)
  let _ : L.Structure (GroundTerm L) := T.struct
  exact (Formula.realize_bot (L := L) (M := GroundTerm L)).mp h0

theorem substModels_top {V : Type w} (σ : Subst L V) :
    T.SubstModels σ (⊤ : RedundancyFormula L V) := by
  rw [substModels_iff_groundModels]
  intro ρ
  let _ : L.Structure (GroundTerm L) := T.struct
  exact (Formula.realize_top (L := L) (M := GroundTerm L)).mpr trivial

theorem substModels_iff_of_ground {V : Type w} [Nonempty L.Constants]
    {θ : Subst L V} {R : RedundancyFormula L V}
    (hground : ∀ x, HasFreeVar x R → IsGroundTerm (θ x)) :
    T.SubstModels θ R ↔ T.GroundModels θ.toGroundAssign R := by
  rw [substModels_iff_groundModels]
  have hsub : ∀ (g : GroundTerm L) (ρ : V → GroundTerm L),
      (ofGroundTerm (α := V) g).subst ρ = g :=
    ofGroundTerm_subst_ground
  constructor
  · intro h
    have h0 := h (fun _ ↦ (Classical.arbitrary L.Constants).term)
    refine (T.groundModels_eq_of_eq_on_freeVars R (xs := default) ?_).mp h0
    intro x hx
    rw [← Subst.ofGroundTerm_toGroundAssign_of_isGround θ (hground x hx)]
    exact hsub _ _
  · intro h ρ
    refine (T.groundModels_eq_of_eq_on_freeVars R (xs := default) ?_).mpr h
    intro x hx
    rw [← Subst.ofGroundTerm_toGroundAssign_of_isGround θ (hground x hx)]
    exact hsub _ _

theorem substModels_sup_iff_of_ground {V : Type w} [Nonempty L.Constants]
    {θ : Subst L V} {R₁ R₂ : RedundancyFormula L V}
    (h₁ : ∀ x, HasFreeVar x R₁ → IsGroundTerm (θ x))
    (h₂ : ∀ x, HasFreeVar x R₂ → IsGroundTerm (θ x)) :
    T.SubstModels θ (R₁ ⊔ R₂) ↔ T.SubstModels θ R₁ ∨ T.SubstModels θ R₂ := by
  have h12 : ∀ x, HasFreeVar x (R₁ ⊔ R₂) → IsGroundTerm (θ x) := by
    intro x hx
    change HasFreeVar x ((R₁.imp ⊥).imp R₂) at hx
    rcases hx with (h | h) | h
    · exact h₁ x h
    · exact False.elim h
    · exact h₂ x h
  rw [T.substModels_iff_of_ground h12, T.substModels_iff_of_ground h₁,
    T.substModels_iff_of_ground h₂]
  let _ : L.Structure (GroundTerm L) := T.struct
  exact Formula.realize_sup

/-! ### Paper formula abbreviations (`main.tex:273`) -/

/-- `s ≻ t` as a redundancy formula via `T.gtRel`. -/
@[expose] def gtFormula {V : Type w} (s t : L.Term V) : RedundancyFormula L V :=
  T.gtRel.formula₂ s t

/-- `s ⪰ t` as `s ≻ t ∨ s = t`. -/
@[expose] def geFormula {V : Type w} (s t : L.Term V) : RedundancyFormula L V :=
  T.gtFormula s t ⊔ eqFormula s t

/-- `(s ≈̇ t) ≻ l` as `s ≻ l ∨ t ≻ l` (Section 3, `main.tex:273`). -/
noncomputable def litGtFormula {V : Type w} (lit : Literal L V) (l : L.Term V) :
    RedundancyFormula L V :=
  let p := Quot.out lit.terms
  T.gtFormula p.1 l ⊔ T.gtFormula p.2 l

/-- `(s ≈̇ t) ⪰ l` as `s ⪰ l ∨ t ⪰ l` (Section 3, `main.tex:273`). -/
noncomputable def litGeFormula {V : Type w} (lit : Literal L V) (l : L.Term V) :
    RedundancyFormula L V :=
  let p := Quot.out lit.terms
  T.geFormula p.1 l ⊔ T.geFormula p.2 l

/-- `C ≻ l` as `L₁ ≻ l ∨ ... ∨ Lₙ ≻ l` (Section 3, `main.tex:273`). -/
noncomputable def clauseGtFormula {V : Type w} (C : Clause L V) (l : L.Term V) :
    RedundancyFormula L V :=
  C.toList.foldr (fun lit acc ↦ T.litGtFormula lit l ⊔ acc) ⊥

/-- `C ⪰ l` as `L₁ ⪰ l ∨ ... ∨ Lₙ ⪰ l` (Section 3, `main.tex:273`). -/
noncomputable def clauseGeFormula {V : Type w} (C : Clause L V) (l : L.Term V) :
    RedundancyFormula L V :=
  C.toList.foldr (fun lit acc ↦ T.litGeFormula lit l ⊔ acc) ⊥

theorem groundModels_eqFormula {V : Type w} (ρ : V → GroundTerm L) (s t : L.Term V) :
    T.GroundModels ρ (eqFormula s t) ↔ s.subst ρ = t.subst ρ := by
  let _ : L.Structure (GroundTerm L) := T.struct
  change (Term.equal s t).Realize ρ ↔ _
  rw [Formula.realize_equal, T.term_realize_eq_subst, T.term_realize_eq_subst]

theorem groundModels_neFormula {V : Type w} (ρ : V → GroundTerm L) (s t : L.Term V) :
    T.GroundModels ρ (neFormula s t) ↔ s.subst ρ ≠ t.subst ρ := by
  let _ : L.Structure (GroundTerm L) := T.struct
  change (Term.equal s t).not.Realize ρ ↔ _
  rw [Formula.realize_not, Formula.realize_equal, T.term_realize_eq_subst, T.term_realize_eq_subst]

theorem groundModels_gtFormula {V : Type w} (ρ : V → GroundTerm L) (s t : L.Term V) :
    T.GroundModels ρ (T.gtFormula s t) ↔ T.ord.gt (s.subst ρ) (t.subst ρ) := by
  let _ : L.Structure (GroundTerm L) := T.struct
  change (T.gtRel.formula₂ s t).Realize ρ ↔ _
  rw [Formula.realize_rel₂, T.term_realize_eq_subst, T.term_realize_eq_subst]
  exact T.relMap_gtRel (s.subst ρ) (t.subst ρ)

theorem groundModels_geFormula {V : Type w} (ρ : V → GroundTerm L) (s t : L.Term V) :
    T.GroundModels ρ (T.geFormula s t) ↔ T.ord.ge (s.subst ρ) (t.subst ρ) := by
  let _ : L.Structure (GroundTerm L) := T.struct
  change (T.gtFormula s t ⊔ eqFormula s t).Realize ρ ↔ _
  rw [Formula.realize_sup]
  exact or_congr (T.groundModels_gtFormula ρ s t) (T.groundModels_eqFormula ρ s t)

theorem groundModels_litGtFormula {V : Type w} (ρ : V → GroundTerm L) (lit : Literal L V)
    (l : L.Term V) :
    T.GroundModels ρ (T.litGtFormula lit l) ↔
      ∃ u ∈ lit.terms, T.ord.gt (u.subst ρ) (l.subst ρ) := by
  let _ : L.Structure (GroundTerm L) := T.struct
  set p := Quot.out lit.terms with hp_def
  change (T.gtFormula p.1 l ⊔ T.gtFormula p.2 l).Realize ρ ↔ _
  rw [Formula.realize_sup]
  have h1 : (T.gtFormula p.1 l).Realize ρ ↔ T.ord.gt (p.1.subst ρ) (l.subst ρ) :=
    T.groundModels_gtFormula ρ p.1 l
  have h2 : (T.gtFormula p.2 l).Realize ρ ↔ T.ord.gt (p.2.subst ρ) (l.subst ρ) :=
    T.groundModels_gtFormula ρ p.2 l
  rw [h1, h2]
  have hout : s(p.1, p.2) = lit.terms := Quot.out_eq lit.terms
  rw [← hout]
  constructor
  · rintro (h | h)
    · exact ⟨p.1, Sym2.mem_mk_left _ _, h⟩
    · exact ⟨p.2, Sym2.mem_mk_right _ _, h⟩
  · rintro ⟨u, hu, h⟩
    rw [Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h

theorem groundModels_litGeFormula {V : Type w} (ρ : V → GroundTerm L) (lit : Literal L V)
    (l : L.Term V) :
    T.GroundModels ρ (T.litGeFormula lit l) ↔
      ∃ u ∈ lit.terms, T.ord.ge (u.subst ρ) (l.subst ρ) := by
  let _ : L.Structure (GroundTerm L) := T.struct
  set p := Quot.out lit.terms with hp_def
  change (T.geFormula p.1 l ⊔ T.geFormula p.2 l).Realize ρ ↔ _
  rw [Formula.realize_sup]
  have h1 : (T.geFormula p.1 l).Realize ρ ↔ T.ord.ge (p.1.subst ρ) (l.subst ρ) :=
    T.groundModels_geFormula ρ p.1 l
  have h2 : (T.geFormula p.2 l).Realize ρ ↔ T.ord.ge (p.2.subst ρ) (l.subst ρ) :=
    T.groundModels_geFormula ρ p.2 l
  rw [h1, h2]
  have hout : s(p.1, p.2) = lit.terms := Quot.out_eq lit.terms
  rw [← hout]
  constructor
  · rintro (h | h)
    · exact ⟨p.1, Sym2.mem_mk_left _ _, h⟩
    · exact ⟨p.2, Sym2.mem_mk_right _ _, h⟩
  · rintro ⟨u, hu, h⟩
    rw [Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h

theorem groundModels_clauseGtFormula {V : Type w} (ρ : V → GroundTerm L) (C : Clause L V)
    (l : L.Term V) :
    T.GroundModels ρ (T.clauseGtFormula C l) ↔
      ∃ lit ∈ C, ∃ u ∈ lit.terms, T.ord.gt (u.subst ρ) (l.subst ρ) := by
  let _ : L.Structure (GroundTerm L) := T.struct
  have hfold : ∀ ls : List (Literal L V),
      (ls.foldr (fun lit acc ↦ T.litGtFormula lit l ⊔ acc) ⊥).Realize ρ ↔
        ∃ lit ∈ ls, ∃ u ∈ lit.terms, T.ord.gt (u.subst ρ) (l.subst ρ) := by
    intro ls
    induction ls with
    | nil => simp [Formula.realize_bot]
    | cons lit rest ih =>
      simp only [List.foldr_cons, Formula.realize_sup, ih, List.mem_cons]
      have hlit : (T.litGtFormula lit l).Realize ρ ↔
          ∃ u ∈ lit.terms, T.ord.gt (u.subst ρ) (l.subst ρ) :=
        T.groundModels_litGtFormula ρ lit l
      rw [hlit]
      constructor
      · rintro (h | ⟨l', hl', hu⟩)
        · exact ⟨lit, Or.inl rfl, h⟩
        · exact ⟨l', Or.inr hl', hu⟩
      · rintro ⟨l', rfl | hl', hu⟩
        · exact Or.inl hu
        · exact Or.inr ⟨l', hl', hu⟩
  change (List.foldr (fun lit acc ↦ T.litGtFormula lit l ⊔ acc) ⊥ C.toList).Realize ρ ↔ _
  rw [hfold]
  exact exists_congr fun lit ↦ and_congr_left fun _ ↦ Multiset.mem_toList

theorem groundModels_clauseGeFormula {V : Type w} (ρ : V → GroundTerm L) (C : Clause L V)
    (l : L.Term V) :
    T.GroundModels ρ (T.clauseGeFormula C l) ↔
      ∃ lit ∈ C, ∃ u ∈ lit.terms, T.ord.ge (u.subst ρ) (l.subst ρ) := by
  let _ : L.Structure (GroundTerm L) := T.struct
  have hfold : ∀ ls : List (Literal L V),
      (ls.foldr (fun lit acc ↦ T.litGeFormula lit l ⊔ acc) ⊥).Realize ρ ↔
        ∃ lit ∈ ls, ∃ u ∈ lit.terms, T.ord.ge (u.subst ρ) (l.subst ρ) := by
    intro ls
    induction ls with
    | nil => simp [Formula.realize_bot]
    | cons lit rest ih =>
      simp only [List.foldr_cons, Formula.realize_sup, ih, List.mem_cons]
      have hlit : (T.litGeFormula lit l).Realize ρ ↔
          ∃ u ∈ lit.terms, T.ord.ge (u.subst ρ) (l.subst ρ) :=
        T.groundModels_litGeFormula ρ lit l
      rw [hlit]
      constructor
      · rintro (h | ⟨l', hl', hu⟩)
        · exact ⟨lit, Or.inl rfl, h⟩
        · exact ⟨l', Or.inr hl', hu⟩
      · rintro ⟨l', rfl | hl', hu⟩
        · exact Or.inl hu
        · exact Or.inr ⟨l', hl', hu⟩
  change (List.foldr (fun lit acc ↦ T.litGeFormula lit l ⊔ acc) ⊥ C.toList).Realize ρ ↔ _
  rw [hfold]
  exact exists_congr fun lit ↦ and_congr_left fun _ ↦ Multiset.mem_toList

theorem hasFreeVar_eqFormula {V : Type w} (x : V) (s t : L.Term V) :
    HasFreeVar x (eqFormula s t) ↔ HasFreeVarTerm x s ∨ HasFreeVarTerm x t := by
  have hterm : ∀ u : L.Term V,
      HasFreeVarTerm (Sum.inl x) (u.relabel (Sum.inl : V → V ⊕ Fin 0)) ↔ HasFreeVarTerm x u := by
    intro u
    induction u with
    | var y => simp [Term.relabel, HasFreeVarTerm]
    | func f ts ih => simp [Term.relabel, HasFreeVarTerm, ih]
  change HasFreeVarTerm (Sum.inl x) (s.relabel Sum.inl) ∨
      HasFreeVarTerm (Sum.inl x) (t.relabel Sum.inl) ↔ _
  rw [hterm, hterm]

theorem hasFreeVar_gtFormula {V : Type w} (x : V) (s t : L.Term V) :
    HasFreeVar x (T.gtFormula s t) ↔ HasFreeVarTerm x s ∨ HasFreeVarTerm x t := by
  have hterm : ∀ u : L.Term V,
      HasFreeVarTerm (Sum.inl x) (u.relabel (Sum.inl : V → V ⊕ Fin 0)) ↔ HasFreeVarTerm x u := by
    intro u
    induction u with
    | var y => simp [Term.relabel, HasFreeVarTerm]
    | func f ts ih => simp [Term.relabel, HasFreeVarTerm, ih]
  change (∃ i : Fin 2, HasFreeVarTerm (Sum.inl x) ((![s, t] i).relabel Sum.inl)) ↔ _
  simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, hterm]

theorem hasFreeVar_clauseGtFormula {V : Type w} (x : V) (C : Clause L V) (l : L.Term V) :
    HasFreeVar x (T.clauseGtFormula C l) → ClauseHasVar x C ∨ HasFreeVarTerm x l := by
  have hlit : ∀ lit : Literal L V,
      HasFreeVar x (T.litGtFormula lit l) →
        (∃ u ∈ lit.terms, HasFreeVarTerm x u) ∨ HasFreeVarTerm x l := by
    intro lit h
    set p := Quot.out lit.terms with hp_def
    have hout : s(p.1, p.2) = lit.terms := Quot.out_eq lit.terms
    change HasFreeVar x (((T.gtFormula p.1 l).imp ⊥).imp (T.gtFormula p.2 l)) at h
    rcases h with (h₁ | hbot) | h₂
    · rw [T.hasFreeVar_gtFormula] at h₁
      rcases h₁ with h₁ | hl
      · exact Or.inl ⟨p.1, hout ▸ Sym2.mem_mk_left _ _, h₁⟩
      · exact Or.inr hl
    · exact False.elim hbot
    · rw [T.hasFreeVar_gtFormula] at h₂
      rcases h₂ with h₂ | hl
      · exact Or.inl ⟨p.2, hout ▸ Sym2.mem_mk_right _ _, h₂⟩
      · exact Or.inr hl
  have hfold : ∀ ls : List (Literal L V),
      HasFreeVar x (ls.foldr (fun lit acc ↦ T.litGtFormula lit l ⊔ acc) ⊥) →
        (∃ lit ∈ ls, ∃ u ∈ lit.terms, HasFreeVarTerm x u) ∨ HasFreeVarTerm x l := by
    intro ls
    induction ls with
    | nil => intro h; exact False.elim h
    | cons lit rest ih =>
      intro h
      change HasFreeVar x (((T.litGtFormula lit l).imp ⊥).imp _) at h
      rcases h with (h₁ | hbot) | h₂
      · rcases hlit lit h₁ with hlt | hl
        · exact Or.inl ⟨lit, List.mem_cons_self, hlt⟩
        · exact Or.inr hl
      · exact False.elim hbot
      · rcases ih h₂ with ⟨lit', hlit', hu⟩ | hl
        · exact Or.inl ⟨lit', List.mem_cons_of_mem _ hlit', hu⟩
        · exact Or.inr hl
  intro h
  rcases hfold C.toList h with ⟨lit, hlit_mem, hu⟩ | hl
  · exact Or.inl ⟨lit, Multiset.mem_toList.mp hlit_mem, hu⟩
  · exact Or.inr hl

theorem groundModels_existsVar {V : Type w} (ρ : V → GroundTerm L) (y : V)
    (φ : RedundancyFormula L V) :
    T.GroundModels ρ (existsVar y φ) ↔
      ∃ ρ' : V → GroundTerm L, (∀ x, x ≠ y → ρ' x = ρ x) ∧ T.GroundModels ρ' φ := by
  classical
  let _ : L.Structure (GroundTerm L) := T.struct
  let g : V → V ⊕ Fin 1 := fun x ↦ if x = y then Sum.inr 0 else Sum.inl x
  change (BoundedFormula.relabel (n := 1) g φ).ex.Realize ρ default ↔ _
  rw [BoundedFormula.realize_ex]
  constructor
  · rintro ⟨a, ha⟩
    rw [BoundedFormula.realize_relabel] at ha
    refine ⟨Function.update ρ y a, fun x hxy ↦ Function.update_of_ne hxy a ρ, ?_⟩
    have hv : (Sum.elim ρ (Fin.snoc (default : Fin 0 → GroundTerm L) a ∘ Fin.castAdd 0) ∘ g) =
        Function.update ρ y a := by
      funext x
      simp only [Function.comp_apply, Function.update, g]
      split_ifs with hxy
      · subst hxy
        simp [Fin.snoc, Fin.castAdd]
      · rfl
    have hxs : (Fin.snoc (default : Fin 0 → GroundTerm L) a ∘ Fin.natAdd 1 : Fin 0 → _) =
        default := by
      funext i; exact Fin.elim0 i
    rw [hv, hxs] at ha
    exact ha
  · rintro ⟨ρ', hρ', hφ⟩
    refine ⟨ρ' y, ?_⟩
    rw [BoundedFormula.realize_relabel]
    have hv : (Sum.elim ρ (Fin.snoc (default : Fin 0 → GroundTerm L) (ρ' y) ∘ Fin.castAdd 0) ∘ g) =
        ρ' := by
      funext x
      simp only [Function.comp_apply, g]
      split_ifs with hxy
      · subst hxy
        simp [Fin.snoc, Fin.castAdd]
      · exact (hρ' x hxy).symm
    have hxs : (Fin.snoc (default : Fin 0 → GroundTerm L) (ρ' y) ∘ Fin.natAdd 1 : Fin 0 → _) =
        default := by
      funext i; exact Fin.elim0 i
    rw [hv, hxs]
    exact hφ

theorem groundModels_existsVars {V : Type w} (ρ : V → GroundTerm L) (ys : List V)
    (φ : RedundancyFormula L V) :
    T.GroundModels ρ (existsVars ys φ) ↔
      ∃ ρ' : V → GroundTerm L, (∀ x ∉ ys, ρ' x = ρ x) ∧ T.GroundModels ρ' φ := by
  classical
  induction ys generalizing ρ with
  | nil =>
    simp only [existsVars, List.foldr_nil, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · intro h; exact ⟨ρ, fun _ ↦ rfl, h⟩
    · rintro ⟨ρ', hρ', h⟩
      have heq : ρ' = ρ := funext hρ'
      rwa [heq] at h
  | cons y rest ih =>
    simp only [existsVars, List.foldr_cons]
    rw [T.groundModels_existsVar]
    constructor
    · rintro ⟨ρ₁, hρ₁, hrest⟩
      obtain ⟨ρ₂, hρ₂, hφ⟩ := (ih ρ₁).mp hrest
      refine ⟨ρ₂, fun x hx ↦ ?_, hφ⟩
      simp only [List.mem_cons, not_or] at hx
      rw [hρ₂ x hx.2, hρ₁ x hx.1]
    · rintro ⟨ρ', hρ', hφ⟩
      refine ⟨Function.update ρ y (ρ' y), fun x hxy ↦ Function.update_of_ne hxy _ _,
        (ih _).mpr ⟨ρ', fun x hx ↦ ?_, hφ⟩⟩
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [Function.update_of_ne hxy]
        exact hρ' x (by simp [hxy, hx])

theorem hasFreeVar_existsVar {V : Type w} (x y : V) (φ : RedundancyFormula L V) :
    HasFreeVar x (existsVar y φ) ↔ x ≠ y ∧ HasFreeVar x φ := by
  classical
  let g : V → V ⊕ Fin 1 := fun z ↦ if z = y then Sum.inr 0 else Sum.inl z
  have hterm : ∀ {k : ℕ} (t : L.Term (V ⊕ Fin k)),
      HasFreeVarTerm (Sum.inl x) (t.relabel (BoundedFormula.relabelAux g k)) ↔
        x ≠ y ∧ HasFreeVarTerm (Sum.inl x) t := by
    intro k t
    induction t with
    | var z =>
      cases z with
      | inl w =>
        change HasFreeVarTerm (Sum.inl x) (Term.var (BoundedFormula.relabelAux g k (Sum.inl w))) ↔ _
        simp only [BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl, g]
        split_ifs with hwy
        · subst hwy
          simp only [Equiv.sumAssoc_apply_inl_inr, Sum.map_inr, HasFreeVarTerm, reduceCtorEq,
            Sum.inl.injEq, false_iff, not_and]
          rintro hne rfl; exact hne rfl
        · simp only [Equiv.sumAssoc_apply_inl_inl, Sum.map_inl, id_eq, HasFreeVarTerm,
            Sum.inl.injEq]
          exact ⟨fun h ↦ ⟨h ▸ hwy, h⟩, fun h ↦ h.2⟩
      | inr i =>
        simp [Term.relabel, BoundedFormula.relabelAux, HasFreeVarTerm]
    | func f ts ih =>
      simp only [Term.relabel, HasFreeVarTerm, ih]
      exact ⟨fun ⟨i, hne, hi⟩ ↦ ⟨hne, i, hi⟩, fun ⟨hne, i, hi⟩ ↦ ⟨i, hne, hi⟩⟩
  have hform : ∀ {k : ℕ} (ψ : L.BoundedFormula V k),
      HasFreeVar x (BoundedFormula.relabel (n := 1) g ψ) ↔ x ≠ y ∧ HasFreeVar x ψ := by
    intro k ψ
    induction ψ with
    | falsum => simp [BoundedFormula.relabel_falsum, HasFreeVar]
    | equal t₁ t₂ =>
      simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, HasFreeVar, hterm]
      tauto
    | rel R ts =>
      simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, HasFreeVar, hterm]
      exact ⟨fun ⟨i, hne, hi⟩ ↦ ⟨hne, i, hi⟩, fun ⟨hne, i, hi⟩ ↦ ⟨i, hne, hi⟩⟩
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [BoundedFormula.relabel_imp, HasFreeVar, ih₁, ih₂]
      tauto
    | all ψ ih =>
      simp only [BoundedFormula.relabel_all, HasFreeVar, ih]
  change HasFreeVar x ((BoundedFormula.relabel (n := 1) g φ).not.all).not ↔ _
  simp only [HasFreeVar, or_false]
  exact hform φ

theorem hasFreeVar_existsVars {V : Type w} (x : V) (ys : List V) (φ : RedundancyFormula L V) :
    HasFreeVar x (existsVars ys φ) ↔ x ∉ ys ∧ HasFreeVar x φ := by
  induction ys with
  | nil => simp [existsVars]
  | cons y rest ih =>
    rw [existsVars, List.foldr_cons, hasFreeVar_existsVar, ← existsVars, ih,
      List.mem_cons, not_or, and_assoc]

theorem hasFreeVar_relabelEquiv {V : Type w} (π : Equiv.Perm V) (x : V)
    (φ : RedundancyFormula L V) :
    HasFreeVar x (BoundedFormula.relabelEquiv π φ) ↔ HasFreeVar (π.symm x) φ := by
  have hterm : ∀ {k : ℕ} (t : L.Term (V ⊕ Fin k)),
      HasFreeVarTerm (Sum.inl x)
        (t.relabel (Equiv.sumCongr π (Equiv.refl (Fin k)))) ↔
        HasFreeVarTerm (Sum.inl (π.symm x)) t := by
    intro k t
    induction t with
    | var z =>
      cases z with
      | inl w =>
        simp only [Term.relabel, Equiv.sumCongr_apply, Sum.map_inl, HasFreeVarTerm, Sum.inl.injEq]
        exact ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [← h]; simp⟩
      | inr i =>
        simp [Term.relabel, HasFreeVarTerm]
    | func f ts ih =>
      simp only [Term.relabel, HasFreeVarTerm, ih]
  have hform : ∀ {k : ℕ} (ψ : L.BoundedFormula V k),
      HasFreeVar x (BoundedFormula.relabelEquiv π ψ) ↔ HasFreeVar (π.symm x) ψ := by
    intro k ψ
    induction ψ with
    | falsum => simp [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv,
        BoundedFormula.mapTermRel, HasFreeVar]
    | equal t₁ t₂ =>
      simp only [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk,
        BoundedFormula.mapTermRel, HasFreeVar, Term.relabelEquiv, hterm]
    | rel R ts =>
      simp only [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk,
        BoundedFormula.mapTermRel, HasFreeVar, Term.relabelEquiv, hterm]
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk,
        BoundedFormula.mapTermRel, HasFreeVar] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | all ψ ih =>
      simp only [BoundedFormula.relabelEquiv, BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk,
        BoundedFormula.mapTermRel, HasFreeVar] at ih ⊢
      exact ih
  exact hform φ

theorem groundModels_relabelEquiv {V : Type w} (π : Equiv.Perm V) (ρ : V → GroundTerm L)
    (φ : RedundancyFormula L V) :
    T.GroundModels ρ (BoundedFormula.relabelEquiv π φ) ↔ T.GroundModels (ρ ∘ π) φ := by
  let _ : L.Structure (GroundTerm L) := T.struct
  exact BoundedFormula.realize_relabelEquiv

end RedundancyStructure

/-! ### Partial clauses (`C \ R`, Definition 1 of `arXiv:2505.22213`) -/

/-- A partial clause `C \ R`: a clause `C` together with a redundancy formula `R` whose free
variables occur in `C` (Definition 1, `main.tex:261-267`). -/
@[ext] structure PartialClause (L : Language.{u, v}) (V : Type w) where
  /-- The underlying clause `C`. -/
  clause : Clause L V
  /-- The attached redundancy formula `R`. -/
  formula : RedundancyFormula L V
  /-- Every free variable of `R` occurs in `C`. -/
  freeVars_subset : ∀ x : V, HasFreeVar x formula → ClauseHasVar x clause

namespace PartialClause

variable {L : Language.{u, v}} {V : Type w}

/-- The trivial partial clause `C \ ⊥` representing an unconstrained clause `C`. -/
@[expose] def ofClause (C : Clause L V) : PartialClause L V where
  clause := C
  formula := ⊥
  freeVars_subset _ h := False.elim h

@[simp] theorem clause_ofClause (C : Clause L V) : (ofClause C).clause = C := by rfl

@[simp] theorem formula_ofClause (C : Clause L V) : (ofClause C).formula = ⊥ := by rfl

/-- Strengthen a partial clause `C \ R₁` to `C \ (R₁ ∨ R₂)` when free variables of `R₂` occur in
`C`. -/
@[expose] def orFormula (P : PartialClause L V) (R₂ : RedundancyFormula L V)
    (hR₂ : ∀ x, HasFreeVar x R₂ → ClauseHasVar x P.clause) : PartialClause L V where
  clause := P.clause
  formula := P.formula ⊔ R₂
  freeVars_subset x hx := by
    change HasFreeVar x ((P.formula.imp ⊥).imp R₂) at hx
    rcases hx with (h₁ | hbot) | h₂
    · exact P.freeVars_subset x h₁
    · exact False.elim hbot
    · exact hR₂ x h₂

@[simp] theorem clause_orFormula (P : PartialClause L V) (R₂ : RedundancyFormula L V)
    (hR₂ : ∀ x, HasFreeVar x R₂ → ClauseHasVar x P.clause) :
    (P.orFormula R₂ hR₂).clause = P.clause := rfl

@[simp] theorem formula_orFormula (P : PartialClause L V) (R₂ : RedundancyFormula L V)
    (hR₂ : ∀ x, HasFreeVar x R₂ → ClauseHasVar x P.clause) :
    (P.orFormula R₂ hR₂).formula = P.formula ⊔ R₂ := rfl

/-- Rename all variables of a partial clause by a permutation `π : Equiv.Perm V`. -/
@[expose] def relabelPerm (π : Equiv.Perm V) (P : PartialClause L V) : PartialClause L V where
  clause := Clause.relabel π P.clause
  formula := BoundedFormula.relabelEquiv π P.formula
  freeVars_subset x hx := by
    classical
    rw [clauseHasVar_iff_mem_varFinset, Clause.varFinset_relabel, Finset.mem_image]
    have hprev := P.freeVars_subset (π.symm x)
      ((RedundancyStructure.hasFreeVar_relabelEquiv (L := L) π x P.formula).mp hx)
    rw [clauseHasVar_iff_mem_varFinset] at hprev
    exact ⟨π.symm x, hprev, π.apply_symm_apply x⟩

@[simp] theorem clause_relabelPerm (π : Equiv.Perm V) (P : PartialClause L V) :
    (P.relabelPerm π).clause = Clause.relabel π P.clause := rfl

@[simp] theorem formula_relabelPerm (π : Equiv.Perm V) (P : PartialClause L V) :
    (P.relabelPerm π).formula = BoundedFormula.relabelEquiv π P.formula := rfl

/-- Non-redundant ground instances `(C \ R)^⊛ = { Cθ | Cθ ground and θ ⊭ R }`
(Section 4, `main.tex:352`). -/
def partialGroundInstances (T : RedundancyStructure L) (P : PartialClause L V) :
    Set (GroundClause L) :=
  {G : GroundClause L | ∃ (θ : Subst L V) (hθ : Clause.IsGroundingFor θ P.clause),
    Clause.toGround (Clause.subst θ P.clause) hθ = G ∧ ¬ T.SubstModels θ P.formula}

theorem mem_partialGroundInstances_iff [Nonempty L.Constants] (T : RedundancyStructure L)
    (P : PartialClause L V) {G : GroundClause L} :
    G ∈ P.partialGroundInstances T ↔
      ∃ ρ : V → GroundTerm L, Clause.subst ρ P.clause = G ∧ ¬ T.GroundModels ρ P.formula := by
  classical
  constructor
  · rintro ⟨θ, hθ, rfl, hnot⟩
    refine ⟨θ.toGroundAssign, (Clause.toGround_subst_eq_groundSubst P.clause θ hθ).symm, ?_⟩
    have hgr : ∀ x, HasFreeVar x P.formula → IsGroundTerm (θ x) := fun x hx ↦
      (Clause.isGroundingFor_iff_varFinset θ P.clause).mp hθ x
        ((clauseHasVar_iff_mem_varFinset x P.clause).mp (P.freeVars_subset x hx))
    rwa [← T.substModels_iff_of_ground hgr]
  · rintro ⟨ρ, rfl, hnot⟩
    let θ := Subst.ofGroundOn (Clause.varFinset P.clause) ρ
    have hθ : Clause.IsGroundingFor θ P.clause := by
      rw [Clause.isGroundingFor_iff_varFinset]
      intro x hx
      exact ⟨ρ x, (Subst.ofGroundOn_apply_mem hx).symm⟩
    refine ⟨θ, hθ, ?_, ?_⟩
    · apply Clause.ofGround_injective (α := V)
      rw [Clause.ofGround_toGround, Clause.ofGround_groundSubst]
      apply Clause.subst_eq_of_eq_on_varFinset
      intro x hx
      exact Subst.ofGroundOn_apply_mem hx
    · have hgr : ∀ x, HasFreeVar x P.formula → IsGroundTerm (θ x) := fun x hx ↦
        (Clause.isGroundingFor_iff_varFinset θ P.clause).mp hθ x
          ((clauseHasVar_iff_mem_varFinset x P.clause).mp (P.freeVars_subset x hx))
      rw [T.substModels_iff_of_ground hgr]
      intro hmod
      apply hnot
      refine (T.groundModels_eq_of_eq_on_freeVars P.formula (xs := default) ?_).mp hmod
      intro x hx
      have hxc : x ∈ Clause.varFinset P.clause :=
        (clauseHasVar_iff_mem_varFinset x P.clause).mp (P.freeVars_subset x hx)
      have h1 : ofGroundTerm (α := V) (θ.toGroundAssign x) = θ x :=
        Subst.ofGroundTerm_toGroundAssign_of_isGround θ (hgr x hx)
      rw [Subst.ofGroundOn_apply_mem hxc] at h1
      exact ofGroundTerm_injective h1

theorem partialGroundInstances_ofClause [Nonempty L.Constants] (T : RedundancyStructure L)
    (C : Clause L V) :
    (ofClause C).partialGroundInstances T = Clause.groundInstances C := by
  ext G
  rw [mem_partialGroundInstances_iff, Clause.mem_groundInstances_iff]
  constructor
  · rintro ⟨ρ, rfl, _⟩; exact ⟨ρ, rfl⟩
  · rintro ⟨ρ, rfl⟩
    refine ⟨ρ, rfl, ?_⟩
    let _ : L.Structure (GroundTerm L) := T.struct
    exact Formula.realize_bot.not.mpr not_false

end PartialClause

end Papers.arxiv_2505_22213

end
