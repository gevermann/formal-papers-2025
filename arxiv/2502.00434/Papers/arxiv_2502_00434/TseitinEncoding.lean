module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.Circuits

/-!
# Tseitin Encoding of NNF Circuits and Existential Variable Forgetting

Formalization of the Tseitin CNF encoding and existential variable forgetting (`Exist(C, Z)`) on
decomposable and trimmed deterministic NNF circuits from Section 4.1 of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`):

1. **Tseitin encoding of NNF circuits (`§4.1`)**: `tseitinGateClauses`, `tseitinEquivOnly`,
   `tseitinCNF`, and `familyTseitinCNF`, with exact satisfaction equivalences, unique functional
   determination of auxiliary gate variables, and `tseitinEquivOnly_always_satisfiable`.
2. **Existential forgetting (`Exist(C, Z)`) and trimmed determinism**:
   `NNFCircuit.existForgetZ`, `NNFCircuit.existForget`, `NNFCircuit.existForget_eval`,
   `NNFCircuit.IsTrimmed`, and `NNFCircuit.existForget_isDeterministic_of_trimmed`.
3. **Concrete nontrivial witnesses**: Tseitin encoding of `xorSDNNF2`.

## Main declarations

- `Papers.«arxiv-2502.00434».tseitinGateClauses`, `Papers.«arxiv-2502.00434».tseitinEquivOnly`,
  `Papers.«arxiv-2502.00434».tseitinEquivOnly_always_satisfiable`,
  `Papers.«arxiv-2502.00434».tseitinCNF`,
  `Papers.«arxiv-2502.00434».tseitinCNF_satisfies_iff`,
  `Papers.«arxiv-2502.00434».tseitinCNF_unique_aux`,
  `Papers.«arxiv-2502.00434».familyTseitinCNF`,
  `Papers.«arxiv-2502.00434».familyTseitinCNF_satisfies_iff`
- `Papers.«arxiv-2502.00434».NNFCircuit.existForgetZ`,
  `Papers.«arxiv-2502.00434».NNFCircuit.existForget`,
  `Papers.«arxiv-2502.00434».NNFCircuit.existForget_eval`,
  `Papers.«arxiv-2502.00434».NNFCircuit.IsTrimmed`,
  `Papers.«arxiv-2502.00434».NNFCircuit.existForget_isDeterministic_of_trimmed`,
  `Papers.«arxiv-2502.00434».NNFCircuit.existForgetZ_isDeterministic_of_existForget`

## Source correspondence

Corresponds to `main.tex` §4.1 (`\label{section:tseitin_encoding}`).

## Formalization notes

- In `main.tex` line 665, `H^\tseitin_D` omits the output unit
  clause `z_{output}` (without which every assignment to `X` extends to a satisfying assignment via
  `z_g = D.evalGate α g`, proved by `tseitinEquivOnly_always_satisfiable`); line 671 also writes
  `g` in place of `z_g` in `(\bar z_{g_2} \lor z_g)`. Here `tseitinCNF` includes `{z_{output}}`.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. The Tseitin Encoding (`§4.1`) -/

section MapVar

/-- Map the variable type of a literal along `f : U → W`. -/
def BoolLit.mapVar {U W : Type*} (f : U → W) (ℓ : BoolLit U) : BoolLit W :=
  ⟨f ℓ.var, ℓ.pos⟩

/-- Definitional expansion of `BoolLit.mapVar`. -/
lemma BoolLit.mapVar_def {U W : Type*} (f : U → W) (ℓ : BoolLit U) :
    BoolLit.mapVar f ℓ = ⟨f ℓ.var, ℓ.pos⟩ := by rfl

@[simp, grind =]
lemma BoolLit.eval_mapVar {U W : Type*} (f : U → W) (ℓ : BoolLit U) (γ : W → Bool) :
    (BoolLit.mapVar f ℓ).eval γ = ℓ.eval (γ ∘ f) := by rfl

@[simp, grind =]
lemma BoolLit.var_mapVar {U W : Type*} (f : U → W) (ℓ : BoolLit U) :
    (BoolLit.mapVar f ℓ).var = f ℓ.var := by rfl

private lemma evalClause_image_mapVar {U W : Type*} [DecidableEq W] (f : U → W)
    (C : BoolClause U) (γ : W → Bool) :
    BoolClause.evalClause (C.image (BoolLit.mapVar f)) γ = C.evalClause (γ ∘ f) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [BoolClause.evalClause_eq_true_iff, BoolClause.evalClause_eq_true_iff]
  simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨ℓ, hℓ, rfl⟩, he⟩ ↦ ⟨ℓ, hℓ, he⟩,
    fun ⟨ℓ, hℓ, he⟩ ↦ ⟨BoolLit.mapVar f ℓ, ⟨ℓ, hℓ, rfl⟩, he⟩⟩

end MapVar

section TseitinEncoding

variable {V : Type*} [DecidableEq V]

/-- List of Tseitin clauses encoding the local gate equivalence at gate `g` of `D` over
`V ⊕ Fin D.numGates`, where `.inl v` is an input variable and `.inr g` is the Tseitin variable
for gate `g`. -/
def tseitinGateClauses (D : NNFCircuit V) (g : Fin D.numGates) :
    List (BoolClause (V ⊕ Fin D.numGates)) :=
  match D.gates g with
  | .const b => [{⟨.inr g, b⟩}]
  | .lit v pos =>
    [ {⟨.inr g, false⟩, ⟨.inl v, pos⟩},
      {⟨.inl v, !pos⟩, ⟨.inr g, true⟩} ]
  | .and g₁ g₂ =>
    let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
    let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
    [ {⟨.inr g, false⟩, ⟨.inr g₁', true⟩},
      {⟨.inr g, false⟩, ⟨.inr g₂', true⟩},
      {⟨.inr g₁', false⟩, ⟨.inr g₂', false⟩, ⟨.inr g, true⟩} ]
  | .or g₁ g₂ =>
    let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
    let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
    [ {⟨.inr g, false⟩, ⟨.inr g₁', true⟩, ⟨.inr g₂', true⟩},
      {⟨.inr g₁', false⟩, ⟨.inr g, true⟩},
      {⟨.inr g₂', false⟩, ⟨.inr g, true⟩} ]

/-- Definitional expansion of `tseitinGateClauses`. -/
lemma tseitinGateClauses_def (D : NNFCircuit V) (g : Fin D.numGates) :
    tseitinGateClauses D g =
      match D.gates g with
      | .const b => [{⟨.inr g, b⟩}]
      | .lit v pos =>
        [ {⟨.inr g, false⟩, ⟨.inl v, pos⟩},
          {⟨.inl v, !pos⟩, ⟨.inr g, true⟩} ]
      | .and g₁ g₂ =>
        let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
        let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
        [ {⟨.inr g, false⟩, ⟨.inr g₁', true⟩},
          {⟨.inr g, false⟩, ⟨.inr g₂', true⟩},
          {⟨.inr g₁', false⟩, ⟨.inr g₂', false⟩, ⟨.inr g, true⟩} ]
      | .or g₁ g₂ =>
        let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
        let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
        [ {⟨.inr g, false⟩, ⟨.inr g₁', true⟩, ⟨.inr g₂', true⟩},
          {⟨.inr g₁', false⟩, ⟨.inr g, true⟩},
          {⟨.inr g₂', false⟩, ⟨.inr g, true⟩} ] := by rfl

/-- Each gate produces at most `3` Tseitin clauses. -/
theorem length_tseitinGateClauses_le (D : NNFCircuit V) (g : Fin D.numGates) :
    (tseitinGateClauses D g).length ≤ 3 := by
  cases h : D.gates g <;> simp [tseitinGateClauses_def, h]

private lemma evalClause_tseitinGateClauses_iff (D : NNFCircuit V) (g : Fin D.numGates)
    (α : V → Bool) (β : Fin D.numGates → Bool) :
    (∀ C ∈ tseitinGateClauses D g, C.evalClause (Sum.elim α β) = true) ↔
      β g = match D.gates g with
        | .const b => b
        | .lit v pos => if pos then α v else !(α v)
        | .and g₁ g₂ =>
          β ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ && β ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
        | .or g₁ g₂ =>
          β ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ || β ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ := by
  cases hg : D.gates g with
  | const b =>
    rw [tseitinGateClauses_def, hg]
    simp only [List.mem_singleton, forall_eq, BoolClause.evalClause_singleton, BoolLit.eval_mk,
      Sum.elim_inr]
    cases b <;> cases β g <;> simp
  | lit v pos =>
    rw [tseitinGateClauses_def, hg]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      BoolClause.evalClause_eq_true_iff, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, BoolLit.eval_mk, Sum.elim_inr, Sum.elim_inl]
    cases pos <;> cases α v <;> cases β g <;> simp
  | and g₁ g₂ =>
    rw [tseitinGateClauses_def, hg]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      BoolClause.evalClause_eq_true_iff, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, BoolLit.eval_mk, Sum.elim_inr]
    cases β g <;> cases β ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ <;>
      cases β ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ <;> simp
  | or g₁ g₂ =>
    rw [tseitinGateClauses_def, hg]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      BoolClause.evalClause_eq_true_iff, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, BoolLit.eval_mk, Sum.elim_inr]
    cases β g <;> cases β ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ <;>
      cases β ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ <;> simp

/-- Every variable appearing in a Tseitin clause of gate `g` is either `z_g`, an input variable
from a `lit` gate at `g`, or a child gate variable `z_{g₁}` or `z_{g₂}`. -/
theorem mem_clauseVars_tseitinGateClauses (D : NNFCircuit V) (g : Fin D.numGates)
    {C : BoolClause (V ⊕ Fin D.numGates)} (hC : C ∈ tseitinGateClauses D g)
    {u : V ⊕ Fin D.numGates} (hu : u ∈ C.clauseVars) :
    u = .inr g ∨
    (∃ v pos, D.gates g = .lit v pos ∧ u = .inl v) ∨
    (∃ g₁ g₂, D.gates g = .and g₁ g₂ ∧
      (u = .inr ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∨ u = .inr ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩)) ∨
    (∃ g₁ g₂, D.gates g = .or g₁ g₂ ∧
      (u = .inr ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ∨ u = .inr ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩)) := by
  rw [BoolClause.mem_clauseVars_iff] at hu
  rcases hu with ⟨ℓ, hℓ, rfl⟩
  rw [tseitinGateClauses_def] at hC
  cases hg : D.gates g with
  | const b =>
    rw [hg, List.mem_singleton] at hC; subst hC
    rw [Finset.mem_singleton] at hℓ; subst hℓ
    exact .inl rfl
  | lit v pos =>
    rw [hg] at hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ <;>
      rcases hℓ with rfl | rfl <;>
      [exact .inl rfl; exact .inr (.inl ⟨v, pos, rfl, rfl⟩);
       exact .inr (.inl ⟨v, pos, rfl, rfl⟩); exact .inl rfl]
  | and g₁ g₂ =>
    rw [hg] at hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    · rcases hℓ with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr (.inl ⟨g₁, g₂, rfl, .inl rfl⟩))
    · rcases hℓ with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr (.inl ⟨g₁, g₂, rfl, .inr rfl⟩))
    · rcases hℓ with rfl | rfl | rfl
      · exact .inr (.inr (.inl ⟨g₁, g₂, rfl, .inl rfl⟩))
      · exact .inr (.inr (.inl ⟨g₁, g₂, rfl, .inr rfl⟩))
      · exact .inl rfl
  | or g₁ g₂ =>
    rw [hg] at hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    · rcases hℓ with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr (.inr ⟨g₁, g₂, rfl, .inl rfl⟩))
      · exact .inr (.inr (.inr ⟨g₁, g₂, rfl, .inr rfl⟩))
    · rcases hℓ with rfl | rfl
      · exact .inr (.inr (.inr ⟨g₁, g₂, rfl, .inl rfl⟩))
      · exact .inl rfl
    · rcases hℓ with rfl | rfl
      · exact .inr (.inr (.inr ⟨g₁, g₂, rfl, .inr rfl⟩))
      · exact .inl rfl

/-- Clause index type for the gate-equivalence Tseitin formula without the output unit clause. -/
abbrev TseitinEquivIdx (D : NNFCircuit V) : Type :=
  Σ g : Fin D.numGates, Fin (tseitinGateClauses D g).length

/-- Clause index type for the full Tseitin CNF formula (`none` indexes `{z_{output}}`, and
`some ⟨g, j⟩` indexes the `j`-th local gate-equivalence clause for gate `g`). -/
abbrev TseitinClauseIdx (D : NNFCircuit V) : Type :=
  Option (TseitinEquivIdx D)

/-- The Tseitin gate-equivalence formula `⋀_g tseitin(g)` without the output unit clause. -/
def tseitinEquivOnly (D : NNFCircuit V) :
    CNFFormula (V ⊕ Fin D.numGates) (TseitinEquivIdx D) where
  clauses idx := (tseitinGateClauses D idx.1)[idx.2]

/-- Definitional expansion of `tseitinEquivOnly`. -/
lemma tseitinEquivOnly_def (D : NNFCircuit V) (idx : TseitinEquivIdx D) :
    (tseitinEquivOnly D).clauses idx = (tseitinGateClauses D idx.1)[idx.2] := by rfl

/-- An assignment `(α, β)` satisfies `tseitinEquivOnly D` if and only if every auxiliary variable
`β g` agrees with `D.evalGate α g`. -/
theorem tseitinEquivOnly_satisfies_iff (D : NNFCircuit V) (α : V → Bool)
    (β : Fin D.numGates → Bool) :
    (tseitinEquivOnly D).satisfies (Sum.elim α β) ↔ ∀ g, β g = D.evalGate α g := by
  rw [CNFFormula.satisfies_iff]
  have hmem_iff : ∀ g : Fin D.numGates,
      (∀ j : Fin (tseitinGateClauses D g).length,
        (tseitinGateClauses D g)[j].evalClause (Sum.elim α β) = true) ↔
      (∀ C ∈ tseitinGateClauses D g, C.evalClause (Sum.elim α β) = true) := fun g ↦ by
    rw [List.forall_mem_iff_forall_getElem]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h j ↦ h j.1 j.2⟩
  constructor
  · intro h g
    have hstrong : ∀ k : ℕ, ∀ (g' : Fin D.numGates), g'.val < k → β g' = D.evalGate α g' := by
      intro k
      induction k with
      | zero => intro g' hg'; omega
      | succ k ih =>
        intro g' hg'
        have hrec' := (evalClause_tseitinGateClauses_iff D g' α β).mp
          ((hmem_iff g').mp fun j ↦ h ⟨g', j⟩)
        cases hg'' : D.gates g' with
        | const b => rw [NNFCircuit.evalGate_const hg'']; simpa [hg''] using hrec'
        | lit v pos => rw [NNFCircuit.evalGate_lit hg'']; simpa [hg''] using hrec'
        | and g₁ g₂ =>
          rw [NNFCircuit.evalGate_and hg'']
          have ih₁ := ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega)
          have ih₂ := ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega)
          simpa [hg'', ih₁, ih₂] using hrec'
        | or g₁ g₂ =>
          rw [NNFCircuit.evalGate_or hg'']
          have ih₁ := ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega)
          have ih₂ := ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega)
          simpa [hg'', ih₁, ih₂] using hrec'
    exact hstrong (D.numGates + 1) g (Nat.lt_succ_of_lt g.isLt)
  · intro h ⟨g, j⟩
    refine (hmem_iff g).mpr ((evalClause_tseitinGateClauses_iff D g α β).mpr ?_) j
    rw [h g]
    cases hg : D.gates g with
    | const b => exact NNFCircuit.evalGate_const hg
    | lit v pos => exact NNFCircuit.evalGate_lit hg
    | and g₁ g₂ =>
      dsimp only
      rw [NNFCircuit.evalGate_and hg, h ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩,
        h ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩]
    | or g₁ g₂ =>
      dsimp only
      rw [NNFCircuit.evalGate_or hg, h ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩,
        h ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩]

/-- Without the output unit clause `{z_{D.output}}`, every input assignment `α` extends to a
satisfying assignment of `tseitinEquivOnly D`. -/
theorem tseitinEquivOnly_always_satisfiable (D : NNFCircuit V) (α : V → Bool) :
    ∃ β : Fin D.numGates → Bool, (tseitinEquivOnly D).satisfies (Sum.elim α β) :=
  ⟨fun g ↦ D.evalGate α g, (tseitinEquivOnly_satisfies_iff D α _).mpr fun _ ↦ rfl⟩

/-- The full Tseitin CNF encoding of an NNF circuit `D`, consisting of all gate-equivalence clauses
together with the output unit clause `{z_{D.output}}`. -/
def tseitinCNF (D : NNFCircuit V) :
    CNFFormula (V ⊕ Fin D.numGates) (TseitinClauseIdx D) where
  clauses
    | none => {⟨.inr D.output, true⟩}
    | some idx => (tseitinGateClauses D idx.1)[idx.2]

/-- Definitional expansion of `tseitinCNF`. -/
lemma tseitinCNF_def (D : NNFCircuit V) (idx : TseitinClauseIdx D) :
    (tseitinCNF D).clauses idx = match idx with
      | none => {⟨.inr D.output, true⟩}
      | some idx => (tseitinGateClauses D idx.1)[idx.2] := by rfl

@[simp, grind =]
lemma tseitinCNF_clauses_none (D : NNFCircuit V) :
    (tseitinCNF D).clauses none = {⟨.inr D.output, true⟩} := by rfl

@[simp, grind =]
lemma tseitinCNF_clauses_some (D : NNFCircuit V) (idx : TseitinEquivIdx D) :
    (tseitinCNF D).clauses (some idx) = (tseitinGateClauses D idx.1)[idx.2] := by rfl

/-- Exact characterization of models of `tseitinCNF D`: `(α, β)` satisfies `tseitinCNF D` iff
`D` evaluates to `true` on `α` and `β` equals the gate-evaluation function `D.evalGate α`. -/
theorem tseitinCNF_satisfies_iff (D : NNFCircuit V) (α : V → Bool)
    (β : Fin D.numGates → Bool) :
    (tseitinCNF D).satisfies (Sum.elim α β) ↔
      (D.eval α = true ∧ ∀ g, β g = D.evalGate α g) := by
  rw [CNFFormula.satisfies_iff]
  constructor
  · intro h
    have heq : ∀ g, β g = D.evalGate α g :=
      (tseitinEquivOnly_satisfies_iff D α β).mp (fun idx ↦ h (some idx))
    have hout := h none
    simp only [tseitinCNF_clauses_none, BoolClause.evalClause_singleton, BoolLit.eval_mk,
      ↓reduceIte, Sum.elim_inr] at hout
    rw [heq D.output, ← NNFCircuit.eval_def] at hout
    exact ⟨hout, heq⟩
  · rintro ⟨hout, heq⟩ (_ | idx)
    · simp only [tseitinCNF_clauses_none, BoolClause.evalClause_singleton, BoolLit.eval_mk,
        ↓reduceIte, Sum.elim_inr, heq D.output]
      exact hout
    · exact (tseitinEquivOnly_satisfies_iff D α β).mpr heq idx

/-- Existential projection of `tseitinCNF D` is equivalent to `D`. -/
theorem exists_satisfies_tseitinCNF_iff (D : NNFCircuit V) (α : V → Bool) :
    (∃ β : Fin D.numGates → Bool, (tseitinCNF D).satisfies (Sum.elim α β)) ↔
      D.eval α = true := by
  constructor
  · rintro ⟨β, hβ⟩
    exact ((tseitinCNF_satisfies_iff D α β).mp hβ).1
  · intro hout
    exact ⟨fun g ↦ D.evalGate α g, (tseitinCNF_satisfies_iff D α _).mpr ⟨hout, fun _ ↦ rfl⟩⟩

/-- Auxiliary Tseitin variables of `tseitinCNF D` are functionally determined by `α`. -/
theorem tseitinCNF_unique_aux (D : NNFCircuit V) (α : V → Bool)
    {β₁ β₂ : Fin D.numGates → Bool}
    (h₁ : (tseitinCNF D).satisfies (Sum.elim α β₁))
    (h₂ : (tseitinCNF D).satisfies (Sum.elim α β₂)) : β₁ = β₂ := by
  funext g
  have e₁ := ((tseitinCNF_satisfies_iff D α β₁).mp h₁).2 g
  have e₂ := ((tseitinCNF_satisfies_iff D α β₂).mp h₂).2 g
  exact e₁.trans e₂.symm

/-- Conjunction of Tseitin CNF encodings for an `I`-indexed family of circuits `D` with pairwise
disjoint auxiliary variable namespaces `Σ i : I, Fin (D i).numGates`. -/
def familyTseitinCNF {I : Type*} [DecidableEq I] (D : I → NNFCircuit V) :
    CNFFormula (V ⊕ Σ i : I, Fin (D i).numGates) (Σ i : I, TseitinClauseIdx (D i)) where
  clauses idx :=
    ((tseitinCNF (D idx.1)).clauses idx.2).image
      (BoolLit.mapVar (Sum.map id (fun g ↦ ⟨idx.1, g⟩)))

/-- Definitional expansion of `familyTseitinCNF`. -/
lemma familyTseitinCNF_def {I : Type*} [DecidableEq I] (D : I → NNFCircuit V)
    (idx : Σ i : I, TseitinClauseIdx (D i)) :
    (familyTseitinCNF D).clauses idx =
      ((tseitinCNF (D idx.1)).clauses idx.2).image
        (BoolLit.mapVar (Sum.map id (fun g ↦ ⟨idx.1, g⟩))) := by rfl

/-- Satisfaction characterization of `familyTseitinCNF`: `(α, β)` satisfies `familyTseitinCNF D`
iff every `D i` evaluates to `true` on `α` and every `β ⟨i, g⟩` equals `(D i).evalGate α g`. -/
theorem familyTseitinCNF_satisfies_iff {I : Type*} [DecidableEq I] (D : I → NNFCircuit V)
    (α : V → Bool) (β : (Σ i : I, Fin (D i).numGates) → Bool) :
    (familyTseitinCNF D).satisfies (Sum.elim α β) ↔
      (∀ i : I, (D i).eval α = true ∧ ∀ g, β ⟨i, g⟩ = (D i).evalGate α g) := by
  rw [CNFFormula.satisfies_iff]
  constructor
  · intro h i
    refine (tseitinCNF_satisfies_iff (D i) α (fun g ↦ β ⟨i, g⟩)).mp (fun idx ↦ ?_)
    have hi := h ⟨i, idx⟩
    rw [familyTseitinCNF_def, evalClause_image_mapVar] at hi
    dsimp only at hi
    have hcomp : (Sum.elim α β) ∘ Sum.map id (fun g ↦ (⟨i, g⟩ : Σ j : I, Fin (D j).numGates)) =
        Sum.elim α (fun g ↦ β ⟨i, g⟩) := by funext u; cases u <;> rfl
    rwa [hcomp] at hi
  · intro h ⟨i, idx⟩
    rw [familyTseitinCNF_def, evalClause_image_mapVar]
    dsimp only
    have hcomp : (Sum.elim α β) ∘ Sum.map id (fun g ↦ (⟨i, g⟩ : Σ j : I, Fin (D j).numGates)) =
        Sum.elim α (fun g ↦ β ⟨i, g⟩) := by funext u; cases u <;> rfl
    rw [hcomp]
    exact (tseitinCNF_satisfies_iff (D i) α (fun g ↦ β ⟨i, g⟩)).mpr (h i) idx

/-- Existential projection of `familyTseitinCNF D` is equivalent to `∀ i, (D i).eval α = true`. -/
theorem exists_satisfies_familyTseitinCNF_iff {I : Type*} [DecidableEq I] (D : I → NNFCircuit V)
    (α : V → Bool) :
    (∃ β : (Σ i : I, Fin (D i).numGates) → Bool,
      (familyTseitinCNF D).satisfies (Sum.elim α β)) ↔ ∀ i : I, (D i).eval α = true := by
  constructor
  · rintro ⟨β, hβ⟩ i
    exact ((familyTseitinCNF_satisfies_iff D α β).mp hβ i).1
  · intro h
    refine ⟨fun ⟨i, g⟩ ↦ (D i).evalGate α g, ?_⟩
    exact (familyTseitinCNF_satisfies_iff D α _).mpr fun i ↦ ⟨h i, fun _ ↦ rfl⟩

/-- Auxiliary Tseitin variables of `familyTseitinCNF D` are functionally determined by `α`. -/
theorem familyTseitinCNF_unique_aux {I : Type*} [DecidableEq I] (D : I → NNFCircuit V)
    (α : V → Bool) {β₁ β₂ : (Σ i : I, Fin (D i).numGates) → Bool}
    (h₁ : (familyTseitinCNF D).satisfies (Sum.elim α β₁))
    (h₂ : (familyTseitinCNF D).satisfies (Sum.elim α β₂)) : β₁ = β₂ := by
  funext ⟨i, g⟩
  have e₁ := ((familyTseitinCNF_satisfies_iff D α β₁).mp h₁ i).2 g
  have e₂ := ((familyTseitinCNF_satisfies_iff D α β₂).mp h₂ i).2 g
  exact e₁.trans e₂.symm

end TseitinEncoding

/-! ### 2. Existential Forgetting (`Exist(C, Z)`) and Trimmed Determinism -/

section ExistentialForgetting

variable {X Z : Type*}

/-- Replace every `Z`-literal gate by `.const true`, keeping carrier `X ⊕ Z`. -/
@[expose] def NNFGate.forgetZ {G : Type*} : NNFGate (X ⊕ Z) G → NNFGate (X ⊕ Z) G
  | .const b => .const b
  | .lit (.inl x) pos => .lit (.inl x) pos
  | .lit (.inr _) _ => .const true
  | .and g₁ g₂ => .and g₁ g₂
  | .or g₁ g₂ => .or g₁ g₂

/-- Replace every `Z`-literal gate by `.const true` and project `X`-literals onto `X`. -/
@[expose] def NNFGate.forgetAux {G : Type*} : NNFGate (X ⊕ Z) G → NNFGate X G
  | .const b => .const b
  | .lit (.inl x) pos => .lit x pos
  | .lit (.inr _) _ => .const true
  | .and g₁ g₂ => .and g₁ g₂
  | .or g₁ g₂ => .or g₁ g₂

/-- Replace every `Z`-literal gate in `C : NNFCircuit (X ⊕ Z)` by `.const true`, keeping the
carrier type `X ⊕ Z` so the original vtree and gate-to-position map still structure the circuit. -/
@[expose] def NNFCircuit.existForgetZ (C : NNFCircuit (X ⊕ Z)) : NNFCircuit (X ⊕ Z) where
  numGates := C.numGates
  gates g := NNFGate.forgetZ (C.gates g)
  output := C.output

/-- Linear-time `Exist(C, Z)` operation: replace every `Z`-literal gate in `C : NNFCircuit (X ⊕ Z)`
by `.const true` and project `X`-literals onto `X`. -/
@[expose] def NNFCircuit.existForget (C : NNFCircuit (X ⊕ Z)) : NNFCircuit X where
  numGates := C.numGates
  gates g := NNFGate.forgetAux (C.gates g)
  output := C.output

@[simp]
lemma NNFCircuit.existForgetZ_numGates (C : NNFCircuit (X ⊕ Z)) :
    C.existForgetZ.numGates = C.numGates := by rfl

@[simp]
lemma NNFCircuit.existForgetZ_output (C : NNFCircuit (X ⊕ Z)) :
    C.existForgetZ.output = C.output := by rfl

@[simp]
lemma NNFCircuit.existForget_numGates (C : NNFCircuit (X ⊕ Z)) :
    C.existForget.numGates = C.numGates := by rfl

@[simp]
lemma NNFCircuit.existForget_output (C : NNFCircuit (X ⊕ Z)) :
    C.existForget.output = C.output := by rfl

lemma NNFCircuit.existForgetGateZ_eval_eq :
    ∀ (C : NNFCircuit (X ⊕ Z)) (α : X → Bool) (β : Z → Bool) (g : Fin C.numGates),
      C.existForgetZ.evalGate (Sum.elim α β) ⟨g.1, g.2⟩ = C.existForget.evalGate α ⟨g.1, g.2⟩
  | ⟨n, gates, out⟩, α, β, g => by
    let CZ : NNFCircuit (X ⊕ Z) := ⟨n, fun i ↦ NNFGate.forgetZ (gates i), out⟩
    let CX : NNFCircuit X := ⟨n, fun i ↦ NNFGate.forgetAux (gates i), out⟩
    change CZ.evalGate (Sum.elim α β) g = CX.evalGate α g
    have hg : ∀ k : ℕ, ∀ g' : Fin n, g'.val < k →
        CZ.evalGate (Sum.elim α β) g' = CX.evalGate α g' := by
      intro k
      induction k with
      | zero => intro g' hg'; omega
      | succ k ih =>
        intro g' hg'
        cases hcg : gates g' with
        | const b =>
          have hz : CZ.gates g' = .const b := by dsimp [CZ]; rw [hcg]; rfl
          have hx : CX.gates g' = .const b := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.evalGate_const hz, NNFCircuit.evalGate_const hx]
        | lit u pos =>
          cases u with
          | inl x =>
            have hz : CZ.gates g' = .lit (.inl x) pos := by dsimp [CZ]; rw [hcg]; rfl
            have hx : CX.gates g' = .lit x pos := by dsimp [CX]; rw [hcg]; rfl
            rw [NNFCircuit.evalGate_lit hz, NNFCircuit.evalGate_lit hx]; simp
          | inr z =>
            have hz : CZ.gates g' = .const true := by dsimp [CZ]; rw [hcg]; rfl
            have hx : CX.gates g' = .const true := by dsimp [CX]; rw [hcg]; rfl
            rw [NNFCircuit.evalGate_const hz, NNFCircuit.evalGate_const hx]
        | and g₁ g₂ =>
          have hz : CZ.gates g' = .and g₁ g₂ := by dsimp [CZ]; rw [hcg]; rfl
          have hx : CX.gates g' = .and g₁ g₂ := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.evalGate_and hz, NNFCircuit.evalGate_and hx,
            ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega),
            ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega)]
        | or g₁ g₂ =>
          have hz : CZ.gates g' = .or g₁ g₂ := by dsimp [CZ]; rw [hcg]; rfl
          have hx : CX.gates g' = .or g₁ g₂ := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.evalGate_or hz, NNFCircuit.evalGate_or hx,
            ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega),
            ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega)]
    exact hg (n + 1) g (Nat.lt_succ_of_lt g.isLt)

@[simp, grind =]
theorem NNFCircuit.existForgetZ_eval_eq (C : NNFCircuit (X ⊕ Z)) (α : X → Bool) (β : Z → Bool) :
    C.existForgetZ.eval (Sum.elim α β) = C.existForget.eval α := by
  rcases C with ⟨n, gates, out⟩
  exact NNFCircuit.existForgetGateZ_eval_eq ⟨n, gates, out⟩ α β out

private lemma subcircuitVars_existForgetZ_subset :
    ∀ (C : NNFCircuit (X ⊕ Z)) (g : Fin C.numGates),
      C.existForgetZ.subcircuitVars ⟨g.1, g.2⟩ ⊆ C.subcircuitVars g
  | ⟨n, gates, out⟩, g => by
    let C₀ : NNFCircuit (X ⊕ Z) := ⟨n, gates, out⟩
    let CZ : NNFCircuit (X ⊕ Z) := ⟨n, fun i ↦ NNFGate.forgetZ (gates i), out⟩
    change CZ.subcircuitVars g ⊆ C₀.subcircuitVars g
    have hstrong : ∀ k : ℕ, ∀ g' : Fin n, g'.val < k →
        CZ.subcircuitVars g' ⊆ C₀.subcircuitVars g' := by
      intro k
      induction k with
      | zero => intro g' hg'; omega
      | succ k ih =>
        intro g' hg'
        cases hcg : gates g' with
        | const b =>
          have hz : CZ.gates g' = .const b := by dsimp [CZ]; rw [hcg]; rfl
          rw [NNFCircuit.subcircuitVars_const hz, NNFCircuit.subcircuitVars_const (D := C₀) hcg]
        | lit u pos =>
          cases u with
          | inl x =>
            have hz : CZ.gates g' = .lit (.inl x) pos := by dsimp [CZ]; rw [hcg]; rfl
            rw [NNFCircuit.subcircuitVars_lit hz, NNFCircuit.subcircuitVars_lit (D := C₀) hcg]
          | inr z =>
            have hz : CZ.gates g' = .const true := by dsimp [CZ]; rw [hcg]; rfl
            rw [NNFCircuit.subcircuitVars_const hz]; exact Set.empty_subset _
        | and g₁ g₂ =>
          have hz : CZ.gates g' = .and g₁ g₂ := by dsimp [CZ]; rw [hcg]; rfl
          rw [NNFCircuit.subcircuitVars_and hz, NNFCircuit.subcircuitVars_and (D := C₀) hcg]
          exact Set.union_subset_union
            (ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega))
            (ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega))
        | or g₁ g₂ =>
          have hz : CZ.gates g' = .or g₁ g₂ := by dsimp [CZ]; rw [hcg]; rfl
          rw [NNFCircuit.subcircuitVars_or hz, NNFCircuit.subcircuitVars_or (D := C₀) hcg]
          exact Set.union_subset_union
            (ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega))
            (ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega))
    exact hstrong (n + 1) g (Nat.lt_succ_of_lt g.isLt)

private lemma subcircuitVars_existForget_subset :
    ∀ (C : NNFCircuit (X ⊕ Z)) (g : Fin C.numGates),
      Sum.inl '' C.existForget.subcircuitVars ⟨g.1, g.2⟩ ⊆ C.subcircuitVars g
  | ⟨n, gates, out⟩, g => by
    let C₀ : NNFCircuit (X ⊕ Z) := ⟨n, gates, out⟩
    let CX : NNFCircuit X := ⟨n, fun i ↦ NNFGate.forgetAux (gates i), out⟩
    change Sum.inl '' CX.subcircuitVars g ⊆ C₀.subcircuitVars g
    have hstrong : ∀ k : ℕ, ∀ g' : Fin n, g'.val < k →
        Sum.inl '' CX.subcircuitVars g' ⊆ C₀.subcircuitVars g' := by
      intro k
      induction k with
      | zero => intro g' hg'; omega
      | succ k ih =>
        intro g' hg'
        cases hcg : gates g' with
        | const b =>
          have hx : CX.gates g' = .const b := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.subcircuitVars_const hx, Set.image_empty]; exact Set.empty_subset _
        | lit u pos =>
          cases u with
          | inl x =>
            have hx : CX.gates g' = .lit x pos := by dsimp [CX]; rw [hcg]; rfl
            rw [NNFCircuit.subcircuitVars_lit hx, NNFCircuit.subcircuitVars_lit (D := C₀) hcg,
              Set.image_singleton]
          | inr z =>
            have hx : CX.gates g' = .const true := by dsimp [CX]; rw [hcg]; rfl
            rw [NNFCircuit.subcircuitVars_const hx, Set.image_empty]; exact Set.empty_subset _
        | and g₁ g₂ =>
          have hx : CX.gates g' = .and g₁ g₂ := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.subcircuitVars_and hx, NNFCircuit.subcircuitVars_and (D := C₀) hcg,
            Set.image_union]
          exact Set.union_subset_union
            (ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega))
            (ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega))
        | or g₁ g₂ =>
          have hx : CX.gates g' = .or g₁ g₂ := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.subcircuitVars_or hx, NNFCircuit.subcircuitVars_or (D := C₀) hcg,
            Set.image_union]
          exact Set.union_subset_union
            (ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega))
            (ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega))
    exact hstrong (n + 1) g (Nat.lt_succ_of_lt g.isLt)

/-- `existForget` preserves decomposability (DNNF). -/
theorem NNFCircuit.existForget_isDecomposable :
    ∀ {C : NNFCircuit (X ⊕ Z)}, C.IsDecomposable → C.existForget.IsDecomposable
  | ⟨n, gates, out⟩, hdec => by
    let C₀ : NNFCircuit (X ⊕ Z) := ⟨n, gates, out⟩
    let CX : NNFCircuit X := ⟨n, fun i ↦ NNFGate.forgetAux (gates i), out⟩
    change CX.IsDecomposable
    rw [NNFCircuit.isDecomposable_iff] at hdec ⊢
    intro g g₁ g₂ hg
    dsimp [CX] at hg
    cases hcg : gates g with
    | const _ => rw [hcg] at hg; cases hg
    | lit u _ => cases u <;> rw [hcg] at hg <;> cases hg
    | or _ _ => rw [hcg] at hg; cases hg
    | and a₁ a₂ =>
      rw [hcg] at hg
      injection hg with h₁ h₂; subst h₁; subst h₂
      have hdisj := hdec g a₁ a₂ hcg
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact Set.disjoint_left.mp hdisj
        (subcircuitVars_existForget_subset C₀ _ ⟨x, hx₁, rfl⟩)
        (subcircuitVars_existForget_subset C₀ _ ⟨x, hx₂, rfl⟩)

/-- `existForgetZ` preserves structuredness by `(τ, lam)`. -/
theorem NNFCircuit.existForgetZ_isStructuredBy :
    ∀ {C : NNFCircuit (X ⊕ Z)} {τ : Vtree (X ⊕ Z)}
      {lam : Fin C.numGates → {p : List Bool // p ∈ τ.ValidPos}},
      C.IsStructuredBy τ lam → C.existForgetZ.IsStructuredBy τ (fun g ↦ lam ⟨g.1, g.2⟩)
  | ⟨n, gates, out⟩, τ, lam, hstr => by
    let C₀ : NNFCircuit (X ⊕ Z) := ⟨n, gates, out⟩
    let CZ : NNFCircuit (X ⊕ Z) := ⟨n, fun i ↦ NNFGate.forgetZ (gates i), out⟩
    change CZ.IsStructuredBy τ lam
    rw [NNFCircuit.isStructuredBy_iff] at hstr ⊢
    refine ⟨fun g ↦ (subcircuitVars_existForgetZ_subset C₀ g).trans (hstr.1 g), ?_, ?_⟩
    · intro g g₁ g₂ hg
      dsimp [CZ] at hg
      cases hcg : gates g with
      | const _ => rw [hcg] at hg; cases hg
      | lit u _ => cases u <;> rw [hcg] at hg <;> cases hg
      | and _ _ => rw [hcg] at hg; cases hg
      | or a₁ a₂ =>
        rw [hcg] at hg
        injection hg with h₁ h₂; subst h₁; subst h₂
        exact hstr.2.1 g a₁ a₂ hcg
    · intro g g₁ g₂ hg
      dsimp [CZ] at hg
      cases hcg : gates g with
      | const _ => rw [hcg] at hg; cases hg
      | lit u _ => cases u <;> rw [hcg] at hg <;> cases hg
      | or _ _ => rw [hcg] at hg; cases hg
      | and a₁ a₂ =>
        rw [hcg] at hg
        injection hg with h₁ h₂; subst h₁; subst h₂
        exact hstr.2.2 g a₁ a₂ hcg

/-- On any decomposable circuit `C : NNFCircuit (X ⊕ Z)`, gate-level evaluation of
`C.existForget` computes `∃ β : Z → Bool, C.evalGate (Sum.elim α β) g`. -/
theorem NNFCircuit.existForgetGate_eval_eq_true_iff :
    ∀ {C : NNFCircuit (X ⊕ Z)}, C.IsDecomposable → ∀ (α : X → Bool) (g : Fin C.numGates),
      C.existForget.evalGate α ⟨g.1, g.2⟩ = true ↔
        ∃ β : Z → Bool, C.evalGate (Sum.elim α β) g = true
  | ⟨n, gates, out⟩, hdec, α, g => by
    classical
    let C₀ : NNFCircuit (X ⊕ Z) := ⟨n, gates, out⟩
    let CX : NNFCircuit X := ⟨n, fun i ↦ NNFGate.forgetAux (gates i), out⟩
    change CX.evalGate α g = true ↔ ∃ β : Z → Bool, C₀.evalGate (Sum.elim α β) g = true
    have hstrong : ∀ k : ℕ, ∀ g' : Fin n, g'.val < k →
        (CX.evalGate α g' = true ↔ ∃ β : Z → Bool, C₀.evalGate (Sum.elim α β) g' = true) := by
      intro k
      induction k with
      | zero => intro g' hg'; omega
      | succ k ih =>
        intro g' hg'
        cases hcg : gates g' with
        | const b =>
          have hx : CX.gates g' = .const b := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.evalGate_const hx]
          simp_rw [NNFCircuit.evalGate_const (D := C₀) hcg]; simp
        | lit u pos =>
          cases u with
          | inl x =>
            have hx : CX.gates g' = .lit x pos := by dsimp [CX]; rw [hcg]; rfl
            rw [NNFCircuit.evalGate_lit hx]
            simp_rw [NNFCircuit.evalGate_lit (D := C₀) hcg]; simp
          | inr z =>
            have hx : CX.gates g' = .const true := by dsimp [CX]; rw [hcg]; rfl
            rw [NNFCircuit.evalGate_const hx]
            simp_rw [NNFCircuit.evalGate_lit (D := C₀) hcg]
            simp only [Sum.elim_inr, true_iff]
            exact ⟨fun _ ↦ pos, by cases pos <;> simp⟩
        | and g₁ g₂ =>
          let g₁' : Fin n := ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩
          let g₂' : Fin n := ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩
          have hx : CX.gates g' = .and g₁ g₂ := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.evalGate_and hx, Bool.and_eq_true,
            ih g₁' (by dsimp [g₁']; omega), ih g₂' (by dsimp [g₂']; omega)]
          simp_rw [NNFCircuit.evalGate_and (D := C₀) hcg, Bool.and_eq_true]
          constructor
          · rintro ⟨⟨β₁, hβ₁⟩, ⟨β₂, hβ₂⟩⟩
            let β : Z → Bool := fun z ↦
              if Sum.inr z ∈ C₀.subcircuitVars g₁' then β₁ z else β₂ z
            refine ⟨β, ?_, ?_⟩
            · rw [← hβ₁]
              refine C₀.evalGate_congr_on_subcircuitVars g₁' ?_
              rintro (x | z) hv
              · rfl
              · simp [β, hv]
            · rw [← hβ₂]
              refine C₀.evalGate_congr_on_subcircuitVars g₂' ?_
              rintro (x | z) hv
              · rfl
              · have hnot : Sum.inr z ∉ C₀.subcircuitVars g₁' :=
                  Set.disjoint_right.mp ((NNFCircuit.isDecomposable_iff.mp hdec) g' g₁ g₂ hcg) hv
                simp [β, hnot]
          · rintro ⟨β, h₁, h₂⟩; exact ⟨⟨β, h₁⟩, ⟨β, h₂⟩⟩
        | or g₁ g₂ =>
          let g₁' : Fin n := ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩
          let g₂' : Fin n := ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩
          have hx : CX.gates g' = .or g₁ g₂ := by dsimp [CX]; rw [hcg]; rfl
          rw [NNFCircuit.evalGate_or hx, Bool.or_eq_true,
            ih g₁' (by dsimp [g₁']; omega), ih g₂' (by dsimp [g₂']; omega)]
          simp_rw [NNFCircuit.evalGate_or (D := C₀) hcg, Bool.or_eq_true]
          exact ⟨fun h ↦ h.elim (fun ⟨β, hβ⟩ ↦ ⟨β, .inl hβ⟩) (fun ⟨β, hβ⟩ ↦ ⟨β, .inr hβ⟩),
            fun ⟨β, hβ⟩ ↦ hβ.elim (fun h₁ ↦ .inl ⟨β, h₁⟩) (fun h₂ ↦ .inr ⟨β, h₂⟩)⟩
    exact hstrong (n + 1) g (Nat.lt_succ_of_lt g.isLt)

/-- For any decomposable circuit `C : NNFCircuit (X ⊕ Z)`, `C.existForget` computes `∃ Z, C`. -/
theorem NNFCircuit.existForget_eval {C : NNFCircuit (X ⊕ Z)} (hdec : C.IsDecomposable)
    (α : X → Bool) :
    C.existForget.eval α = true ↔ ∃ β : Z → Bool, C.eval (Sum.elim α β) = true := by
  rcases C with ⟨n, gates, out⟩
  exact NNFCircuit.existForgetGate_eval_eq_true_iff hdec α out

section TrimmedDet

variable {V : Type*}

/-- Direct parent-to-child incidence relation in an NNF circuit `C`. -/
@[expose] def NNFCircuit.ChildStep (C : NNFCircuit V) (h c : Fin C.numGates) : Prop :=
  ∃ g₁ g₂, (C.gates h = .and g₁ g₂ ∨ C.gates h = .or g₁ g₂) ∧ (c.1 = g₁.1 ∨ c.1 = g₂.1)

/-- Definitional expansion of `NNFCircuit.ChildStep`. -/
lemma NNFCircuit.childStep_def (C : NNFCircuit V) (h c : Fin C.numGates) :
    C.ChildStep h c =
      (∃ g₁ g₂, (C.gates h = .and g₁ g₂ ∨ C.gates h = .or g₁ g₂) ∧ (c.1 = g₁.1 ∨ c.1 = g₂.1)) := by
        rfl

private lemma subcircuitVars_subset_of_childStep {C : NNFCircuit V} {h c : Fin C.numGates}
    (hs : C.ChildStep h c) : C.subcircuitVars c ⊆ C.subcircuitVars h := by
  rcases hs with ⟨g₁, g₂, hgate | hgate, hc | hc⟩
  · have hc' : c = ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩ := Fin.ext hc
    rw [hc', NNFCircuit.subcircuitVars_and hgate]; exact Set.subset_union_left
  · have hc' : c = ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩ := Fin.ext hc
    rw [hc', NNFCircuit.subcircuitVars_and hgate]; exact Set.subset_union_right
  · have hc' : c = ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩ := Fin.ext hc
    rw [hc', NNFCircuit.subcircuitVars_or hgate]; exact Set.subset_union_left
  · have hc' : c = ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩ := Fin.ext hc
    rw [hc', NNFCircuit.subcircuitVars_or hgate]; exact Set.subset_union_right

/-- A circuit `C` is *trimmed* if either it is the canonical 1-gate `const false` circuit or every
gate is reachable from `C.output` and satisfiable. -/
@[expose] def NNFCircuit.IsTrimmed (C : NNFCircuit V) : Prop :=
  (C.numGates = 1 ∧ ∃ h0 : 0 < C.numGates, C.gates ⟨0, h0⟩ = .const false) ∨
    ((∀ g : Fin C.numGates, Relation.ReflTransGen C.ChildStep C.output g) ∧
      (∀ g : Fin C.numGates, ∃ γ : V → Bool, C.evalGate γ g = true))

/-- Definitional expansion of `NNFCircuit.IsTrimmed`. -/
lemma NNFCircuit.isTrimmed_def (C : NNFCircuit V) :
    C.IsTrimmed =
      ((C.numGates = 1 ∧ ∃ h0 : 0 < C.numGates, C.gates ⟨0, h0⟩ = .const false) ∨
        ((∀ g : Fin C.numGates, Relation.ReflTransGen C.ChildStep C.output g) ∧
          (∀ g : Fin C.numGates, ∃ γ : V → Bool, C.evalGate γ g = true))) := by rfl

private lemma extend_and_step {X Z : Type*} (C : NNFCircuit (X ⊕ Z))
    {c g' s : Fin C.numGates} (hc_sub : C.subcircuitVars g' ⊆ C.subcircuitVars c)
    (hdisj : Disjoint (C.subcircuitVars g') (C.subcircuitVars s))
    [DecidablePred (· ∈ C.subcircuitVars g')]
    (γ₁ γ₂ γ_sib : X ⊕ Z → Bool) (h₁ : C.evalGate γ₁ g' = true) (h₂ : C.evalGate γ₂ g' = true)
    (hsib : C.evalGate γ_sib s = true) :
    let γ₁'' : X ⊕ Z → Bool := fun v ↦ if v ∈ C.subcircuitVars g' then γ₁ v else γ_sib v
    let γ₂'' : X ⊕ Z → Bool := fun v ↦ if v ∈ C.subcircuitVars g' then γ₂ v else γ_sib v
    C.evalGate γ₁'' g' = true ∧ C.evalGate γ₁'' s = true ∧
    C.evalGate γ₂'' g' = true ∧ C.evalGate γ₂'' s = true ∧
    (∀ x : X, Sum.inl x ∉ C.subcircuitVars c → γ₁'' (.inl x) = γ₂'' (.inl x)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [← h₁]; exact C.evalGate_congr_on_subcircuitVars g' fun v hv ↦ by simp only [hv, ↓reduceIte]
  · rw [← hsib]; exact C.evalGate_congr_on_subcircuitVars s fun v hv ↦ by
      simp only [Set.disjoint_right.mp hdisj hv, ↓reduceIte]
  · rw [← h₂]; exact C.evalGate_congr_on_subcircuitVars g' fun v hv ↦ by simp only [hv, ↓reduceIte]
  · rw [← hsib]; exact C.evalGate_congr_on_subcircuitVars s fun v hv ↦ by
      simp only [Set.disjoint_right.mp hdisj hv, ↓reduceIte]
  · have hnot : Sum.inl x ∉ C.subcircuitVars g' := fun hm ↦ hx (hc_sub hm)
    simp only [hnot, ↓reduceIte]

private lemma exists_extend_pair_of_reachable {X Z : Type*} (C : NNFCircuit (X ⊕ Z))
    (hdec : C.IsDecomposable) (hsat : ∀ k : Fin C.numGates, ∃ γ, C.evalGate γ k = true)
    {h g : Fin C.numGates} (hr : Relation.ReflTransGen C.ChildStep h g)
    (γ₁ γ₂ : X ⊕ Z → Bool)
    (hagree_left_off : ∀ x : X, Sum.inl x ∉ C.subcircuitVars g → γ₁ (.inl x) = γ₂ (.inl x))
    (h₁ : C.evalGate γ₁ g = true) (h₂ : C.evalGate γ₂ g = true) :
    ∃ γ₁' γ₂' : X ⊕ Z → Bool,
      (∀ v ∈ C.subcircuitVars g, γ₁' v = γ₁ v ∧ γ₂' v = γ₂ v) ∧
      (∀ x : X, Sum.inl x ∉ C.subcircuitVars g → γ₁' (.inl x) = γ₂' (.inl x)) ∧
      C.evalGate γ₁' h = true ∧ C.evalGate γ₂' h = true := by
  classical
  induction hr generalizing γ₁ γ₂ with
  | refl => exact ⟨γ₁, γ₂, fun _ _ ↦ ⟨rfl, rfl⟩, hagree_left_off, h₁, h₂⟩
  | @tail c g' _ hstep ih =>
    have hc_sub : C.subcircuitVars g' ⊆ C.subcircuitVars c :=
      subcircuitVars_subset_of_childStep hstep
    rcases hstep with ⟨g₁, g₂, hgate | hgate, hcg | hcg⟩
    · have hg'_eq : g' = ⟨g₁.1, Nat.lt_trans g₁.2 c.2⟩ := Fin.ext hcg
      let s : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 c.2⟩
      obtain ⟨γ_sib, hγ_sib⟩ := hsat s
      have hdisj : Disjoint (C.subcircuitVars g') (C.subcircuitVars s) := by
        simpa [hg'_eq] using (NNFCircuit.isDecomposable_iff.mp hdec) c g₁ g₂ hgate
      obtain ⟨e₁, es₁, e₂, es₂, hoff_c⟩ :=
        extend_and_step C hc_sub hdisj γ₁ γ₂ γ_sib h₁ h₂ hγ_sib
      let γ₁'' : X ⊕ Z → Bool := fun v ↦ if v ∈ C.subcircuitVars g' then γ₁ v else γ_sib v
      let γ₂'' : X ⊕ Z → Bool := fun v ↦ if v ∈ C.subcircuitVars g' then γ₂ v else γ_sib v
      have hev₁ : C.evalGate γ₁'' c = true := by
        rw [NNFCircuit.evalGate_and hgate, Bool.and_eq_true, ← hg'_eq]; exact ⟨e₁, es₁⟩
      have hev₂ : C.evalGate γ₂'' c = true := by
        rw [NNFCircuit.evalGate_and hgate, Bool.and_eq_true, ← hg'_eq]; exact ⟨e₂, es₂⟩
      obtain ⟨γ₁', γ₂', hag_c, hoff_c', hh₁, hh₂⟩ := ih γ₁'' γ₂'' hoff_c hev₁ hev₂
      refine ⟨γ₁', γ₂', fun v hv ↦ ?_, fun x hx ↦ ?_, hh₁, hh₂⟩
      · obtain ⟨p₁, p₂⟩ := hag_c v (hc_sub hv); simp only [γ₁'', γ₂'', hv, ↓reduceIte] at p₁ p₂
        exact ⟨p₁, p₂⟩
      · by_cases hxc : Sum.inl x ∈ C.subcircuitVars c
        · obtain ⟨p₁, p₂⟩ := hag_c (.inl x) hxc
          exact p₁.trans ((by simp [γ₁'', γ₂'', hx] : γ₁'' (.inl x) = γ₂'' (.inl x)).trans p₂.symm)
        · exact hoff_c' x hxc
    · have hg'_eq : g' = ⟨g₂.1, Nat.lt_trans g₂.2 c.2⟩ := Fin.ext hcg
      let s : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 c.2⟩
      obtain ⟨γ_sib, hγ_sib⟩ := hsat s
      have hdisj : Disjoint (C.subcircuitVars g') (C.subcircuitVars s) := by
        simpa [hg'_eq] using ((NNFCircuit.isDecomposable_iff.mp hdec) c g₁ g₂ hgate).symm
      obtain ⟨e₁, es₁, e₂, es₂, hoff_c⟩ :=
        extend_and_step C hc_sub hdisj γ₁ γ₂ γ_sib h₁ h₂ hγ_sib
      let γ₁'' : X ⊕ Z → Bool := fun v ↦ if v ∈ C.subcircuitVars g' then γ₁ v else γ_sib v
      let γ₂'' : X ⊕ Z → Bool := fun v ↦ if v ∈ C.subcircuitVars g' then γ₂ v else γ_sib v
      have hev₁ : C.evalGate γ₁'' c = true := by
        rw [NNFCircuit.evalGate_and hgate, Bool.and_eq_true, ← hg'_eq]; exact ⟨es₁, e₁⟩
      have hev₂ : C.evalGate γ₂'' c = true := by
        rw [NNFCircuit.evalGate_and hgate, Bool.and_eq_true, ← hg'_eq]; exact ⟨es₂, e₂⟩
      obtain ⟨γ₁', γ₂', hag_c, hoff_c', hh₁, hh₂⟩ := ih γ₁'' γ₂'' hoff_c hev₁ hev₂
      refine ⟨γ₁', γ₂', fun v hv ↦ ?_, fun x hx ↦ ?_, hh₁, hh₂⟩
      · obtain ⟨p₁, p₂⟩ := hag_c v (hc_sub hv); simp only [γ₁'', γ₂'', hv, ↓reduceIte] at p₁ p₂
        exact ⟨p₁, p₂⟩
      · by_cases hxc : Sum.inl x ∈ C.subcircuitVars c
        · obtain ⟨p₁, p₂⟩ := hag_c (.inl x) hxc
          exact p₁.trans ((by simp [γ₁'', γ₂'', hx] : γ₁'' (.inl x) = γ₂'' (.inl x)).trans p₂.symm)
        · exact hoff_c' x hxc
    · have hg'_eq : g' = ⟨g₁.1, Nat.lt_trans g₁.2 c.2⟩ := Fin.ext hcg
      have hev₁ : C.evalGate γ₁ c = true := by
        rw [NNFCircuit.evalGate_or hgate, Bool.or_eq_true]; exact .inl (hg'_eq ▸ h₁)
      have hev₂ : C.evalGate γ₂ c = true := by
        rw [NNFCircuit.evalGate_or hgate, Bool.or_eq_true]; exact .inl (hg'_eq ▸ h₂)
      obtain ⟨γ₁', γ₂', hag_c, hoff_c', hh₁, hh₂⟩ :=
        ih γ₁ γ₂ (fun x hx ↦ hagree_left_off x fun hm ↦ hx (hc_sub hm)) hev₁ hev₂
      refine ⟨γ₁', γ₂', fun v hv ↦ hag_c v (hc_sub hv), fun x hx ↦ ?_, hh₁, hh₂⟩
      by_cases hxc : Sum.inl x ∈ C.subcircuitVars c
      · obtain ⟨p₁, p₂⟩ := hag_c (.inl x) hxc
        exact p₁.trans ((hagree_left_off x hx).trans p₂.symm)
      · exact hoff_c' x hxc
    · have hg'_eq : g' = ⟨g₂.1, Nat.lt_trans g₂.2 c.2⟩ := Fin.ext hcg
      have hev₁ : C.evalGate γ₁ c = true := by
        rw [NNFCircuit.evalGate_or hgate, Bool.or_eq_true]; exact .inr (hg'_eq ▸ h₁)
      have hev₂ : C.evalGate γ₂ c = true := by
        rw [NNFCircuit.evalGate_or hgate, Bool.or_eq_true]; exact .inr (hg'_eq ▸ h₂)
      obtain ⟨γ₁', γ₂', hag_c, hoff_c', hh₁, hh₂⟩ :=
        ih γ₁ γ₂ (fun x hx ↦ hagree_left_off x fun hm ↦ hx (hc_sub hm)) hev₁ hev₂
      refine ⟨γ₁', γ₂', fun v hv ↦ hag_c v (hc_sub hv), fun x hx ↦ ?_, hh₁, hh₂⟩
      by_cases hxc : Sum.inl x ∈ C.subcircuitVars c
      · obtain ⟨p₁, p₂⟩ := hag_c (.inl x) hxc
        exact p₁.trans ((hagree_left_off x hx).trans p₂.symm)
      · exact hoff_c' x hxc

/-- If `C : NNFCircuit (X ⊕ Z)` is a trimmed d-DNNF and `Z` is functionally determined by `X`
on models of `C`, then `C.existForget` is deterministic (hence in d-DNNF). -/
theorem NNFCircuit.existForget_isDeterministic_of_trimmed :
    ∀ {C : NNFCircuit (X ⊕ Z)}, C.IsTrimmed → C.IsDDNNF →
      (∀ (α : X → Bool) (β₁ β₂ : Z → Bool),
        C.eval (Sum.elim α β₁) = true → C.eval (Sum.elim α β₂) = true → β₁ = β₂) →
      C.existForget.IsDeterministic
  | ⟨n, gates, out⟩, htrim, hddnnf, hfunc => by
    let C₀ : NNFCircuit (X ⊕ Z) := ⟨n, gates, out⟩
    let CX : NNFCircuit X := ⟨n, fun i ↦ NNFGate.forgetAux (gates i), out⟩
    change CX.IsDeterministic
    rcases htrim with ⟨h1, _, _⟩ | ⟨hreach, hsat⟩
    · rw [NNFCircuit.isDeterministic_iff]
      intro g g₁ _ _
      have hg_lt : g.val < 1 := by
        have := g.isLt; dsimp [CX] at this; dsimp at h1; omega
      have := g₁.isLt; omega
    · rw [NNFCircuit.isDeterministic_iff]
      intro g g₁ g₂ hg α ⟨h₁, h₂⟩
      dsimp [CX] at hg
      cases hcg : gates g with
      | const _ => rw [hcg] at hg; cases hg
      | lit u _ => cases u <;> rw [hcg] at hg <;> cases hg
      | and _ _ => rw [hcg] at hg; cases hg
      | or a₁ a₂ =>
        rw [hcg] at hg
        injection hg with ha₁ ha₂; subst ha₁; subst ha₂
        let a₁' : Fin n := ⟨a₁.1, Nat.lt_trans a₁.2 g.2⟩
        let a₂' : Fin n := ⟨a₂.1, Nat.lt_trans a₂.2 g.2⟩
        have h0 : C₀.gates g = .or a₁ a₂ := hcg
        obtain ⟨β₁, hβ₁⟩ := (C₀.existForgetGate_eval_eq_true_iff hddnnf.1 α a₁').mp h₁
        obtain ⟨β₂, hβ₂⟩ := (C₀.existForgetGate_eval_eq_true_iff hddnnf.1 α a₂').mp h₂
        have hg_ev₁ : C₀.evalGate (Sum.elim α β₁) g = true := by
          rw [NNFCircuit.evalGate_or h0, Bool.or_eq_true]; exact .inl hβ₁
        have hg_ev₂ : C₀.evalGate (Sum.elim α β₂) g = true := by
          rw [NNFCircuit.evalGate_or h0, Bool.or_eq_true]; exact .inr hβ₂
        obtain ⟨γ₁', γ₂', hag_on, hag_off, ho₁, ho₂⟩ :=
          exists_extend_pair_of_reachable C₀ hddnnf.1 hsat (hreach g)
            (Sum.elim α β₁) (Sum.elim α β₂) (fun _ _ ↦ rfl) hg_ev₁ hg_ev₂
        have hleft : (fun x ↦ γ₁' (.inl x)) = (fun x ↦ γ₂' (.inl x)) := by
          funext x
          by_cases hx : Sum.inl x ∈ C₀.subcircuitVars g
          · obtain ⟨e₁, e₂⟩ := hag_on (.inl x) hx; exact e₁.trans e₂.symm
          · exact hag_off x hx
        let α' : X → Bool := fun x ↦ γ₁' (.inl x)
        let β₁' : Z → Bool := fun z ↦ γ₁' (.inr z)
        let β₂' : Z → Bool := fun z ↦ γ₂' (.inr z)
        have hγ₁'_eq : γ₁' = Sum.elim α' β₁' := by funext u; cases u <;> rfl
        have hγ₂'_eq : γ₂' = Sum.elim α' β₂' := by
          funext u; cases u with | inl x => exact (congrFun hleft x).symm | inr _ => rfl
        have hβ_eq : β₁' = β₂' := hfunc α' β₁' β₂'
          (by rw [NNFCircuit.eval_def, ← hγ₁'_eq]; exact ho₁)
          (by rw [NNFCircuit.eval_def, ← hγ₂'_eq]; exact ho₂)
        have hγ_eq : γ₁' = γ₂' := by rw [hγ₁'_eq, hγ₂'_eq, hβ_eq]
        have ev₁ : C₀.evalGate γ₁' a₁' = true := by
          have hsub : C₀.subcircuitVars a₁' ⊆ C₀.subcircuitVars g := by
            rw [NNFCircuit.subcircuitVars_or h0]; exact Set.subset_union_left
          rw [C₀.evalGate_congr_on_subcircuitVars a₁' fun v hv ↦ (hag_on v (hsub hv)).1]
          exact hβ₁
        have ev₂ : C₀.evalGate γ₁' a₂' = true := by
          have hsub : C₀.subcircuitVars a₂' ⊆ C₀.subcircuitVars g := by
            rw [NNFCircuit.subcircuitVars_or h0]; exact Set.subset_union_right
          rw [hγ_eq, C₀.evalGate_congr_on_subcircuitVars a₂' fun v hv ↦ (hag_on v (hsub hv)).2]
          exact hβ₂
        exact (NNFCircuit.isDeterministic_iff.mp hddnnf.2) g a₁ a₂ h0 γ₁' ⟨ev₁, ev₂⟩

/-- Determinism of `existForgetZ` follows from determinism of `existForget`. -/
theorem NNFCircuit.existForgetZ_isDeterministic_of_existForget
    {C : NNFCircuit (X ⊕ Z)} (hdet : C.existForget.IsDeterministic) :
    C.existForgetZ.IsDeterministic := by
  rcases C with ⟨n, gates, out⟩
  let C₀ : NNFCircuit (X ⊕ Z) := ⟨n, gates, out⟩
  let CZ : NNFCircuit (X ⊕ Z) := C₀.existForgetZ
  let CX : NNFCircuit X := C₀.existForget
  change CZ.IsDeterministic
  rw [NNFCircuit.isDeterministic_iff] at hdet ⊢
  intro g g₁ g₂ hg γ ⟨h₁, h₂⟩
  let α : X → Bool := fun x ↦ γ (.inl x)
  let β : Z → Bool := fun z ↦ γ (.inr z)
  have hγ : γ = Sum.elim α β := by funext u; cases u <;> rfl
  rw [hγ] at h₁ h₂
  have hx : CX.gates g = .or g₁ g₂ := by
    dsimp [CZ, C₀, NNFCircuit.existForgetZ] at hg
    dsimp [CX, C₀, NNFCircuit.existForget]
    cases hcg : gates g with
    | const _ => rw [hcg] at hg; cases hg
    | lit u _ => cases u <;> rw [hcg] at hg <;> cases hg
    | and _ _ => rw [hcg] at hg; cases hg
    | or a₁ a₂ => rw [hcg] at hg; injection hg with e₁ e₂; subst e₁; subst e₂; rfl
  have e₁ : CX.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ = true := by
    rw [← C₀.existForgetGateZ_eval_eq α β ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩]; exact h₁
  have e₂ : CX.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ = true := by
    rw [← C₀.existForgetGateZ_eval_eq α β ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩]; exact h₂
  exact hdet g g₁ g₂ hx α ⟨e₁, e₂⟩

end TrimmedDet

end ExistentialForgetting

/-! ### 3. Concrete Nontrivial Witness -/

section Witnesses

/-- Positive witness for `tseitinCNF`: on the 7-gate XOR d-SDNNF `xorSDNNF2`, `tseitinCNF` is
satisfied on `(![true, false], evalGate)` and falsified on `(![true, true], evalGate)`, whereas
`tseitinEquivOnly` is satisfiable on every input assignment. -/
theorem tseitinCNF_xorSDNNF2_witness :
    let α₁ : Fin 2 → Bool := ![true, false]
    let α₂ : Fin 2 → Bool := ![true, true]
    (tseitinCNF xorSDNNF2).satisfies (Sum.elim α₁ (xorSDNNF2.evalGate α₁)) ∧
    ¬ (∃ β, (tseitinCNF xorSDNNF2).satisfies (Sum.elim α₂ β)) ∧
    (∃ β, (tseitinEquivOnly xorSDNNF2).satisfies (Sum.elim α₂ β)) := by
  intro α₁ α₂
  obtain ⟨_, _, _, _, hev⟩ := xorSDNNF2_witness
  refine ⟨?_, ?_, tseitinEquivOnly_always_satisfiable xorSDNNF2 α₂⟩
  · rw [tseitinCNF_satisfies_iff]
    exact ⟨by rw [hev]; rfl, fun _ ↦ rfl⟩
  · rw [exists_satisfies_tseitinCNF_iff, hev]
    decide

end Witnesses

end Papers.arxiv_2502_00434
