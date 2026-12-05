module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.QRATA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Setup and Star-Variable Allocation for Lemma 6 (`lem:mixedred`, `mainlncs.tex:1234–1376`)

This module factors out the variable-renaming clause combinators and the extension-variable
allocation (`x^{¬u}`, `x^u`, `o_D`, `noO`, `cond`, `x^*`) for Lemma 6, used by
`QRATMixedRedDerive.lean`, `QRATMixedRed.lean`, and `DRRS.lean`.

## Main definitions

- `Papers.arxiv_2505_20069.substClauseVars`: variable-level literal renaming on clauses.

## Main results

- `Papers.arxiv_2505_20069.frege_cond_clause_map`: conditional clause mapping under a guard.
- `Papers.arxiv_2505_20069.frege_clause_map_imp`: unconditional clause mapping.
- `Papers.arxiv_2505_20069.mixedred_alloc_star`: allocates `x^{¬u}`, `x^u`, `o_D`, `noO`,
  `cond`, `x^*` and derives their conditional equivalence implications.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-- Apply a variable-renaming map `f : V → V` to every literal of a clause (preserving polarity). -/
@[expose] def substClauseVars (f : V → V) (C : Clause V) : Clause V :=
  C.map (fun l => (f l.1, l.2))

theorem substClauseVars_eq_map (f : V → V) (C : Clause V) :
    substClauseVars f C = C.map (fun l => (f l.1, l.2)) := rfl

@[simp] theorem substClauseVars_nil (f : V → V) : substClauseVars f [] = [] := rfl
@[simp] theorem substClauseVars_cons (f : V → V) (l : Literal V) (C : Clause V) :
    substClauseVars f (l :: C) = (f l.1, l.2) :: substClauseVars f C := rfl
@[simp] theorem substClauseVars_length (f : V → V) (C : Clause V) :
    (substClauseVars f C).length = C.length := List.length_map _

/-! ### 1. Reusable propositional schemas and clause-mapping combinators -/

private theorem sch_cond_lit_pos :
    IsTautology (Proposition.imp
      (.imp (.and (.atom (0 : Fin 3)) Proposition.verum)
        (propIff (.atom 1) (.and (.atom 2) Proposition.verum)))
      (.imp (.atom 0) (propIff (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_lit_neg :
    IsTautology (Proposition.imp
      (.imp (.atom (0 : Fin 3)) (propIff (.atom 1) (.atom 2)))
      (.imp (.atom 0) (propIff (Proposition.neg (.atom 1)) (Proposition.neg (.atom 2))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_iff_to_imp :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (propIff (.atom 1) (.atom 2)))
      (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_imp_clause_cons :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 5)) (.imp (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (.imp (.atom 3) (.atom 4)))
        (.imp (.atom 0) (.imp (.or (.atom 1) (.atom 3)) (.or (.atom 2) (.atom 4)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_cond_imp_nil :
    IsTautology (Proposition.imp (.atom (0 : Fin 1)) (.imp .falsum .falsum)) := by
  intro σ; simp

private theorem sch_cond_refl_imp :
    IsTautology (Proposition.imp (.atom (0 : Fin 2)) (.imp (.atom 1) (.atom 1))) := by
  intro σ; simp

private theorem sch_uncond_imp_clause_cons :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 4)) (.atom 1))
      (.imp (.imp (.atom 2) (.atom 3))
        (.imp (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_imp_refl_m :
    IsTautology (Proposition.imp (.atom (0 : Fin 1)) (.atom 0)) := by
  intro σ; simp

private theorem sch_star_b2_true :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.or (Proposition.neg (.atom 1)) (.or (.atom 2) .falsum))))
      (.imp (Proposition.neg (.atom 1)) (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_star_b1_true :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (.atom 1) (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_star_of_b2 :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 5)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (.imp (Proposition.neg (.atom 1)) (.atom 4))
        (.imp
          (.imp Proposition.verum
            (propIff (.atom 3) (.and (.atom 0) (.and (.atom 4) Proposition.verum))))
          (.imp (Proposition.neg (.atom 1)) (propIff (.atom 2) (.atom 3)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_and_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_star_of_b1 :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 5)) (.or (Proposition.neg (.atom 1)) (.or (.atom 2) .falsum))))
      (.imp (.imp (.atom 1) (.atom 4))
        (.imp
          (.imp Proposition.verum
            (propIff (.atom 3) (.and (.atom 4) (.and (.atom 0) Proposition.verum))))
          (.imp (.atom 1) (propIff (.atom 2) (.atom 3)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_and_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_cond_def_u :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3))
          (.and (.atom 1) (.and (Proposition.neg (.atom 2)) Proposition.verum))))
      (.imp (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_def_nO :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3))
          (.and (.atom 1) (.and (Proposition.neg (.atom 2)) Proposition.verum))))
      (.imp (.atom 0) (Proposition.neg (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_from_u_nO :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3))
          (.and (.atom 1) (.and (Proposition.neg (.atom 2)) Proposition.verum))))
      (.imp (.atom 1) (.imp (Proposition.neg (.atom 2)) (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

/-- Given conditional literal implications `cond → (litToProp l → litToProp (f l))` in `Γ` (or
`f l = l`) for all `l ∈ C`, derive `cond → (clauseToProp C → clauseToProp (C.map f))` in `O(|C|)`
Frege steps. -/
theorem frege_cond_clause_map :
    ∃ k B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (cond : Proposition W)
      (C : Clause W) (f : Literal W → Literal W),
      (∀ l ∈ C, f l = l ∨ Proposition.imp cond (.imp (litToProp l) (litToProp (f l))) ∈ Γ) →
      FregeBounded Γ (.imp cond (.imp (clauseToProp C) (clauseToProp (C.map f))))
        (k * (C.length + 1)) (B * (propSize cond + C.length + 1)) := by
  obtain ⟨nc, Bc, hc⟩ := frege_taut5 _ sch_cond_imp_clause_cons
  obtain ⟨nn, Bn, hn⟩ := frege_taut1 _ sch_cond_imp_nil
  obtain ⟨nr, Br, hr⟩ := frege_taut2 _ sch_cond_refl_imp
  refine ⟨nc + nn + nr + 6, 16 * (Bc + Bn + Br + 12), fun {W} Γ cond C f hΓ => ?_⟩
  induction C with
  | nil =>
    simp only [List.map_nil, clauseToProp_nil, List.length_nil]
    have h0 := hn Γ cond
    change FregeBounded Γ (.imp cond (.imp .falsum .falsum)) _ _ at h0
    exact h0.mono (fun _ h => h) (by omega) (by nlinarith)
  | cons l rest ih =>
    simp only [List.map_cons, clauseToProp_cons, List.length_cons]
    have hrest := ih fun r hr' => hΓ r (List.mem_cons_of_mem _ hr')
    have hszl := propSize_litToProp_le l
    have hszfl := propSize_litToProp_le (f l)
    have hszR := propSize_clauseToProp_le rest
    have hszfR := propSize_clauseToProp_le (rest.map f)
    simp only [List.length_map] at hszfR
    have hl : FregeBounded Γ (.imp cond (.imp (litToProp l) (litToProp (f l))))
        (nr + 1) ((Br + 4) * (propSize cond + 4)) := by
      rcases hΓ l List.mem_cons_self with heq | hmem
      · rw [heq]
        have h0 := hr Γ cond (litToProp l)
        change FregeBounded Γ (.imp cond (.imp (litToProp l) (litToProp l))) _ _ at h0
        have hm : max (propSize cond) (propSize (litToProp l)) ≤ propSize cond + 4 := by omega
        have hBr : max (propSize cond) (propSize (litToProp l)) * Br ≤
            (Br + 4) * (propSize cond + 4) := by
          calc _ ≤ (propSize cond + 4) * Br := Nat.mul_le_mul_right Br hm
            _ = Br * (propSize cond + 4) := Nat.mul_comm _ _
            _ ≤ (Br + 4) * (propSize cond + 4) := Nat.mul_le_mul_right _ (by omega)
        exact h0.mono (fun _ h => h) (by omega) hBr
      · exact (FregeBounded.hyp hmem).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp]; nlinarith)
    set M := propSize cond + 4 * rest.length + 6
    have hstep := hc Γ cond (litToProp l) (litToProp (f l))
      (clauseToProp rest) (clauseToProp (rest.map f)) M
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    change FregeBounded Γ
      (.imp (.imp cond (.imp (litToProp l) (litToProp (f l))))
        (.imp (.imp cond (.imp (clauseToProp rest) (clauseToProp (rest.map f))))
          (.imp cond (.imp (.or (litToProp l) (clauseToProp rest))
            (.or (litToProp (f l)) (clauseToProp (rest.map f))))))) _ _ at hstep
    have hmp := (hstep.mp hl).mp hrest
    refine hmp.mono (fun _ h => h) (by nlinarith) ?_
    simp only [propSize_imp, propSize_or]
    dsimp only [M]
    refine max_le (max_le (max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith))
      (by nlinarith)) (by nlinarith)

/-- Unconditional clause mapping: given `litToProp l → litToProp (f l)` in `Γ` (or `f l = l`)
for all `l ∈ C`, derive `clauseToProp C → clauseToProp (C.map f)` in `O(|C|)` Frege steps. -/
theorem frege_clause_map_imp :
    ∃ k B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (C : Clause W) (f : Literal W → Literal W),
      (∀ l ∈ C, f l = l ∨ Proposition.imp (litToProp l) (litToProp (f l)) ∈ Γ) →
      FregeBounded Γ (.imp (clauseToProp C) (clauseToProp (C.map f)))
        (k * (C.length + 1)) (B * (C.length + 1)) := by
  obtain ⟨nc, Bc, hc⟩ := frege_taut4 _ sch_uncond_imp_clause_cons
  obtain ⟨nr, Br, hr⟩ := frege_taut1 _ sch_imp_refl_m
  refine ⟨nc + nr + 6, 12 * (Bc + Br + 12), fun {W} Γ C f hΓ => ?_⟩
  induction C with
  | nil =>
    simp only [List.map_nil, clauseToProp_nil, List.length_nil]
    have h0 := hr Γ .falsum
    change FregeBounded Γ (.imp .falsum .falsum) _ _ at h0
    exact h0.mono (fun _ h => h) (by omega) (by simp; nlinarith)
  | cons l rest ih =>
    simp only [List.map_cons, clauseToProp_cons, List.length_cons]
    have hrest := ih fun r hr' => hΓ r (List.mem_cons_of_mem _ hr')
    have hl : FregeBounded Γ (.imp (litToProp l) (litToProp (f l))) (nr + 1) (3 * Br + 10) := by
      rcases hΓ l List.mem_cons_self with heq | hmem
      · rw [heq]
        have h0 := hr Γ (litToProp l)
        change FregeBounded Γ (.imp (litToProp l) (litToProp l)) _ _ at h0
        have := propSize_litToProp_le l
        exact h0.mono (fun _ h => h) (by omega) (by nlinarith)
      · have := propSize_litToProp_le l; have := propSize_litToProp_le (f l)
        exact (FregeBounded.hyp hmem).mono (fun _ h => h) (by omega) (by simp; omega)
    have hszl := propSize_litToProp_le l
    have hszfl := propSize_litToProp_le (f l)
    have hszR := propSize_clauseToProp_le rest
    have hszfR := propSize_clauseToProp_le (rest.map f)
    simp only [List.length_map] at hszfR
    have hstep := hc Γ (litToProp l) (litToProp (f l))
      (clauseToProp rest) (clauseToProp (rest.map f))
    change FregeBounded Γ
      (.imp (.imp (litToProp l) (litToProp (f l)))
        (.imp (.imp (clauseToProp rest) (clauseToProp (rest.map f)))
          (.imp (.or (litToProp l) (clauseToProp rest))
            (.or (litToProp (f l)) (clauseToProp (rest.map f)))))) _ _ at hstep
    have hmp := (hstep.mp hl).mp hrest
    have hmx : max (max (propSize (litToProp l)) (propSize (litToProp (f l))))
        (max (propSize (clauseToProp rest)) (propSize (clauseToProp (rest.map f)))) ≤
        4 * rest.length + 4 :=
      max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))
    refine hmp.mono (fun _ h => h) (by nlinarith) ?_
    simp only [propSize_imp, propSize_or]
    refine max_le (max_le (max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith))
      (by nlinarith)) (by nlinarith)

/-! ### 2. Active-set outer clauses and allocation of `x^{¬u}`, `x^u`, `o_D`, `noO`, `cond` -/

/-- Existential variables inside an active subset `Eact` that depend on universal variable `u`. -/
@[expose] def depExistVarsIn [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V) (u : V) :
    Finset V :=
  Eact.filter (fun x => u ∈ pfx.deps x)

theorem depExistVarsIn_eq_filter [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V) (u : V) :
    depExistVarsIn pfx Eact u = Eact.filter (fun x => u ∈ pfx.deps x) := rfl

/-- Universal variables `v ≠ u` belonging to `pfx.deps x` for every
`x ∈ depExistVarsIn pfx Eact u`. -/
@[expose] def outerUnivSetIn [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V) (u : V) :
    Finset V :=
  pfx.univVars.filter (fun v => v ≠ u ∧ ∀ x ∈ depExistVarsIn pfx Eact u, v ∈ pfx.deps x)

/-- Active-set universal outer clause `O_D` wrt universal literal `u` and active existential
variables `Eact`: literals `k ∈ D` whose variable is either in `Eact` with
`D_k ⊆ outerUnivSetIn pfx Eact u.1` or in `pfx.univVars ∩ outerUnivSetIn pfx Eact u.1`. -/
@[expose] def outerClauseDQBFUnivIn [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V)
    (u : Literal V) (D : Clause V) : Clause V :=
  D.filter (fun k => decide (
    (k.1 ∈ Eact ∧ pfx.deps k.1 ⊆ outerUnivSetIn pfx Eact u.1) ∨
    (k.1 ∈ pfx.univVars ∧ k.1 ∈ outerUnivSetIn pfx Eact u.1)))

theorem outerClauseDQBFUnivIn_subset [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V)
    (u : Literal V) (D : Clause V) :
    outerClauseDQBFUnivIn pfx Eact u D ⊆ D :=
  fun _ hk => (List.mem_filter.1 hk).1

theorem outerClauseDQBFUnivIn_dep_subset [DecidableEq V] {pfx : DQBFPrefix V} {Eact : Finset V}
    (hEact : Eact ⊆ pfx.existVars) (u : Literal V) (D : Clause V) {r : Literal V}
    (hr : r ∈ outerClauseDQBFUnivIn pfx Eact u D) :
    pfx.depSet r.1 ⊆ outerUnivSetIn pfx Eact u.1 ∧ r.1 ∈ pfx.allVars := by
  have hcond := of_decide_eq_true (List.mem_filter.1 hr).2
  rcases hcond with ⟨hE, hsub⟩ | ⟨hU, hmem⟩
  · have hE' : r.1 ∈ pfx.existVars := hEact hE
    exact ⟨by rw [pfx.depSet_exist hE']; exact hsub, Finset.mem_union_right _ hE'⟩
  · exact ⟨by rw [pfx.depSet_univ hU]; exact Finset.singleton_subset_iff.2 hmem,
      Finset.mem_union_left _ hU⟩

/-- Step 1 of Lemma 6 (`mainlncs.tex:1253–1260`), parameterized by an active existential subset
`Eact ⊆ pfx1.existVars` and dependency-card bound `Ubound`: allocate `x^{¬u}` and `x^u`
(`D = D_x \ {u.1}`), `o_D` (`D ∈ Ds`), `noO ↔ ⋀ o_D`, `cond ↔ u ∧ ¬noO`, and
`x^* ↔ (cond ∨ x^{¬u}) ∧ (¬cond ∨ x^u)` (`D_{x^*} ⊆ D_x`) for every
`x ∈ S := depExistVarsIn pfx1 Eact u.1`, together with all literal implications relating
`x`, `x^{¬u}`, `x^u`, and `x^*`. -/
theorem mixedred_alloc_star :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {u : Literal ℕ} (Eact : Finset ℕ) (Ubound : ℕ),
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      Eact ⊆ pfx1.existVars →
      u.1 ∈ pfx1.univVars →
      let S := depExistVarsIn pfx1 Eact u.1
      let ψ := (u :: C) :: φ
      let χ₀ := rpathC ψ [u :: C] S
      let Ds := φ.filter (fun D => decide (D ∈ χ₀ ∧ u.negate ∈ D))
      let M := cnfSize φ + C.length + Eact.card + Ubound + 1
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ))
        (nuVar uVar starVar : ℕ → ℕ) (oVar : Clause ℕ → ℕ) (noO cond : ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂ (k * M) (B * M) ∧
        pfx2.univVars = pfx1.univVars ∧
        noO ∈ pfx2.existVars ∧ cond ∈ pfx2.existVars ∧
        (∀ x ∈ S, nuVar x ∈ pfx2.existVars ∧ uVar x ∈ pfx2.existVars ∧
          starVar x ∈ pfx2.existVars ∧
          pfx2.deps (nuVar x) = pfx1.deps x \ {u.1} ∧
          pfx2.deps (uVar x) = pfx1.deps x \ {u.1} ∧
          pfx2.deps (starVar x) ⊆ pfx1.deps x ∧
          (∀ b : Bool,
            Proposition.imp (litToProp u.negate)
              (.imp (litToProp (x, b)) (litToProp (nuVar x, b))) ∈ L₂ ∧
            Proposition.imp (litToProp u)
              (.imp (litToProp (x, b)) (litToProp (uVar x, b))) ∈ L₂ ∧
            Proposition.imp (Proposition.neg (.atom cond))
              (.imp (litToProp (nuVar x, b)) (litToProp (starVar x, b))) ∈ L₂ ∧
            Proposition.imp (.atom cond)
              (.imp (litToProp (uVar x, b)) (litToProp (starVar x, b))) ∈ L₂)) ∧
        (∀ D ∈ Ds, oVar D ∈ pfx2.existVars ∧
          indExtOrFormula [] (oVar D) (outerClauseDQBFUnivIn pfx1 Eact u D) ∈ L₂) ∧
        indExtAndFormula [] noO (Ds.map (fun D => (oVar D, true))) ∈ L₂ ∧
        Proposition.imp (.atom cond) (litToProp u) ∈ L₂ ∧
        Proposition.imp (.atom cond) (Proposition.neg (.atom noO)) ∈ L₂ ∧
        Proposition.imp (litToProp u)
          (.imp (Proposition.neg (.atom noO)) (.atom cond)) ∈ L₂ := by
  obtain ⟨nLP, BLP, hLP⟩ := frege_taut3 _ sch_cond_lit_pos
  obtain ⟨nLN, BLN, hLN⟩ := frege_taut3 _ sch_cond_lit_neg
  obtain ⟨nCI, BCI, hCI⟩ := frege_taut3 _ sch_cond_iff_to_imp
  obtain ⟨nB1, BB1, hB1⟩ := frege_taut3 _ sch_star_b1_true
  obtain ⟨nB2, BB2, hB2⟩ := frege_taut3 _ sch_star_b2_true
  obtain ⟨nS1, BS1, hS1⟩ := frege_taut5 _ sch_star_of_b1
  obtain ⟨nS2, BS2, hS2⟩ := frege_taut5 _ sch_star_of_b2
  obtain ⟨nCU, BCU, hCU⟩ := frege_taut3 _ sch_cond_def_u
  obtain ⟨nCO, BCO, hCO⟩ := frege_taut3 _ sch_cond_def_nO
  obtain ⟨nCF, BCF, hCF⟩ := frege_taut3 _ sch_cond_from_u_nO
  let k0 := 16 * (nLP + nLN + nCI + nB1 + nB2 + nS1 + nS2 + nCU + nCO + nCF + 20)
  let B0 := 80 * (BLP + BLN + BCI + BB1 + BB2 + BS1 + BS2 + BCU + BCO + BCF + 20)
  refine ⟨k0, B0, fun {pfx0 pfx1 φ₀ L₁ φ C u} Eact Ubound hφ₀ hL₁ hext0 hEact huU => ?_⟩
  intro S ψ χ₀ Ds M
  have hM1 : 1 ≤ M := by omega
  have hD_len : ∀ D ∈ φ, D.length ≤ cnfSize φ := fun D hD => clause_length_le_cnfSize hD
  have hDs_sub : ∀ D ∈ Ds, D ∈ φ ∧ D ∈ χ₀ ∧ u.negate ∈ D := fun D hD => by
    have := List.mem_filter.1 hD
    have h2 := of_decide_eq_true this.2
    exact ⟨this.1, h2.1, h2.2⟩
  have hDs_len : Ds.length ≤ cnfSize φ := (List.length_filter_le _ _).trans (length_le_cnfSize φ)
  have hS_sub_E : ∀ x ∈ S, x ∈ pfx1.existVars ∧ u.1 ∈ pfx1.deps x := fun x hx =>
    ⟨hEact (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  have hT_sub_S : ∀ x ∈ S, outerUnivSetIn pfx1 Eact u.1 ⊆ pfx1.deps x := fun x hx w hw =>
    (Finset.mem_filter.1 hw).2.2 x hx
  -- Helper: from `cond → (a ↔ b)` in `L`, derive `cond → (litToProp (a, pol) → litToProp (b,
  -- pol))`.
  have hderive_cond_lits : ∀ {pfx : DQBFPrefix ℕ} {L : List (Proposition ℕ)}
      (g : Proposition ℕ) (a b : ℕ),
      .imp g (propIff (.atom a) (.atom b)) ∈ L →
      propVars g ⊆ pfx.allVars → a ∈ pfx.allVars → b ∈ pfx.allVars → propSize g ≤ 4 →
      ∃ L', IndExtGrows pfx0 φ₀ pfx L pfx L' (2 * nCI + nLN + 8) (20 * (BCI + BLN + 8)) ∧
        ∀ pol : Bool, Proposition.imp g (.imp (litToProp (a, pol)) (litToProp (b, pol))) ∈ L' := by
    intro pfx L g a b hmem hgv ha hb hgsz
    have hIff_v : propVars (.imp g (propIff (.atom a) (.atom b))) ⊆ pfx.allVars := fun w hw => by
      simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
        Finset.mem_singleton] at hw
      rcases hw with hg | (rfl | rfl) | (rfl | rfl)
      · exact hgv hg
      · exact ha
      · exact hb
      · exact hb
      · exact ha
    have hhyp : FregeBounded [.imp g (propIff (.atom a) (.atom b))]
        (.imp g (propIff (.atom a) (.atom b))) 1 12 :=
      (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
        (by simp only [propSize_imp, propSize_propIff, propSize_atom]; omega)
    have hFp : FregeBounded [.imp g (propIff (.atom a) (.atom b))]
        (.imp g (.imp (.atom a) (.atom b))) (nCI + 2) (12 * (BCI + 4)) := by
      have hs := hCI [.imp g (propIff (.atom a) (.atom b))] g (.atom a) (.atom b)
      change FregeBounded _ (.imp (.imp g (propIff (.atom a) (.atom b)))
        (.imp g (.imp (.atom a) (.atom b)))) _ _ at hs
      have hB' : max (propSize g) (max (propSize (.atom a)) (propSize (.atom b))) * BCI ≤
          4 * BCI := Nat.mul_le_mul_right BCI (by simp only [propSize_atom]; omega)
      refine (hs.mp hhyp).mono (fun _ h => h) (by omega) ?_
      refine max_le (max_le (hB'.trans (by omega)) (by omega)) ?_
      simp only [propSize_imp, propSize_atom]; omega
    have hFn : FregeBounded [.imp g (propIff (.atom a) (.atom b))]
        (.imp g (.imp (Proposition.neg (.atom a)) (Proposition.neg (.atom b))))
        (nLN + nCI + 4) (12 * (BLN + BCI + 4)) := by
      have h1 := hLN [.imp g (propIff (.atom a) (.atom b))] g (.atom a) (.atom b)
      change FregeBounded _ (.imp (.imp g (propIff (.atom a) (.atom b)))
        (.imp g (propIff (Proposition.neg (.atom a)) (Proposition.neg (.atom b))))) _ _ at h1
      have h2 := hCI [.imp g (propIff (.atom a) (.atom b))] g
        (Proposition.neg (.atom a)) (Proposition.neg (.atom b))
      change FregeBounded _ (.imp (.imp g (propIff (Proposition.neg (.atom a))
          (Proposition.neg (.atom b))))
        (.imp g (.imp (Proposition.neg (.atom a)) (Proposition.neg (.atom b))))) _ _ at h2
      have hB1' : max (propSize g) (max (propSize (.atom a)) (propSize (.atom b))) * BLN ≤
          4 * BLN := Nat.mul_le_mul_right BLN (by simp only [propSize_atom]; omega)
      have hB2' : max (propSize g) (max (propSize (Proposition.neg (.atom a)))
          (propSize (Proposition.neg (.atom b)))) * BCI ≤ 4 * BCI :=
        Nat.mul_le_mul_right BCI (by simp only [propSize_imp, propSize_atom, propSize_bot]; omega)
      refine (h2.mp (h1.mp hhyp)).mono (fun _ h => h) (by omega) ?_
      refine max_le (max_le (hB2'.trans (by omega))
        (max_le (max_le (hB1'.trans (by omega)) (by omega)) ?_)) ?_
      · simp only [propSize_imp, propSize_propIff, propSize_atom, propSize_bot]; omega
      · simp only [propSize_imp, propSize_atom, propSize_bot]; omega
    obtain ⟨L1, hg1, hmp⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx)
      (L₁ := L) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hmem)
      (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hIff_v)
      (fun w hw => by
        simp only [propVars_imp, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
        rcases hw with h | rfl | rfl
        · exact hgv h
        · exact ha
        · exact hb) hFp
    obtain ⟨L2, hg2, hmn⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx)
      (L₁ := L1) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hg1.subset hmem)
      (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hIff_v)
      (fun w hw => by
        simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
          Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
        rcases hw with h | rfl | rfl
        · exact hgv h
        · exact ha
        · exact hb) hFn
    refine ⟨L2, (hg1.trans hg2).mono (by omega) (by omega), fun pol => ?_⟩
    cases pol
    · simpa [litToProp_false] using hmn
    · simpa [litToProp_true] using hg2.subset hmp
  -- Part A: allocate `nuVar x` and `uVar x` for all `x ∈ S`.
  have halloc_nu : ∀ (xs : List ℕ), (∀ x ∈ xs, x ∈ S) →
      ∃ (pfxA : DQBFPrefix ℕ) (LA : List (Proposition ℕ)) (nuVar uVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfxA LA ((4 * nCI + 2 * nLN + 2 * nLP + 24) * xs.length)
          (20 * (BLP + BLN + BCI + 12)) ∧
        pfxA.univVars = pfx1.univVars ∧
        (∀ x ∈ xs, nuVar x ∈ pfxA.existVars ∧ uVar x ∈ pfxA.existVars ∧
          pfxA.deps (nuVar x) = pfx1.deps x \ {u.1} ∧
          pfxA.deps (uVar x) = pfx1.deps x \ {u.1} ∧
          (∀ b : Bool,
            Proposition.imp (litToProp u.negate)
              (.imp (litToProp (x, b)) (litToProp (nuVar x, b))) ∈ LA ∧
            Proposition.imp (litToProp u)
              (.imp (litToProp (x, b)) (litToProp (uVar x, b))) ∈ LA)) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨pfx1, L₁, fun _ => 0, fun _ => 0, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons x rest ih =>
      intro hxs
      obtain ⟨pfxA, LA, nuVar, uVar, hgA, hUA, hrec⟩ :=
        ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hxS : x ∈ S := hxs x List.mem_cons_self
      have hxE1 : x ∈ pfx1.existVars := (hS_sub_E x hxS).1
      have hxEA : x ∈ pfxA.existVars := hgA.1.2.1 hxE1
      have huUA : u.1 ∈ pfxA.univVars := hUA ▸ huU
      have hLAv : VarsInPrefix pfxA LA := hgA.varsInPrefix hL₁
      have hextA : pfx0.Extends pfxA := hext0.trans hgA.1
      -- Allocate `v_nu` (`u.negate → (v_nu ↔ x)`).
      obtain ⟨pfxB, v_nu, hgB, _, hvnuE, hUB, hvnuD⟩ := IndExtGrows.addIndExtAndFresh
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxA) (L₁ := LA) (α := [u.negate]) (Y := [(x, true)])
        hφ₀ hLAv hextA
        (fun l hl => by rw [List.mem_singleton.1 hl]; simpa [Std.Sat.Literal.negate] using huUA)
        (fun y hy => by rw [List.mem_singleton.1 hy]; exact Finset.mem_union_right _ hxEA)
      have hvnuD_eq : pfxB.deps v_nu = pfx1.deps x \ {u.1} := by
        rw [hvnuD, ← hgA.1.2.2 x hxE1]; ext w
        simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps, pfxA.depSet_exist hxEA,
          Std.Sat.Literal.negate]
      -- Derive `litToProp u.negate → (x ↔ v_nu)` then both polarities.
      set defNu := indExtAndFormula [u.negate] v_nu [(x, true)]
      have hdefNu_eq : defNu = Proposition.imp (.and (litToProp u.negate) Proposition.verum)
          (propIff (.atom v_nu) (.and (.atom x) Proposition.verum)) := by
        simp [defNu, indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]
      have hFnu : FregeBounded [defNu]
          (.imp (litToProp u.negate) (propIff (.atom x) (.atom v_nu)))
          (nLP + 2) (16 * (BLP + 4)) := by
        have hs := hLP [defNu] (litToProp u.negate) (.atom v_nu) (.atom x)
        change FregeBounded [defNu] (.imp
          (.imp (.and (litToProp u.negate) Proposition.verum)
            (propIff (.atom v_nu) (.and (.atom x) Proposition.verum)))
          (.imp (litToProp u.negate) (propIff (.atom x) (.atom v_nu)))) _ _ at hs
        rw [← hdefNu_eq] at hs
        have h1 := propSize_litToProp_le u.negate
        have hhyp : FregeBounded [defNu] defNu 1 40 :=
          (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
            ((propSize_indExtAndFormula_le [u.negate] v_nu [(x, true)]).trans (by simp))
        have hB' : max (propSize (litToProp u.negate))
            (max (propSize (.atom v_nu)) (propSize (.atom x))) * BLP ≤ 4 * BLP :=
          Nat.mul_le_mul_right BLP (by simp only [propSize_atom]; omega)
        refine (hs.mp hhyp).mono (fun _ h => h) (by omega) ?_
        refine max_le (max_le (hB'.trans (by omega)) (by omega)) ?_
        simp only [propSize_imp, propSize_propIff, propSize_atom]; omega
      have hLBv := (hgA.trans hgB).varsInPrefix hL₁
      have huNv : propVars (litToProp u.negate) ⊆ pfxB.allVars := fun w hw => by
        simp only [propVars_litToProp, Finset.mem_singleton] at hw
        exact hw ▸ Finset.mem_union_left _ (hUB ▸ huUA)
      have hnu_iff_v : propVars (.imp (litToProp u.negate) (propIff (.atom x) (.atom v_nu))) ⊆
          pfxB.allVars := fun w hw => by
        simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with h | (rfl | rfl) | (rfl | rfl)
        · exact huNv h
        · exact Finset.mem_union_right _ (hgB.1.2.1 hxEA)
        · exact Finset.mem_union_right _ hvnuE
        · exact Finset.mem_union_right _ hvnuE
        · exact Finset.mem_union_right _ (hgB.1.2.1 hxEA)
      obtain ⟨LB1, hgB1, hnuIff⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxB) (L₁ := defNu :: LA)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLBv defNu List.mem_cons_self)
        hnu_iff_v hFnu
      obtain ⟨LB2, hgB2, hnuLits⟩ := hderive_cond_lits (litToProp u.negate) x v_nu hnuIff huNv
        (Finset.mem_union_right _ (hgB.1.2.1 hxEA)) (Finset.mem_union_right _ hvnuE)
        ((propSize_litToProp_le _).trans (by omega))
      -- Allocate `v_u` (`u → (v_u ↔ x)`).
      have hgAB2 := (hgA.trans hgB).trans (hgB1.trans hgB2)
      have hLB2v := hgAB2.varsInPrefix hL₁
      have hextB : pfx0.Extends pfxB := hext0.trans hgAB2.1
      have hxEB : x ∈ pfxB.existVars := hgB.1.2.1 hxEA
      have huUB : u.1 ∈ pfxB.univVars := hUB ▸ huUA
      obtain ⟨pfxC, v_u, hgC, _, hvuE, hUC, hvuD⟩ := IndExtGrows.addIndExtAndFresh
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxB) (L₁ := LB2) (α := [u]) (Y := [(x, true)])
        hφ₀ hLB2v hextB
        (fun l hl => by rw [List.mem_singleton.1 hl]; exact huUB)
        (fun y hy => by rw [List.mem_singleton.1 hy]; exact Finset.mem_union_right _ hxEB)
      have hvuD_eq : pfxC.deps v_u = pfx1.deps x \ {u.1} := by
        rw [hvuD, ← hgAB2.1.2.2 x hxE1]; ext w
        simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps, pfxB.depSet_exist hxEB]
      set defU := indExtAndFormula [u] v_u [(x, true)]
      have hdefU_eq : defU = Proposition.imp (.and (litToProp u) Proposition.verum)
          (propIff (.atom v_u) (.and (.atom x) Proposition.verum)) := by
        simp [defU, indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]
      have hFu : FregeBounded [defU]
          (.imp (litToProp u) (propIff (.atom x) (.atom v_u))) (nLP + 2) (16 * (BLP + 4)) := by
        have hs := hLP [defU] (litToProp u) (.atom v_u) (.atom x)
        change FregeBounded [defU] (.imp
          (.imp (.and (litToProp u) Proposition.verum)
            (propIff (.atom v_u) (.and (.atom x) Proposition.verum)))
          (.imp (litToProp u) (propIff (.atom x) (.atom v_u)))) _ _ at hs
        rw [← hdefU_eq] at hs
        have h1 := propSize_litToProp_le u
        have hhyp : FregeBounded [defU] defU 1 40 :=
          (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
            ((propSize_indExtAndFormula_le [u] v_u [(x, true)]).trans (by simp))
        have hB' : max (propSize (litToProp u))
            (max (propSize (.atom v_u)) (propSize (.atom x))) * BLP ≤ 4 * BLP :=
          Nat.mul_le_mul_right BLP (by simp only [propSize_atom]; omega)
        refine (hs.mp hhyp).mono (fun _ h => h) (by omega) ?_
        refine max_le (max_le (hB'.trans (by omega)) (by omega)) ?_
        simp only [propSize_imp, propSize_propIff, propSize_atom]; omega
      have hLCv := (hgAB2.trans hgC).varsInPrefix hL₁
      have huPv : propVars (litToProp u) ⊆ pfxC.allVars := fun w hw => by
        simp only [propVars_litToProp, Finset.mem_singleton] at hw
        exact hw ▸ Finset.mem_union_left _ (hUC ▸ huUB)
      have hu_iff_v : propVars (.imp (litToProp u) (propIff (.atom x) (.atom v_u))) ⊆
          pfxC.allVars := fun w hw => by
        simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with h | (rfl | rfl) | (rfl | rfl)
        · exact huPv h
        · exact Finset.mem_union_right _ (hgC.1.2.1 hxEB)
        · exact Finset.mem_union_right _ hvuE
        · exact Finset.mem_union_right _ hvuE
        · exact Finset.mem_union_right _ (hgC.1.2.1 hxEB)
      obtain ⟨LC1, hgC1, huIff⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := defU :: LB2)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLCv defU List.mem_cons_self)
        hu_iff_v hFu
      obtain ⟨LC2, hgC2, huLits⟩ := hderive_cond_lits (litToProp u) x v_u huIff huPv
        (Finset.mem_union_right _ (hgC.1.2.1 hxEB)) (Finset.mem_union_right _ hvuE)
        ((propSize_litToProp_le _).trans (by omega))
      have hstep := ((hgB.trans (hgB1.trans hgB2)).trans (hgC.trans (hgC1.trans hgC2)))
      refine ⟨pfxC, LC2, Function.update nuVar x v_nu, Function.update uVar x v_u,
        (hgA.trans hstep).mono
          (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)
          (by simp only [List.length_singleton]; repeat' apply max_le
              all_goals omega),
        (hUC.trans (hUB.trans hUA)), fun y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx
        simp only [Function.update_self]
        refine ⟨hgC.1.2.1 hvnuE, hvuE, (hgC.1.2.2 _ hvnuE).trans hvnuD_eq, hvuD_eq, fun b =>
          ⟨(hgC.trans (hgC1.trans hgC2)).subset (hnuLits b), huLits b⟩⟩
      · have hyr : y ∈ rest := (List.mem_cons.1 hy).resolve_left hyx
        obtain ⟨h1, h2, h3, h4, h5⟩ := hrec y hyr
        simp only [Function.update_of_ne hyx]
        exact ⟨hstep.1.2.1 h1, hstep.1.2.1 h2, (hstep.1.2.2 _ h1).trans h3,
          (hstep.1.2.2 _ h2).trans h4, fun b =>
            ⟨hstep.subset (h5 b).1, hstep.subset (h5 b).2⟩⟩
  obtain ⟨pfxA, LA, nuVar, uVar, hgA, hUA, hnu_u⟩ := halloc_nu S.toList fun x hx =>
    Finset.mem_toList.1 hx
  have hS_len : S.toList.length ≤ M := by
    rw [Finset.length_toList]
    have : S.card ≤ Eact.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- Part B: allocate `oVar D` for each `D ∈ Ds`, then `noO ↔ ⋀ oVar D`, then `cond ↔ u ∧ ¬noO`.
  have halloc_o : ∀ (ds : List (Clause ℕ)), (∀ D ∈ ds, D ∈ φ) →
      ∃ (pfxO : DQBFPrefix ℕ) (LO : List (Proposition ℕ)) (oVar : Clause ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfxA LA pfxO LO ds.length (10 * (M + 2)) ∧
        pfxO.univVars = pfx1.univVars ∧
        (∀ D ∈ ds, oVar D ∈ pfxO.existVars ∧
          pfxO.deps (oVar D) ⊆ outerUnivSetIn pfx1 Eact u.1 ∧
          indExtOrFormula [] (oVar D) (outerClauseDQBFUnivIn pfx1 Eact u D) ∈ LO) := by
    intro ds
    induction ds with
    | nil =>
      intro _
      exact ⟨pfxA, LA, fun _ => 0, IndExtGrows.refl.mono (by simp) (by omega), hUA,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons D rest ih =>
      intro hds
      obtain ⟨pfxO, LO, oVar, hgO, hUO, hrec⟩ := ih fun E hE => hds E (List.mem_cons_of_mem _ hE)
      have hDφ : D ∈ φ := hds D List.mem_cons_self
      have hgAO := hgA.trans hgO
      have hextO : pfx0.Extends pfxO := hext0.trans hgAO.1
      have hLOv : VarsInPrefix pfxO LO := hgAO.varsInPrefix hL₁
      have hallO : pfx1.allVars ⊆ pfxO.allVars := Finset.union_subset_union hgAO.1.1 hgAO.1.2.1
      let OD := outerClauseDQBFUnivIn pfx1 Eact u D
      have hOD_Y : ∀ y ∈ OD, y.1 ∈ pfxO.allVars := fun y hy =>
        hallO (outerClauseDQBFUnivIn_dep_subset hEact u D hy).2
      obtain ⟨pfxO', v, hgV, _, hvE, hUV, hvD⟩ := IndExtGrows.addIndExtOrFresh (pfx0 := pfx0)
        (φ := φ₀) (pfx1 := pfxO) (L₁ := LO) (α := []) (Y := OD) hφ₀ hLOv hextO (by simp) hOD_Y
      have hvD_sub : pfxO'.deps v ⊆ outerUnivSetIn pfx1 Eact u.1 := by
        rw [hvD]; intro w hw
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps] at hw
        obtain ⟨r, hrOD, hwr⟩ := hw
        have h1 := outerClauseDQBFUnivIn_dep_subset hEact u D hrOD
        have hdeq : pfxO.depSet r.1 = pfx1.depSet r.1 := by
          rcases Finset.mem_union.1 h1.2 with hU | hE
          · rw [pfx1.depSet_univ hU, pfxO.depSet_univ (hgAO.1.1 hU)]
          · rw [pfx1.depSet_exist hE, pfxO.depSet_exist (hgAO.1.2.1 hE), hgAO.1.2.2 r.1 hE]
        rw [hdeq] at hwr
        exact h1.1 hwr
      have hOD_len : OD.length ≤ cnfSize φ := (List.length_filter_le _ _).trans (hD_len D hDφ)
      refine ⟨pfxO', indExtOrFormula [] v OD :: LO, Function.update oVar D v,
        (hgO.trans hgV).mono (by simp) (max_le le_rfl (by simp; omega)),
        hUV.trans hUO, fun E hE => ?_⟩
      by_cases hED : E = D
      · subst hED; simp only [Function.update_self]; exact ⟨hvE, hvD_sub, List.mem_cons_self⟩
      · have hEr : E ∈ rest := (List.mem_cons.1 hE).resolve_left hED
        obtain ⟨hE1, hE2, hE3⟩ := hrec E hEr
        simp only [Function.update_of_ne hED]
        exact ⟨hgV.1.2.1 hE1, by rw [hgV.1.2.2 _ hE1]; exact hE2, List.mem_cons_of_mem _ hE3⟩
  obtain ⟨pfxO, LO, oVar, hgO, hUO, hoVar⟩ := halloc_o Ds fun D hD => (hDs_sub D hD).1
  have hgAO := hgA.trans hgO
  have hLOv := hgAO.varsInPrefix hL₁
  have hextO := hext0.trans hgAO.1
  let noOY : List (Literal ℕ) := Ds.map (fun D => (oVar D, true))
  obtain ⟨pfxN, noO, hgN, _, hnoOE, hUN, hnoOD⟩ := IndExtGrows.addIndExtAndFresh (pfx0 := pfx0)
    (φ := φ₀) (pfx1 := pfxO) (L₁ := LO) (α := []) (Y := noOY) hφ₀ hLOv hextO (by simp)
    (fun y hy => by
      obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hy; exact Finset.mem_union_right _ (hoVar D hD).1)
  have hnoOD_sub : pfxN.deps noO ⊆ outerUnivSetIn pfx1 Eact u.1 := by
    rw [hnoOD]; intro w hw
    simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
      DQBFPrefix.mem_litListDeps] at hw
    obtain ⟨r, hr, hwr⟩ := hw
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hr
    rw [pfxO.depSet_exist (hoVar D hD).1] at hwr
    exact (hoVar D hD).2.1 hwr
  set LN := indExtAndFormula [] noO noOY :: LO
  have hgAN := hgAO.trans hgN
  have hLNv := hgAN.varsInPrefix hL₁
  have hextN := hext0.trans hgAN.1
  have huUN : u.1 ∈ pfxN.univVars := (hUN.trans hUO) ▸ huU
  obtain ⟨pfxC, cond, hgC, _, hcondE, hUC, hcondD⟩ := IndExtGrows.addIndExtAndFresh (pfx0 := pfx0)
    (φ := φ₀) (pfx1 := pfxN) (L₁ := LN) (α := []) (Y := [u, (noO, false)]) hφ₀ hLNv hextN (by simp)
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_union_left _ huUN
      · exact Finset.mem_union_right _ hnoOE)
  have hcondD_sub : pfxC.deps cond ⊆ insert u.1 (outerUnivSetIn pfx1 Eact u.1) := by
    rw [hcondD]; intro w hw
    simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
      DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain ⟨r, rfl | rfl, hwr⟩ := hw
    · rw [pfxN.depSet_univ huUN, Finset.mem_singleton] at hwr
      exact Finset.mem_insert.2 (Or.inl hwr)
    · rw [pfxN.depSet_exist hnoOE] at hwr
      exact Finset.mem_insert.2 (Or.inr (hnoOD_sub hwr))
  -- Derive `cond → u`, `cond → ¬noO`, `u → (¬noO → cond)`.
  set defCond := indExtAndFormula [] cond [u, (noO, false)]
  have hdefCond_eq : defCond = Proposition.imp Proposition.verum
      (propIff (.atom cond)
        (.and (litToProp u) (.and (Proposition.neg (.atom noO)) Proposition.verum))) := by
    simp [defCond, indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_false]
  have hdefCond_sz : propSize defCond ≤ 40 :=
    (propSize_indExtAndFormula_le [] cond [u, (noO, false)]).trans (by simp)
  have hgAC := hgAN.trans hgC
  have hLCv := hgAC.varsInPrefix hL₁
  have hhypC : FregeBounded [defCond] defCond 1 40 :=
    (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl hdefCond_sz
  have hszu := propSize_litToProp_le u
  have hFcu : FregeBounded [defCond] (.imp (.atom cond) (litToProp u))
      (nCU + 2) (40 * (BCU + 4)) := by
    have hs := hCU [defCond] (.atom cond) (litToProp u) (.atom noO)
    change FregeBounded [defCond] (.imp (.imp Proposition.verum (propIff (.atom cond)
      (.and (litToProp u) (.and (Proposition.neg (.atom noO)) Proposition.verum))))
      (.imp (.atom cond) (litToProp u))) _ _ at hs
    rw [← hdefCond_eq] at hs
    have hB' : max (propSize (.atom cond))
        (max (propSize (litToProp u)) (propSize (.atom noO))) * BCU ≤ 4 * BCU :=
      Nat.mul_le_mul_right BCU (by simp only [propSize_atom]; omega)
    refine (hs.mp hhypC).mono (fun _ h => h) (by omega) ?_
    refine max_le (max_le (hB'.trans (by omega)) (by omega)) ?_
    simp only [propSize_imp, propSize_atom]; omega
  have hFco : FregeBounded [defCond] (.imp (.atom cond) (Proposition.neg (.atom noO)))
      (nCO + 2) (40 * (BCO + 4)) := by
    have hs := hCO [defCond] (.atom cond) (litToProp u) (.atom noO)
    change FregeBounded [defCond] (.imp (.imp Proposition.verum (propIff (.atom cond)
      (.and (litToProp u) (.and (Proposition.neg (.atom noO)) Proposition.verum))))
      (.imp (.atom cond) (Proposition.neg (.atom noO)))) _ _ at hs
    rw [← hdefCond_eq] at hs
    have hB' : max (propSize (.atom cond))
        (max (propSize (litToProp u)) (propSize (.atom noO))) * BCO ≤ 4 * BCO :=
      Nat.mul_le_mul_right BCO (by simp only [propSize_atom]; omega)
    refine (hs.mp hhypC).mono (fun _ h => h) (by omega) ?_
    refine max_le (max_le (hB'.trans (by omega)) (by omega)) ?_
    simp only [propSize_imp, propSize_atom, propSize_bot]; omega
  have hFcf : FregeBounded [defCond]
      (.imp (litToProp u) (.imp (Proposition.neg (.atom noO)) (.atom cond)))
      (nCF + 2) (40 * (BCF + 4)) := by
    have hs := hCF [defCond] (.atom cond) (litToProp u) (.atom noO)
    change FregeBounded [defCond] (.imp (.imp Proposition.verum (propIff (.atom cond)
      (.and (litToProp u) (.and (Proposition.neg (.atom noO)) Proposition.verum))))
      (.imp (litToProp u) (.imp (Proposition.neg (.atom noO)) (.atom cond)))) _ _ at hs
    rw [← hdefCond_eq] at hs
    have hB' : max (propSize (.atom cond))
        (max (propSize (litToProp u)) (propSize (.atom noO))) * BCF ≤ 4 * BCF :=
      Nat.mul_le_mul_right BCF (by simp only [propSize_atom]; omega)
    refine (hs.mp hhypC).mono (fun _ h => h) (by omega) ?_
    refine max_le (max_le (hB'.trans (by omega)) (by omega)) ?_
    simp only [propSize_imp, propSize_atom, propSize_bot]; omega
  have hcondAll : cond ∈ pfxC.allVars := Finset.mem_union_right _ hcondE
  have hnoOAll : noO ∈ pfxC.allVars := Finset.mem_union_right _ (hgC.1.2.1 hnoOE)
  have huAllC : u.1 ∈ pfxC.allVars := Finset.mem_union_left _ (hUC ▸ huUN)
  obtain ⟨LC1, hgC1, hcond_u⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfxC) (L₁ := defCond :: LN)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLCv defCond List.mem_cons_self)
    (fun w hw => by
      simp only [propVars_imp, propVars_atom, propVars_litToProp, Finset.mem_union,
        Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption) hFcu
  obtain ⟨LC2, hgC2, hcond_nO⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfxC) (L₁ := LC1)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hgC1.subset List.mem_cons_self)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLCv defCond List.mem_cons_self)
    (fun w hw => by
      simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
      rcases hw with rfl | rfl <;> assumption) hFco
  obtain ⟨LC3, hgC3, hu_nO_cond⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfxC) (L₁ := LC2)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ]; exact hgC2.subset (hgC1.subset List.mem_cons_self))
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLCv defCond List.mem_cons_self)
    (fun w hw => by
      simp only [propVars_imp, propVars_atom, propVars_bot, propVars_litToProp, Finset.mem_union,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> assumption) hFcf
  have hgAC3 := hgAC.trans ((hgC1.trans hgC2).trans hgC3)
  have hUC3 : pfxC.univVars = pfx1.univVars := hUC.trans (hUN.trans hUO)
  -- Part C: allocate `starVar x` for every `x ∈ S`.
  have halloc_star : ∀ (xs : List ℕ), (∀ x ∈ xs, x ∈ S) →
      ∃ (pfxS : DQBFPrefix ℕ) (LS : List (Proposition ℕ)) (starVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfxC LC3 pfxS LS
            ((nB1 + nB2 + nS1 + nS2 + 4 * nCI + 2 * nLN + 40) * xs.length)
            (40 * (BB1 + BB2 + BS1 + BS2 + BCI + BLN + 12)) ∧
        pfxS.univVars = pfx1.univVars ∧
        (∀ x ∈ xs, starVar x ∈ pfxS.existVars ∧ pfxS.deps (starVar x) ⊆ pfx1.deps x ∧
          ∀ b : Bool,
            Proposition.imp (Proposition.neg (.atom cond))
              (.imp (litToProp (nuVar x, b)) (litToProp (starVar x, b))) ∈ LS ∧
            Proposition.imp (.atom cond)
              (.imp (litToProp (uVar x, b)) (litToProp (starVar x, b))) ∈ LS) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨pfxC, LC3, fun _ => 0, IndExtGrows.refl.mono (by simp) (by omega), hUC3,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons x rest ih =>
      intro hxs
      obtain ⟨pfxS, LS, starVar, hgS, hUS, hrec⟩ :=
        ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hxS : x ∈ S := hxs x List.mem_cons_self
      have hxs1 := hnu_u x (Finset.mem_toList.2 hxS)
      have hgCS := (hgO.trans (hgN.trans (hgC.trans ((hgC1.trans hgC2).trans hgC3)))).trans hgS
      have hnuE_S : nuVar x ∈ pfxS.existVars := hgCS.1.2.1 hxs1.1
      have huE_S : uVar x ∈ pfxS.existVars := hgCS.1.2.1 hxs1.2.1
      have hcondE_S : cond ∈ pfxS.existVars := hgS.1.2.1 hcondE
      have hnuD_S : pfxS.deps (nuVar x) ⊆ pfx1.deps x := by
        rw [hgCS.1.2.2 _ hxs1.1, hxs1.2.2.1]; exact Finset.sdiff_subset
      have huD_S : pfxS.deps (uVar x) ⊆ pfx1.deps x := by
        rw [hgCS.1.2.2 _ hxs1.2.1, hxs1.2.2.2.1]; exact Finset.sdiff_subset
      have hcondD_S : pfxS.deps cond ⊆ pfx1.deps x := by
        rw [hgS.1.2.2 _ hcondE]
        refine hcondD_sub.trans ?_
        exact Finset.insert_subset (hS_sub_E x hxS).2 (hT_sub_S x hxS)
      have hLSv := (hgAC3.trans hgS).varsInPrefix hL₁
      have hextS := hext0.trans (hgAC3.trans hgS).1
      -- `b1 ↔ cond ∨ nuVar x`
      obtain ⟨pfx1', b1, hgb1, _, hb1E, hUb1, hb1D⟩ := IndExtGrows.addIndExtOrFresh (pfx0 := pfx0)
        (φ := φ₀) (pfx1 := pfxS) (L₁ := LS) (α := []) (Y := [(cond, true), (nuVar x, true)])
        hφ₀ hLSv hextS (by simp) (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_union_right _ hcondE_S
          · exact Finset.mem_union_right _ hnuE_S)
      have hb1D_sub : pfx1'.deps b1 ⊆ pfx1.deps x := by
        rw [hb1D]; intro w hw
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false] at hw
        obtain ⟨r, rfl | rfl, hwr⟩ := hw
        · rw [pfxS.depSet_exist hcondE_S] at hwr; exact hcondD_S hwr
        · rw [pfxS.depSet_exist hnuE_S] at hwr; exact hnuD_S hwr
      -- `b2 ↔ ¬cond ∨ uVar x`
      have hL1'v := hgb1.varsInPrefix hLSv
      have hext1' := hextS.trans hgb1.1
      obtain ⟨pfx2', b2, hgb2, _, hb2E, hUb2, hb2D⟩ := IndExtGrows.addIndExtOrFresh (pfx0 := pfx0)
        (φ := φ₀) (pfx1 := pfx1') (L₁ :=
          indExtOrFormula [] b1 [(cond, true), (nuVar x, true)] :: LS)
        (α := []) (Y := [(cond, false), (uVar x, true)]) hφ₀ hL1'v hext1' (by simp) (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_union_right _ (hgb1.1.2.1 hcondE_S)
          · exact Finset.mem_union_right _ (hgb1.1.2.1 huE_S))
      have hb2D_sub : pfx2'.deps b2 ⊆ pfx1.deps x := by
        rw [hb2D]; intro w hw
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false] at hw
        obtain ⟨r, rfl | rfl, hwr⟩ := hw
        · rw [pfx1'.depSet_exist (hgb1.1.2.1 hcondE_S), hgb1.1.2.2 _ hcondE_S] at hwr
          exact hcondD_S hwr
        · rw [pfx1'.depSet_exist (hgb1.1.2.1 huE_S), hgb1.1.2.2 _ huE_S] at hwr
          exact huD_S hwr
      -- `xs' ↔ b1 ∧ b2`
      have hL2'v := hgb2.varsInPrefix hL1'v
      have hext2' := hext1'.trans hgb2.1
      set d1 := indExtOrFormula [] b1 [(cond, true), (nuVar x, true)]
      set d2 := indExtOrFormula [] b2 [(cond, false), (uVar x, true)]
      obtain ⟨pfx3', xs', hgxs, _, hxsE, hUxs, hxsD⟩ := IndExtGrows.addIndExtAndFresh
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx2') (L₁ := d2 :: d1 :: LS)
        (α := []) (Y := [(b1, true), (b2, true)]) hφ₀ hL2'v hext2' (by simp) (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_union_right _ (hgb2.1.2.1 hb1E)
          · exact Finset.mem_union_right _ hb2E)
      have hxsD_sub : pfx3'.deps xs' ⊆ pfx1.deps x := by
        rw [hxsD]; intro w hw
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false] at hw
        obtain ⟨r, rfl | rfl, hwr⟩ := hw
        · rw [pfx2'.depSet_exist (hgb2.1.2.1 hb1E), hgb2.1.2.2 _ hb1E] at hwr
          exact hb1D_sub hwr
        · rw [pfx2'.depSet_exist hb2E] at hwr; exact hb2D_sub hwr
      set d3 := indExtAndFormula [] xs' [(b1, true), (b2, true)]
      have hd1_eq : d1 = Proposition.imp Proposition.verum
          (propIff (.atom b1) (.or (.atom cond) (.or (.atom (nuVar x)) .falsum))) := by
        simp [d1, indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]
      have hd2_eq : d2 = Proposition.imp Proposition.verum
          (propIff (.atom b2)
            (.or (Proposition.neg (.atom cond)) (.or (.atom (uVar x)) .falsum))) := by
        simp [d2, indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true,
          litToProp_false]
      have hd3_eq : d3 = Proposition.imp Proposition.verum
          (propIff (.atom xs') (.and (.atom b1) (.and (.atom b2) Proposition.verum))) := by
        simp [d3, indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]
      let Γ := [d3, d2, d1]
      have hd1_h : FregeBounded Γ d1 1 40 :=
        (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).mono
          (fun _ h => h) le_rfl ((propSize_indExtOrFormula_le _ _ _).trans (by simp))
      have hd2_h : FregeBounded Γ d2 1 40 :=
        (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self)).mono
          (fun _ h => h) le_rfl ((propSize_indExtOrFormula_le _ _ _).trans (by simp))
      have hd3_h : FregeBounded Γ d3 1 40 :=
        (FregeBounded.hyp List.mem_cons_self).mono
          (fun _ h => h) le_rfl ((propSize_indExtAndFormula_le _ _ _).trans (by simp))
      have hszd3 : propSize d3 ≤ 40 :=
        (propSize_indExtAndFormula_le [] xs' [(b1, true), (b2, true)]).trans (by simp)
      have hFnu' : FregeBounded Γ
          (.imp (Proposition.neg (.atom cond)) (propIff (.atom (nuVar x)) (.atom xs')))
          (nB2 + nS2 + 8) (40 * (BB2 + BS2 + 4)) := by
        have ha := hB2 Γ (.atom b2) (.atom cond) (.atom (uVar x))
        change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom b2)
          (.or (Proposition.neg (.atom cond)) (.or (.atom (uVar x)) .falsum))))
          (.imp (Proposition.neg (.atom cond)) (.atom b2))) _ _ at ha
        rw [← hd2_eq] at ha
        have hb := hS2 Γ (.atom b1) (.atom cond) (.atom (nuVar x)) (.atom xs') (.atom b2) 1
          (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
        change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom b1)
            (.or (.atom cond) (.or (.atom (nuVar x)) .falsum))))
          (.imp (.imp (Proposition.neg (.atom cond)) (.atom b2))
            (.imp (.imp Proposition.verum (propIff (.atom xs')
                (.and (.atom b1) (.and (.atom b2) Proposition.verum))))
              (.imp (Proposition.neg (.atom cond)) (propIff (.atom (nuVar x)) (.atom xs'))))))
          _ _ at hb
        rw [← hd1_eq, ← hd3_eq] at hb
        refine (((hb.mp hd1_h).mp (ha.mp hd2_h)).mp hd3_h).mono (fun _ h => h) (by omega) ?_
        simp only [propSize_imp, propSize_propIff, propSize_atom, propSize_bot, max_self, one_mul]
        omega
      have hFu' : FregeBounded Γ
          (.imp (.atom cond) (propIff (.atom (uVar x)) (.atom xs')))
          (nB1 + nS1 + 8) (40 * (BB1 + BS1 + 4)) := by
        have ha := hB1 Γ (.atom b1) (.atom cond) (.atom (nuVar x))
        change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom b1)
          (.or (.atom cond) (.or (.atom (nuVar x)) .falsum))))
          (.imp (.atom cond) (.atom b1))) _ _ at ha
        rw [← hd1_eq] at ha
        have hb := hS1 Γ (.atom b2) (.atom cond) (.atom (uVar x)) (.atom xs') (.atom b1) 1
          (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
        change FregeBounded Γ (.imp (.imp Proposition.verum (propIff (.atom b2)
            (.or (Proposition.neg (.atom cond)) (.or (.atom (uVar x)) .falsum))))
          (.imp (.imp (.atom cond) (.atom b1))
            (.imp (.imp Proposition.verum (propIff (.atom xs')
                (.and (.atom b1) (.and (.atom b2) Proposition.verum))))
              (.imp (.atom cond) (propIff (.atom (uVar x)) (.atom xs'))))))
          _ _ at hb
        rw [← hd2_eq, ← hd3_eq] at hb
        refine (((hb.mp hd2_h).mp (ha.mp hd1_h)).mp hd3_h).mono (fun _ h => h) (by omega) ?_
        simp only [propSize_imp, propSize_propIff, propSize_atom, max_self, one_mul]; omega
      have hL3'v := hgxs.varsInPrefix hL2'v
      have hcondAll3 : cond ∈ pfx3'.allVars :=
        Finset.mem_union_right _ ((hgb1.1.trans (hgb2.1.trans hgxs.1)).2.1 hcondE_S)
      have hnuAll3 : nuVar x ∈ pfx3'.allVars :=
        Finset.mem_union_right _ ((hgb1.1.trans (hgb2.1.trans hgxs.1)).2.1 hnuE_S)
      have huAll3 : uVar x ∈ pfx3'.allVars :=
        Finset.mem_union_right _ ((hgb1.1.trans (hgb2.1.trans hgxs.1)).2.1 huE_S)
      have hxsAll3 : xs' ∈ pfx3'.allVars := Finset.mem_union_right _ hxsE
      have hΓ_sub : ∀ δ ∈ Γ, δ ∈ d3 :: d2 :: d1 :: LS := fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨La, hga, hnuIff'⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfx3') (L₁ := d3 :: d2 :: d1 :: LS) hΓ_sub
        (fun δ hδ => hL3'v δ (hΓ_sub δ hδ))
        (fun w hw => by
          simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, propVars_bot,
            Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
          rcases hw with rfl | (rfl | rfl) | (rfl | rfl) <;> assumption) hFnu'
      obtain ⟨Lb, hgb, huIff'⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfx3') (L₁ := La) (fun δ hδ => hga.subset (hΓ_sub δ hδ))
        (fun δ hδ => hL3'v δ (hΓ_sub δ hδ))
        (fun w hw => by
          simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom,
            Finset.mem_union, Finset.mem_singleton] at hw
          rcases hw with rfl | (rfl | rfl) | (rfl | rfl) <;> assumption) hFu'
      obtain ⟨Lc, hgc, hnuLits'⟩ := hderive_cond_lits (Proposition.neg (.atom cond))
        (nuVar x) xs' (hgb.subset hnuIff')
        (fun w hw => by
          simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
            Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
          exact hw ▸ hcondAll3)
        hnuAll3 hxsAll3 (by simp only [propSize_imp, propSize_atom, propSize_bot]; omega)
      obtain ⟨Ld, hgd, huLits'⟩ := hderive_cond_lits (.atom cond) (uVar x) xs'
        (hgc.subset huIff')
        (fun w hw => by simp only [propVars_atom, Finset.mem_singleton] at hw; exact hw ▸ hcondAll3)
        huAll3 hxsAll3 (by simp)
      have hstep := ((hgb1.trans hgb2).trans hgxs).trans ((hga.trans hgb).trans (hgc.trans hgd))
      refine ⟨pfx3', Ld, Function.update starVar x xs',
        (hgS.trans hstep).mono
          (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)
          (by simp only [List.length_nil, List.length_cons]; repeat' apply max_le
              all_goals omega),
        hUxs.trans (hUb2.trans (hUb1.trans hUS)), fun y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simp only [Function.update_self]
        exact ⟨hxsE, hxsD_sub, fun b => ⟨hgd.subset (hnuLits' b), huLits' b⟩⟩
      · have hyr : y ∈ rest := (List.mem_cons.1 hy).resolve_left hyx
        obtain ⟨h1, h2, h3⟩ := hrec y hyr
        simp only [Function.update_of_ne hyx]
        exact ⟨hstep.1.2.1 h1, by rw [hstep.1.2.2 _ h1]; exact h2,
          fun b => ⟨hstep.subset (h3 b).1, hstep.subset (h3 b).2⟩⟩
  obtain ⟨pfx2, L₂, starVar, hgS, hU2, hstar⟩ := halloc_star S.toList fun x hx =>
    Finset.mem_toList.1 hx
  have hgAll := hgAC3.trans hgS
  have hgOS := (hgO.trans (hgN.trans (hgC.trans ((hgC1.trans hgC2).trans hgC3)))).trans hgS
  refine ⟨pfx2, L₂, nuVar, uVar, starVar, oVar, noO, cond, hgAll.mono ?_ ?_, hU2,
    (hgC.trans ((hgC1.trans hgC2).trans (hgC3.trans hgS))).1.2.1 hnoOE, hgS.1.2.1 hcondE,
    fun x hx => ?_, fun D hD => ?_, ?_,
    (hgC2.trans (hgC3.trans hgS)).subset hcond_u,
    (hgC3.trans hgS).subset hcond_nO, hgS.subset hu_nO_cond⟩
  · have h1 : (4 * nCI + 2 * nLN + 2 * nLP + 24) * S.toList.length ≤
        (4 * nCI + 2 * nLN + 2 * nLP + 24) * M := Nat.mul_le_mul_left _ hS_len
    have h2 : (nB1 + nB2 + nS1 + nS2 + 4 * nCI + 2 * nLN + 40) * S.toList.length ≤
        (nB1 + nB2 + nS1 + nS2 + 4 * nCI + 2 * nLN + 40) * M := Nat.mul_le_mul_left _ hS_len
    have h3 : Ds.length ≤ 1 * M := by omega
    have h4 : (1 + 1 + (nCU + 2) + (nCO + 2) + (nCF + 2)) ≤
        (1 + 1 + (nCU + 2) + (nCO + 2) + (nCF + 2)) * M := Nat.le_mul_of_pos_right _ hM1
    have hsum : (4 * nCI + 2 * nLN + 2 * nLP + 24) + 1 +
        (1 + 1 + (nCU + 2) + (nCO + 2) + (nCF + 2)) +
        (nB1 + nB2 + nS1 + nS2 + 4 * nCI + 2 * nLN + 40) ≤ k0 := by dsimp only [k0]; omega
    have htot := Nat.mul_le_mul_right M hsum
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at htot
    omega
  · have h10M : 10 * (M + 2) ≤ B0 * M :=
      (by omega : 10 * (M + 2) ≤ 30 * M).trans (Nat.mul_le_mul_right M (by dsimp only [B0]; omega))
    have hnoOM : 10 * (([] : List (Literal ℕ)).length + noOY.length + 2) ≤ B0 * M := by
      have : 10 * (([] : List (Literal ℕ)).length + noOY.length + 2) ≤ 30 * M := by
        simp only [noOY, List.length_nil, List.length_map]; omega
      exact this.trans (Nat.mul_le_mul_right M (by dsimp only [B0]; omega))
    repeat' apply max_le
    all_goals
      first
      | exact h10M
      | exact hnoOM
      | (simp only [List.length_nil, List.length_cons]
         exact (Nat.le_mul_of_pos_right _ hM1).trans
           (Nat.mul_le_mul_right M (by dsimp only [B0]; omega)))
      | exact (Nat.le_mul_of_pos_right _ hM1).trans
          (Nat.mul_le_mul_right M (by dsimp only [B0]; omega))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hnu_u x (Finset.mem_toList.2 hx)
    obtain ⟨hs1, hs2, hs3⟩ := hstar x (Finset.mem_toList.2 hx)
    exact ⟨hgOS.1.2.1 h1, hgOS.1.2.1 h2, hs1, (hgOS.1.2.2 _ h1).trans h3,
      (hgOS.1.2.2 _ h2).trans h4, hs2, fun b =>
        ⟨hgOS.subset (h5 b).1, hgOS.subset (h5 b).2, (hs3 b).1, (hs3 b).2⟩⟩
  · obtain ⟨hD1, _, hD3⟩ := hoVar D hD
    have hgNS := (hgN.trans (hgC.trans ((hgC1.trans hgC2).trans (hgC3.trans hgS))))
    exact ⟨hgNS.1.2.1 hD1, hgNS.subset hD3⟩
  · exact (hgC.trans ((hgC1.trans hgC2).trans (hgC3.trans hgS))).subset List.mem_cons_self

/-- Given conditional literal implications
`cond → (litToProp (g₁ l.1, l.2) → litToProp (g₂ l.1, l.2))` (or `g₁ l.1 = g₂ l.1`) for every
`l ∈ K`, derive
`cond → (clauseToProp (substClauseVars g₁ K) → clauseToProp (substClauseVars g₂ K))` in `O(|K|)`
Frege steps without requiring injectivity of `g₁`. -/
theorem frege_cond_clause_subst :
    ∃ k B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (cond : Proposition W)
      (K : Clause W) (g₁ g₂ : W → W),
      (∀ l ∈ K, g₁ l.1 = g₂ l.1 ∨
        Proposition.imp cond (.imp (litToProp (g₁ l.1, l.2)) (litToProp (g₂ l.1, l.2))) ∈ Γ) →
      FregeBounded Γ
        (.imp cond (.imp (clauseToProp (substClauseVars g₁ K))
          (clauseToProp (substClauseVars g₂ K))))
        (k * (K.length + 1)) (B * (propSize cond + K.length + 1)) := by
  obtain ⟨nc, Bc, hc⟩ := frege_taut5 _ sch_cond_imp_clause_cons
  obtain ⟨nn, Bn, hn⟩ := frege_taut1 _ sch_cond_imp_nil
  obtain ⟨nr, Br, hr⟩ := frege_taut2 _ sch_cond_refl_imp
  refine ⟨nc + nn + nr + 6, 16 * (Bc + Bn + Br + 12), fun {W} Γ cond K g₁ g₂ hΓ => ?_⟩
  induction K with
  | nil =>
    simp only [substClauseVars_nil, clauseToProp_nil, List.length_nil]
    have h0 := hn Γ cond
    change FregeBounded Γ (.imp cond (.imp .falsum .falsum)) _ _ at h0
    exact h0.mono (fun _ h => h) (by omega) (by nlinarith)
  | cons l rest ih =>
    simp only [substClauseVars_cons, clauseToProp_cons, List.length_cons]
    have hrest := ih fun r hr' => hΓ r (List.mem_cons_of_mem _ hr')
    have hszl1 := propSize_litToProp_le (g₁ l.1, l.2)
    have hszl2 := propSize_litToProp_le (g₂ l.1, l.2)
    have hszR1 := propSize_clauseToProp_le (substClauseVars g₁ rest)
    have hszR2 := propSize_clauseToProp_le (substClauseVars g₂ rest)
    simp only [substClauseVars_length] at hszR1 hszR2
    have hl : FregeBounded Γ
        (.imp cond (.imp (litToProp (g₁ l.1, l.2)) (litToProp (g₂ l.1, l.2))))
        (nr + 1) ((Br + 4) * (propSize cond + 4)) := by
      rcases hΓ l List.mem_cons_self with heq | hmem
      · rw [heq]
        have h0 := hr Γ cond (litToProp (g₂ l.1, l.2))
        change FregeBounded Γ
          (.imp cond (.imp (litToProp (g₂ l.1, l.2)) (litToProp (g₂ l.1, l.2)))) _ _ at h0
        have hm : max (propSize cond) (propSize (litToProp (g₂ l.1, l.2))) ≤ propSize cond + 4 :=
          by omega
        have hBr : max (propSize cond) (propSize (litToProp (g₂ l.1, l.2))) * Br ≤
            (Br + 4) * (propSize cond + 4) := by
          calc _ ≤ (propSize cond + 4) * Br := Nat.mul_le_mul_right Br hm
            _ = Br * (propSize cond + 4) := Nat.mul_comm _ _
            _ ≤ (Br + 4) * (propSize cond + 4) := Nat.mul_le_mul_right _ (by omega)
        exact h0.mono (fun _ h => h) (by omega) hBr
      · exact (FregeBounded.hyp hmem).mono (fun _ h => h) (by omega)
          (by simp only [propSize_imp]; nlinarith)
    set M := propSize cond + 4 * rest.length + 6
    have hstep := hc Γ cond (litToProp (g₁ l.1, l.2)) (litToProp (g₂ l.1, l.2))
      (clauseToProp (substClauseVars g₁ rest)) (clauseToProp (substClauseVars g₂ rest)) M
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    change FregeBounded Γ
      (.imp (.imp cond (.imp (litToProp (g₁ l.1, l.2)) (litToProp (g₂ l.1, l.2))))
        (.imp (.imp cond (.imp (clauseToProp (substClauseVars g₁ rest))
            (clauseToProp (substClauseVars g₂ rest))))
          (.imp cond (.imp (.or (litToProp (g₁ l.1, l.2)) (clauseToProp (substClauseVars g₁ rest)))
            (.or (litToProp (g₂ l.1, l.2)) (clauseToProp (substClauseVars g₂ rest)))))))
      _ _ at hstep
    have hmp := (hstep.mp hl).mp hrest
    refine hmp.mono (fun _ h => h) (by nlinarith) ?_
    simp only [propSize_imp, propSize_or]
    dsimp only [M]
    refine max_le (max_le (max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith))
      (by nlinarith)) (by nlinarith)

/-- Unconditional variable-renaming clause implication: given
`litToProp (g₁ l.1, l.2) → litToProp (g₂ l.1, l.2)` (or `g₁ l.1 = g₂ l.1`) for every `l ∈ K`,
derive `clauseToProp (substClauseVars g₁ K) → clauseToProp (substClauseVars g₂ K)` in `O(|K|)`
Frege steps without requiring injectivity of `g₁`. -/
theorem frege_clause_subst :
    ∃ k B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (K : Clause W) (g₁ g₂ : W → W),
      (∀ l ∈ K, g₁ l.1 = g₂ l.1 ∨
        Proposition.imp (litToProp (g₁ l.1, l.2)) (litToProp (g₂ l.1, l.2)) ∈ Γ) →
      FregeBounded Γ
        (.imp (clauseToProp (substClauseVars g₁ K)) (clauseToProp (substClauseVars g₂ K)))
        (k * (K.length + 1)) (B * (K.length + 1)) := by
  obtain ⟨nc, Bc, hc⟩ := frege_taut4 _ sch_uncond_imp_clause_cons
  obtain ⟨nr, Br, hr⟩ := frege_taut1 _ sch_imp_refl_m
  refine ⟨nc + nr + 6, 12 * (Bc + Br + 12), fun {W} Γ K g₁ g₂ hΓ => ?_⟩
  induction K with
  | nil =>
    simp only [substClauseVars_nil, clauseToProp_nil, List.length_nil]
    have h0 := hr Γ .falsum
    change FregeBounded Γ (.imp .falsum .falsum) _ _ at h0
    exact h0.mono (fun _ h => h) (by omega) (by simp; nlinarith)
  | cons l rest ih =>
    simp only [substClauseVars_cons, clauseToProp_cons, List.length_cons]
    have hrest := ih fun r hr' => hΓ r (List.mem_cons_of_mem _ hr')
    have hl : FregeBounded Γ (.imp (litToProp (g₁ l.1, l.2)) (litToProp (g₂ l.1, l.2)))
        (nr + 1) (3 * Br + 10) := by
      rcases hΓ l List.mem_cons_self with heq | hmem
      · rw [heq]
        have h0 := hr Γ (litToProp (g₂ l.1, l.2))
        change FregeBounded Γ (.imp (litToProp (g₂ l.1, l.2)) (litToProp (g₂ l.1, l.2))) _ _ at h0
        have := propSize_litToProp_le (g₂ l.1, l.2)
        exact h0.mono (fun _ h => h) (by omega) (by nlinarith)
      · have := propSize_litToProp_le (g₁ l.1, l.2); have := propSize_litToProp_le (g₂ l.1, l.2)
        exact (FregeBounded.hyp hmem).mono (fun _ h => h) (by omega) (by simp; omega)
    have hszl1 := propSize_litToProp_le (g₁ l.1, l.2)
    have hszl2 := propSize_litToProp_le (g₂ l.1, l.2)
    have hszR1 := propSize_clauseToProp_le (substClauseVars g₁ rest)
    have hszR2 := propSize_clauseToProp_le (substClauseVars g₂ rest)
    simp only [substClauseVars_length] at hszR1 hszR2
    have hstep := hc Γ (litToProp (g₁ l.1, l.2)) (litToProp (g₂ l.1, l.2))
      (clauseToProp (substClauseVars g₁ rest)) (clauseToProp (substClauseVars g₂ rest))
    change FregeBounded Γ
      (.imp (.imp (litToProp (g₁ l.1, l.2)) (litToProp (g₂ l.1, l.2)))
        (.imp (.imp (clauseToProp (substClauseVars g₁ rest))
            (clauseToProp (substClauseVars g₂ rest)))
          (.imp (.or (litToProp (g₁ l.1, l.2)) (clauseToProp (substClauseVars g₁ rest)))
            (.or (litToProp (g₂ l.1, l.2)) (clauseToProp (substClauseVars g₂ rest))))))
      _ _ at hstep
    have hmp := (hstep.mp hl).mp hrest
    have hmx : max (max (propSize (litToProp (g₁ l.1, l.2))) (propSize (litToProp (g₂ l.1, l.2))))
        (max (propSize (clauseToProp (substClauseVars g₁ rest)))
          (propSize (clauseToProp (substClauseVars g₂ rest)))) ≤ 4 * rest.length + 4 :=
      max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))
    refine hmp.mono (fun _ h => h) (by nlinarith) ?_
    simp only [propSize_imp, propSize_or]
    refine max_le (max_le (max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith))
      (by nlinarith)) (by nlinarith)

end Papers.arxiv_2505_20069
