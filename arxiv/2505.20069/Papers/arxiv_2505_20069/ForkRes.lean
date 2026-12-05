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

public import Papers.arxiv_2505_20069.DQBFGrow
import Mathlib.Tactic.Linarith

/-!
# Fork Resolution and its P-Simulation by `IndExtFrege + ∀red` (Section 4.1)

This module formalizes the Fork Resolution proof system (`mainlncs.tex:986–1003`), proves its
refutational soundness under Skolem semantics, and proves **Lemma 3** (`indExtFrege_psim_forkExt`,
`mainlncs.tex:1011`) and **Corollary 2** (`indExtFrege_psim_forkRes`, `mainlncs.tex:1036`):
`IndExtFrege + ∀red` p-simulates Fork Resolution.

## Main definitions

- `Papers.arxiv_2505_20069.forkDepSet`: intersection dependency set
  `(⋃_{y ∈ C₁} D_y) ∩ (⋃_{y ∈ C₂} D_y)`.
- `Papers.arxiv_2505_20069.ForkResProof`, `Papers.arxiv_2505_20069.ForkResRefutes`.

## Main results

- `Papers.arxiv_2505_20069.forkRes_sound`: soundness of Fork Resolution.
- `Papers.arxiv_2505_20069.indExtFrege_psim_forkExt`: **Lemma 3 (`mainlncs.tex:1011`)**,
  `IndExtFrege + ∀red` p-simulates the Fork Extension rule `(F-Ext)`.
- `Papers.arxiv_2505_20069.indExtFrege_psim_forkRes`: **Corollary 2 (`mainlncs.tex:1036`)**,
  `IndExtFrege + ∀red` p-simulates Fork Resolution.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Definition and soundness of Fork Resolution (`mainlncs.tex:986–1003`) -/

/-- Dependency set of a Fork Extension variable splitting `C₁ ∪ C₂`:
`(⋃_{y ∈ C₁} D_y) ∩ (⋃_{y ∈ C₂} D_y)`. -/
def forkDepSet [DecidableEq V] (pfx : DQBFPrefix V) (C₁ C₂ : Clause V) : Finset V :=
  pfx.litListDeps C₁ ∩ pfx.litListDeps C₂

theorem forkDepSet_subset_univ [DecidableEq V] (pfx : DQBFPrefix V) (C₁ C₂ : Clause V) :
    forkDepSet pfx C₁ C₂ ⊆ pfx.univVars :=
  Finset.inter_subset_left.trans (pfx.litListDeps_subset_univ C₁)

/-- A valid derivation in **Fork Resolution** (`mainlncs.tex:986–1003`) from initial CNF DQBF
`(Π₀, φ)`, yielding extended prefix `Π` and clause sequence `π`. -/
inductive ForkResProof [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : CNF V) :
    DQBFPrefix V → List (Clause V) → Prop
  /-- Empty derivation at initial prefix `Π₀`. -/
  | nil : ForkResProof pfx0 φ pfx0 []
  /-- Matrix axiom: emit a clause `C ∈ φ`. -/
  | ax {pfx π C} : ForkResProof pfx0 φ pfx π → C ∈ φ → ForkResProof pfx0 φ pfx (C :: π)
  /-- Resolution `(Res)` on pivot `x`. -/
  | res {pfx π C₁ C₂ x} :
      ForkResProof pfx0 φ pfx π → C₁ ∈ π → C₂ ∈ π →
      (x, true) ∈ C₁ → (x, false) ∈ C₂ →
      ForkResProof pfx0 φ pfx (C₁.resolvent C₂ x :: π)
  /-- Universal reduction `(∀red)` removing literal `(u, b)` when `(u, !b) ∉ C` and no existential
  variable in `C` depends on `u`. -/
  | forallRed {pfx π C u b} :
      ForkResProof pfx0 φ pfx π → C ∈ π → u ∈ pfx.univVars → (u, !b) ∉ C →
      (∀ l ∈ C, l.1 ∈ pfx.existVars → u ∉ pfx.deps l.1) →
      ForkResProof pfx0 φ pfx (C.filter (· ≠ (u, b)) :: π)
  /-- Fork Extension `(F-Ext)`: from `C ⊆ C₁ ∪ C₂`, introduce fresh existential `e` with
  `D_e = (⋃_{y ∈ C₁} D_y) ∩ (⋃_{y ∈ C₂} D_y)` and derive both `e ∨ C₁` and `¬e ∨ C₂`. -/
  | forkExt {pfx π C C₁ C₂ e} :
      ForkResProof pfx0 φ pfx π → C ∈ π →
      (∀ l ∈ C, l ∈ C₁ ∨ l ∈ C₂) →
      (∀ l ∈ C₁, l.1 ∈ pfx.allVars) → (∀ l ∈ C₂, l.1 ∈ pfx.allVars) →
      (heU : e ∉ pfx.univVars) → (heE : e ∉ pfx.existVars) →
      ForkResProof pfx0 φ
        (pfx.addExist e (forkDepSet pfx C₁ C₂) heU heE (forkDepSet_subset_univ pfx C₁ C₂))
        (((e, true) :: C₁) :: ((e, false) :: C₂) :: π)

/-- `(Π₀, φ)` is refutable in Fork Resolution when the empty clause `[]` is derived. -/
def ForkResRefutes [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : CNF V) : Prop :=
  ∃ pfx π, ForkResProof pfx0 φ pfx π ∧ [] ∈ π

/-- Maximum clause length occurring in a Fork Resolution derivation (including `φ`). -/
def forkResWidth (π : List (Clause V)) : ℕ :=
  (π.map List.length).foldr max 0

theorem length_le_forkResWidth {π : List (Clause V)} {C : Clause V} (hC : C ∈ π) :
    C.length ≤ forkResWidth π := by
  induction π with
  | nil => simp at hC
  | cons D π ih =>
    simp only [forkResWidth, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hC with rfl | hC
    · exact le_max_left _ _
    · exact (ih hC).trans (le_max_right _ _)

theorem ForkResProof.prefix_extends [DecidableEq V] {pfx0 pfx : DQBFPrefix V} {φ : CNF V}
    {π : List (Clause V)} (h : ForkResProof pfx0 φ pfx π) : pfx0.Extends pfx := by
  induction h with
  | nil => exact DQBFPrefix.Extends.refl _
  | ax _ _ ih | res _ _ _ _ _ ih | forallRed _ _ _ _ _ ih => exact ih
  | forkExt _ _ _ _ _ _ _ ih => exact ih.trans (DQBFPrefix.extends_addExist _ _ _ _ _ _)

theorem ForkResProof.clauses_in_prefix [DecidableEq V] {pfx0 pfx : DQBFPrefix V} {φ : CNF V}
    {π : List (Clause V)} (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars)
    (h : ForkResProof pfx0 φ pfx π) :
    ∀ C ∈ π, ∀ l ∈ C, l.1 ∈ pfx.allVars := by
  induction h with
  | nil => simp
  | @ax pfx π C hprev hC ih =>
    intro D hD l hl
    rcases List.mem_cons.1 hD with rfl | hD
    · exact (Finset.union_subset_union hprev.prefix_extends.1 hprev.prefix_extends.2.1)
        (hφ _ hC l hl)
    · exact ih D hD l hl
  | res _ h1 h2 _ _ ih =>
    intro D hD l hl
    rcases List.mem_cons.1 hD with rfl | hD
    · rcases Clause.mem_resolvent.1 hl with ⟨hl1, _⟩ | ⟨hl2, _⟩
      · exact ih _ h1 l hl1
      · exact ih _ h2 l hl2
    · exact ih D hD l hl
  | forallRed _ hC _ _ _ ih =>
    intro D hD l hl
    rcases List.mem_cons.1 hD with rfl | hD
    · exact ih _ hC l (List.mem_filter.1 hl).1
    · exact ih D hD l hl
  | @forkExt pfx π C C₁ C₂ e _ _ _ hC₁ hC₂ heU heE ih =>
    intro D hD l hl
    have hext := DQBFPrefix.extends_addExist pfx e (forkDepSet pfx C₁ C₂) heU heE
      (forkDepSet_subset_univ pfx C₁ C₂)
    have hsub := Finset.union_subset_union hext.1 hext.2.1
    rcases List.mem_cons.1 hD with rfl | hD
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact Finset.mem_union_right _ (Finset.mem_insert_self e _)
      · exact hsub (hC₁ l hl)
    · rcases List.mem_cons.1 hD with rfl | hD
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact Finset.mem_union_right _ (Finset.mem_insert_self e _)
        · exact hsub (hC₂ l hl)
      · exact hsub (ih D hD l hl)

/-- Soundness of Fork Resolution (`mainlncs.tex:986–1003`): no true CNF DQBF is refutable. -/
theorem forkRes_sound [DecidableEq V] {pfx0 : DQBFPrefix V} {φ : CNF V}
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars)
    (href : ForkResRefutes pfx0 φ) : ¬ DQBFTrueCNF pfx0 φ := by
  intro htrue
  have hinv : ∀ {pfx π}, ForkResProof pfx0 φ pfx π → DQBFTrueCNF pfx (π ++ φ) := by
    intro pfx π hproof
    induction hproof with
    | nil => exact htrue
    | ax _ hC ih =>
      obtain ⟨σ, hval, hsat⟩ := ih
      refine ⟨σ, hval, fun α => (CNF.eval_eq_true_iff _ _).2 fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · exact (CNF.eval_eq_true_iff _ _).1 (hsat α) _ (List.mem_append_right _ hC)
      · exact (CNF.eval_eq_true_iff _ _).1 (hsat α) D hD
    | @res pfx π C₁ C₂ x _ h1 h2 _ _ ih =>
      obtain ⟨σ, hval, hsat⟩ := ih
      refine ⟨σ, hval, fun α => (CNF.eval_eq_true_iff _ _).2 fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · have e1 := (CNF.eval_eq_true_iff _ _).1 (hsat α) C₁ (List.mem_append_left _ h1)
        have e2 := (CNF.eval_eq_true_iff _ _).1 (hsat α) C₂ (List.mem_append_left _ h2)
        simp only [Clause.eval, List.any_eq_true] at e1 e2 ⊢
        obtain ⟨l1, hl1, hev1⟩ := e1
        obtain ⟨l2, hl2, hev2⟩ := e2
        by_cases h1x : l1 = (x, true)
        · by_cases h2x : l2 = (x, false)
          · subst h1x; subst h2x
            simp only [Literal.eval, beq_true, beq_false, Bool.not_eq_true'] at hev1 hev2
            rw [hev1] at hev2; cases hev2
          · exact ⟨l2, Clause.mem_resolvent.2 (Or.inr ⟨hl2, h2x⟩), hev2⟩
        · exact ⟨l1, Clause.mem_resolvent.2 (Or.inl ⟨hl1, h1x⟩), hev1⟩
      · exact (CNF.eval_eq_true_iff _ _).1 (hsat α) D hD
    | @forallRed pfx π C u b _ hC huU hnot hnd ih =>
      obtain ⟨σ, hval, hsat⟩ := ih
      have huE : u ∉ pfx.existVars := Finset.disjoint_left.1 pfx.disjoint huU
      refine ⟨σ, hval, fun α => (CNF.eval_eq_true_iff _ _).2 fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · have hC' := (CNF.eval_eq_true_iff _ _).1
          (hsat (Function.update α u (!b))) C (List.mem_append_left _ hC)
        simp only [Clause.eval, List.any_eq_true] at hC' ⊢
        obtain ⟨l, hl, hevl⟩ := hC'
        have hne : l ≠ (u, b) := by
          rintro rfl
          simp [Literal.eval, evalAssign_eq_ite, huE] at hevl
        refine ⟨l, List.mem_filter.2 ⟨hl, by simp [hne]⟩, ?_⟩
        have hlvar : l.1 ≠ u := by
          intro heq
          obtain ⟨v, bl⟩ := l
          simp only at heq; subst heq
          cases bl <;> cases b <;> first | exact hne rfl | exact hnot hl
        rw [← hevl]
        simp only [Literal.eval, evalAssign_eq_ite]
        split_ifs with hlE
        · congr 1
          exact hval l.1 hlE α (Function.update α u (!b)) fun w hw => by
            have hwu : w ≠ u := fun h => hnd l hl hlE (h ▸ hw)
            simp [Function.update_of_ne hwu]
        · simp [Function.update_of_ne hlvar]
      · exact (CNF.eval_eq_true_iff _ _).1 (hsat α) D hD
    | @forkExt pfx π C C₁ C₂ e hprev hC hsub hC₁ hC₂ heU heE ih =>
      obtain ⟨σ, hval, hsat⟩ := ih
      classical
      let D_e := forkDepSet pfx C₁ C₂
      let pfx' := pfx.addExist e D_e heU heE (forkDepSet_subset_univ pfx C₁ C₂)
      -- `σ' e γ` holds iff `C₂` is satisfied for every `γ'` agreeing with `γ` on `D_e`.
      let σe (γ : V → Bool) : Bool :=
        decide (∀ γ' : V → Bool, (∀ u ∈ D_e, γ' u = γ u) →
          C₂.eval (evalAssign pfx γ' σ) = true)
      let σ' := Function.update σ e σe
      have heval_old : ∀ (γ : V → Bool) (w : V), w ≠ e →
          evalAssign pfx' γ σ' w = evalAssign pfx γ σ w := fun γ w hne => by
        simp [evalAssign_eq_ite, pfx', hne, σ']
      have hclause_old : ∀ (γ : V → Bool) (D : Clause V), (∀ l ∈ D, l.1 ∈ pfx.allVars) →
          D.eval (evalAssign pfx' γ σ') = D.eval (evalAssign pfx γ σ) := fun γ D hD => by
        rw [Bool.eq_iff_iff]
        simp only [Clause.eval, List.any_eq_true]
        refine exists_congr fun l => and_congr_right fun hl => ?_
        have hne : l.1 ≠ e := fun h => by
          rcases Finset.mem_union.1 (hD l hl) with hU | hE
          · exact heU (h ▸ hU)
          · exact heE (h ▸ hE)
        simp [Literal.eval, heval_old γ l.1 hne]
      have hval' : IsValidSkolem pfx' σ' := by
        intro x hx γ₁ γ₂ hγ
        simp only [pfx', DQBFPrefix.addExist_existVars, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · dsimp only [σ', σe]
          rw [Function.update_self]
          show decide (∀ γ' : V → Bool, (∀ u ∈ D_e, γ' u = γ₁ u) →
              C₂.eval (evalAssign pfx γ' σ) = true) =
            decide (∀ γ' : V → Bool, (∀ u ∈ D_e, γ' u = γ₂ u) →
              C₂.eval (evalAssign pfx γ' σ) = true)
          refine decide_eq_decide.2 ⟨fun h γ' hγ' => h γ' fun u hu => ?_,
            fun h γ' hγ' => h γ' fun u hu => ?_⟩
          · exact (hγ' u hu).trans (hγ u (by simpa [pfx'] using hu)).symm
          · exact (hγ' u hu).trans (hγ u (by simpa [pfx'] using hu))
        · have hne : x ≠ e := fun h => heE (h ▸ hx)
          simp only [σ', Function.update_of_ne hne]
          exact hval x hx γ₁ γ₂ fun u hu => hγ u (by simpa [pfx', DQBFPrefix.addExist_deps_eq,
            hne] using hu)
      refine ⟨σ', hval', fun γ => (CNF.eval_eq_true_iff _ _).2 fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · -- Clause `(e, true) :: C₁`
        dsimp only [Clause.eval]
        rw [List.any_cons, Bool.or_eq_true]
        change Literal.eval (evalAssign pfx' γ σ') (e, true) = true ∨
          C₁.eval (evalAssign pfx' γ σ') = true
        by_cases h1 : C₁.eval (evalAssign pfx γ σ) = true
        · right; rw [hclause_old γ C₁ hC₁]; exact h1
        · left
          have he_in : e ∈ pfx'.existVars := Finset.mem_insert_self e _
          simp only [Literal.eval, evalAssign_eq_ite, he_in, ↓reduceIte, σ', Function.update_self,
            beq_true, σe, decide_eq_true_eq]
          intro γ' hγ'
          -- Merge `γ` on `D(C₁)` and `γ'` outside `D(C₁)`.
          let γm (u : V) : Bool := if u ∈ pfx.litListDeps C₁ then γ u else γ' u
          have hagree1 : ∀ l ∈ C₁, Literal.eval (evalAssign pfx γm σ) l =
              Literal.eval (evalAssign pfx γ σ) l := fun l hl => by
            simp only [Literal.eval, evalAssign_eq_ite]
            split_ifs with hlE
            · congr 1
              exact hval l.1 hlE γm γ fun u hu => by
                have hu1 : u ∈ pfx.litListDeps C₁ :=
                  pfx.mem_litListDeps.2 ⟨l, hl, by rwa [pfx.depSet_exist hlE]⟩
                simp [γm, hu1]
            · have hlU : l.1 ∈ pfx.univVars := (Finset.mem_union.1 (hC₁ l hl)).resolve_right hlE
              have hu1 : l.1 ∈ pfx.litListDeps C₁ :=
                pfx.mem_litListDeps.2 ⟨l, hl, by rw [pfx.depSet_univ hlU]; simp⟩
              simp [γm, hu1]
          have hagree2 : ∀ l ∈ C₂, Literal.eval (evalAssign pfx γm σ) l =
              Literal.eval (evalAssign pfx γ' σ) l := fun l hl => by
            simp only [Literal.eval, evalAssign_eq_ite]
            split_ifs with hlE
            · congr 1
              exact hval l.1 hlE γm γ' fun u hu => by
                have hu2 : u ∈ pfx.litListDeps C₂ :=
                  pfx.mem_litListDeps.2 ⟨l, hl, by rwa [pfx.depSet_exist hlE]⟩
                dsimp only [γm]
                split_ifs with hu1
                · exact (hγ' u (Finset.mem_inter.2 ⟨hu1, hu2⟩)).symm
                · rfl
            · have hlU : l.1 ∈ pfx.univVars := (Finset.mem_union.1 (hC₂ l hl)).resolve_right hlE
              have hu2 : l.1 ∈ pfx.litListDeps C₂ :=
                pfx.mem_litListDeps.2 ⟨l, hl, by rw [pfx.depSet_univ hlU]; simp⟩
              dsimp only [γm]
              split_ifs with hu1
              · exact congrArg (· == l.2) (hγ' l.1 (Finset.mem_inter.2 ⟨hu1, hu2⟩)).symm
              · rfl
          have hCm := (CNF.eval_eq_true_iff _ _).1 (hsat γm) C (List.mem_append_left _ hC)
          simp only [Clause.eval, List.any_eq_true] at hCm
          obtain ⟨l, hlC, hevl⟩ := hCm
          rcases hsub l hlC with hl1 | hl2
          · exfalso; apply h1
            simp only [Clause.eval, List.any_eq_true]
            exact ⟨l, hl1, (hagree1 l hl1).symm.trans hevl⟩
          · simp only [Clause.eval, List.any_eq_true]
            exact ⟨l, hl2, (hagree2 l hl2).symm.trans hevl⟩
      · rcases List.mem_cons.1 hD with rfl | hD
        · -- Clause `(e, false) :: C₂`
          dsimp only [Clause.eval]
          rw [List.any_cons, Bool.or_eq_true]
          change Literal.eval (evalAssign pfx' γ σ') (e, false) = true ∨
            C₂.eval (evalAssign pfx' γ σ') = true
          have he_in : e ∈ pfx'.existVars := Finset.mem_insert_self e _
          by_cases hval_e : σe γ = true
          · right
            rw [hclause_old γ C₂ hC₂]
            exact (of_decide_eq_true hval_e) γ fun _ _ => rfl
          · left
            simp only [Literal.eval, evalAssign_eq_ite, he_in, ↓reduceIte, σ', Function.update_self]
            have hfalse : σe γ = false := Bool.eq_false_iff.2 hval_e
            simp [hfalse]
        · have hDvars : ∀ l ∈ D, l.1 ∈ pfx.allVars := by
            rcases List.mem_append.1 hD with hD' | hD'
            · exact hprev.clauses_in_prefix hφ D hD'
            · intro l hl
              exact (Finset.union_subset_union hprev.prefix_extends.1 hprev.prefix_extends.2.1)
                (hφ D hD' l hl)
          rw [hclause_old γ D hDvars]
          exact (CNF.eval_eq_true_iff _ _).1 (hsat γ) D hD
  obtain ⟨pfx, π, hproof, hnil⟩ := href
  obtain ⟨σ, _, hsat⟩ := hinv hproof
  have := (CNF.eval_eq_true_iff _ _).1 (hsat (fun _ => false)) [] (List.mem_append_left _ hnil)
  simp [Clause.eval] at this

private theorem ForkResProof.univVars_eq [DecidableEq V] {pfx0 pfx : DQBFPrefix V} {φ : CNF V}
    {π : List (Clause V)} (h : ForkResProof pfx0 φ pfx π) : pfx.univVars = pfx0.univVars := by
  induction h with
  | nil => rfl
  | ax _ _ ih | res _ _ _ _ _ ih | forallRed _ _ _ _ _ ih => exact ih
  | forkExt _ _ _ _ _ _ _ ih => exact ih

/-! ### Lemma 3 (`mainlncs.tex:1011`): P-simulation of `(F-Ext)` in `IndExtFrege + ∀red` -/

section ForkExtSim

private theorem sch_fork_base_pos :
    IsTautology (Proposition.imp (.imp Proposition.verum (propIff (.atom (0 : Fin 3)) (.atom 2)))
      (.imp (.or (.atom 1) (.atom 2)) (.or (.atom 0) (.atom 1)))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_atom_bool]; cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_fork_base_neg :
    IsTautology (Proposition.imp (.imp Proposition.verum (propIff (.atom (0 : Fin 2)) (.atom 1)))
      (.or (Proposition.neg (.atom 0)) (.atom 1))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_atom_bool]; cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_fork_step_neg :
    IsTautology (Proposition.imp
      (.imp (.and (.atom (0 : Fin 5)) Proposition.verum)
        (propIff (.atom 2) (.and (.atom 1) Proposition.verum)))
      (.imp (.imp (.and (Proposition.neg (.atom 0)) Proposition.verum)
          (propIff (.atom 3) (.and (.atom 1) Proposition.verum)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.and (.atom 2) (.and (.atom 3) Proposition.verum))))
          (.imp (.atom 4) (.atom 1))))) := by
  intro σ; simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_fork_neg_chain :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.or (Proposition.neg (.atom 1)) (.atom 2))
        (.or (Proposition.neg (.atom 0)) (.atom 2)))) := by
  intro σ; simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool,
    Proposition.eval_atom_bool]; cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_fork_pos_guard :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 4)) (.atom 1))
      (.imp (.imp (.and (.atom 2) Proposition.verum)
        (propIff (.atom 3) (.and (.atom 0) Proposition.verum)))
        (.or (Proposition.neg (.atom 2)) (.or (.atom 3) (.atom 1))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_and_bool,
    eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_fork_neg_guard :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 4)) (.atom 1))
      (.imp (.imp (.and (Proposition.neg (.atom 2)) Proposition.verum)
        (propIff (.atom 3) (.and (.atom 0) Proposition.verum)))
        (.or (.atom 2) (.or (.atom 3) (.atom 1))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_and_bool,
    eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_fork_drop_neg_verum :
    IsTautology (Proposition.imp (.or (Proposition.neg Proposition.verum) (.atom (0 : Fin 1)))
      (.atom 0)) := by
  intro σ; simp [Proposition.eval_imp_bool, Proposition.eval_or_bool]

private theorem sch_fork_drop_falsum :
    IsTautology (Proposition.imp (.or .falsum (.atom (0 : Fin 1))) (.atom 0)) := by
  intro σ; simp [Proposition.eval_imp_bool, Proposition.eval_or_bool]

private theorem sch_fork_combine_pos :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 4)) (.atom 3))
      (.imp (.or (.atom 1) (.atom 3))
        (.imp (.imp Proposition.verum
          (propIff (.atom 2) (.and (.atom 0) (.and (.atom 1) Proposition.verum))))
          (.or (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_and_bool,
    eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem frege_clause_append_split :
    ∃ c B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W)) (C₁ C₂ : Clause W),
      FregeBounded Γ (.imp (clauseToProp (C₁ ++ C₂)) (.or (clauseToProp C₁) (clauseToProp C₂)))
        (c * (C₁.length + 1)) (B * (C₁.length + C₂.length + 1)) := by
  have sch_nil : IsTautology (Proposition.imp (.atom (0 : Fin 1)) (.or .falsum (.atom 0))) := by
    intro σ; simp [Proposition.eval_imp_bool, Proposition.eval_or_bool]
  have sch_cons : IsTautology (Proposition.imp (.imp (.atom (0 : Fin 4)) (.or (.atom 1) (.atom 2)))
      (.imp (.or (.atom 3) (.atom 0)) (.or (.or (.atom 3) (.atom 1)) (.atom 2)))) := by
    intro σ
    simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl
  obtain ⟨n0, B0, h0⟩ := frege_taut1 _ sch_nil
  obtain ⟨n1, B1, h1⟩ := frege_taut4 _ sch_cons
  let c := max n0 (n1 + 1)
  let B := 16 * (B0 + B1 + 4)
  refine ⟨c, B, fun Γ C₁ C₂ => ?_⟩
  induction C₁ with
  | nil =>
    have h := h0 Γ (clauseToProp C₂)
    change FregeBounded Γ (.imp (clauseToProp C₂) (.or .falsum (clauseToProp C₂))) _ _ at h
    rw [List.nil_append, clauseToProp_nil]
    have hsz2 := propSize_clauseToProp_le C₂
    refine h.mono (List.Subset.refl _) (by simp only [List.length_nil, zero_add, mul_one]
                                           dsimp only [c]; omega) ?_
    dsimp only [B]; nlinarith
  | cons l rest ih =>
    simp only [List.cons_append, clauseToProp_cons]
    have hstep := h1 Γ (clauseToProp (rest ++ C₂)) (clauseToProp rest) (clauseToProp C₂)
      (litToProp l)
    change FregeBounded Γ
      (.imp (.imp (clauseToProp (rest ++ C₂)) (.or (clauseToProp rest) (clauseToProp C₂)))
        (.imp (.or (litToProp l) (clauseToProp (rest ++ C₂)))
          (.or (.or (litToProp l) (clauseToProp rest)) (clauseToProp C₂)))) _ _ at hstep
    have hmp := hstep.mp ih
    have hszL := propSize_litToProp_le l
    have hszR := propSize_clauseToProp_le rest
    have hsz2 := propSize_clauseToProp_le C₂
    have hszApp : propSize (clauseToProp (rest ++ C₂)) ≤ 4 * (rest.length + C₂.length) + 1 := by
      simpa [List.length_append] using propSize_clauseToProp_le (rest ++ C₂)
    refine hmp.mono (List.Subset.refl _)
      (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; dsimp only [c]; omega) ?_
    simp only [propSize_imp, propSize_or, List.length_cons]
    dsimp only [B]
    have hm4 : max (max (propSize (clauseToProp (rest ++ C₂))) (propSize (clauseToProp rest)))
        (max (propSize (clauseToProp C₂)) (propSize (litToProp l))) ≤
        4 * (rest.length + C₂.length) + 4 := by
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
    refine max_le (max_le ?_ ?_) ?_ <;> nlinarith

/-- **Lemma 3 (`mainlncs.tex:1011`)**: `IndExtFrege + ∀red` p-simulates the Fork Extension rule
`(F-Ext)`! Given `clauseToProp C ∈ L₁` with `C ⊆ C₁ ∪ C₂`, allocate a fresh existential variable
`e` with exact dependency set `forkDepSet Π₁ C₁ C₂` and derive both `clauseToProp ((e, true) :: C₁)`
and `clauseToProp ((e, false) :: C₂)` in `O((|C| + |C₁| + |C₂| + 1)^2 + |Π₁.univVars|)` steps and
`O(|C| + |C₁| + |C₂| + 1)` formula size. -/
theorem indExtFrege_psim_forkExt :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      (C C₁ C₂ : Clause ℕ),
      VarsInPrefix pfx0 φ → VarsInPrefix pfx1 L₁ → pfx0.Extends pfx1 →
      clauseToProp C ∈ L₁ →
      (∀ l ∈ C, l ∈ C₁ ∨ l ∈ C₂) →
      (∀ l ∈ C₁, l.1 ∈ pfx1.allVars) → (∀ l ∈ C₂, l.1 ∈ pfx1.allVars) →
      ∃ pfx2 L₂ e,
        IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂
          (k * ((C.length + C₁.length + C₂.length + 1) ^ 2 + pfx1.univVars.card))
          (B * (C.length + C₁.length + C₂.length + 1)) ∧
        e ∉ pfx1.allVars ∧ e ∈ pfx2.existVars ∧ pfx2.univVars = pfx1.univVars ∧
        pfx2.deps e = forkDepSet pfx1 C₁ C₂ ∧
        clauseToProp ((e, true) :: C₁) ∈ L₂ ∧
        clauseToProp ((e, false) :: C₂) ∈ L₂ := by
  obtain ⟨cW, BW, hW⟩ := frege_clause_weaken
  obtain ⟨cSp, BSp, hSp⟩ := frege_clause_append_split
  obtain ⟨nBP, BBP, hBP⟩ := frege_taut3 _ sch_fork_base_pos
  obtain ⟨nBN, BBN, hBN⟩ := frege_taut2 _ sch_fork_base_neg
  obtain ⟨nSN, BSN, hSN⟩ := frege_taut5 _ sch_fork_step_neg
  obtain ⟨nNC, BNC, hNC⟩ := frege_taut3 _ sch_fork_neg_chain
  obtain ⟨nPG, BPG, hPG⟩ := frege_taut4 _ sch_fork_pos_guard
  obtain ⟨nNG, BNG, hNG⟩ := frege_taut4 _ sch_fork_neg_guard
  obtain ⟨nNV, BNV, hNV⟩ := frege_taut1 _ sch_fork_drop_neg_verum
  obtain ⟨nDF, BDF, hDF⟩ := frege_taut1 _ sch_fork_drop_falsum
  obtain ⟨nCP, BCP, hCP⟩ := frege_taut4 _ sch_fork_combine_pos
  let kStep := nSN + nNC + nPG + nNG + nNV + nDF + nCP + 40
  let k := 4 * (cW + cSp + nBP + nBN + kStep + 16)
  let B := 32 * (BW + BSp + BBP + BBN + BSN + BNC + BPG + BNG + BNV + BDF + BCP + 16)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} C C₁ C₂ hφ hL₁ hext0 hC hsub hC₁ hC₂ => ?_⟩
  set M := C.length + C₁.length + C₂.length + 1
  have hC₁v : propVars (clauseToProp C₁) ⊆ pfx1.allVars := fun v hv => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C₁ hv))
    exact hC₁ l hl
  have hC₂v : propVars (clauseToProp C₂) ⊆ pfx1.allVars := fun v hv => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C₂ hv))
    exact hC₂ l hl
  -- Step 0: introduce `e₀ ↔ C₂` via `(IndExt-∨)` with `α = []`, `Y = C₂`.
  obtain ⟨pfxA, e₀, hg0, he0_fresh, he0E, hUa, hdep0⟩ :=
    IndExtGrows.addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ := L₁) [] C₂ hφ hL₁ hext0 (by simp) hC₂
  have hdep0_eq : pfxA.deps e₀ = pfx1.litListDeps C₂ := by
    rw [hdep0]; simp [indExtDepSet_eq_sdiff]
  set f0 := indExtOrFormula [] e₀ C₂
  have hf0_eq : f0 = .imp Proposition.verum (propIff (.atom e₀) (clauseToProp C₂)) := by
    simp only [f0, indExtOrFormula_eq_imp, List.map_nil, propConj_nil]
    have hpd : ∀ D : Clause ℕ, propDisj (D.map litToProp) = clauseToProp D := fun D => by
      induction D with
      | nil => simp [propDisj_nil, clauseToProp_nil]
      | cons l rest ih => simp only [List.map_cons, propDisj_cons, clauseToProp_cons, ih]
    rw [hpd C₂]
  have hLa := hg0.varsInPrefix hL₁
  have hC₁_in_a : propVars (clauseToProp C₁) ⊆ pfxA.allVars :=
    hC₁v.trans (Finset.union_subset_union hg0.1.1 hg0.1.2.1)
  have hC₂_in_a : propVars (clauseToProp C₂) ⊆ pfxA.allVars :=
    hC₂v.trans (Finset.union_subset_union hg0.1.1 hg0.1.2.1)
  have he0_in_a : e₀ ∈ pfxA.allVars := Finset.mem_union_right _ he0E
  -- Base case: derive `e₀ ∨ C₁` and `¬e₀ ∨ C₂`.
  have hW_split := (hW [f0, clauseToProp C] C (C₁ ++ C₂)
    (fun l hl => List.mem_append.2 (hsub l hl))).mp (FregeBounded.hyp (by simp))
  have hSp_step := (hSp [f0, clauseToProp C] C₁ C₂).mp hW_split
  have hBP' := hBP [f0, clauseToProp C] (.atom e₀) (clauseToProp C₁) (clauseToProp C₂)
  change FregeBounded _ (.imp (.imp Proposition.verum (propIff (.atom e₀) (clauseToProp C₂)))
    (.imp (.or (clauseToProp C₁) (clauseToProp C₂)) (.or (.atom e₀) (clauseToProp C₁)))) _ _ at hBP'
  rw [← hf0_eq] at hBP'
  have hF_pos0 := (hBP'.mp (FregeBounded.hyp (by simp))).mp hSp_step
  have hBN' := hBN [f0, clauseToProp C] (.atom e₀) (clauseToProp C₂)
  change FregeBounded _ (.imp (.imp Proposition.verum (propIff (.atom e₀) (clauseToProp C₂)))
    (.or (Proposition.neg (.atom e₀)) (clauseToProp C₂))) _ _ at hBN'
  rw [← hf0_eq] at hBN'
  have hF_neg0 := hBN'.mp (FregeBounded.hyp (by simp))
  have h_pos0_eq : .or (.atom e₀) (clauseToProp C₁) = clauseToProp ((e₀, true) :: C₁) := by
    simp [clauseToProp_cons, litToProp_true]
  have h_neg0_eq : .or (Proposition.neg (.atom e₀)) (clauseToProp C₂) =
      clauseToProp ((e₀, false) :: C₂) := by
    simp [clauseToProp_cons, litToProp_false]
  rw [h_pos0_eq] at hF_pos0
  rw [h_neg0_eq] at hF_neg0
  obtain ⟨Lb, hgb, hpos0⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfxA)
    (L₁ := f0 :: L₁)
    (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hC)
    (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl
      · exact hLa _ List.mem_cons_self
      · exact hLa _ (List.mem_cons_of_mem _ hC))
    (by rw [← h_pos0_eq]; intro w hw
        simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
        exact hw.elim (fun h => h ▸ he0_in_a) (fun h => hC₁_in_a h))
    hF_pos0
  obtain ⟨Lc, hgc, hneg0⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
    (pfx1 := pfxA) (L₁ := Lb)
    (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl
      · exact hgb.subset List.mem_cons_self
      · exact hgb.subset (List.mem_cons_of_mem _ hC))
    (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl
      · exact hLa _ List.mem_cons_self
      · exact hLa _ (List.mem_cons_of_mem _ hC))
    (by rw [← h_neg0_eq]; intro w hw
        simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        exact hw.elim (fun h => h ▸ he0_in_a) (fun h => hC₂_in_a h))
    hF_neg0
  have hg_base := (hg0.trans hgb).trans hgc
  have hpos0' : clauseToProp ((e₀, true) :: C₁) ∈ Lc := hgc.subset hpos0
  -- Inductive loop removing each `u ∈ (D(C₂) \ D(C₁)).toList` from `e`'s dependency set.
  have hloop : ∀ (us : List ℕ) (pfxI : DQBFPrefix ℕ) (Li : List (Proposition ℕ)) (ei : ℕ),
      VarsInPrefix pfxI Li → pfx0.Extends pfxI → pfx1.Extends pfxI → pfxI.univVars = pfx1.univVars →
      ei ∈ pfxI.existVars → ei ∉ pfx1.allVars →
      clauseToProp ((ei, true) :: C₁) ∈ Li → clauseToProp ((ei, false) :: C₂) ∈ Li →
      (∀ u ∈ us, u ∈ pfx1.univVars ∧ u ∉ pfx1.litListDeps C₁) →
      ∃ pfxF Lf ef,
        IndExtGrows pfx0 φ pfxI Li pfxF Lf (kStep * us.length) (B * M) ∧
        ef ∉ pfx1.allVars ∧ ef ∈ pfxF.existVars ∧ pfxF.univVars = pfx1.univVars ∧
        pfxF.deps ef = pfxI.deps ei \ us.toFinset ∧
        clauseToProp ((ef, true) :: C₁) ∈ Lf ∧ clauseToProp ((ef, false) :: C₂) ∈ Lf := by
    intro us
    induction us with
    | nil =>
      intro pfxI Li ei _ _ _ hUi heiE heiF hpos hneg _
      exact ⟨pfxI, Li, ei, IndExtGrows.refl.mono (by simp) (by omega), heiF, heiE, hUi,
        by simp, hpos, hneg⟩
    | cons u rest ih =>
      intro pfxI Li ei hLi hext0i hext1i hUi heiE heiF hpos hneg hus
      obtain ⟨huU1, hu_not_C1⟩ := hus u List.mem_cons_self
      have huUi : u ∈ pfxI.univVars := hUi ▸ huU1
      -- 1. `ep`: `u → (ep ↔ ei)` with `D_ep = D_ei \ {u}`.
      obtain ⟨pfxP, ep, hgp, hep_fresh, hepE, hUp, hdepp⟩ :=
        IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := Li)
          [(u, true)] [(ei, true)] hφ hLi hext0i (by simp [huUi])
          (by simp [DQBFPrefix.allVars_eq_union, heiE])
      have hLp := hgp.varsInPrefix hLi
      have hdepp_eq : pfxP.deps ep = pfxI.deps ei \ {u} := by
        rw [hdepp]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps,
          pfxI.depSet_exist heiE]
      -- 2. `en`: `¬u → (en ↔ ei)` with `D_en = D_ei \ {u}`.
      obtain ⟨pfxN, en, hgn, hen_fresh, henE, hUn, hdepn⟩ :=
        IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ)
          (L₁ := indExtAndFormula [(u, true)] ep [(ei, true)] :: Li)
          [(u, false)] [(ei, true)] hφ hLp (hext0i.trans hgp.1) (by simp [hUp, huUi])
          (by simp [DQBFPrefix.allVars_eq_union, hgp.1.2.1 heiE])
      have hLn := hgn.varsInPrefix hLp
      have hdepn_eq : pfxN.deps en = pfxI.deps ei \ {u} := by
        rw [hdepn]; ext w
        simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps, pfxP.depSet_exist (hgp.1.2.1 heiE),
          hgp.1.2.2 ei heiE]
      -- 3. `ek`: `⊤ → (ek ↔ ep ∧ en)` with `D_ek = D_ei \ {u}`.
      have hep_n : ep ∈ pfxN.existVars := hgn.1.2.1 hepE
      obtain ⟨pfxK, ek, hgk, hek_fresh, hekE, hUk, hdepk⟩ :=
        IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ)
          (L₁ := indExtAndFormula [(u, false)] en [(ei, true)] ::
            indExtAndFormula [(u, true)] ep [(ei, true)] :: Li)
          [] [(ep, true), (en, true)] hφ hLn (hext0i.trans (hgp.1.trans hgn.1)) (by simp)
          (by intro l hl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · exact Finset.mem_union_right _ hep_n
              · exact Finset.mem_union_right _ henE)
      have hLk := hgk.varsInPrefix hLn
      have hdepk_eq : pfxK.deps ek = pfxI.deps ei \ {u} := by
        rw [hdepk]; ext w
        simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
          DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨l, rfl | rfl, hw⟩
          · rw [pfxN.depSet_exist hep_n, hgn.1.2.2 ep hepE, hdepp_eq] at hw; exact hw
          · rw [pfxN.depSet_exist henE, hdepn_eq] at hw; exact hw
        · intro hw
          refine ⟨(ep, true), Or.inl rfl, ?_⟩
          rw [pfxN.depSet_exist hep_n, hgn.1.2.2 ep hepE, hdepp_eq]; exact hw
      have hga := (hgp.trans hgn).trans hgk
      set fp := indExtAndFormula [(u, true)] ep [(ei, true)]
      set fn := indExtAndFormula [(u, false)] en [(ei, true)]
      set fk := indExtAndFormula [] ek [(ep, true), (en, true)]
      have hfp_eq : fp = .imp (.and (.atom u) Proposition.verum)
          (propIff (.atom ep) (.and (.atom ei) Proposition.verum)) := by
        simp [fp, indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]
      have hfn_eq : fn = .imp (.and (Proposition.neg (.atom u)) Proposition.verum)
          (propIff (.atom en) (.and (.atom ei) Proposition.verum)) := by
        simp [fn, indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true,
          litToProp_false]
      have hfk_eq : fk = .imp Proposition.verum
          (propIff (.atom ek) (.and (.atom ep) (.and (.atom en) Proposition.verum))) := by
        simp [fk, indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]
      let hL_cur := fk :: fn :: fp :: Li
      have hUk_eq : pfxK.univVars = pfx1.univVars := hUk.trans (hUn.trans (hUp.trans hUi))
      have hext1k : pfx1.Extends pfxK := hext1i.trans hga.1
      have hC₁_in_k : propVars (clauseToProp C₁) ⊆ pfxK.allVars :=
        hC₁v.trans (Finset.union_subset_union hext1k.1 hext1k.2.1)
      have hC₂_in_k : propVars (clauseToProp C₂) ⊆ pfxK.allVars :=
        hC₂v.trans (Finset.union_subset_union hext1k.1 hext1k.2.1)
      have hu_in_k : u ∈ pfxK.univVars := hUk_eq ▸ huU1
      have hep_in_k : ep ∈ pfxK.existVars := hgk.1.2.1 hep_n
      have hen_in_k : en ∈ pfxK.existVars := hgk.1.2.1 henE
      -- 4. Derive `¬ek ∨ C₂`.
      let Δn := [fk, fn, fp, clauseToProp ((ei, false) :: C₂)]
      have hSN' := hSN Δn (.atom u) (.atom ei) (.atom ep) (.atom en) (.atom ek) 1
        (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
      change FregeBounded Δn (.imp (.imp (.and (.atom u) Proposition.verum)
        (propIff (.atom ep) (.and (.atom ei) Proposition.verum)))
        (.imp (.imp (.and (Proposition.neg (.atom u)) Proposition.verum)
          (propIff (.atom en) (.and (.atom ei) Proposition.verum)))
          (.imp (.imp Proposition.verum
            (propIff (.atom ek) (.and (.atom ep) (.and (.atom en) Proposition.verum))))
            (.imp (.atom ek) (.atom ei))))) _ _ at hSN'
      rw [← hfp_eq, ← hfn_eq, ← hfk_eq] at hSN'
      have h_ek_imp_ei := ((hSN'.mp (FregeBounded.hyp (by simp [Δn]))).mp
        (FregeBounded.hyp (by simp [Δn]))).mp (FregeBounded.hyp (by simp [Δn]))
      have hNC' := hNC Δn (.atom ek) (.atom ei) (clauseToProp C₂)
      change FregeBounded Δn (.imp (.imp (.atom ek) (.atom ei))
        (.imp (.or (Proposition.neg (.atom ei)) (clauseToProp C₂))
          (.or (Proposition.neg (.atom ek)) (clauseToProp C₂)))) _ _ at hNC'
      have hneg_ei_eq : clauseToProp ((ei, false) :: C₂) =
          .or (Proposition.neg (.atom ei)) (clauseToProp C₂) := by
        simp [clauseToProp_cons, litToProp_false]
      have hneg_ek_eq : clauseToProp ((ek, false) :: C₂) =
          .or (Proposition.neg (.atom ek)) (clauseToProp C₂) := by
        simp [clauseToProp_cons, litToProp_false]
      rw [← hneg_ei_eq, ← hneg_ek_eq] at hNC'
      have hF_negk := (hNC'.mp h_ek_imp_ei).mp (FregeBounded.hyp (by simp [Δn]))
      obtain ⟨L1, hg1, hnegk_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
        (pfx1 := pfxK) (L₁ := hL_cur)
        (fun δ hδ => by
          simp only [Δn, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hneg)))
        (fun δ hδ => hLk δ (by
          simp only [Δn, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hneg))))
        (by rw [hneg_ek_eq]; intro w hw
            simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
              Finset.mem_singleton] at hw
            exact hw.elim (fun h => h ▸ Finset.mem_union_right _ hekE) (fun h => hC₂_in_k h))
        hF_negk
      -- 5. Derive `¬u ∨ (ep ∨ C₁)`, reduce `u := true`, drop `¬⊤` → `ep ∨ C₁`.
      have hpos_ei_eq : clauseToProp ((ei, true) :: C₁) = .or (.atom ei) (clauseToProp C₁) := by
        simp [clauseToProp_cons, litToProp_true]
      let Δp := [fp, clauseToProp ((ei, true) :: C₁)]
      have hPG' := hPG Δp (.atom ei) (clauseToProp C₁) (.atom u) (.atom ep)
      change FregeBounded Δp (.imp (.or (.atom ei) (clauseToProp C₁))
        (.imp (.imp (.and (.atom u) Proposition.verum)
          (propIff (.atom ep) (.and (.atom ei) Proposition.verum)))
          (.or (Proposition.neg (.atom u)) (.or (.atom ep) (clauseToProp C₁))))) _ _ at hPG'
      rw [← hpos_ei_eq, ← hfp_eq] at hPG'
      have hF_pg := (hPG'.mp (FregeBounded.hyp (by simp [Δp]))).mp (FregeBounded.hyp (by simp [Δp]))
      have hL1_vars := hg1.varsInPrefix hLk
      obtain ⟨L2, hg2, hpg_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
        (pfx1 := pfxK) (L₁ := L1)
        (fun δ hδ => hg1.subset (by
          simp only [Δp, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpos))))
        (fun δ hδ => hL1_vars δ (hg1.subset (by
          simp only [Δp, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpos)))))
        (by intro w hw
            simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | hw
            · exact Finset.mem_union_left _ hu_in_k
            · exact Finset.mem_union_right _ hep_in_k
            · exact hC₁_in_k hw)
        hF_pg
      -- Show `u ∉ propVars (clauseToProp C₁)` and no existential in `C₁` depends on `u`.
      have hu_not_C1_var : u ∉ propVars (clauseToProp C₁) := fun h => by
        obtain ⟨l, hl, hlu⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C₁ h))
        apply hu_not_C1
        exact pfx1.mem_litListDeps.2 ⟨l, hl, by rw [hlu, pfx1.depSet_univ huU1]; simp⟩
      have hC1_noU : ∀ x ∈ propVars (clauseToProp C₁), x ∈ pfxK.existVars → u ∉ pfxK.deps x := by
        intro x hx hxE hux
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C₁ hx))
        have hlE1 : l.1 ∈ pfx1.existVars := by
          rcases Finset.mem_union.1 (hC₁ l hl) with hU | hE
          · exact absurd (hext1k.1 hU) (Finset.disjoint_right.1 pfxK.disjoint hxE)
          · exact hE
        rw [hext1k.2.2 l.1 hlE1] at hux
        exact hu_not_C1 (pfx1.mem_litListDeps.2 ⟨l, hl, by rwa [pfx1.depSet_exist hlE1]⟩)
      have hep_noU : u ∉ pfxK.deps ep := by
        rw [hgk.1.2.2 ep hep_n, hgn.1.2.2 ep hepE, hdepp_eq]; simp
      have hen_noU : u ∉ pfxK.deps en := by
        rw [hgk.1.2.2 en henE, hdepn_eq]; simp
      have hne_ep_u : ep ≠ u := fun h => Finset.disjoint_left.1 pfxK.disjoint hu_in_k (h ▸ hep_in_k)
      have hne_en_u : en ≠ u := fun h => Finset.disjoint_left.1 pfxK.disjoint hu_in_k (h ▸ hen_in_k)
      have hg3 := IndExtGrows.addForallRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfxK) (L₁ := L2)
        true hpg_mem hu_in_k
        (by intro w hw
            simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | hw
            · exact Finset.mem_union_left _ hu_in_k
            · exact Finset.mem_union_right _ hep_in_k
            · exact hC₁_in_k hw)
        (by intro x hx hxE
            simp only [propVars_or, propVars_neg, propVars_atom, Finset.mem_union,
              Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | hx
            · exact absurd hu_in_k (Finset.disjoint_right.1 pfxK.disjoint hxE)
            · exact hep_noU
            · exact hC1_noU x hx hxE)
      have hsub_p : propSubstVar u (boolToProp true)
          (.or (Proposition.neg (.atom u)) (.or (.atom ep) (clauseToProp C₁))) =
          .or (Proposition.neg Proposition.verum) (.or (.atom ep) (clauseToProp C₁)) := by
        rw [propSubstVar_or, propSubstVar_neg, propSubstVar_atom, propSubstVar_or,
          propSubstVar_atom, propSubstVar_of_not_mem hu_not_C1_var]
        simp [boolToProp_true, hne_ep_u]
      rw [hsub_p] at hg3
      have hNV' := hNV [.or (Proposition.neg Proposition.verum) (.or (.atom ep) (clauseToProp C₁))]
        (.or (.atom ep) (clauseToProp C₁))
      change FregeBounded _ (.imp
        (.or (Proposition.neg Proposition.verum) (.or (.atom ep) (clauseToProp C₁)))
        (.or (.atom ep) (clauseToProp C₁))) _ _ at hNV'
      have hF_dropP := hNV'.mp (FregeBounded.hyp List.mem_cons_self)
      obtain ⟨L4, hg4, hpos_ep_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
        (pfx1 := pfxK)
        (L₁ := .or (Proposition.neg Proposition.verum) (.or (.atom ep) (clauseToProp C₁)) :: L2)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by
          rw [List.mem_singleton.1 hδ]
          intro w hw
          simp only [propVars_or, propVars_neg, propVars_bot, propVars_atom, Finset.empty_union,
            Finset.mem_union, Finset.mem_singleton] at hw
          rcases hw with rfl | hw
          · exact Finset.mem_union_right _ hep_in_k
          · exact hC₁_in_k hw)
        (by intro w hw
            simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with rfl | hw
            · exact Finset.mem_union_right _ hep_in_k
            · exact hC₁_in_k hw)
        hF_dropP
      -- 6. Symmetrically derive `u ∨ (en ∨ C₁)`, reduce `u := false`, drop `⊥` → `en ∨ C₁`.
      have hg_up4 := ((hg1.trans hg2).trans hg3).trans hg4
      have hL4_vars := hg_up4.varsInPrefix hLk
      let Δq := [fn, clauseToProp ((ei, true) :: C₁)]
      have hNG' := hNG Δq (.atom ei) (clauseToProp C₁) (.atom u) (.atom en)
      change FregeBounded Δq (.imp (.or (.atom ei) (clauseToProp C₁))
        (.imp (.imp (.and (Proposition.neg (.atom u)) Proposition.verum)
          (propIff (.atom en) (.and (.atom ei) Proposition.verum)))
          (.or (.atom u) (.or (.atom en) (clauseToProp C₁))))) _ _ at hNG'
      rw [← hpos_ei_eq, ← hfn_eq] at hNG'
      have hF_ng := (hNG'.mp (FregeBounded.hyp (by simp [Δq]))).mp (FregeBounded.hyp (by simp [Δq]))
      obtain ⟨L5, hg5, hng_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
        (pfx1 := pfxK) (L₁ := L4)
        (fun δ hδ => hg_up4.subset (by
          simp only [Δq, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpos))))
        (fun δ hδ => hL4_vars δ (hg_up4.subset (by
          simp only [Δq, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpos)))))
        (by intro w hw
            simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | hw
            · exact Finset.mem_union_left _ hu_in_k
            · exact Finset.mem_union_right _ hen_in_k
            · exact hC₁_in_k hw)
        hF_ng
      have hg6 := IndExtGrows.addForallRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfxK) (L₁ := L5)
        false hng_mem hu_in_k
        (by intro w hw
            simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | hw
            · exact Finset.mem_union_left _ hu_in_k
            · exact Finset.mem_union_right _ hen_in_k
            · exact hC₁_in_k hw)
        (by intro x hx hxE
            simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | hx
            · exact absurd hu_in_k (Finset.disjoint_right.1 pfxK.disjoint hxE)
            · exact hen_noU
            · exact hC1_noU x hx hxE)
      have hsub_n : propSubstVar u (boolToProp false)
          (.or (.atom u) (.or (.atom en) (clauseToProp C₁))) =
          .or .falsum (.or (.atom en) (clauseToProp C₁)) := by
        rw [propSubstVar_or, propSubstVar_atom, propSubstVar_or,
          propSubstVar_atom, propSubstVar_of_not_mem hu_not_C1_var]
        simp [boolToProp_false, hne_en_u]
      rw [hsub_n] at hg6
      have hDF' := hDF [.or .falsum (.or (.atom en) (clauseToProp C₁))]
        (.or (.atom en) (clauseToProp C₁))
      change FregeBounded _ (.imp (.or .falsum (.or (.atom en) (clauseToProp C₁)))
        (.or (.atom en) (clauseToProp C₁))) _ _ at hDF'
      have hF_dropN := hDF'.mp (FregeBounded.hyp List.mem_cons_self)
      obtain ⟨L7, hg7, hpos_en_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
        (pfx1 := pfxK) (L₁ := .or .falsum (.or (.atom en) (clauseToProp C₁)) :: L5)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by
          rw [List.mem_singleton.1 hδ]
          intro w hw
          simp only [propVars_or, propVars_falsum, propVars_atom, Finset.empty_union,
            Finset.mem_union, Finset.mem_singleton] at hw
          rcases hw with rfl | hw
          · exact Finset.mem_union_right _ hen_in_k
          · exact hC₁_in_k hw)
        (by intro w hw
            simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with rfl | hw
            · exact Finset.mem_union_right _ hen_in_k
            · exact hC₁_in_k hw)
        hF_dropN
      -- 7. Combine `ep ∨ C₁`, `en ∨ C₁`, and `fk` → `ek ∨ C₁`.
      have hg_up7 := hg_up4.trans ((hg5.trans hg6).trans hg7)
      have hL7_vars := hg_up7.varsInPrefix hLk
      let Δc := [.or (.atom ep) (clauseToProp C₁), .or (.atom en) (clauseToProp C₁), fk]
      have hCP' := hCP Δc (.atom ep) (.atom en) (.atom ek) (clauseToProp C₁)
      change FregeBounded Δc (.imp (.or (.atom ep) (clauseToProp C₁))
        (.imp (.or (.atom en) (clauseToProp C₁))
          (.imp (.imp Proposition.verum
            (propIff (.atom ek) (.and (.atom ep) (.and (.atom en) Proposition.verum))))
            (.or (.atom ek) (clauseToProp C₁))))) _ _ at hCP'
      rw [← hfk_eq] at hCP'
      have hpos_ek_eq : clauseToProp ((ek, true) :: C₁) = .or (.atom ek) (clauseToProp C₁) := by
        simp [clauseToProp_cons, litToProp_true]
      rw [← hpos_ek_eq] at hCP'
      have hF_comb := ((hCP'.mp (FregeBounded.hyp (by simp [Δc]))).mp
        (FregeBounded.hyp (by simp [Δc]))).mp (FregeBounded.hyp (by simp [Δc]))
      obtain ⟨L8, hg8, hposk_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
        (pfx1 := pfxK) (L₁ := L7)
        (fun δ hδ => by
          simp only [Δc, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · exact ((hg5.trans hg6).trans hg7).subset hpos_ep_mem
          · exact hpos_en_mem
          · exact hg_up7.subset List.mem_cons_self)
        (fun δ hδ => hL7_vars δ (by
          simp only [Δc, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl
          · exact ((hg5.trans hg6).trans hg7).subset hpos_ep_mem
          · exact hpos_en_mem
          · exact hg_up7.subset List.mem_cons_self))
        (by rw [hpos_ek_eq]; intro w hw
            simp only [propVars_or, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
            exact hw.elim (fun h => h ▸ Finset.mem_union_right _ hekE) (fun h => hC₁_in_k h))
        hF_comb
      have hg_step := hga.trans (hg_up7.trans hg8)
      have hnegk_mem' : clauseToProp ((ek, false) :: C₂) ∈ L8 :=
        (((hg2.trans hg3).trans hg4).trans (((hg5.trans hg6).trans hg7).trans hg8)).subset hnegk_mem
      have hek_fresh1 : ek ∉ pfx1.allVars := fun h =>
        hek_fresh ((Finset.union_subset_union (hext1i.trans (hgp.1.trans hgn.1)).1
          (hext1i.trans (hgp.1.trans hgn.1)).2.1) h)
      obtain ⟨pfxF, Lf, ef, hg_rest, hef_fresh, hefE, hUf, hdepf, hposf, hnegf⟩ :=
        ih pfxK L8 ek (hg_step.varsInPrefix hLi) (hext0i.trans hg_step.1) hext1k hUk_eq hekE
          hek_fresh1 hposk_mem hnegk_mem' (fun w hw => hus w (List.mem_cons_of_mem _ hw))
      have hszC1 : propSize (clauseToProp C₁) ≤ 4 * C₁.length + 1 := propSize_clauseToProp_le C₁
      have hszC2 : propSize (clauseToProp C₂) ≤ 4 * C₂.length + 1 := propSize_clauseToProp_le C₂
      have hszfp : propSize fp ≤ 40 := (propSize_indExtAndFormula_le _ _ _).trans (by simp)
      have hszfn : propSize fn ≤ 40 := (propSize_indExtAndFormula_le _ _ _).trans (by simp)
      have hszfk : propSize fk ≤ 40 := (propSize_indExtAndFormula_le _ _ _).trans (by simp)
      have hM1 : 1 ≤ M := by omega
      have hC1_le : propSize (clauseToProp C₁) ≤ 4 * M := by omega
      have hC2_le : propSize (clauseToProp C₂) ≤ 4 * M := by omega
      have hB_ge : ∀ c, c ≤ B → c * M ≤ B * M := fun c hc => Nat.mul_le_mul_right M hc
      have h512M : 512 * M ≤ B * M := hB_ge 512 (by dsimp only [B]; omega)
      have h512 : 512 ≤ B * M := (by omega : 512 ≤ 512 * M).trans h512M
      have h8M200 : 12 * M + 200 ≤ B * M := (by omega : 12 * M + 200 ≤ 512 * M).trans h512M
      have hBSN_le : 1 * BSN ≤ B * M := by
        calc 1 * BSN = BSN * 1 := Nat.mul_comm _ _
          _ ≤ B * M := Nat.mul_le_mul (by dsimp only [B]; omega) hM1
      have hBNC_le : max 1 (max 1 (propSize (clauseToProp C₂))) * BNC ≤ B * M := by
        calc _ ≤ (4 * M) * BNC := Nat.mul_le_mul_right BNC (by omega)
          _ = (4 * BNC) * M := by rw [Nat.mul_right_comm]
          _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
      have hBPG_le : max (max 1 (propSize (clauseToProp C₁))) (max 1 1) * BPG ≤ B * M := by
        calc _ ≤ (4 * M) * BPG := Nat.mul_le_mul_right BPG (by omega)
          _ = (4 * BPG) * M := by rw [Nat.mul_right_comm]
          _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
      have hBNG_le : max (max 1 (propSize (clauseToProp C₁))) (max 1 1) * BNG ≤ B * M := by
        calc _ ≤ (4 * M) * BNG := Nat.mul_le_mul_right BNG (by omega)
          _ = (4 * BNG) * M := by rw [Nat.mul_right_comm]
          _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
      have hBNV_le : (1 + propSize (clauseToProp C₁) + 1) * BNV ≤ B * M := by
        calc _ ≤ (6 * M) * BNV := Nat.mul_le_mul_right BNV (by omega)
          _ = (6 * BNV) * M := by rw [Nat.mul_right_comm]
          _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
      have hBDF_le : (1 + propSize (clauseToProp C₁) + 1) * BDF ≤ B * M := by
        calc _ ≤ (6 * M) * BDF := Nat.mul_le_mul_right BDF (by omega)
          _ = (6 * BDF) * M := by rw [Nat.mul_right_comm]
          _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
      have hBCP_le : max (max 1 1) (max 1 (propSize (clauseToProp C₁))) * BCP ≤ B * M := by
        calc _ ≤ (4 * M) * BCP := Nat.mul_le_mul_right BCP (by omega)
          _ = (4 * BCP) * M := by rw [Nat.mul_right_comm]
          _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
      refine ⟨pfxF, Lf, ef, (hg_step.trans hg_rest).mono ?_ ?_, hef_fresh, hefE, hUf, ?_,
        hposf, hnegf⟩
      · simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; dsimp only [kStep]; omega
      · simp only [propSize_or, propSize_imp, propSize_atom, clauseToProp_cons,
          litToProp_true, litToProp_false, List.length_cons, List.length_nil]
        repeat' apply max_le
        all_goals
          first
          | exact le_rfl
          | exact hBSN_le
          | exact hBNC_le
          | exact hBPG_le
          | exact hBNG_le
          | exact hBNV_le
          | exact hBDF_le
          | exact hBCP_le
          | ((try simp only [propSize_falsum, propSize_bot]); omega)
      · rw [hdepf, hdepk_eq]
        ext w; simp [Finset.mem_sdiff, not_or, and_assoc]
  -- Run the loop on `us := (Π₁.litListDeps C₂ \ Π₁.litListDeps C₁).toList`.
  let us := (pfx1.litListDeps C₂ \ pfx1.litListDeps C₁).toList
  have hus_len : us.length ≤ pfx1.univVars.card := by
    rw [Finset.length_toList]
    exact Finset.card_le_card (Finset.sdiff_subset.trans (pfx1.litListDeps_subset_univ C₂))
  have hus_ok : ∀ u ∈ us, u ∈ pfx1.univVars ∧ u ∉ pfx1.litListDeps C₁ := fun u hu => by
    obtain ⟨h1', h2'⟩ := Finset.mem_sdiff.1 (Finset.mem_toList.1 hu)
    exact ⟨pfx1.litListDeps_subset_univ C₂ h1', h2'⟩
  obtain ⟨pfxF, Lf, ef, hg_loop, hef_fresh, hefE, hUf, hdepf, hposf, hnegf⟩ :=
    hloop us pfxA Lc e₀ (hg_base.varsInPrefix hL₁) (hext0.trans hg_base.1) hg_base.1 hUa he0E
      he0_fresh hpos0' hneg0 hus_ok
  have hszC : propSize (clauseToProp C) ≤ 4 * C.length + 1 := propSize_clauseToProp_le C
  have hszC1 : propSize (clauseToProp C₁) ≤ 4 * C₁.length + 1 := propSize_clauseToProp_le C₁
  have hszC2 : propSize (clauseToProp C₂) ≤ 4 * C₂.length + 1 := propSize_clauseToProp_le C₂
  have hszApp : propSize (clauseToProp (C₁ ++ C₂)) ≤ 4 * (C₁.length + C₂.length) + 1 := by
    simpa [List.length_append] using propSize_clauseToProp_le (C₁ ++ C₂)
  have hszf0 : propSize f0 ≤ 10 * (C₂.length + 2) := by
    simpa using propSize_indExtOrFormula_le [] e₀ C₂
  refine ⟨pfxF, Lf, ef, (hg_base.trans hg_loop).mono ?_ ?_, hef_fresh, hefE, hUf, ?_, hposf, hnegf⟩
  · dsimp only [k, M]
    have hmul1 : cW * (C.length + 1) * ((C₁ ++ C₂).length + 1) ≤ cW * M ^ 2 := by
      rw [List.length_append]
      have h1 : (C.length + 1) * (C₁.length + C₂.length + 1) ≤ M * M :=
        Nat.mul_le_mul (by omega) (by omega)
      calc cW * (C.length + 1) * (C₁.length + C₂.length + 1)
          = cW * ((C.length + 1) * (C₁.length + C₂.length + 1)) := Nat.mul_assoc _ _ _
        _ ≤ cW * (M * M) := Nat.mul_le_mul_left _ h1
        _ = cW * M ^ 2 := by rw [sq]
    have hmul2 : kStep * us.length ≤ kStep * pfx1.univVars.card := Nat.mul_le_mul_left _ hus_len
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hC1M : cSp * (C₁.length + 1) ≤ cSp * M ^ 2 :=
      Nat.mul_le_mul_left cSp ((by omega : C₁.length + 1 ≤ M).trans hM2)
    have h1M2 : 1 ≤ M ^ 2 := by
      have h1 : 1 ≤ M := by omega
      rw [sq]; exact Nat.mul_le_mul h1 h1
    have hU0 : 0 ≤ pfx1.univVars.card := Nat.zero_le _
    set A := M ^ 2
    set U := pfx1.univVars.card
    have hA_le : A ≤ A + U := Nat.le_add_right A U
    have hU_le : U ≤ A + U := Nat.le_add_left U A
    have h1_le : 1 ≤ A + U := h1M2.trans hA_le
    have hstep1 : cW * (C.length + 1) * ((C₁ ++ C₂).length + 1) + cSp * (C₁.length + 1) +
        (nBP + nBN + 10) ≤ (cW + cSp + nBP + nBN + 10) * (A + U) := by nlinarith
    have hstep2 : kStep * us.length ≤ kStep * (A + U) := hmul2.trans (Nat.mul_le_mul_left _ hU_le)
    nlinarith
  · have hM1 : 1 ≤ M := by omega
    have hB_ge : ∀ x, x ≤ B → x * M ≤ B * M := fun x hx => Nat.mul_le_mul_right M hx
    have hC1_le : propSize (clauseToProp C₁) ≤ 4 * M := by omega
    have hC2_le : propSize (clauseToProp C₂) ≤ 4 * M := by omega
    have hC_le : propSize (clauseToProp C) ≤ 4 * M := by omega
    have hApp_le : propSize (clauseToProp (C₁ ++ C₂)) ≤ 4 * M := by omega
    have hf0_le : propSize f0 ≤ 20 * M := by omega
    have h32 : 32 * M ≤ B * M := hB_ge 32 (by dsimp only [B]; omega)
    have h64 : 64 * M ≤ B * M := hB_ge 64 (by dsimp only [B]; omega)
    have hBW : BW * (C.length + (C₁ ++ C₂).length + 1) ≤ B * M := by
      have : C.length + (C₁ ++ C₂).length + 1 ≤ 2 * M := by rw [List.length_append]; omega
      calc BW * (C.length + (C₁ ++ C₂).length + 1) ≤ BW * (2 * M) := Nat.mul_le_mul_left _ this
        _ = (2 * BW) * M := by rw [Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
    have hBSp : BSp * (C₁.length + C₂.length + 1) ≤ B * M := by
      have : C₁.length + C₂.length + 1 ≤ M := by omega
      calc BSp * (C₁.length + C₂.length + 1) ≤ BSp * M := Nat.mul_le_mul_left _ this
        _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
    have hBBP : max 1 (max (propSize (clauseToProp C₁)) (propSize (clauseToProp C₂))) * BBP ≤
        B * M := by
      have hm : max 1 (max (propSize (clauseToProp C₁)) (propSize (clauseToProp C₂))) ≤ 4 * M :=
        max_le (by omega) (max_le hC1_le hC2_le)
      calc _ ≤ (4 * M) * BBP := Nat.mul_le_mul_right BBP hm
        _ = (4 * BBP) * M := by rw [Nat.mul_right_comm]
        _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
    have hBBN : max 1 (propSize (clauseToProp C₂)) * BBN ≤ B * M := by
      have hm : max 1 (propSize (clauseToProp C₂)) ≤ 4 * M := max_le (by omega) hC2_le
      calc _ ≤ (4 * M) * BBN := Nat.mul_le_mul_right BBN hm
        _ = (4 * BBN) * M := by rw [Nat.mul_right_comm]
        _ ≤ B * M := hB_ge _ (by dsimp only [B]; omega)
    simp only [propSize_or, propSize_imp, propSize_atom, clauseToProp_cons,
      litToProp_true, litToProp_false, propSize_bot, List.length_nil]
    refine max_le (max_le (max_le (by omega) ?_) ?_) le_rfl
    · refine max_le (max_le (max_le (max_le hBBP (by omega)) (by omega)) ?_) (by omega)
      refine max_le (max_le hBSp (max_le (max_le hBW (by omega)) (by omega))) (by omega)
    · refine max_le (max_le hBBN (by omega)) (by omega)
  · rw [hdepf, hdep0_eq]
    ext w
    simp only [us, forkDepSet, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList,
      Finset.mem_inter]
    tauto

end ForkExtSim

/-! ### Corollary 2 (`mainlncs.tex:1036`): `IndExtFrege + ∀red` p-simulates Fork Resolution -/

/-- Apply a variable renaming `ρ` to a clause `C`. -/
def renameClause (ρ : V → V) (C : Clause V) : Clause V :=
  C.map (fun l => (ρ l.1, l.2))

private theorem renameClause_resolvent [DecidableEq V] (ρ : V → V) (C₁ C₂ : Clause V) (x : V)
    (hinj : ∀ l ∈ C₁ ++ C₂, ρ l.1 = ρ x → l.1 = x) :
    renameClause ρ (C₁.resolvent C₂ x) =
      (renameClause ρ C₁).resolvent (renameClause ρ C₂) (ρ x) := by
  simp only [renameClause, Clause.resolvent, List.map_append]
  congr 1
  · induction C₁ with
    | nil => rfl
    | cons l rest ih =>
      have h1 : ∀ m ∈ rest ++ C₂, ρ m.1 = ρ x → m.1 = x := fun m hm =>
        hinj m (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hm)
      have hne_iff : (ρ l.1, l.2) ≠ (ρ x, true) ↔ l ≠ (x, true) := by
        obtain ⟨v, b⟩ := l
        simp only [ne_eq, Prod.mk.injEq, not_and]
        exact ⟨fun h hv hb => h (congrArg ρ hv) hb,
          fun h hρ hb => h (hinj (v, b) List.mem_cons_self hρ) hb⟩
      simp only [List.map_cons, List.filter_cons]
      by_cases hl : l = (x, true)
      · subst hl
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih h1
      · have hρl : (ρ l.1, l.2) ≠ (ρ x, true) := hne_iff.2 hl
        simp only [hl, hρl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
        exact congrArg _ (ih h1)
  · induction C₂ with
    | nil => rfl
    | cons l rest ih =>
      have h2 : ∀ m ∈ C₁ ++ rest, ρ m.1 = ρ x → m.1 = x := fun m hm =>
        hinj m (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
      have hne_iff : (ρ l.1, l.2) ≠ (ρ x, false) ↔ l ≠ (x, false) := by
        obtain ⟨v, b⟩ := l
        simp only [ne_eq, Prod.mk.injEq, not_and]
        exact ⟨fun h hv hb => h (congrArg ρ hv) hb,
          fun h hρ hb => h (hinj (v, b) (List.mem_append_right _ List.mem_cons_self) hρ) hb⟩
      simp only [List.map_cons, List.filter_cons]
      by_cases hl : l = (x, false)
      · subst hl
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih h2
      · have hρl : (ρ l.1, l.2) ≠ (ρ x, false) := hne_iff.2 hl
        simp only [hl, hρl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
        exact congrArg _ (ih h2)

private theorem renameClause_filter [DecidableEq V] (ρ : V → V) (C : Clause V) (u : V) (b : Bool)
    (hinj : ∀ l ∈ C, ρ l.1 = ρ u → l.1 = u) :
    renameClause ρ (C.filter (· ≠ (u, b))) = (renameClause ρ C).filter (· ≠ (ρ u, b)) := by
  induction C with
  | nil => rfl
  | cons l rest ih =>
    have hrest : ∀ m ∈ rest, ρ m.1 = ρ u → m.1 = u := fun m hm => hinj m (List.mem_cons_of_mem _ hm)
    have hne_iff : (ρ l.1, l.2) ≠ (ρ u, b) ↔ l ≠ (u, b) := by
      obtain ⟨v, bl⟩ := l
      simp only [ne_eq, Prod.mk.injEq, not_and]
      exact ⟨fun h hv hb => h (congrArg ρ hv) hb,
        fun h hρ hb => h (hinj (v, bl) List.mem_cons_self hρ) hb⟩
    simp only [renameClause, List.map_cons, List.filter_cons]
    by_cases hl : l = (u, b)
    · subst hl
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest
    · have hρl : (ρ l.1, l.2) ≠ (ρ u, b) := hne_iff.2 hl
      simp only [hl, hρl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
      exact congrArg _ (ih hrest)

/-- **Corollary 2 (`mainlncs.tex:1036`)**: `IndExtFrege + ∀red` p-simulates Fork Resolution.
Given a Fork Resolution refutation `π` of `(Π₀, φ)` with max clause width `W = forkResWidth π`,
there is an `IndExtFrege + ∀red` refutation of `(Π₀, φ.map clauseToProp)` with
`O((W^2 + |Π₀.univVars|) * |π|)` steps and `O(W + 1)` max formula size. -/
theorem indExtFrege_psim_forkRes :
    ∃ k B : ℕ, ∀ {pfx0 pfx : DQBFPrefix ℕ} {φ : CNF ℕ} {π : List (Clause ℕ)},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      ForkResProof pfx0 φ pfx π → [] ∈ π →
      let W := forkResWidth π + 1
      ∃ pfx' L s,
        s ≤ k * (W ^ 2 + pfx0.univVars.card) * (π.length + 1) ∧
        IndExtFregeProof pfx0 (φ.map clauseToProp) pfx' L s ∧
        .falsum ∈ L ∧
        ∀ A ∈ L, propSize A ≤ B * W := by
  obtain ⟨cR, BR, hR⟩ := frege_clause_res (V := ℕ)
  obtain ⟨kRed, BRed, hRed⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  obtain ⟨kF, BF, hF⟩ := indExtFrege_psim_forkExt
  let k := 16 * (cR + kRed + kF + 4)
  let B := 16 * (BR + BRed + BF + 8)
  refine ⟨k, B, fun {pfx0 pfx φ π} hφ hproof hnil => ?_⟩
  intro W
  have hφ_vars : VarsInPrefix pfx0 (φ.map clauseToProp) := by
    intro A hA
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
    exact hφ C hC l hl
  have hsim : ∀ {pfx1 : DQBFPrefix ℕ} {π₁ : List (Clause ℕ)},
      ForkResProof pfx0 φ pfx1 π₁ →
      (∀ C ∈ π₁, C.length ≤ W) →
      ∃ pfx2 L₂, ∃ ρ : ℕ → ℕ,
        IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx2 L₂
          (k * (W ^ 2 + pfx0.univVars.card) * π₁.length) (B * W) ∧
        pfx2.univVars = pfx0.univVars ∧
        (∀ v ∈ pfx0.allVars, ρ v = v) ∧
        (∀ u ∈ pfx1.univVars, ρ u = u) ∧
        (∀ v ∈ pfx1.allVars, ρ v ∈ pfx2.allVars) ∧
        (∀ v ∈ pfx1.existVars, ρ v ∈ pfx2.existVars ∧ pfx2.deps (ρ v) = pfx1.deps v) ∧
        (∀ v₁ ∈ pfx1.allVars, ∀ v₂ ∈ pfx1.allVars, ρ v₁ = ρ v₂ → v₁ = v₂) ∧
        (∀ C ∈ π₁, clauseToProp (renameClause ρ C) ∈ L₂) := by
    intro pfx1 π₁ hp
    induction hp with
    | nil =>
      intro _
      refine ⟨pfx0, [], id, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ h => ⟨h, rfl⟩,
        fun _ _ _ _ h => h, by simp⟩
    | @ax pfx1 π₁ C hprev hC ih =>
      intro hlen
      obtain ⟨pfx2, L₂, ρ, hg, hU2, hρ0, hρU, hρall, hρE, hρinj, hmem⟩ :=
        ih fun D hD => hlen D (List.mem_cons_of_mem _ hD)
      have hρ_id_C : renameClause ρ C = C := by
        unfold renameClause
        have hC_in := hφ C hC
        clear hC hlen hg hmem
        induction C with
        | nil => rfl
        | cons l rest ihl =>
          simp only [List.map_cons]
          congr 1
          · exact Prod.ext (hρ0 l.1 (hC_in l List.mem_cons_self)) rfl
          · exact ihl fun r hr => hC_in r (List.mem_cons_of_mem _ hr)
      have hC_vars : propVars (clauseToProp C) ⊆ pfx2.allVars :=
        (hφ_vars (clauseToProp C) (List.mem_map_of_mem hC)).trans
          (Finset.union_subset_union hg.1.1 hg.1.2.1)
      have hg1 := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx2)
        (L₁ := L₂) (List.mem_map_of_mem hC) hC_vars
      have hW1 : 1 ≤ W := by omega
      have hW2 : 1 ≤ W ^ 2 := by nlinarith
      have hC_len : C.length ≤ W := hlen C List.mem_cons_self
      have hszC : propSize (clauseToProp C) ≤ 4 * C.length + 1 := propSize_clauseToProp_le C
      refine ⟨pfx2, clauseToProp C :: L₂, ρ, (hg.trans hg1).mono ?_ ?_, hU2, hρ0, hρU, hρall, hρE,
        hρinj, fun D hD => ?_⟩
      · simp only [List.length_cons]; dsimp only [k]; nlinarith
      · dsimp only [B]; exact max_le (by omega) (by nlinarith)
      · rcases List.mem_cons.1 hD with rfl | hD
        · rw [hρ_id_C]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem D hD)
    | @res pfx1 π₁ C₁ C₂ x hprev h1 h2 hx1 hx2 ih =>
      intro hlen
      obtain ⟨pfx2, L₂, ρ, hg, hU2, hρ0, hρU, hρall, hρE, hρinj, hmem⟩ :=
        ih fun D hD => hlen D (List.mem_cons_of_mem _ hD)
      have hC1_in := hprev.clauses_in_prefix hφ C₁ h1
      have hC2_in := hprev.clauses_in_prefix hφ C₂ h2
      have hx_in : x ∈ pfx1.allVars := hC1_in (x, true) hx1
      have hren : renameClause ρ (C₁.resolvent C₂ x) =
          (renameClause ρ C₁).resolvent (renameClause ρ C₂) (ρ x) :=
        renameClause_resolvent ρ C₁ C₂ x fun l hl =>
          hρinj l.1 (by
            rcases List.mem_append.1 hl with h | h
            · exact hC1_in l h
            · exact hC2_in l h)
            x hx_in
      have hF := hR [clauseToProp (renameClause ρ C₁), clauseToProp (renameClause ρ C₂)]
        (renameClause ρ C₁) (renameClause ρ C₂) (ρ x) (by simp) (by simp)
      have hL2v := hg.varsInPrefix (by intro _ h; simp at h)
      have hres_vars :
          propVars (clauseToProp ((renameClause ρ C₁).resolvent (renameClause ρ C₂) (ρ x)))
            ⊆ pfx2.allVars := by
        intro v hv
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hv))
        rcases Clause.mem_resolvent.1 hl with ⟨hl', _⟩ | ⟨hl', _⟩
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl'
          exact hρall m.1 (hC1_in m hm)
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl'
          exact hρall m.1 (hC2_in m hm)
      obtain ⟨L₃, hg1, hres_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0)
        (φ := φ.map clauseToProp) (pfx1 := pfx2) (L₁ := L₂)
        (fun δ hδ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · exact hmem C₁ h1
          · exact hmem C₂ h2)
        (fun δ hδ => hL2v δ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · exact hmem C₁ h1
          · exact hmem C₂ h2))
        hres_vars hF
      have hlen1 : (renameClause ρ C₁).length ≤ W := by
        simpa [renameClause] using hlen C₁ (List.mem_cons_of_mem _ h1)
      have hlen2 : (renameClause ρ C₂).length ≤ W := by
        simpa [renameClause] using hlen C₂ (List.mem_cons_of_mem _ h2)
      have hW1 : 1 ≤ W := by omega
      have hW2 : W ≤ W ^ 2 := by nlinarith
      refine ⟨pfx2, L₃, ρ, (hg.trans hg1).mono ?_ ?_, hU2, hρ0, hρU, hρall, hρE, hρinj,
        fun D hD => ?_⟩
      · simp only [List.length_cons]; dsimp only [k]; nlinarith
      · dsimp only [B]; exact max_le (by omega) (by nlinarith)
      · rcases List.mem_cons.1 hD with rfl | hD
        · rwa [hren]
        · exact hg1.subset (hmem D hD)
    | @forallRed pfx1 π₁ C u b hprev hC huU hnot hnd ih =>
      intro hlen
      obtain ⟨pfx2, L₂, ρ, hg, hU2, hρ0, hρU, hρall, hρE, hρinj, hmem⟩ :=
        ih fun D hD => hlen D (List.mem_cons_of_mem _ hD)
      have hC_in := hprev.clauses_in_prefix hφ C hC
      have hu_in : u ∈ pfx1.allVars := Finset.mem_union_left _ huU
      have hren : renameClause ρ (C.filter (· ≠ (u, b))) =
          (renameClause ρ C).filter (· ≠ (u, b)) := by
        have h1 := renameClause_filter ρ C u b fun l hl => hρinj l.1 (hC_in l hl) u hu_in
        rwa [hρU u huU] at h1
      have huU2 : u ∈ pfx2.univVars := by
        rw [hU2, ← hprev.univVars_eq]; exact huU
      have hnot2 : (u, !b) ∉ renameClause ρ C := by
        intro hm
        obtain ⟨l, hl, hleq⟩ := List.mem_map.1 hm
        have h1 : ρ l.1 = u := congrArg Prod.fst hleq
        have h2 : l.2 = !b := congrArg Prod.snd hleq
        have hl1 : l.1 = u := hρinj l.1 (hC_in l hl) u hu_in (h1.trans (hρU u huU).symm)
        have hle : l = (u, !b) := Prod.ext hl1 h2
        exact hnot (hle ▸ hl)
      have hnd2 : ∀ l ∈ renameClause ρ C, l.1 ∈ pfx2.existVars → u ∉ pfx2.deps l.1 := by
        intro l hl hlE
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
        have hmE : m.1 ∈ pfx1.existVars := by
          rcases Finset.mem_union.1 (hC_in m hm) with hU | hE
          · have hmU2 : ρ m.1 ∈ pfx2.univVars := by
              rw [hρU m.1 hU, hU2, ← hprev.univVars_eq]; exact hU
            exact absurd hmU2 (Finset.disjoint_right.1 pfx2.disjoint hlE)
          · exact hE
        rw [(hρE m.1 hmE).2]
        exact hnd m hm hmE
      obtain ⟨L₃, hg1, hred_mem⟩ := hRed (renameClause ρ C) u b (hmem C hC) huU2 hnot2
        (fun l hl => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl; exact hρall m.1 (hC_in m hm))
        hnd2
      have hlenC : (renameClause ρ C).length ≤ W := by
        simpa [renameClause] using hlen C (List.mem_cons_of_mem _ hC)
      have hW1 : 1 ≤ W := by omega
      have hW2 : W ≤ W ^ 2 := by nlinarith
      refine ⟨pfx2, L₃, ρ, (hg.trans hg1).mono ?_ ?_, hU2, hρ0, hρU, hρall, hρE, hρinj,
        fun D hD => ?_⟩
      · simp only [List.length_cons]; dsimp only [k]; nlinarith
      · dsimp only [B]; exact max_le (by omega) (by nlinarith)
      · rcases List.mem_cons.1 hD with rfl | hD
        · rwa [hren]
        · exact hg1.subset (hmem D hD)
    | @forkExt pfx1 π₁ C C₁ C₂ e hprev hC hsub hC₁ hC₂ heU heE ih =>
      intro hlen
      obtain ⟨pfx2, L₂, ρ, hg, hU2, hρ0, hρU, hρall, hρE, hρinj, hmem⟩ :=
        ih fun D hD => hlen D (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hD))
      have hL2v := hg.varsInPrefix (by intro _ h; simp at h)
      have hsub_ren : ∀ l ∈ renameClause ρ C, l ∈ renameClause ρ C₁ ∨ l ∈ renameClause ρ C₂ := by
        intro l hl
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
        rcases hsub m hm with h1 | h2
        · exact Or.inl (List.mem_map_of_mem h1)
        · exact Or.inr (List.mem_map_of_mem h2)
      obtain ⟨pfx3, L₃, e', hg1, he'_fresh, he'E, hU3, hdepe', hpos, hneg⟩ :=
        hF (renameClause ρ C) (renameClause ρ C₁) (renameClause ρ C₂) hφ_vars hL2v hg.1
          (hmem C hC) hsub_ren
          (fun l hl => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl; exact hρall m.1 (hC₁ m hm))
          (fun l hl => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl; exact hρall m.1 (hC₂ m hm))
      -- Show `forkDepSet Π₂ (renameClause ρ C₁) (renameClause ρ C₂) = forkDepSet Π₁ C₁ C₂`.
      have hdeps_ren : ∀ (D : Clause ℕ), (∀ l ∈ D, l.1 ∈ pfx1.allVars) →
          pfx2.litListDeps (renameClause ρ D) = pfx1.litListDeps D := by
        intro D hD
        ext w
        simp only [DQBFPrefix.mem_litListDeps, renameClause, List.mem_map]
        constructor
        · rintro ⟨_, ⟨l, hl, rfl⟩, hw⟩
          refine ⟨l, hl, ?_⟩
          rcases Finset.mem_union.1 (hD l hl) with hU | hE
          · rw [hρU l.1 hU, pfx2.depSet_univ (hU2 ▸ hprev.univVars_eq ▸ hU)] at hw
            rwa [pfx1.depSet_univ hU]
          · obtain ⟨hlE2, hdep2⟩ := hρE l.1 hE
            rw [pfx2.depSet_exist hlE2, hdep2] at hw
            rwa [pfx1.depSet_exist hE]
        · rintro ⟨l, hl, hw⟩
          refine ⟨(ρ l.1, l.2), ⟨l, hl, rfl⟩, ?_⟩
          rcases Finset.mem_union.1 (hD l hl) with hU | hE
          · rw [pfx1.depSet_univ hU] at hw
            rwa [hρU l.1 hU, pfx2.depSet_univ (hU2 ▸ hprev.univVars_eq ▸ hU)]
          · obtain ⟨hlE2, hdep2⟩ := hρE l.1 hE
            rw [pfx1.depSet_exist hE] at hw
            rwa [pfx2.depSet_exist hlE2, hdep2]
      have hdepe'_eq : pfx3.deps e' = forkDepSet pfx1 C₁ C₂ := by
        rw [hdepe', forkDepSet, forkDepSet, hdeps_ren C₁ hC₁, hdeps_ren C₂ hC₂]
      let ρ' := Function.update ρ e e'
      have hren_old : ∀ (D : Clause ℕ), (∀ l ∈ D, l.1 ∈ pfx1.allVars) →
          renameClause ρ' D = renameClause ρ D := by
        intro D hD
        refine List.map_congr_left fun l hl => ?_
        have hne : l.1 ≠ e := fun h => by
          rcases Finset.mem_union.1 (hD l hl) with hU | hE
          · exact heU (h ▸ hU)
          · exact heE (h ▸ hE)
        simp [ρ', Function.update_of_ne hne]
      have hlenC : (renameClause ρ C).length ≤ W := by
        simpa [renameClause] using hlen C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC))
      have hlenC1 : (renameClause ρ C₁).length ≤ W := by
        have := hlen ((e, true) :: C₁) List.mem_cons_self
        simp only [renameClause, List.length_map, List.length_cons] at this ⊢; omega
      have hlenC2 : (renameClause ρ C₂).length ≤ W := by
        have := hlen ((e, false) :: C₂) (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [renameClause, List.length_map, List.length_cons] at this ⊢; omega
      have hW1 : 1 ≤ W := by omega
      have hsq_le : ((renameClause ρ C).length + (renameClause ρ C₁).length +
          (renameClause ρ C₂).length + 1) ^ 2 ≤ 16 * W ^ 2 := by
        have hsum : (renameClause ρ C).length + (renameClause ρ C₁).length +
            (renameClause ρ C₂).length + 1 ≤ 4 * W := by omega
        nlinarith
      refine ⟨pfx3, L₃, ρ', (hg.trans hg1).mono ?_ ?_, hU3.trans hU2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [hU2]
        dsimp only [k]
        have hmul : kF * (((renameClause ρ C).length + (renameClause ρ C₁).length +
            (renameClause ρ C₂).length + 1) ^ 2 + pfx0.univVars.card) ≤
            kF * (16 * W ^ 2 + pfx0.univVars.card) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · dsimp only [B]; exact max_le (by omega) (by nlinarith)
      · intro v hv
        have hv1 : v ∈ pfx1.allVars :=
          (Finset.union_subset_union hprev.prefix_extends.1 hprev.prefix_extends.2.1) hv
        have hne : v ≠ e := fun h => by
          rcases Finset.mem_union.1 hv1 with hU | hE
          · exact heU (h ▸ hU)
          · exact heE (h ▸ hE)
        simp [ρ', Function.update_of_ne hne, hρ0 v hv]
      · intro u hu
        have hne : u ≠ e := fun h => heU (h ▸ hu)
        simp [ρ', Function.update_of_ne hne, hρU u hu]
      · intro v hv
        simp only [DQBFPrefix.allVars_eq_union, DQBFPrefix.addExist_univVars,
          DQBFPrefix.addExist_existVars, Finset.mem_union,
          Finset.mem_insert] at hv
        rcases hv with hU | rfl | hE
        · have hne : v ≠ e := fun h => heU (h ▸ hU)
          simp only [ρ', Function.update_of_ne hne]
          exact (Finset.union_subset_union hg1.1.1 hg1.1.2.1) (hρall v (Finset.mem_union_left _ hU))
        · simp only [ρ', Function.update_self]; exact Finset.mem_union_right _ he'E
        · have hne : v ≠ e := fun h => heE (h ▸ hE)
          simp only [ρ', Function.update_of_ne hne]
          exact (Finset.union_subset_union hg1.1.1 hg1.1.2.1)
            (hρall v (Finset.mem_union_right _ hE))
      · intro v hv
        simp only [DQBFPrefix.addExist_existVars, Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · simp only [ρ', Function.update_self, DQBFPrefix.addExist_deps_eq]
          exact ⟨he'E, hdepe'_eq⟩
        · have hne : v ≠ e := fun h => heE (h ▸ hv)
          obtain ⟨hvE2, hdep2⟩ := hρE v hv
          simp only [ρ', Function.update_of_ne hne, DQBFPrefix.addExist_deps_eq]
          exact ⟨hg1.1.2.1 hvE2, (hg1.1.2.2 _ hvE2).trans hdep2⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [DQBFPrefix.allVars_eq_union, DQBFPrefix.addExist_univVars,
          DQBFPrefix.addExist_existVars, Finset.mem_union,
          Finset.mem_insert] at hv₁ hv₂
        by_cases h1e : v₁ = e <;> by_cases h2e : v₂ = e
        · exact h1e.trans h2e.symm
        · subst h1e
          simp only [ρ', Function.update_self, Function.update_of_ne h2e] at heq
          have hv2_old : v₂ ∈ pfx1.allVars := by
            rcases hv₂ with hU | h | hE
            · exact Finset.mem_union_left _ hU
            · exact absurd h h2e
            · exact Finset.mem_union_right _ hE
          exact absurd (heq ▸ hρall v₂ hv2_old) he'_fresh
        · subst h2e
          simp only [ρ', Function.update_self, Function.update_of_ne h1e] at heq
          have hv1_old : v₁ ∈ pfx1.allVars := by
            rcases hv₁ with hU | h | hE
            · exact Finset.mem_union_left _ hU
            · exact absurd h h1e
            · exact Finset.mem_union_right _ hE
          exact absurd (heq.symm ▸ hρall v₁ hv1_old) he'_fresh
        · simp only [ρ', Function.update_of_ne h1e, Function.update_of_ne h2e] at heq
          have hv1_old : v₁ ∈ pfx1.allVars := by
            rcases hv₁ with hU | h | hE
            · exact Finset.mem_union_left _ hU
            · exact absurd h h1e
            · exact Finset.mem_union_right _ hE
          have hv2_old : v₂ ∈ pfx1.allVars := by
            rcases hv₂ with hU | h | hE
            · exact Finset.mem_union_left _ hU
            · exact absurd h h2e
            · exact Finset.mem_union_right _ hE
          exact hρinj v₁ hv1_old v₂ hv2_old heq
      · intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · have heq : renameClause ρ' ((e, true) :: C₁) = (e', true) :: renameClause ρ C₁ := by
            simp only [renameClause, List.map_cons, ρ', Function.update_self]
            exact congrArg ((e', true) :: ·) (hren_old C₁ hC₁)
          rw [heq]; exact hpos
        · rcases List.mem_cons.1 hD with rfl | hD
          · have heq : renameClause ρ' ((e, false) :: C₂) = (e', false) :: renameClause ρ C₂ := by
              simp only [renameClause, List.map_cons, ρ', Function.update_self]
              exact congrArg ((e', false) :: ·) (hren_old C₂ hC₂)
            rw [heq]; exact hneg
          · rw [hren_old D (hprev.clauses_in_prefix hφ D hD)]
            exact hg1.subset (hmem D hD)
  obtain ⟨pfx2, L₂, ρ, hg, _, _, _, _, _, _, hmem⟩ :=
    hsim hproof (fun C hC => (length_le_forkResWidth hC).trans (by omega))
  obtain ⟨s, hs, hproof', hsz⟩ := hg.toProof
  have hbot : .falsum ∈ L₂ := by
    have := hmem [] hnil
    simpa [renameClause, clauseToProp_nil] using this
  exact ⟨pfx2, L₂, s, hs.trans (by nlinarith), hproof', hbot, hsz⟩

end Papers.arxiv_2505_20069
