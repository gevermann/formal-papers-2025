module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basel Khouri, Yakir Vizel, "Revisiting
   DRUP-based Interpolants with CaDiCaL 2.0", arXiv:2501.02608,
   https://arxiv.org/abs/2501.02608. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.Interpolation
public import Papers.arxiv_2501_02608.DRUP

/-!
# Craig Interpolation, Sequence Interpolants, and Proof Minimization (`arXiv:2501.02608`)

This module formalizes McMillan's interpolation system on resolution and DRUP refutations
(`main.tex:238-245, 394`), sequence interpolants for `N`-colored (striped) CNFs
(`def:colored_cnf`, `main.tex:247-273`), the bridge to `Cslib.Logic.PL.CNF.IsInterpolant` and
polynomial-size Boolean circuit interpolants (`CslibFrontier`), soundness of single-step and
iterated proof minimization (`Minimizer`, `main.tex:371-387, 396-398`), and a concrete
non-degenerate 3-color striped BMC witness with DRUP deletion steps.

## Main definitions

- `litToProp`, `clauseToProp`: embedding of clauses into `Cslib.Logic.PL.Proposition`.
- `mcmillanAt`: McMillan's binary Craig interpolation system over `CNF.Derivation`.
- `mcmillanColoredAt`, `seqInterpolantOfDerivation`: McMillan's sequence interpolation system over
  `N`-colored CNFs.
- `bmcWitness`, `bmcDRUPProof`: concrete 3-color striped BMC instance and valid DRUP refutation
  with a clause-deletion step.

## Main results

- `mcmillan_isCraigInterpolant`, `drup_exists_craigInterpolant`: Craig interpolant construction
  from resolution and DRUP refutations (`main.tex:238-245`).
- `drup_exists_circuit_interpolant`: linear-size Boolean circuit Craig interpolant from a DRUP
  refutation via `Cslib.Logic.PL.CNF.IsProof.exists_interpolant`.
- `seqInterpolantOfDerivation_isGeneralSequenceInterpolant`,
  `seqInterpolantOfDerivation_isSequenceInterpolant`, `drup_exists_sequenceInterpolant`: sequence
  interpolant extraction from resolution and DRUP refutations of `N`-colored striped CNFs
  (`main.tex:247-273`).
- `minimizer_craigInterpolant_sound`, `minimizer_sequenceInterpolant_sound`,
  `iteratedMinimizer_sound`: soundness of `Minimizer` and iterated proof minimization
  (`main.tex:371-387, 396-398`).
- `bmcWitness_joint_nonvacuity`: unconditional joint non-vacuity witness for the main theorems.
-/

public section

namespace Papers.arxiv_2501_02608

open Cslib.Logic.PL

section ClauseEmbeddingAndMcMillan

variable {V : Type*} [DecidableEq V]

/-- Embed a literal into `Cslib.Logic.PL.Proposition V`. -/
@[expose] def litToProp (l : Literal V) : Proposition V :=
  if l.2 then Proposition.atom l.1 else (Proposition.atom l.1).neg

omit [DecidableEq V] in
/-- Evaluation of `litToProp` agrees with `Literal.eval`. -/
@[simp] theorem propEval_litToProp (σ : V → Bool) (l : Literal V) :
    propEval σ (litToProp l) = Literal.eval σ l := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [litToProp, Bool.false_eq_true, ↓reduceIte]
    rw [propEval_neg, propEval_atom, Literal.eval_mk]
    cases σ v <;> rfl
  · simp [litToProp, Literal.eval_mk]

/-- The sole variable occurring in `litToProp l` is `l.1`. -/
@[simp] theorem propVars_litToProp (l : Literal V) : propVars (litToProp l) = {l.1} := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [litToProp, Bool.false_eq_true, ↓reduceIte]
    rw [propVars_neg, propVars_atom]
  · simp [litToProp]

/-- Embed a clause as a disjunction in `Cslib.Logic.PL.Proposition V`. -/
@[expose] def clauseToProp : Clause V → Proposition V
  | [] => .falsum
  | l :: ls => .or (litToProp l) (clauseToProp ls)

omit [DecidableEq V] in
/-- Evaluation of `clauseToProp` agrees with `Clause.eval`. -/
@[simp] theorem propEval_clauseToProp (σ : V → Bool) (c : Clause V) :
    propEval σ (clauseToProp c) = c.eval σ := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [clauseToProp, Clause.eval_cons, ih]

/-- Variables of `clauseToProp c` are exactly the variables of literals in `c`. -/
theorem mem_propVars_clauseToProp {c : Clause V} {v : V} :
    v ∈ propVars (clauseToProp c) ↔ ∃ b : Bool, (v, b) ∈ c := by
  induction c with
  | nil => simp [clauseToProp]
  | cons l ls ih =>
    simp only [clauseToProp, propVars_or, propVars_litToProp, Finset.mem_union,
      Finset.mem_singleton, ih, List.mem_cons]
    constructor
    · rintro (rfl | ⟨b, hb⟩)
      · exact ⟨l.2, Or.inl rfl⟩
      · exact ⟨b, Or.inr hb⟩
    · rintro ⟨b, hmem | hmem⟩
      · exact Or.inl (congrArg Prod.fst hmem)
      · exact Or.inr ⟨b, hmem⟩

/-- **McMillan's interpolation system (`main.tex:245, 394`)** on a resolution derivation from
`A ++ B`. -/
@[expose] def mcmillanAt (A B : CNF V) : {c : Clause V} → (A ++ B).Derivation c → Proposition V
  | _, .mem (c := c) _ =>
    if c ∈ A then
      clauseToProp (c.filter (fun l ↦ decide (l.1 ∈ B.vars)))
    else
      Proposition.verum
  | _, .resolvent v d₁ d₂ _ _ =>
    if v ∈ B.vars then
      .and (mcmillanAt A B d₁) (mcmillanAt A B d₂)
    else
      .or (mcmillanAt A B d₁) (mcmillanAt A B d₂)

/-- Core inductive invariant of McMillan's interpolation system at any clause `c` of a resolution
derivation from `A ++ B`. -/
theorem mcmillanAt_spec {A B : CNF V} {c : Clause V} (d : (A ++ B).Derivation c) :
    (∀ σ, A.eval σ = true →
      propEval σ (mcmillanAt A B d) = true ∨
        ∃ l ∈ c, l.1 ∉ B.vars ∧ Literal.eval σ l = true) ∧
    (∀ σ, B.eval σ = true → propEval σ (mcmillanAt A B d) = true →
      ∃ l ∈ c, l.1 ∈ B.vars ∧ Literal.eval σ l = true) ∧
    (∀ v ∈ propVars (mcmillanAt A B d), v ∈ A.vars ∧ v ∈ B.vars) := by
  induction d with
  | @mem c hc =>
    dsimp only [mcmillanAt]
    by_cases hcA : c ∈ A
    · simp only [hcA, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro σ hA
        have hc_true : c.eval σ = true := (CNF.eval_eq_true_iff σ A).1 hA c hcA
        rw [Clause.eval_eq_true_iff] at hc_true
        obtain ⟨l, hlc, hσl⟩ := hc_true
        by_cases hlB : l.1 ∈ B.vars
        · left
          rw [propEval_clauseToProp, Clause.eval_eq_true_iff]
          exact ⟨l, List.mem_filter.2 ⟨hlc, decide_eq_true hlB⟩, hσl⟩
        · right
          exact ⟨l, hlc, hlB, (Literal.eval_eq_true_iff σ l).2 hσl⟩
      · intro σ _ hI
        rw [propEval_clauseToProp, Clause.eval_eq_true_iff] at hI
        obtain ⟨l, hlf, hσl⟩ := hI
        rw [List.mem_filter, decide_eq_true_eq] at hlf
        exact ⟨l, hlf.1, hlf.2, (Literal.eval_eq_true_iff σ l).2 hσl⟩
      · intro v hv
        rw [mem_propVars_clauseToProp] at hv
        obtain ⟨b, hb⟩ := hv
        rw [List.mem_filter, decide_eq_true_eq] at hb
        exact ⟨CNF.mem_vars.2 ⟨c, hcA, b, hb.1⟩, hb.2⟩
    · simp only [hcA, ↓reduceIte]
      have hcB : c ∈ B := (List.mem_append.1 hc).resolve_left hcA
      refine ⟨fun _ _ ↦ Or.inl (propEval_verum _), ?_, fun v hv ↦ by
        rw [propVars_verum] at hv
        exact absurd hv (Finset.notMem_empty v)⟩
      intro σ hB _
      have hc_true : c.eval σ = true := (CNF.eval_eq_true_iff σ B).1 hB c hcB
      rw [Clause.eval_eq_true_iff] at hc_true
      obtain ⟨l, hlc, hσl⟩ := hc_true
      exact ⟨l, hlc, CNF.mem_vars.2 ⟨c, hcB, l.2, hlc⟩, (Literal.eval_eq_true_iff σ l).2 hσl⟩
  | @resolvent c₁ c₂ v d₁ d₂ _ _ ih₁ ih₂ =>
    obtain ⟨ihA₁, ihB₁, ihV₁⟩ := ih₁
    obtain ⟨ihA₂, ihB₂, ihV₂⟩ := ih₂
    dsimp only [mcmillanAt]
    by_cases hvB : v ∈ B.vars
    · simp only [hvB, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro σ hA
        rcases ihA₁ σ hA with hI₁ | ⟨l, hl, hlnotB, hσl⟩
        · rcases ihA₂ σ hA with hI₂ | ⟨l, hl, hlnotB, hσl⟩
          · exact Or.inl (by simp [hI₁, hI₂])
          · right
            have hne : l ≠ (v, false) := fun heq ↦ hlnotB (heq ▸ hvB)
            exact ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hlnotB, hσl⟩
        · right
          have hne : l ≠ (v, true) := fun heq ↦ hlnotB (heq ▸ hvB)
          exact ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hlnotB, hσl⟩
      · intro σ hB hI
        simp only [propEval_and, Bool.and_eq_true] at hI
        cases hσv : σ v with
        | false =>
          obtain ⟨l, hl, hlB, hσl⟩ := ihB₁ σ hB hI.1
          have hne : l ≠ (v, true) := by
            rintro rfl
            have := (Literal.eval_eq_true_iff σ (v, true)).1 hσl
            exact Bool.noConfusion (hσv.symm.trans this)
          exact ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hlB, hσl⟩
        | true =>
          obtain ⟨l, hl, hlB, hσl⟩ := ihB₂ σ hB hI.2
          have hne : l ≠ (v, false) := by
            rintro rfl
            have := (Literal.eval_eq_true_iff σ (v, false)).1 hσl
            exact Bool.noConfusion (hσv.symm.trans this)
          exact ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hlB, hσl⟩
      · intro u hu
        simp only [propVars_and, Finset.mem_union] at hu
        exact hu.elim (ihV₁ u) (ihV₂ u)
    · simp only [hvB, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro σ hA
        cases hσv : σ v with
        | false =>
          rcases ihA₁ σ hA with hI₁ | ⟨l, hl, hlnotB, hσl⟩
          · exact Or.inl (by simp [hI₁])
          · right
            have hne : l ≠ (v, true) := by
              rintro rfl
              have := (Literal.eval_eq_true_iff σ (v, true)).1 hσl
              exact Bool.noConfusion (hσv.symm.trans this)
            exact ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hlnotB, hσl⟩
        | true =>
          rcases ihA₂ σ hA with hI₂ | ⟨l, hl, hlnotB, hσl⟩
          · exact Or.inl (by simp [hI₂])
          · right
            have hne : l ≠ (v, false) := by
              rintro rfl
              have := (Literal.eval_eq_true_iff σ (v, false)).1 hσl
              exact Bool.noConfusion (hσv.symm.trans this)
            exact ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hlnotB, hσl⟩
      · intro σ hB hI
        simp only [propEval_or, Bool.or_eq_true] at hI
        rcases hI with hI₁ | hI₂
        · obtain ⟨l, hl, hlB, hσl⟩ := ihB₁ σ hB hI₁
          have hne : l ≠ (v, true) := fun heq ↦ hvB (by simpa [heq] using hlB)
          exact ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hlB, hσl⟩
        · obtain ⟨l, hl, hlB, hσl⟩ := ihB₂ σ hB hI₂
          have hne : l ≠ (v, false) := fun heq ↦ hvB (by simpa [heq] using hlB)
          exact ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hlB, hσl⟩
      · intro u hu
        simp only [propVars_or, Finset.mem_union] at hu
        exact hu.elim (ihV₁ u) (ihV₂ u)

/-- **Craig interpolation via McMillan's system (`main.tex:238-245, 394`)**: any resolution
refutation `d : (A ++ B).Derivation []` yields a valid Craig interpolant `mcmillanAt A B d`. -/
theorem mcmillan_isCraigInterpolant {A B : CNF V} (d : (A ++ B).Derivation []) :
    IsCraigInterpolant A B (mcmillanAt A B d) := by
  obtain ⟨hA, hB, hV⟩ := mcmillanAt_spec d
  rw [isCraigInterpolant_iff]
  refine ⟨fun σ hσ ↦ ?_, fun σ hI ↦ ?_, hV⟩
  · rcases hA σ hσ with h | ⟨_, hl, _, _⟩
    · exact h
    · exact absurd hl List.not_mem_nil
  · cases hBe : B.eval σ with
    | false => rfl
    | true =>
      obtain ⟨_, hl, _, _⟩ := hB σ hBe hI
      exact absurd hl List.not_mem_nil

/-- **DRUP-based Craig interpolation (`main.tex:238-245, 345-362, 394`)**: any valid DRUP
refutation `π` of `A ++ B` yields a Craig interpolant `I : Proposition V` for `⟨A, B⟩`. -/
theorem drup_exists_craigInterpolant {A B : CNF V} {π : List (DRUPStep V)}
    (href : IsDRUPRefutation (A ++ B) π) :
    ∃ I : Proposition V, IsCraigInterpolant A B I := by
  obtain ⟨d⟩ := isDRUPRefutation_toDerivation href
  exact ⟨mcmillanAt A B d, mcmillan_isCraigInterpolant d⟩

/-- **Bridge to `CslibFrontier` feasible interpolation (`main.tex:245`)**: any valid DRUP
refutation of `A.appendShared B` yields a Boolean circuit Craig interpolant of size at most
`4 * ls.length` for the lowered resolution proof `ls`. -/
theorem drup_exists_circuit_interpolant {n : ℕ} {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)} {π : List (DRUPStep (Fin n ⊕ (Y ⊕ Z)))}
    (href : IsDRUPRefutation (A.appendShared B) π) :
    ∃ ls, (A.appendShared B).IsProof ls ∧ [] ∈ ls ∧
      ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1,
        C.size ≤ 4 * ls.length ∧
        A.IsInterpolant B fun a ↦ C.eval Cslib.Circuits.Boolean.interpretation a 0 := by
  obtain ⟨ls, hp, hnil⟩ := isDRUPRefutation_exists_isProof href
  exact ⟨ls, hp, hnil, hp.exists_interpolant hnil⟩

end ClauseEmbeddingAndMcMillan

section SequenceInterpolation

variable {V : Type*} [DecidableEq V]

/-- **McMillan's interpolation system at cut `k`** of an `N`-colored CNF `G` (`main.tex:247-273`).
-/
@[expose] def mcmillanColoredAt {N : ℕ} (G : ColoredCNF V N) (k : ℕ) :
    {c : Clause V} → G.formula.Derivation c → Proposition V
  | _, .mem (c := c) _ =>
    if (G.color c).val < k then
      clauseToProp (c.filter (fun l ↦ decide (l.1 ∈ (G.suffixCNF k).vars)))
    else
      Proposition.verum
  | _, .resolvent v d₁ d₂ _ _ =>
    if v ∈ (G.suffixCNF k).vars then
      .and (mcmillanColoredAt G k d₁) (mcmillanColoredAt G k d₂)
    else
      .or (mcmillanColoredAt G k d₁) (mcmillanColoredAt G k d₂)

/-- Sequence of `N + 1` interpolant formulas `(I₀, ..., I_N)` extracted from a single resolution
refutation `d : G.formula.Derivation []` (`main.tex:264-273`). -/
@[expose] def seqInterpolantOfDerivation {N : ℕ} (G : ColoredCNF V N)
    (d : G.formula.Derivation []) : Fin (N + 1) → Proposition V :=
  fun k ↦ mcmillanColoredAt G k.val d

private theorem mcmillanColoredAt_zero {N : ℕ} (G : ColoredCNF V N) {c : Clause V}
    (d : G.formula.Derivation c) (σ : V → Bool) :
    propEval σ (mcmillanColoredAt G 0 d) = true := by
  induction d with
  | mem _ =>
    simp [mcmillanColoredAt]
  | resolvent v _ _ _ _ ih₁ ih₂ =>
    dsimp only [mcmillanColoredAt]
    split <;> simp [ih₁, ih₂]

private theorem mcmillanColoredAt_end {N : ℕ} (G : ColoredCNF V N) {c : Clause V}
    (d : G.formula.Derivation c) (σ : V → Bool) :
    propEval σ (mcmillanColoredAt G N d) = false := by
  induction d with
  | @mem c _ =>
    dsimp only [mcmillanColoredAt]
    simp only [(G.color c).isLt, ↓reduceIte, G.suffixCNF_end, CNF.vars]
    simp [clauseToProp]
  | resolvent v _ _ _ _ ih₁ ih₂ =>
    dsimp only [mcmillanColoredAt]
    rw [G.suffixCNF_end]
    simp [CNF.vars, ih₁, ih₂]

private theorem mcmillanColoredAt_vars {N : ℕ} (G : ColoredCNF V N) (k : ℕ) {c : Clause V}
    (d : G.formula.Derivation c) :
    ∀ v ∈ propVars (mcmillanColoredAt G k d),
      ∃ hv : v ∈ G.formula.vars,
        (G.minColor v hv).val + 1 ≤ k ∧ k + 1 ≤ (G.maxColor v hv).val + 1 := by
  induction d with
  | @mem c hc =>
    intro v hv
    dsimp only [mcmillanColoredAt] at hv
    by_cases hlt : (G.color c).val < k
    · simp only [hlt, ↓reduceIte, mem_propVars_clauseToProp] at hv
      obtain ⟨b, hb⟩ := hv
      rw [List.mem_filter, decide_eq_true_eq] at hb
      have hvG : v ∈ G.formula.vars := CNF.mem_vars.2 ⟨c, hc, b, hb.1⟩
      have hmin_le : G.minColor v hvG ≤ G.color c :=
        G.minColor_le hvG (ColoredCNF.mem_varColors_iff.2
          ⟨c, ColoredCNF.mem_partition_iff.2 ⟨hc, rfl⟩, b, hb.1⟩)
      have hvB := CNF.mem_vars.1 hb.2
      obtain ⟨c₂, hc₂, b₂, hb₂⟩ := hvB
      rw [ColoredCNF.mem_suffixCNF_iff] at hc₂
      have hle_max : G.color c₂ ≤ G.maxColor v hvG :=
        G.le_maxColor hvG (ColoredCNF.mem_varColors_iff.2
          ⟨c₂, ColoredCNF.mem_partition_iff.2 ⟨hc₂.1, rfl⟩, b₂, hb₂⟩)
      exact ⟨hvG, by omega, by omega⟩
    · simp only [hlt, ↓reduceIte, propVars_verum] at hv
      exact absurd hv (Finset.notMem_empty v)
  | resolvent v _ _ _ _ ih₁ ih₂ =>
    intro u hu
    dsimp only [mcmillanColoredAt] at hu
    by_cases hvB : v ∈ (G.suffixCNF k).vars
    · simp only [hvB, ↓reduceIte, propVars_and, Finset.mem_union] at hu
      exact hu.elim (ih₁ u) (ih₂ u)
    · simp only [hvB, ↓reduceIte, propVars_or, Finset.mem_union] at hu
      exact hu.elim (ih₁ u) (ih₂ u)

omit [DecidableEq V] in
private theorem suffixCNF_vars_succ_subset {N : ℕ} (G : ColoredCNF V N) (k : ℕ) :
    (G.suffixCNF (k + 1)).vars ⊆ (G.suffixCNF k).vars := by
  intro v hv
  rw [CNF.mem_vars] at hv ⊢
  obtain ⟨c, hc, b, hb⟩ := hv
  rw [ColoredCNF.mem_suffixCNF_iff] at hc
  exact ⟨c, ColoredCNF.mem_suffixCNF_iff.2 ⟨hc.1, Nat.le_of_succ_le hc.2⟩, b, hb⟩

private theorem mcmillanColoredAt_step_inv {N : ℕ} (G : ColoredCNF V N) (i : Fin N)
    {c : Clause V} (d : G.formula.Derivation c) {σ : V → Bool}
    (hpart : (G.partition i).eval σ = true) :
    propEval σ (mcmillanColoredAt G i.val d) = true →
      propEval σ (mcmillanColoredAt G (i.val + 1) d) = true ∨
        ∃ l ∈ c, l.1 ∈ (G.suffixCNF i.val).vars ∧
          l.1 ∉ (G.suffixCNF (i.val + 1)).vars ∧ Literal.eval σ l = true := by
  induction d with
  | @mem c hc =>
    intro hprev
    dsimp only [mcmillanColoredAt] at hprev ⊢
    by_cases hlt : (G.color c).val < i.val
    · have hlt' : (G.color c).val < i.val + 1 := Nat.lt_succ_of_lt hlt
      simp only [hlt, ↓reduceIte, propEval_clauseToProp, Clause.eval_eq_true_iff] at hprev
      simp only [hlt', ↓reduceIte]
      obtain ⟨l, hlf, hσl⟩ := hprev
      rw [List.mem_filter, decide_eq_true_eq] at hlf
      by_cases hlS : l.1 ∈ (G.suffixCNF (i.val + 1)).vars
      · left
        rw [propEval_clauseToProp, Clause.eval_eq_true_iff]
        exact ⟨l, List.mem_filter.2 ⟨hlf.1, decide_eq_true hlS⟩, hσl⟩
      · right
        exact ⟨l, hlf.1, hlf.2, hlS, (Literal.eval_eq_true_iff σ l).2 hσl⟩
    · by_cases heq : (G.color c).val = i.val
      · have hlt' : (G.color c).val < i.val + 1 := by omega
        simp only [hlt', ↓reduceIte]
        have hc_part : c ∈ G.partition i :=
          ColoredCNF.mem_partition_iff.2 ⟨hc, Fin.ext heq⟩
        have hc_true : c.eval σ = true := (CNF.eval_eq_true_iff σ (G.partition i)).1 hpart c hc_part
        rw [Clause.eval_eq_true_iff] at hc_true
        obtain ⟨l, hlc, hσl⟩ := hc_true
        have hlS₀ : l.1 ∈ (G.suffixCNF i.val).vars :=
          CNF.mem_vars.2 ⟨c, ColoredCNF.mem_suffixCNF_iff.2 ⟨hc, by omega⟩, l.2, hlc⟩
        by_cases hlS₁ : l.1 ∈ (G.suffixCNF (i.val + 1)).vars
        · left
          rw [propEval_clauseToProp, Clause.eval_eq_true_iff]
          exact ⟨l, List.mem_filter.2 ⟨hlc, decide_eq_true hlS₁⟩, hσl⟩
        · right
          exact ⟨l, hlc, hlS₀, hlS₁, (Literal.eval_eq_true_iff σ l).2 hσl⟩
      · have hnot' : ¬ (G.color c).val < i.val + 1 := by omega
        simp only [hnot', ↓reduceIte]
        exact Or.inl (propEval_verum σ)
  | @resolvent c₁ c₂ v d₁ d₂ _ _ ih₁ ih₂ =>
    intro hprev
    dsimp only [mcmillanColoredAt] at hprev ⊢
    by_cases hvS₁ : v ∈ (G.suffixCNF (i.val + 1)).vars
    · have hvS₀ : v ∈ (G.suffixCNF i.val).vars := suffixCNF_vars_succ_subset G i.val hvS₁
      simp only [hvS₀, ↓reduceIte, propEval_and, Bool.and_eq_true] at hprev
      simp only [hvS₁, ↓reduceIte]
      rcases ih₁ hprev.1 with h1 | ⟨l, hl, hlS₀, hlnotS₁, hσl⟩
      · rcases ih₂ hprev.2 with h2 | ⟨l, hl, hlS₀, hlnotS₁, hσl⟩
        · exact Or.inl (by simp [h1, h2])
        · right
          have hne : l ≠ (v, false) := fun heq ↦ hlnotS₁ (heq ▸ hvS₁)
          exact ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hlS₀, hlnotS₁, hσl⟩
      · right
        have hne : l ≠ (v, true) := fun heq ↦ hlnotS₁ (heq ▸ hvS₁)
        exact ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hlS₀, hlnotS₁, hσl⟩
    · by_cases hvS₀ : v ∈ (G.suffixCNF i.val).vars
      · simp only [hvS₀, ↓reduceIte, propEval_and, Bool.and_eq_true] at hprev
        simp only [hvS₁, ↓reduceIte]
        cases hσv : σ v with
        | false =>
          rcases ih₁ hprev.1 with h1 | ⟨l, hl, hlS₀, hlnotS₁, hσl⟩
          · exact Or.inl (by simp [h1])
          · right
            have hne : l ≠ (v, true) := by
              rintro rfl
              have := (Literal.eval_eq_true_iff σ (v, true)).1 hσl
              exact Bool.noConfusion (hσv.symm.trans this)
            exact ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hlS₀, hlnotS₁, hσl⟩
        | true =>
          rcases ih₂ hprev.2 with h2 | ⟨l, hl, hlS₀, hlnotS₁, hσl⟩
          · exact Or.inl (by simp [h2])
          · right
            have hne : l ≠ (v, false) := by
              rintro rfl
              have := (Literal.eval_eq_true_iff σ (v, false)).1 hσl
              exact Bool.noConfusion (hσv.symm.trans this)
            exact ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hlS₀, hlnotS₁, hσl⟩
      · simp only [hvS₀, ↓reduceIte, propEval_or, Bool.or_eq_true] at hprev
        simp only [hvS₁, ↓reduceIte]
        rcases hprev with h1 | h2
        · rcases ih₁ h1 with h1' | ⟨l, hl, hlS₀, hlnotS₁, hσl⟩
          · exact Or.inl (by simp [h1'])
          · right
            have hne : l ≠ (v, true) := fun heq ↦ hvS₀ (by simpa [heq] using hlS₀)
            exact ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hlS₀, hlnotS₁, hσl⟩
        · rcases ih₂ h2 with h2' | ⟨l, hl, hlS₀, hlnotS₁, hσl⟩
          · exact Or.inl (by simp [h2'])
          · right
            have hne : l ≠ (v, false) := fun heq ↦ hvS₀ (by simpa [heq] using hlS₀)
            exact ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hlS₀, hlnotS₁, hσl⟩

/-- **General sequence interpolation for arbitrary `N`-colored CNFs (`main.tex:247-273`)**:
`seqInterpolantOfDerivation G d` satisfies `IsGeneralSequenceInterpolant G`. -/
theorem seqInterpolantOfDerivation_isGeneralSequenceInterpolant {N : ℕ} (G : ColoredCNF V N)
    (d : G.formula.Derivation []) :
    IsGeneralSequenceInterpolant G (seqInterpolantOfDerivation G d) := by
  rw [isGeneralSequenceInterpolant_iff]
  refine ⟨fun σ ↦ mcmillanColoredAt_zero G d σ, fun σ ↦ mcmillanColoredAt_end G d σ, ?_, ?_⟩
  · intro i σ hprev hpart
    rcases mcmillanColoredAt_step_inv G i d hpart hprev with hnext | ⟨_, hl, _, _, _⟩
    · exact hnext
    · exact absurd hl List.not_mem_nil
  · intro i v hv
    exact mcmillanColoredAt_vars G i.val d v hv

/-- **Sequence interpolation for `N`-colored striped CNFs (`main.tex:264-273`)**: on any striped
`N`-colored CNF `G`, `seqInterpolantOfDerivation G d` satisfies `IsSequenceInterpolant G` with
exact adjacent variable colors `κ_↓(v) = i ∧ κ_↑(v) = i + 1`. -/
theorem seqInterpolantOfDerivation_isSequenceInterpolant {N : ℕ} {G : ColoredCNF V N}
    (hstr : G.IsStriped) (d : G.formula.Derivation []) :
    IsSequenceInterpolant G (seqInterpolantOfDerivation G d) :=
  (seqInterpolantOfDerivation_isGeneralSequenceInterpolant G d).toSequenceInterpolant hstr

/-- **End-to-end DRUP-based sequence interpolation (`main.tex:247-273, 308-310, 345-362`)**: any
valid DRUP refutation `π` of a striped `N`-colored CNF `G` yields a sequence interpolant
`I : Fin (N + 1) → Proposition V` satisfying `IsSequenceInterpolant G I`. -/
theorem drup_exists_sequenceInterpolant {N : ℕ} {G : ColoredCNF V N}
    (hstr : G.IsStriped) {π : List (DRUPStep V)} (href : IsDRUPRefutation G.formula π) :
    ∃ I : Fin (N + 1) → Proposition V, IsSequenceInterpolant G I := by
  obtain ⟨d⟩ := isDRUPRefutation_toDerivation href
  exact ⟨seqInterpolantOfDerivation G d, seqInterpolantOfDerivation_isSequenceInterpolant hstr d⟩

end SequenceInterpolation

section ProofMinimization

variable {V : Type*} [DecidableEq V]

/-- Any Craig interpolant of subformulas `A_core ⊆ A`, `B_core ⊆ B` is a Craig interpolant of
`⟨A, B⟩`. -/
theorem craigInterpolant_of_subset {A_core A B_core B : CNF V} {I : Proposition V}
    (hA : A_core ⊆ A) (hB : B_core ⊆ B) (hI : IsCraigInterpolant A_core B_core I) :
    IsCraigInterpolant A B I := by
  obtain ⟨h1, h2, h3⟩ := isCraigInterpolant_iff.1 hI
  rw [isCraigInterpolant_iff]
  refine ⟨fun σ hσ ↦ h1 σ ?_, fun σ hσ ↦ ?_, fun v hv ↦ ?_⟩
  · rw [CNF.eval_eq_true_iff] at hσ ⊢
    exact fun c hc ↦ hσ c (hA hc)
  · cases hBe : B.eval σ with
    | false => rfl
    | true =>
      have hBc : B_core.eval σ = true := by
        rw [CNF.eval_eq_true_iff] at hBe ⊢
        exact fun c hc ↦ hBe c (hB hc)
      exact Bool.noConfusion (hBc.symm.trans (h2 σ hσ))
  · obtain ⟨hvA, hvB⟩ := h3 v hv
    rw [CNF.mem_vars] at hvA hvB
    obtain ⟨cA, hcA, bA, hbA⟩ := hvA
    obtain ⟨cB, hcB, bB, hbB⟩ := hvB
    exact ⟨CNF.mem_vars.2 ⟨cA, hA hcA, bA, hbA⟩, CNF.mem_vars.2 ⟨cB, hB hcB, bB, hbB⟩⟩

/-- **Soundness of `Minimizer` for Craig interpolation (`main.tex:371-387`)**: given a valid DRUP
refutation `π` of `A ++ B`, extracting `core := (trimDRUP strat (A ++ B) π).coreOriginal`
and splitting it into `A_core := core.filter (· ∈ A)` and `B_core := core.filter (· ∈ B)` yields
an unsatisfiable sub-problem `A_core ++ B_core` whose re-solved DRUP refutation `π_min` is valid
for `A ++ B` and produces valid Craig interpolants for `⟨A, B⟩`. -/
theorem minimizer_craigInterpolant_sound (strat : UnitSelectionStrategy V) {A B : CNF V}
    {π : List (DRUPStep V)} (href : IsDRUPRefutation (A ++ B) π) :
    let core := (trimDRUP strat (A ++ B) π).coreOriginal
    let A_core := core.filter (fun c ↦ decide (c ∈ A))
    let B_core := core.filter (fun c ↦ decide (c ∈ B))
    A_core ⊆ A ∧ B_core ⊆ B ∧ ¬ CNF.Satisfiable (A_core ++ B_core) ∧
    (∀ π_min, IsDRUPRefutation (A_core ++ B_core) π_min →
      IsDRUPRefutation (A ++ B) π_min ∧
      (∃ I, IsCraigInterpolant A_core B_core I) ∧
      (∀ I, IsCraigInterpolant A_core B_core I → IsCraigInterpolant A B I)) := by
  set core := (trimDRUP strat (A ++ B) π).coreOriginal
  set A_core := core.filter (fun c ↦ decide (c ∈ A))
  set B_core := core.filter (fun c ↦ decide (c ∈ B))
  obtain ⟨hcore_sub, hcore_unsat⟩ := trimDRUP_extracts_unsat_core strat href
  have hA_sub : A_core ⊆ A := fun c hc ↦ of_decide_eq_true (List.mem_filter.1 hc).2
  have hB_sub : B_core ⊆ B := fun c hc ↦ of_decide_eq_true (List.mem_filter.1 hc).2
  have hcore_in_AB : core ⊆ A_core ++ B_core := by
    intro c hc
    rcases List.mem_append.1 (hcore_sub hc) with hcA | hcB
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨hc, decide_eq_true hcA⟩)
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨hc, decide_eq_true hcB⟩)
  have hAB_sub : A_core ++ B_core ⊆ A ++ B := by
    intro c hc
    rcases List.mem_append.1 hc with h1 | h2
    · exact List.mem_append_left _ (hA_sub h1)
    · exact List.mem_append_right _ (hB_sub h2)
  have hunsat : ¬ CNF.Satisfiable (A_core ++ B_core) := by
    rintro ⟨σ, hσ⟩
    apply hcore_unsat
    refine ⟨σ, (CNF.eval_eq_true_iff σ core).2 (fun c hc ↦ ?_)⟩
    exact (CNF.eval_eq_true_iff σ (A_core ++ B_core)).1 hσ c (hcore_in_AB hc)
  refine ⟨hA_sub, hB_sub, hunsat, fun π_min hmin ↦ ?_⟩
  exact ⟨hmin.mono hAB_sub, drup_exists_craigInterpolant hmin,
    fun I hI ↦ craigInterpolant_of_subset hA_sub hB_sub hI⟩

/-- Any general sequence interpolant of a subformula `G.restrictFormula H` (`H ⊆ G.formula`) is a
valid general sequence interpolant of `G`. -/
theorem generalSequenceInterpolant_of_restrictFormula {N : ℕ} {G : ColoredCNF V N} {H : CNF V}
    (hsub : H ⊆ G.formula) {I : Fin (N + 1) → Proposition V}
    (hI : IsGeneralSequenceInterpolant (G.restrictFormula H) I) :
    IsGeneralSequenceInterpolant G I := by
  obtain ⟨h0, hN, hstep, hvars⟩ := isGeneralSequenceInterpolant_iff.1 hI
  rw [isGeneralSequenceInterpolant_iff]
  refine ⟨h0, hN, fun i σ hprev hpart ↦ hstep i σ hprev ?_, fun i v hv ↦ ?_⟩
  · rw [CNF.eval_eq_true_iff] at hpart ⊢
    intro c hc
    rw [ColoredCNF.mem_partition_iff] at hc
    exact hpart c (ColoredCNF.mem_partition_iff.2 ⟨hsub hc.1, hc.2⟩)
  · obtain ⟨hvH, hlo, hhi⟩ := hvars i v hv
    have hvG : v ∈ G.formula.vars := by
      rw [CNF.mem_vars] at hvH ⊢
      obtain ⟨c, hc, b, hb⟩ := hvH
      exact ⟨c, hsub hc, b, hb⟩
    have hmin : G.minColor v hvG ≤ (G.restrictFormula H).minColor v hvH :=
      G.minColor_le hvG
        (ColoredCNF.varColors_restrictFormula_subset hsub v
          ((G.restrictFormula H).minColor_mem hvH))
    have hmax : (G.restrictFormula H).maxColor v hvH ≤ G.maxColor v hvG :=
      G.le_maxColor hvG
        (ColoredCNF.varColors_restrictFormula_subset hsub v
          ((G.restrictFormula H).maxColor_mem hvH))
    exact ⟨hvG, by omega, by omega⟩

/-- On a striped `N`-colored CNF `G`, any sequence interpolant of a subformula
`G.restrictFormula H` (`H ⊆ G.formula`) is a valid sequence interpolant of `G` with exact
adjacent colors `κ_↓^G(v) = i ∧ κ_↑^G(v) = i + 1` (`main.tex:371-387`). -/
theorem sequenceInterpolant_of_restrictFormula {N : ℕ} {G : ColoredCNF V N} {H : CNF V}
    (hstr : G.IsStriped) (hsub : H ⊆ G.formula) {I : Fin (N + 1) → Proposition V}
    (hI : IsSequenceInterpolant (G.restrictFormula H) I) :
    IsSequenceInterpolant G I := by
  obtain ⟨h0, hN, hstep, hvars⟩ := isSequenceInterpolant_iff.1 hI
  have hgen : IsGeneralSequenceInterpolant (G.restrictFormula H) I := by
    rw [isGeneralSequenceInterpolant_iff]
    refine ⟨h0, hN, hstep, fun i v hv ↦ ?_⟩
    obtain ⟨hvH, hlo, hhi⟩ := hvars i v hv
    exact ⟨hvH, by omega, by omega⟩
  exact (generalSequenceInterpolant_of_restrictFormula hsub hgen).toSequenceInterpolant hstr

/-- **Soundness of `Minimizer` for sequence interpolation (`main.tex:371-387`)**: given a striped
`N`-colored CNF `G` and a valid DRUP refutation `π` of `G.formula`, the extracted core
`G_core := G.restrictFormula (trimDRUP strat G.formula π).coreOriginal` is striped and
unsatisfiable, any re-solved DRUP refutation `π_min` of `G_core.formula` is valid for `G.formula`,
and every sequence interpolant computed from `G_core` is a valid sequence interpolant for `G`. -/
theorem minimizer_sequenceInterpolant_sound (strat : UnitSelectionStrategy V) {N : ℕ}
    {G : ColoredCNF V N} (hstr : G.IsStriped) {π : List (DRUPStep V)}
    (href : IsDRUPRefutation G.formula π) :
    let G_core := G.restrictFormula (trimDRUP strat G.formula π).coreOriginal
    G_core.formula ⊆ G.formula ∧ G_core.IsStriped ∧ ¬ G_core.formula.Satisfiable ∧
    (∀ π_min, IsDRUPRefutation G_core.formula π_min →
      IsDRUPRefutation G.formula π_min ∧
      (∃ I, IsSequenceInterpolant G_core I) ∧
      (∀ I, IsSequenceInterpolant G_core I → IsSequenceInterpolant G I)) := by
  obtain ⟨hsub, hunsat⟩ := trimDRUP_extracts_unsat_core strat href
  have hstr_core : (G.restrictFormula (trimDRUP strat G.formula π).coreOriginal).IsStriped :=
    hstr.restrictFormula hsub
  refine ⟨hsub, hstr_core, hunsat, fun π_min hmin ↦ ?_⟩
  exact ⟨hmin.mono hsub, drup_exists_sequenceInterpolant hstr_core hmin,
    fun I hI ↦ sequenceInterpolant_of_restrictFormula hstr hsub hI⟩

/-- **Iterated minimization soundness (`main.tex:398`)**: repeating `m` steps of
`trim()` + re-solve preserves monotone core inclusion `H_m ⊆ ... ⊆ H_0 = G.formula`,
unsatisfiability, stripedness, and sequence-interpolant validity for the original `G`. -/
theorem iteratedMinimizer_sound {N m : ℕ} {G : ColoredCNF V N} (hstr : G.IsStriped)
    (H : Fin (m + 1) → CNF V) (π : Fin (m + 1) → List (DRUPStep V))
    (strat : Fin m → UnitSelectionStrategy V)
    (hinit : H 0 = G.formula)
    (hstep : ∀ j : Fin m,
      H j.succ = (trimDRUP (strat j) (H j.castSucc) (π j.castSucc)).coreOriginal)
    (href : ∀ j : Fin (m + 1), IsDRUPRefutation (H j) (π j)) :
    (∀ j : Fin m, H j.succ ⊆ H j.castSucc) ∧
    H (Fin.last m) ⊆ G.formula ∧
    (∀ j : Fin (m + 1), ¬ (H j).Satisfiable) ∧
    (G.restrictFormula (H (Fin.last m))).IsStriped ∧
    (∃ I, IsSequenceInterpolant (G.restrictFormula (H (Fin.last m))) I) ∧
    (∀ I, IsSequenceInterpolant (G.restrictFormula (H (Fin.last m))) I →
      IsSequenceInterpolant G I) := by
  have hmono : ∀ j : Fin m, H j.succ ⊆ H j.castSucc := by
    intro j
    rw [hstep j]
    exact trimDRUP_coreOriginal_subset (strat j) (href j.castSucc)
  have hsub_all : ∀ k : ℕ, (hk : k ≤ m) → H ⟨k, Nat.lt_succ_of_le hk⟩ ⊆ G.formula := by
    intro k hk
    induction k with
    | zero => exact hinit ▸ List.Subset.refl _
    | succ r ih =>
      have hr : r < m := Nat.lt_of_succ_le hk
      exact List.Subset.trans (hmono ⟨r, hr⟩) (ih (Nat.le_of_lt hr))
  have hsub_last : H (Fin.last m) ⊆ G.formula := hsub_all m le_rfl
  have hstr_last : (G.restrictFormula (H (Fin.last m))).IsStriped :=
    hstr.restrictFormula hsub_last
  refine ⟨hmono, hsub_last, fun j ↦ isDRUPRefutation_not_satisfiable (href j), hstr_last,
    drup_exists_sequenceInterpolant hstr_last (href (Fin.last m)),
    fun I hI ↦ sequenceInterpolant_of_restrictFormula hstr hsub_last hI⟩

end ProofMinimization

section ConcreteBMCWitness

/-- A concrete non-degenerate 3-color striped BMC formula (`main.tex:247-276`):
- Color `0` (`Init ∧ Tr₀`): `s₀`, `¬s₀ ∨ a₁`, `¬a₁ ∨ s₁` (variables `0, 1, 2`)
- Color `1` (`Tr₁` + redundant clause): `¬s₁ ∨ s₂`, `s₁ ∨ u` (variables `2, 3, 5`)
- Color `2` (`Bad`): `¬s₂ ∨ a₃`, `¬a₃` (variables `3, 4`) -/
@[expose] def bmcWitness : ColoredCNF ℕ 3 where
  formula :=
    [ [(0, true)],
      [(0, false), (1, true)],
      [(1, false), (2, true)],
      [(2, false), (3, true)],
      [(2, true), (5, true)],
      [(3, false), (4, true)],
      [(4, false)] ]
  color c :=
    if c = [(0, true)] || c = [(0, false), (1, true)] || c = [(1, false), (2, true)] then
      ⟨0, by decide⟩
    else if c = [(2, false), (3, true)] || c = [(2, true), (5, true)] then
      ⟨1, by decide⟩
    else
      ⟨2, by decide⟩

/-- Explicit DRUP refutation of `bmcWitness.formula` including learned clauses and a clause
deletion step (`deleted = true`). -/
@[expose] def bmcDRUPProof : List (DRUPStep ℕ) :=
  [ ⟨[(2, true)], false⟩,
    ⟨[(0, true)], true⟩,
    ⟨[(3, true)], false⟩,
    ⟨[], false⟩ ]

/-- **Joint non-vacuity witness on a genuine intended-domain 3-step BMC instance**:
unconditionally certifies that `bmcWitness` is striped, `bmcDRUPProof` is a valid DRUP refutation
containing a clause-deletion step, `bmcWitness` is unsatisfiable, and `bmcWitness` admits a valid
sequence interpolant. -/
theorem bmcWitness_joint_nonvacuity :
    bmcWitness.IsStriped ∧
    IsDRUPRefutation bmcWitness.formula bmcDRUPProof ∧
    ¬ bmcWitness.formula.Satisfiable ∧
    (∃ I, IsSequenceInterpolant bmcWitness I) ∧
    (∃ s ∈ bmcDRUPProof, s.deleted = true) := by
  have hstr : bmcWitness.IsStriped := by
    rw [ColoredCNF.isStriped_iff]
    intro v hv
    have hv' : v ∈ ([0, 0, 1, 1, 2, 2, 3, 2, 5, 3, 4, 4] : List ℕ) := by
      simpa [bmcWitness, CNF.vars] using hv
    have hcase : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      omega
    have hmin_ge : ∀ (a : Fin 3), (∀ i ∈ bmcWitness.varColors v, a ≤ i) →
        a ≤ bmcWitness.minColor v hv := fun a ha ↦
      ha _ (bmcWitness.minColor_mem hv)
    have hmax_le : ∀ (b : Fin 3), (∀ i ∈ bmcWitness.varColors v, i ≤ b) →
        bmcWitness.maxColor v hv ≤ b := fun b hb ↦
      hb _ (bmcWitness.maxColor_mem hv)
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
    · have hmax : (bmcWitness.maxColor 0 hv).val ≤ 0 := hmax_le ⟨0, by decide⟩ (by decide)
      omega
    · have hmax : (bmcWitness.maxColor 1 hv).val ≤ 0 := hmax_le ⟨0, by decide⟩ (by decide)
      omega
    · have hmax : (bmcWitness.maxColor 2 hv).val ≤ 1 := hmax_le ⟨1, by decide⟩ (by decide)
      omega
    · have hmin : 1 ≤ (bmcWitness.minColor 3 hv).val := hmin_ge ⟨1, by decide⟩ (by decide)
      have hmax : (bmcWitness.maxColor 3 hv).val ≤ 2 := hmax_le ⟨2, by decide⟩ (by decide)
      omega
    · have hmin : 2 ≤ (bmcWitness.minColor 4 hv).val := hmin_ge ⟨2, by decide⟩ (by decide)
      have hmax : (bmcWitness.maxColor 4 hv).val ≤ 2 := hmax_le ⟨2, by decide⟩ (by decide)
      omega
    · have hmin : 1 ≤ (bmcWitness.minColor 5 hv).val := hmin_ge ⟨1, by decide⟩ (by decide)
      have hmax : (bmcWitness.maxColor 5 hv).val ≤ 1 := hmax_le ⟨1, by decide⟩ (by decide)
      omega
  have href : IsDRUPRefutation bmcWitness.formula bmcDRUPProof :=
    isDRUPRefutation_iff.2 ⟨validateDRUPForward_eq_true_iff.1 (by decide), rfl⟩
  exact ⟨hstr, href, isDRUPRefutation_not_satisfiable href,
    drup_exists_sequenceInterpolant hstr href,
    ⟨⟨[(0, true)], true⟩, by simp [bmcDRUPProof], rfl⟩⟩

end ConcreteBMCWitness

end Papers.arxiv_2501_02608
