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
# Multi-Output d-SDNNF Gate Sequences

Reusable gate-sequence combinators (`GateSeq`, `addGate`, `shiftStep`, `concat`, `addOrList`,
`buildTable`) supporting bottom-up d-SDNNF compilation over nice tree decompositions in
`CNFFPTCompile.lean`.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Multi-Output d-SDNNF Gate Sequences for Nice-TD Compilation -/

section MultiDSDNNF

variable {V : Type*}

/-- A multi-output d-SDNNF circuit over vtree `τ`, carrying a canonical root `false` gate at
`circ.output`. -/
structure GateSeq (V : Type*) (τ : Vtree V) where
  /-- Underlying NNF circuit. -/
  circ : NNFCircuit V
  /-- Gate-to-vtree-position labeling. -/
  lam : Fin circ.numGates → {p : List Bool // p ∈ τ.ValidPos}
  /-- Witness that `circ` is a d-SDNNF structured by `(τ, lam)`. -/
  hds : circ.IsDSDNNF τ lam
  /-- Canonical output gate is `.const false`. -/
  hfalse : circ.gates circ.output = .const false
  /-- Canonical output gate sits at the root vtree position `[]`. -/
  hlam0 : (lam circ.output).1 = []

namespace GateSeq

/-- Evaluate gate `g` of `M` under assignment `α`. -/
@[expose] def eval {τ : Vtree V} (M : GateSeq V τ) (α : V → Bool) (g : Fin M.circ.numGates) :
    Bool :=
  M.circ.evalGate α g

lemma eval_output {τ : Vtree V} (M : GateSeq V τ) (α : V → Bool) :
    M.eval α M.circ.output = false := by
  rw [eval, M.circ.evalGate_const M.hfalse]

/-- Single-gate `GateSeq` containing only `.const false` at root position `[]`. -/
@[expose] def base (τ : Vtree V) : GateSeq V τ where
  circ :=
    { numGates := 1
      gates := fun _ ↦ .const false
      output := ⟨0, Nat.zero_lt_one⟩ }
  lam := fun _ ↦ ⟨[], τ.nil_mem_validPos⟩
  hds :=
    ⟨⟨fun _ ↦ by
        rw [NNFCircuit.subcircuitVars_const rfl]
        exact Set.empty_subset _,
      (fun _ _ _ h ↦ by cases h),
      (fun _ _ _ h ↦ by cases h)⟩,
     (fun _ _ _ h ↦ by cases h)⟩
  hfalse := rfl
  hlam0 := rfl

lemma base_numGates (τ : Vtree V) : (base τ).circ.numGates = 1 := by rfl

/-- Append a single new gate `newG` at vtree position `newP` to `M`. -/
@[expose] def addGate {τ : Vtree V} (M : GateSeq V τ)
    (newG : NNFGate V (Fin M.circ.numGates))
    (newP : {p : List Bool // p ∈ τ.ValidPos})
    (hnew_vars : match newG with
      | .const _ => True
      | .lit v _ => v ∈ τ.posVars newP.1
      | .and g₁ g₂ =>
          τ.isInternalPos newP.1 ∧
          ((newP.1 ++ [false] <+: (M.lam g₁).1 ∧ newP.1 ++ [true] <+: (M.lam g₂).1) ∨
           (newP.1 ++ [true] <+: (M.lam g₁).1 ∧ newP.1 ++ [false] <+: (M.lam g₂).1))
      | .or g₁ g₂ => newP = M.lam g₁ ∧ newP = M.lam g₂)
    (hnew_det : ∀ g₁ g₂, newG = .or g₁ g₂ →
      ∀ α, ¬ (M.eval α g₁ = true ∧ M.eval α g₂ = true)) :
    GateSeq V τ :=
  let n := M.circ.numGates
  let C' : NNFCircuit V :=
    { numGates := n + 1
      gates := fun i ↦
        if h : i.val < n then M.circ.gates ⟨i.val, h⟩
        else
          match newG with
          | .const b => .const b
          | .lit v pos => .lit v pos
          | .and g₁ g₂ =>
              .and ⟨g₁.1, by have := g₁.2; have := i.2; omega⟩
                   ⟨g₂.1, by have := g₂.2; have := i.2; omega⟩
          | .or g₁ g₂ =>
              .or ⟨g₁.1, by have := g₁.2; have := i.2; omega⟩
                  ⟨g₂.1, by have := g₂.2; have := i.2; omega⟩
      output := ⟨M.circ.output.1, Nat.lt_succ_of_lt M.circ.output.2⟩ }
  let lam' : Fin (n + 1) → {p : List Bool // p ∈ τ.ValidPos} := fun i ↦
    if h : i.val < n then M.lam ⟨i.val, h⟩ else newP
  have hsub_old : ∀ (k : ℕ) (hk : k < n),
      C'.subcircuitVars ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.subcircuitVars ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hg_eq : C'.gates ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.gates ⟨k, hk⟩ := by
        dsimp only [C']; simp [hk]
      cases hm : M.circ.gates ⟨k, hk⟩ with
      | const b =>
        rw [C'.subcircuitVars_const (hg_eq.trans hm), M.circ.subcircuitVars_const hm]
      | lit v pos =>
        rw [C'.subcircuitVars_lit (hg_eq.trans hm), M.circ.subcircuitVars_lit hm]
      | and g₁ g₂ =>
        rw [C'.subcircuitVars_and (hg_eq.trans hm), M.circ.subcircuitVars_and hm,
          ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
      | or g₁ g₂ =>
        rw [C'.subcircuitVars_or (hg_eq.trans hm), M.circ.subcircuitVars_or hm,
          ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
  have heval_old : ∀ (α : V → Bool) (k : ℕ) (hk : k < n),
      C'.evalGate α ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.evalGate α ⟨k, hk⟩ := by
    intro α k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hg_eq : C'.gates ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.gates ⟨k, hk⟩ := by
        dsimp only [C']; simp [hk]
      cases hm : M.circ.gates ⟨k, hk⟩ with
      | const b => rw [C'.evalGate_const (hg_eq.trans hm), M.circ.evalGate_const hm]
      | lit v pos => rw [C'.evalGate_lit (hg_eq.trans hm), M.circ.evalGate_lit hm]
      | and g₁ g₂ =>
        rw [C'.evalGate_and (hg_eq.trans hm), M.circ.evalGate_and hm,
          ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
      | or g₁ g₂ =>
        rw [C'.evalGate_or (hg_eq.trans hm), M.circ.evalGate_or hm,
          ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
  have hstr' : C'.IsStructuredBy τ lam' := by
    refine ⟨?_, ?_, ?_⟩
    · intro g
      cases g with
      | mk gv hgv =>
        by_cases hg : gv < n
        · have hlam : lam' ⟨gv, hgv⟩ = M.lam ⟨gv, hg⟩ := by dsimp only [lam']; simp [hg]
          rw [hlam, hsub_old gv hg]
          exact M.hds.1.1 ⟨gv, hg⟩
        · have hlam : lam' ⟨gv, hgv⟩ = newP := by dsimp only [lam']; simp [hg]
          rw [hlam]
          cases hng : newG with
          | const b =>
            have hc : C'.gates ⟨gv, hgv⟩ = .const b := by dsimp only [C']; simp [hg, hng]
            rw [C'.subcircuitVars_const hc]; exact Set.empty_subset _
          | lit v pos =>
            have hc : C'.gates ⟨gv, hgv⟩ = .lit v pos := by dsimp only [C']; simp [hg, hng]
            rw [C'.subcircuitVars_lit hc]
            simpa [hng] using hnew_vars
          | and g₁ g₂ =>
            have hc : C'.gates ⟨gv, hgv⟩ = .and ⟨g₁.1, by dsimp; have := g₁.2; omega⟩
                ⟨g₂.1, by dsimp; have := g₂.2; omega⟩ := by dsimp only [C']; simp [hg, hng]
            rw [C'.subcircuitVars_and hc, hsub_old g₁.1 g₁.2, hsub_old g₂.1 g₂.2]
            rw [hng] at hnew_vars
            refine Set.union_subset ?_ ?_
            · rcases hnew_vars.2 with ⟨hl, _⟩ | ⟨hl, _⟩
              · exact (M.hds.1.1 g₁).trans
                  ((Vtree.posVars_subset_of_prefix hl).trans
                    (Vtree.posVars_subset_of_prefix ⟨[false], rfl⟩))
              · exact (M.hds.1.1 g₁).trans
                  ((Vtree.posVars_subset_of_prefix hl).trans
                    (Vtree.posVars_subset_of_prefix ⟨[true], rfl⟩))
            · rcases hnew_vars.2 with ⟨_, hr⟩ | ⟨_, hr⟩
              · exact (M.hds.1.1 g₂).trans
                  ((Vtree.posVars_subset_of_prefix hr).trans
                    (Vtree.posVars_subset_of_prefix ⟨[true], rfl⟩))
              · exact (M.hds.1.1 g₂).trans
                  ((Vtree.posVars_subset_of_prefix hr).trans
                    (Vtree.posVars_subset_of_prefix ⟨[false], rfl⟩))
          | or g₁ g₂ =>
            have hc : C'.gates ⟨gv, hgv⟩ = .or ⟨g₁.1, by dsimp; have := g₁.2; omega⟩
                ⟨g₂.1, by dsimp; have := g₂.2; omega⟩ := by dsimp only [C']; simp [hg, hng]
            rw [C'.subcircuitVars_or hc, hsub_old g₁.1 g₁.2, hsub_old g₂.1 g₂.2]
            rw [hng] at hnew_vars
            exact Set.union_subset (hnew_vars.1 ▸ M.hds.1.1 g₁) (hnew_vars.2 ▸ M.hds.1.1 g₂)
    · intro g g₁ g₂ hg
      by_cases hlt : g.val < n
      · have hgm : M.circ.gates ⟨g.val, hlt⟩ = .or g₁ g₂ := by
          dsimp only [C'] at hg; simpa [hlt] using hg
        have h := M.hds.1.2.1 ⟨g.val, hlt⟩ g₁ g₂ hgm
        have h1 : g₁.1 < n := Nat.lt_trans g₁.2 hlt
        have h2 : g₂.1 < n := Nat.lt_trans g₂.2 hlt
        dsimp only [lam']; simp only [hlt, h1, h2, ↓reduceDIte]
        exact h
      · cases hng : newG with
        | const _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
        | lit _ _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
        | and _ _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
        | or a b =>
          dsimp only [C'] at hg
          simp only [hlt, ↓reduceDIte, hng, NNFGate.or.injEq] at hg
          rcases hg with ⟨rfl, rfl⟩
          rw [hng] at hnew_vars
          have ha : a.1 < n := a.2
          have hb : b.1 < n := b.2
          dsimp only [lam']
          simp only [hlt, ha, hb, ↓reduceDIte]
          exact hnew_vars
    · intro g g₁ g₂ hg
      by_cases hlt : g.val < n
      · have hgm : M.circ.gates ⟨g.val, hlt⟩ = .and g₁ g₂ := by
          dsimp only [C'] at hg; simpa [hlt] using hg
        have h := M.hds.1.2.2 ⟨g.val, hlt⟩ g₁ g₂ hgm
        have h1 : g₁.1 < n := Nat.lt_trans g₁.2 hlt
        have h2 : g₂.1 < n := Nat.lt_trans g₂.2 hlt
        dsimp only [lam']; simp only [hlt, h1, h2, ↓reduceDIte]
        exact h
      · cases hng : newG with
        | const _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
        | lit _ _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
        | or _ _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
        | and a b =>
          dsimp only [C'] at hg
          simp only [hlt, ↓reduceDIte, hng, NNFGate.and.injEq] at hg
          rcases hg with ⟨rfl, rfl⟩
          rw [hng] at hnew_vars
          have ha : a.1 < n := a.2
          have hb : b.1 < n := b.2
          dsimp only [lam']
          simp only [hlt, ha, hb, ↓reduceDIte]
          exact hnew_vars
  have hdet' : C'.IsDeterministic := by
    intro g g₁ g₂ hg α ⟨e1, e2⟩
    by_cases hlt : g.val < n
    · have hgm : M.circ.gates ⟨g.val, hlt⟩ = .or g₁ g₂ := by
        dsimp only [C'] at hg; simpa [hlt] using hg
      rw [heval_old α g₁.1 (Nat.lt_trans g₁.2 hlt)] at e1
      rw [heval_old α g₂.1 (Nat.lt_trans g₂.2 hlt)] at e2
      exact M.hds.2 ⟨g.val, hlt⟩ g₁ g₂ hgm α ⟨e1, e2⟩
    · cases hng : newG with
      | const _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
      | lit _ _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
      | and _ _ => dsimp only [C'] at hg; simp [hlt, hng] at hg
      | or a b =>
        dsimp only [C'] at hg
        simp only [hlt, ↓reduceDIte, hng, NNFGate.or.injEq] at hg
        rcases hg with ⟨rfl, rfl⟩
        rw [heval_old α a.1 a.2] at e1
        rw [heval_old α b.1 b.2] at e2
        exact hnew_det a b hng α ⟨e1, e2⟩
  { circ := C'
    lam := lam'
    hds := ⟨hstr', hdet'⟩
    hfalse := by
      have ho : M.circ.output.val < n := M.circ.output.2
      dsimp only [C']; simp [ho, M.hfalse]
    hlam0 := by
      have ho : M.circ.output.val < n := M.circ.output.2
      dsimp only [lam', C']; simp [ho, M.hlam0] }

lemma addGate_numGates {τ : Vtree V} (M : GateSeq V τ)
    (newG : NNFGate V (Fin M.circ.numGates)) (newP : {p : List Bool // p ∈ τ.ValidPos})
    (hv) (hd) : (M.addGate newG newP hv hd).circ.numGates = M.circ.numGates + 1 := by rfl

lemma addGate_eval_old {τ : Vtree V} (M : GateSeq V τ)
    (newG : NNFGate V (Fin M.circ.numGates)) (newP : {p : List Bool // p ∈ τ.ValidPos})
    (hv) (hd) (α : V → Bool) (g : Fin M.circ.numGates) :
    (M.addGate newG newP hv hd).eval α ⟨g.1, Nat.lt_succ_of_lt g.2⟩ = M.eval α g := by
  let M' := M.addGate newG newP hv hd
  change M'.circ.evalGate α ⟨g.1, Nat.lt_succ_of_lt g.2⟩ = M.circ.evalGate α g
  obtain ⟨k, hk⟩ := g
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hg_eq : M'.circ.gates ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.gates ⟨k, hk⟩ := by
      dsimp only [M', addGate]; simp [hk]
    cases hm : M.circ.gates ⟨k, hk⟩ with
    | const b => rw [M'.circ.evalGate_const (hg_eq.trans hm), M.circ.evalGate_const hm]
    | lit v pos => rw [M'.circ.evalGate_lit (hg_eq.trans hm), M.circ.evalGate_lit hm]
    | and g₁ g₂ =>
      rw [M'.circ.evalGate_and (hg_eq.trans hm), M.circ.evalGate_and hm,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
    | or g₁ g₂ =>
      rw [M'.circ.evalGate_or (hg_eq.trans hm), M.circ.evalGate_or hm,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]

lemma addGate_lam_old {τ : Vtree V} (M : GateSeq V τ)
    (newG : NNFGate V (Fin M.circ.numGates)) (newP : {p : List Bool // p ∈ τ.ValidPos})
    (hv) (hd) (g : Fin M.circ.numGates) :
    (M.addGate newG newP hv hd).lam ⟨g.1, Nat.lt_succ_of_lt g.2⟩ = M.lam g := by
  dsimp only [addGate]; simp [g.2]

lemma addGate_lam_last {τ : Vtree V} (M : GateSeq V τ)
    (newG : NNFGate V (Fin M.circ.numGates)) (newP : {p : List Bool // p ∈ τ.ValidPos})
    (hv) (hd) :
    (M.addGate newG newP hv hd).lam ⟨M.circ.numGates, Nat.lt_succ_self _⟩ = newP := by
  dsimp only [addGate]; simp

lemma addGate_eval_last_const {τ : Vtree V} (M : GateSeq V τ) (b : Bool)
    (newP : {p : List Bool // p ∈ τ.ValidPos}) (hv) (hd) (α : V → Bool) :
    (M.addGate (.const b) newP hv hd).eval α ⟨M.circ.numGates, Nat.lt_succ_self _⟩ = b := by
  have hg : (M.addGate (.const b) newP hv hd).circ.gates
      ⟨M.circ.numGates, Nat.lt_succ_self _⟩ = .const b := by dsimp only [addGate]; simp
  rw [eval, NNFCircuit.evalGate_const hg]

lemma addGate_eval_last_lit {τ : Vtree V} (M : GateSeq V τ) (v : V) (pos : Bool)
    (newP : {p : List Bool // p ∈ τ.ValidPos}) (hv) (hd) (α : V → Bool) :
    (M.addGate (.lit v pos) newP hv hd).eval α ⟨M.circ.numGates, Nat.lt_succ_self _⟩ =
      (if pos then α v else !(α v)) := by
  have hg : (M.addGate (.lit v pos) newP hv hd).circ.gates
      ⟨M.circ.numGates, Nat.lt_succ_self _⟩ = .lit v pos := by dsimp only [addGate]; simp
  rw [eval, NNFCircuit.evalGate_lit hg]

lemma addGate_eval_last_and {τ : Vtree V} (M : GateSeq V τ)
    (g₁ g₂ : Fin M.circ.numGates) (newP : {p : List Bool // p ∈ τ.ValidPos}) (hv) (hd)
    (α : V → Bool) :
    (M.addGate (.and g₁ g₂) newP hv hd).eval α ⟨M.circ.numGates, Nat.lt_succ_self _⟩ =
      (M.eval α g₁ && M.eval α g₂) := by
  have hg : (M.addGate (.and g₁ g₂) newP hv hd).circ.gates
      ⟨M.circ.numGates, Nat.lt_succ_self _⟩ =
        .and ⟨g₁.1, g₁.2⟩ ⟨g₂.1, g₂.2⟩ := by dsimp only [addGate]; simp
  rw [eval, NNFCircuit.evalGate_and hg]
  exact congrArg₂ (· && ·) (addGate_eval_old M (.and g₁ g₂) newP hv hd α g₁)
    (addGate_eval_old M (.and g₁ g₂) newP hv hd α g₂)

lemma addGate_eval_last_or {τ : Vtree V} (M : GateSeq V τ)
    (g₁ g₂ : Fin M.circ.numGates) (newP : {p : List Bool // p ∈ τ.ValidPos}) (hv) (hd)
    (α : V → Bool) :
    (M.addGate (.or g₁ g₂) newP hv hd).eval α ⟨M.circ.numGates, Nat.lt_succ_self _⟩ =
      (M.eval α g₁ || M.eval α g₂) := by
  have hg : (M.addGate (.or g₁ g₂) newP hv hd).circ.gates
      ⟨M.circ.numGates, Nat.lt_succ_self _⟩ =
        .or ⟨g₁.1, g₁.2⟩ ⟨g₂.1, g₂.2⟩ := by dsimp only [addGate]; simp
  rw [eval, NNFCircuit.evalGate_or hg]
  exact congrArg₂ (· || ·) (addGate_eval_old M (.or g₁ g₂) newP hv hd α g₁)
    (addGate_eval_old M (.or g₁ g₂) newP hv hd α g₂)

/-- Shift every vtree position in `M` by prepending a Boolean step `b`, moving from `τ₁` (when
`b = false`) or `τ₂` (when `b = true`) into `.node τ₁ τ₂`, and appending a fresh root `.const false`
output gate at position `[]`. -/
@[expose] def shiftStep {τ₁ τ₂ : Vtree V} (b : Bool)
    (M : GateSeq V (if b then τ₂ else τ₁)) : GateSeq V (.node τ₁ τ₂) :=
  let n := M.circ.numGates
  let hpos : ∀ p, p ∈ (if b then τ₂ else τ₁).ValidPos → (b :: p) ∈ (Vtree.node τ₁ τ₂).ValidPos := by
    intro p hp
    rw [Vtree.mem_validPos_iff] at hp ⊢
    cases b <;> simpa using hp
  let hvars : ∀ p, (if b then τ₂ else τ₁).posVars p = (Vtree.node τ₁ τ₂).posVars (b :: p) := by
    intro p; cases b <;> simp [Vtree.posVars_def]
  let C' : NNFCircuit V :=
    { numGates := n + 1
      gates := fun i ↦ if h : i.val < n then M.circ.gates ⟨i.val, h⟩ else .const false
      output := ⟨n, Nat.lt_succ_self n⟩ }
  let lam' : Fin (n + 1) → {p : List Bool // p ∈ (Vtree.node τ₁ τ₂).ValidPos} := fun i ↦
    if h : i.val < n then ⟨b :: (M.lam ⟨i.val, h⟩).1, hpos _ (M.lam ⟨i.val, h⟩).2⟩
    else ⟨[], (Vtree.node τ₁ τ₂).nil_mem_validPos⟩
  have hsub_old : ∀ (k : ℕ) (hk : k < n),
      C'.subcircuitVars ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.subcircuitVars ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hg_eq : C'.gates ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.gates ⟨k, hk⟩ := by
        dsimp only [C']; simp [hk]
      cases hm : M.circ.gates ⟨k, hk⟩ with
      | const c => rw [C'.subcircuitVars_const (hg_eq.trans hm), M.circ.subcircuitVars_const hm]
      | lit v pos => rw [C'.subcircuitVars_lit (hg_eq.trans hm), M.circ.subcircuitVars_lit hm]
      | and g₁ g₂ =>
        rw [C'.subcircuitVars_and (hg_eq.trans hm), M.circ.subcircuitVars_and hm,
          ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
      | or g₁ g₂ =>
        rw [C'.subcircuitVars_or (hg_eq.trans hm), M.circ.subcircuitVars_or hm,
          ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
  have heval_old : ∀ (α : V → Bool) (k : ℕ) (hk : k < n),
      C'.evalGate α ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.evalGate α ⟨k, hk⟩ := by
    intro α k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hg_eq : C'.gates ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.gates ⟨k, hk⟩ := by
        dsimp only [C']; simp [hk]
      cases hm : M.circ.gates ⟨k, hk⟩ with
      | const c => rw [C'.evalGate_const (hg_eq.trans hm), M.circ.evalGate_const hm]
      | lit v pos => rw [C'.evalGate_lit (hg_eq.trans hm), M.circ.evalGate_lit hm]
      | and g₁ g₂ =>
        rw [C'.evalGate_and (hg_eq.trans hm), M.circ.evalGate_and hm,
          ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
      | or g₁ g₂ =>
        rw [C'.evalGate_or (hg_eq.trans hm), M.circ.evalGate_or hm,
          ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
  { circ := C'
    lam := lam'
    hds :=
      ⟨⟨fun g ↦ by
          cases g with
          | mk gv hgv =>
            by_cases hg : gv < n
            · dsimp only [lam']; simp only [hg, ↓reduceDIte]
              rw [hsub_old gv hg, ← hvars]
              exact M.hds.1.1 ⟨gv, hg⟩
            · have hc : C'.gates ⟨gv, hgv⟩ = .const false := by dsimp only [C']; simp [hg]
              rw [C'.subcircuitVars_const hc]; exact Set.empty_subset _,
        fun g g₁ g₂ hg ↦ by
          by_cases hlt : g.val < n
          · have hgm : M.circ.gates ⟨g.val, hlt⟩ = .or g₁ g₂ := by
              dsimp only [C'] at hg; simpa [hlt] using hg
            have h := M.hds.1.2.1 ⟨g.val, hlt⟩ g₁ g₂ hgm
            have h1 : g₁.1 < n := Nat.lt_trans g₁.2 hlt
            have h2 : g₂.1 < n := Nat.lt_trans g₂.2 hlt
            dsimp only [lam']; simp only [hlt, h1, h2, ↓reduceDIte]
            exact ⟨Subtype.ext (congrArg (b :: ·) (congrArg Subtype.val h.1)),
                   Subtype.ext (congrArg (b :: ·) (congrArg Subtype.val h.2))⟩
          · dsimp only [C'] at hg; simp [hlt] at hg,
        fun g g₁ g₂ hg ↦ by
          by_cases hlt : g.val < n
          · have hgm : M.circ.gates ⟨g.val, hlt⟩ = .and g₁ g₂ := by
              dsimp only [C'] at hg; simpa [hlt] using hg
            have h := M.hds.1.2.2 ⟨g.val, hlt⟩ g₁ g₂ hgm
            have h1 : g₁.1 < n := Nat.lt_trans g₁.2 hlt
            have h2 : g₂.1 < n := Nat.lt_trans g₂.2 hlt
            dsimp only [lam']; simp only [hlt, h1, h2, ↓reduceDIte]
            refine ⟨?_, ?_⟩
            · have hi := h.1
              rw [Vtree.isInternalPos_iff] at hi ⊢
              cases b <;> simpa using hi
            · rcases h.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · exact .inl ⟨by rw [List.cons_append]; exact List.cons_prefix_cons.mpr ⟨rfl, hl⟩,
                            by rw [List.cons_append]; exact List.cons_prefix_cons.mpr ⟨rfl, hr⟩⟩
              · exact .inr ⟨by rw [List.cons_append]; exact List.cons_prefix_cons.mpr ⟨rfl, hl⟩,
                            by rw [List.cons_append]; exact List.cons_prefix_cons.mpr ⟨rfl, hr⟩⟩
          · dsimp only [C'] at hg; simp [hlt] at hg⟩,
       fun g g₁ g₂ hg α ⟨e1, e2⟩ ↦ by
         by_cases hlt : g.val < n
         · have hgm : M.circ.gates ⟨g.val, hlt⟩ = .or g₁ g₂ := by
             dsimp only [C'] at hg; simpa [hlt] using hg
           rw [heval_old α g₁.1 (Nat.lt_trans g₁.2 hlt)] at e1
           rw [heval_old α g₂.1 (Nat.lt_trans g₂.2 hlt)] at e2
           exact M.hds.2 ⟨g.val, hlt⟩ g₁ g₂ hgm α ⟨e1, e2⟩
         · dsimp only [C'] at hg; simp [hlt] at hg⟩
    hfalse := by dsimp only [C']; simp
    hlam0 := by dsimp only [lam', C']; simp }

lemma shiftStep_numGates {τ₁ τ₂ : Vtree V} (b : Bool)
    (M : GateSeq V (if b then τ₂ else τ₁)) :
    (M.shiftStep b).circ.numGates = M.circ.numGates + 1 := by rfl

lemma shiftStep_lam {τ₁ τ₂ : Vtree V} (b : Bool)
    (M : GateSeq V (if b then τ₂ else τ₁)) (g : Fin M.circ.numGates) :
    ((M.shiftStep b).lam ⟨g.1, Nat.lt_succ_of_lt g.2⟩).1 = b :: (M.lam g).1 := by
  dsimp only [shiftStep]; simp [g.2]

lemma shiftStep_eval {τ₁ τ₂ : Vtree V} (b : Bool)
    (M : GateSeq V (if b then τ₂ else τ₁)) (α : V → Bool) (g : Fin M.circ.numGates) :
    (M.shiftStep b).eval α ⟨g.1, Nat.lt_succ_of_lt g.2⟩ = M.eval α g := by
  let M' := M.shiftStep b
  change M'.circ.evalGate α ⟨g.1, Nat.lt_succ_of_lt g.2⟩ = M.circ.evalGate α g
  obtain ⟨k, hk⟩ := g
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hg_eq : M'.circ.gates ⟨k, Nat.lt_succ_of_lt hk⟩ = M.circ.gates ⟨k, hk⟩ := by
      dsimp only [M', shiftStep]; simp [hk]
    cases hm : M.circ.gates ⟨k, hk⟩ with
    | const c => rw [M'.circ.evalGate_const (hg_eq.trans hm), M.circ.evalGate_const hm]
    | lit v pos => rw [M'.circ.evalGate_lit (hg_eq.trans hm), M.circ.evalGate_lit hm]
    | and g₁ g₂ =>
      rw [M'.circ.evalGate_and (hg_eq.trans hm), M.circ.evalGate_and hm,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]
    | or g₁ g₂ =>
      rw [M'.circ.evalGate_or (hg_eq.trans hm), M.circ.evalGate_or hm,
        ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk), ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)]

/-- Shift child indices inside an `NNFGate` upward by `k`. -/
private def shiftGate {m n : ℕ} (k : ℕ) (h : ∀ x : Fin m, x.1 + k < n) :
    NNFGate V (Fin m) → NNFGate V (Fin n)
  | .const b => .const b
  | .lit v pos => .lit v pos
  | .and a b => .and ⟨a.1 + k, h a⟩ ⟨b.1 + k, h b⟩
  | .or a b => .or ⟨a.1 + k, h a⟩ ⟨b.1 + k, h b⟩

private lemma shiftGate_congr_gates {m : ℕ} (gates : (i : Fin m) → NNFGate V (Fin i.1))
    {a b : Fin m} (hab : a = b) {n : ℕ} (k : ℕ)
    (h₁ : ∀ x : Fin a.1, x.1 + k < n) (h₂ : ∀ x : Fin b.1, x.1 + k < n) :
    shiftGate k h₁ (gates a) = shiftGate k h₂ (gates b) := by
  subst hab; rfl

/-- Concatenate two `GateSeq`s over the same vtree `τ`, adding a fresh root `.const false` gate. -/
lemma concat {τ : Vtree V} (M₁ M₂ : GateSeq V τ) :
    ∃ M : GateSeq V τ,
      M.circ.numGates = M₁.circ.numGates + M₂.circ.numGates + 1 ∧
      (∀ (g : Fin M₁.circ.numGates),
        ∃ g' : Fin M.circ.numGates, M.lam g' = M₁.lam g ∧ ∀ α, M.eval α g' = M₁.eval α g) ∧
      (∀ (g : Fin M₂.circ.numGates),
        ∃ g' : Fin M.circ.numGates, M.lam g' = M₂.lam g ∧ ∀ α, M.eval α g' = M₂.eval α g) := by
  let n₁ := M₁.circ.numGates
  let n₂ := M₂.circ.numGates
  let C : NNFCircuit V :=
    { numGates := n₁ + n₂ + 1
      gates := fun i ↦
        if h0 : i.val = 0 then .const false
        else if h1 : i.val < n₁ + 1 then
          shiftGate 1 (fun a ↦ by have := a.2; dsimp at this; omega)
            (M₁.circ.gates ⟨i.val - 1, by omega⟩)
        else
          shiftGate (n₁ + 1) (fun a ↦ by have := a.2; dsimp at this; omega)
            (M₂.circ.gates ⟨i.val - (n₁ + 1), by have := i.2; omega⟩)
      output := ⟨0, Nat.zero_lt_succ _⟩ }
  let lamC : Fin (n₁ + n₂ + 1) → {p : List Bool // p ∈ τ.ValidPos} := fun i ↦
    if h0 : i.val = 0 then ⟨[], τ.nil_mem_validPos⟩
    else if h1 : i.val < n₁ + 1 then M₁.lam ⟨i.val - 1, by omega⟩
    else M₂.lam ⟨i.val - (n₁ + 1), by have := i.2; omega⟩
  have hsub₁ : ∀ (k : ℕ) (hk : k < n₁),
      C.subcircuitVars ⟨k + 1, by dsimp [C]; omega⟩ = M₁.circ.subcircuitVars ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hne0 : k + 1 ≠ 0 := by omega
      have hlt1 : k + 1 < n₁ + 1 := by omega
      have hgate : C.gates ⟨k + 1, by dsimp [C]; omega⟩ =
          shiftGate 1 (fun a ↦ by have := a.2; dsimp at this ⊢; omega) (M₁.circ.gates ⟨k, hk⟩) := by
        dsimp only [C]; simp only [hne0, hlt1, ↓reduceDIte]
        exact shiftGate_congr_gates M₁.circ.gates (Fin.ext (Nat.add_sub_cancel k 1)) 1 _ _
      cases hm : M₁.circ.gates ⟨k, hk⟩ with
      | const b =>
        rw [hm] at hgate
        rw [C.subcircuitVars_const hgate, M₁.circ.subcircuitVars_const hm]
      | lit v pos =>
        rw [hm] at hgate
        rw [C.subcircuitVars_lit hgate, M₁.circ.subcircuitVars_lit hm]
      | and a b =>
        rw [hm] at hgate
        rw [C.subcircuitVars_and hgate, M₁.circ.subcircuitVars_and hm,
          ih a.1 a.2 (Nat.lt_trans a.2 hk), ih b.1 b.2 (Nat.lt_trans b.2 hk)]
      | or a b =>
        rw [hm] at hgate
        rw [C.subcircuitVars_or hgate, M₁.circ.subcircuitVars_or hm,
          ih a.1 a.2 (Nat.lt_trans a.2 hk), ih b.1 b.2 (Nat.lt_trans b.2 hk)]
  have heval₁ : ∀ (α : V → Bool) (k : ℕ) (hk : k < n₁),
      C.evalGate α ⟨k + 1, by dsimp [C]; omega⟩ = M₁.circ.evalGate α ⟨k, hk⟩ := by
    intro α k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hne0 : k + 1 ≠ 0 := by omega
      have hlt1 : k + 1 < n₁ + 1 := by omega
      have hgate : C.gates ⟨k + 1, by dsimp [C]; omega⟩ =
          shiftGate 1 (fun a ↦ by have := a.2; dsimp at this ⊢; omega) (M₁.circ.gates ⟨k, hk⟩) := by
        dsimp only [C]; simp only [hne0, hlt1, ↓reduceDIte]
        exact shiftGate_congr_gates M₁.circ.gates (Fin.ext (Nat.add_sub_cancel k 1)) 1 _ _
      cases hm : M₁.circ.gates ⟨k, hk⟩ with
      | const b => rw [hm] at hgate; rw [C.evalGate_const hgate, M₁.circ.evalGate_const hm]
      | lit v pos => rw [hm] at hgate; rw [C.evalGate_lit hgate, M₁.circ.evalGate_lit hm]
      | and a b =>
        rw [hm] at hgate
        rw [C.evalGate_and hgate, M₁.circ.evalGate_and hm,
          ih a.1 a.2 (Nat.lt_trans a.2 hk), ih b.1 b.2 (Nat.lt_trans b.2 hk)]
      | or a b =>
        rw [hm] at hgate
        rw [C.evalGate_or hgate, M₁.circ.evalGate_or hm,
          ih a.1 a.2 (Nat.lt_trans a.2 hk), ih b.1 b.2 (Nat.lt_trans b.2 hk)]
  have hsub₂ : ∀ (k : ℕ) (hk : k < n₂),
      C.subcircuitVars ⟨k + (n₁ + 1), by dsimp [C]; omega⟩ = M₂.circ.subcircuitVars ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hne0 : k + (n₁ + 1) ≠ 0 := by omega
      have hnot1 : ¬ k + (n₁ + 1) < n₁ + 1 := by omega
      have hgate : C.gates ⟨k + (n₁ + 1), by dsimp [C]; omega⟩ =
          shiftGate (n₁ + 1) (fun a ↦ by have := a.2; dsimp at this ⊢; omega)
            (M₂.circ.gates ⟨k, hk⟩) := by
        dsimp only [C]; simp only [hne0, hnot1, ↓reduceDIte]
        exact shiftGate_congr_gates M₂.circ.gates (Fin.ext (Nat.add_sub_cancel k (n₁ + 1)))
          (n₁ + 1) _ _
      cases hm : M₂.circ.gates ⟨k, hk⟩ with
      | const b =>
        rw [hm] at hgate
        rw [C.subcircuitVars_const hgate, M₂.circ.subcircuitVars_const hm]
      | lit v pos =>
        rw [hm] at hgate
        rw [C.subcircuitVars_lit hgate, M₂.circ.subcircuitVars_lit hm]
      | and a b =>
        rw [hm] at hgate
        rw [C.subcircuitVars_and hgate, M₂.circ.subcircuitVars_and hm,
          ih a.1 a.2 (Nat.lt_trans a.2 hk), ih b.1 b.2 (Nat.lt_trans b.2 hk)]
      | or a b =>
        rw [hm] at hgate
        rw [C.subcircuitVars_or hgate, M₂.circ.subcircuitVars_or hm,
          ih a.1 a.2 (Nat.lt_trans a.2 hk), ih b.1 b.2 (Nat.lt_trans b.2 hk)]
  have heval₂ : ∀ (α : V → Bool) (k : ℕ) (hk : k < n₂),
      C.evalGate α ⟨k + (n₁ + 1), by dsimp [C]; omega⟩ = M₂.circ.evalGate α ⟨k, hk⟩ := by
    intro α k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hne0 : k + (n₁ + 1) ≠ 0 := by omega
      have hnot1 : ¬ k + (n₁ + 1) < n₁ + 1 := by omega
      have hgate : C.gates ⟨k + (n₁ + 1), by dsimp [C]; omega⟩ =
          shiftGate (n₁ + 1) (fun a ↦ by have := a.2; dsimp at this ⊢; omega)
            (M₂.circ.gates ⟨k, hk⟩) := by
        dsimp only [C]; simp only [hne0, hnot1, ↓reduceDIte]
        exact shiftGate_congr_gates M₂.circ.gates (Fin.ext (Nat.add_sub_cancel k (n₁ + 1)))
          (n₁ + 1) _ _
      cases hm : M₂.circ.gates ⟨k, hk⟩ with
      | const b => rw [hm] at hgate; rw [C.evalGate_const hgate, M₂.circ.evalGate_const hm]
      | lit v pos => rw [hm] at hgate; rw [C.evalGate_lit hgate, M₂.circ.evalGate_lit hm]
      | and a b =>
        rw [hm] at hgate
        rw [C.evalGate_and hgate, M₂.circ.evalGate_and hm,
          ih a.1 a.2 (Nat.lt_trans a.2 hk), ih b.1 b.2 (Nat.lt_trans b.2 hk)]
      | or a b =>
        rw [hm] at hgate
        rw [C.evalGate_or hgate, M₂.circ.evalGate_or hm,
          ih a.1 a.2 (Nat.lt_trans a.2 hk), ih b.1 b.2 (Nat.lt_trans b.2 hk)]
  have hstrC : C.IsStructuredBy τ lamC := by
    refine ⟨?_, ?_, ?_⟩
    · intro g
      cases g with
      | mk gv hgv =>
        by_cases h0 : gv = 0
        · have hc : C.gates ⟨gv, hgv⟩ = .const false := by dsimp only [C]; simp [h0]
          rw [C.subcircuitVars_const hc]; exact Set.empty_subset _
        · by_cases h1 : gv < n₁ + 1
          · have hlam : lamC ⟨gv, hgv⟩ = M₁.lam ⟨gv - 1, by omega⟩ := by
              dsimp only [lamC]; simp [h0, h1]
            have hgv_eq : gv = (gv - 1) + 1 := by omega
            have hsub_eq : C.subcircuitVars ⟨gv, hgv⟩ =
                C.subcircuitVars ⟨(gv - 1) + 1, by dsimp [C]; omega⟩ :=
              congrArg C.subcircuitVars (Fin.ext hgv_eq)
            rw [hlam, hsub_eq, hsub₁ (gv - 1) (by omega)]
            exact M₁.hds.1.1 ⟨gv - 1, by omega⟩
          · have h2 : gv - (n₁ + 1) < n₂ := by dsimp [C] at hgv; omega
            have hlam : lamC ⟨gv, hgv⟩ = M₂.lam ⟨gv - (n₁ + 1), h2⟩ := by
              dsimp only [lamC]; simp [h0, h1]
            have hgv_eq : gv = (gv - (n₁ + 1)) + (n₁ + 1) := by omega
            have hsub_eq : C.subcircuitVars ⟨gv, hgv⟩ =
                C.subcircuitVars ⟨(gv - (n₁ + 1)) + (n₁ + 1), by dsimp [C]; omega⟩ :=
              congrArg C.subcircuitVars (Fin.ext hgv_eq)
            rw [hlam, hsub_eq, hsub₂ (gv - (n₁ + 1)) h2]
            exact M₂.hds.1.1 ⟨gv - (n₁ + 1), h2⟩
    · intro g g₁ g₂ hg
      by_cases h0 : g.val = 0
      · dsimp only [C] at hg; simp [h0] at hg
      · by_cases h1 : g.val < n₁ + 1
        · dsimp only [C] at hg; simp only [h0, h1, ↓reduceDIte] at hg
          cases hm : M₁.circ.gates ⟨g.val - 1, by omega⟩ with
          | const _ => rw [hm] at hg; cases hg
          | lit _ _ => rw [hm] at hg; cases hg
          | and _ _ => rw [hm] at hg; cases hg
          | or a b =>
            rw [hm] at hg; dsimp only [shiftGate] at hg; cases hg
            have h := M₁.hds.1.2.1 ⟨g.val - 1, by omega⟩ a b hm
            have ha0 : a.1 + 1 ≠ 0 := by omega
            have hb0 : b.1 + 1 ≠ 0 := by omega
            have ha1 : a.1 + 1 < n₁ + 1 := by have := a.2; dsimp at this; omega
            have hb1 : b.1 + 1 < n₁ + 1 := by have := b.2; dsimp at this; omega
            dsimp only [lamC]
            simp only [h0, h1, ha0, hb0, ha1, hb1, ↓reduceDIte, Nat.add_sub_cancel]
            exact h
        · have h2 : g.val - (n₁ + 1) < n₂ := by have := g.2; dsimp [C] at this; omega
          dsimp only [C] at hg; simp only [h0, h1, ↓reduceDIte] at hg
          cases hm : M₂.circ.gates ⟨g.val - (n₁ + 1), h2⟩ with
          | const _ => rw [hm] at hg; cases hg
          | lit _ _ => rw [hm] at hg; cases hg
          | and _ _ => rw [hm] at hg; cases hg
          | or a b =>
            rw [hm] at hg; dsimp only [shiftGate] at hg; cases hg
            have h := M₂.hds.1.2.1 ⟨g.val - (n₁ + 1), h2⟩ a b hm
            have ha0 : a.1 + (n₁ + 1) ≠ 0 := by omega
            have hb0 : b.1 + (n₁ + 1) ≠ 0 := by omega
            have ha1 : ¬ a.1 + (n₁ + 1) < n₁ + 1 := by omega
            have hb1 : ¬ b.1 + (n₁ + 1) < n₁ + 1 := by omega
            dsimp only [lamC]
            simp only [h0, h1, ha0, hb0, ha1, hb1, ↓reduceDIte, Nat.add_sub_cancel]
            exact h
    · intro g g₁ g₂ hg
      by_cases h0 : g.val = 0
      · dsimp only [C] at hg; simp [h0] at hg
      · by_cases h1 : g.val < n₁ + 1
        · dsimp only [C] at hg; simp only [h0, h1, ↓reduceDIte] at hg
          cases hm : M₁.circ.gates ⟨g.val - 1, by omega⟩ with
          | const _ => rw [hm] at hg; cases hg
          | lit _ _ => rw [hm] at hg; cases hg
          | or _ _ => rw [hm] at hg; cases hg
          | and a b =>
            rw [hm] at hg; dsimp only [shiftGate] at hg; cases hg
            have h := M₁.hds.1.2.2 ⟨g.val - 1, by omega⟩ a b hm
            have ha0 : a.1 + 1 ≠ 0 := by omega
            have hb0 : b.1 + 1 ≠ 0 := by omega
            have ha1 : a.1 + 1 < n₁ + 1 := by have := a.2; dsimp at this; omega
            have hb1 : b.1 + 1 < n₁ + 1 := by have := b.2; dsimp at this; omega
            dsimp only [lamC]
            simp only [h0, h1, ha0, hb0, ha1, hb1, ↓reduceDIte, Nat.add_sub_cancel]
            exact h
        · have h2 : g.val - (n₁ + 1) < n₂ := by have := g.2; dsimp [C] at this; omega
          dsimp only [C] at hg; simp only [h0, h1, ↓reduceDIte] at hg
          cases hm : M₂.circ.gates ⟨g.val - (n₁ + 1), h2⟩ with
          | const _ => rw [hm] at hg; cases hg
          | lit _ _ => rw [hm] at hg; cases hg
          | or _ _ => rw [hm] at hg; cases hg
          | and a b =>
            rw [hm] at hg; dsimp only [shiftGate] at hg; cases hg
            have h := M₂.hds.1.2.2 ⟨g.val - (n₁ + 1), h2⟩ a b hm
            have ha0 : a.1 + (n₁ + 1) ≠ 0 := by omega
            have hb0 : b.1 + (n₁ + 1) ≠ 0 := by omega
            have ha1 : ¬ a.1 + (n₁ + 1) < n₁ + 1 := by omega
            have hb1 : ¬ b.1 + (n₁ + 1) < n₁ + 1 := by omega
            dsimp only [lamC]
            simp only [h0, h1, ha0, hb0, ha1, hb1, ↓reduceDIte, Nat.add_sub_cancel]
            exact h
  have hdetC : C.IsDeterministic := by
    intro g g₁ g₂ hg α ⟨e1, e2⟩
    by_cases h0 : g.val = 0
    · dsimp only [C] at hg; simp [h0] at hg
    · by_cases h1 : g.val < n₁ + 1
      · dsimp only [C] at hg; simp only [h0, h1, ↓reduceDIte] at hg
        cases hm : M₁.circ.gates ⟨g.val - 1, by omega⟩ with
        | const _ => rw [hm] at hg; cases hg
        | lit _ _ => rw [hm] at hg; cases hg
        | and _ _ => rw [hm] at hg; cases hg
        | or a b =>
          rw [hm] at hg; dsimp only [shiftGate] at hg; cases hg
          rw [heval₁ α a.1 (Nat.lt_trans a.2 (by dsimp; omega))] at e1
          rw [heval₁ α b.1 (Nat.lt_trans b.2 (by dsimp; omega))] at e2
          exact M₁.hds.2 ⟨g.val - 1, by omega⟩ a b hm α ⟨e1, e2⟩
      · have h2 : g.val - (n₁ + 1) < n₂ := by have := g.2; dsimp [C] at this; omega
        dsimp only [C] at hg; simp only [h0, h1, ↓reduceDIte] at hg
        cases hm : M₂.circ.gates ⟨g.val - (n₁ + 1), h2⟩ with
        | const _ => rw [hm] at hg; cases hg
        | lit _ _ => rw [hm] at hg; cases hg
        | and _ _ => rw [hm] at hg; cases hg
        | or a b =>
          rw [hm] at hg; dsimp only [shiftGate] at hg; cases hg
          rw [heval₂ α a.1 (Nat.lt_trans a.2 (by dsimp; omega))] at e1
          rw [heval₂ α b.1 (Nat.lt_trans b.2 (by dsimp; omega))] at e2
          exact M₂.hds.2 ⟨g.val - (n₁ + 1), h2⟩ a b hm α ⟨e1, e2⟩
  refine ⟨⟨C, lamC, ⟨hstrC, hdetC⟩, by dsimp only [C]; simp, by dsimp only [lamC, C]; simp⟩,
    rfl, ?_, ?_⟩
  · intro g
    refine ⟨⟨g.1 + 1, by dsimp [C]; have := g.2; omega⟩, ?_, fun α ↦ heval₁ α g.1 g.2⟩
    have h1 : g.1 + 1 < n₁ + 1 := by have := g.2; omega
    dsimp only [lamC]; simp [h1]
  · intro g
    refine ⟨⟨g.1 + (n₁ + 1), by dsimp [C]; have := g.2; omega⟩, ?_, fun α ↦ heval₂ α g.1 g.2⟩
    have hne0 : g.1 + (n₁ + 1) ≠ 0 := by omega
    have hnot1 : ¬ g.1 + (n₁ + 1) < n₁ + 1 := by omega
    dsimp only [lamC]; simp only [hne0, hnot1, ↓reduceDIte, Nat.add_sub_cancel]

/-- Fold a list of pairwise-disjoint gates all lying at the same vtree position `p` into their
disjunction, adding at most `gs.length + 1` gates. -/
lemma addOrList {τ : Vtree V} (M : GateSeq V τ) (p : {p : List Bool // p ∈ τ.ValidPos})
    (gs : List (Fin M.circ.numGates))
    (hlam : ∀ g ∈ gs, M.lam g = p)
    (hdisj : gs.Pairwise fun g₁ g₂ ↦ ∀ α, ¬ (M.eval α g₁ = true ∧ M.eval α g₂ = true)) :
    ∃ (M' : GateSeq V τ) (out : Fin M'.circ.numGates),
      M'.circ.numGates ≤ M.circ.numGates + gs.length + 1 ∧
      M'.lam out = p ∧
      (∀ (g : Fin M.circ.numGates),
        ∃ g' : Fin M'.circ.numGates, M'.lam g' = M.lam g ∧ ∀ α, M'.eval α g' = M.eval α g) ∧
      (∀ α, M'.eval α out = true ↔ ∃ g ∈ gs, M.eval α g = true) := by
  induction gs with
  | nil =>
    let M' := M.addGate (.const false) p (by trivial) (fun _ _ h ↦ by cases h)
    refine ⟨M', ⟨M.circ.numGates, Nat.lt_succ_self _⟩, by simp [M', addGate_numGates],
      addGate_lam_last ..,
      fun g ↦ ⟨⟨g.1, Nat.lt_succ_of_lt g.2⟩, addGate_lam_old .., fun α ↦ addGate_eval_old ..⟩,
      fun α ↦ by simp [M', addGate_eval_last_const]⟩
  | cons g rest ih =>
    rw [List.pairwise_cons] at hdisj
    obtain ⟨M₁, out₁, hsz₁, hlam₁, hlift₁, hev₁⟩ :=
      ih (fun x hx ↦ hlam x (List.mem_cons_of_mem g hx)) hdisj.2
    obtain ⟨g₁, hg₁_lam, hg₁_ev⟩ := hlift₁ g
    have hg₁_p : M₁.lam g₁ = p := hg₁_lam.trans (hlam g (List.mem_cons_self ..))
    have hdet : ∀ a b, (NNFGate.or g₁ out₁ : NNFGate V _) = .or a b →
        ∀ α, ¬ (M₁.eval α a = true ∧ M₁.eval α b = true) := by
      intro a b hab α ⟨ea, eb⟩
      cases hab
      rw [hg₁_ev] at ea
      obtain ⟨x, hx, hex⟩ := (hev₁ α).mp eb
      exact hdisj.1 x hx α ⟨ea, hex⟩
    let M₂ := M₁.addGate (.or g₁ out₁) p ⟨hg₁_p.symm, hlam₁.symm⟩ hdet
    refine ⟨M₂, ⟨M₁.circ.numGates, Nat.lt_succ_self _⟩, ?_, addGate_lam_last .., ?_, ?_⟩
    · simp only [M₂, addGate_numGates, List.length_cons]; omega
    · intro h
      obtain ⟨h₁, hl₁, he₁⟩ := hlift₁ h
      exact ⟨⟨h₁.1, Nat.lt_succ_of_lt h₁.2⟩, (addGate_lam_old ..).trans hl₁,
        fun α ↦ (addGate_eval_old ..).trans (he₁ α)⟩
    · intro α
      rw [addGate_eval_last_or, Bool.or_eq_true, hg₁_ev, hev₁]
      simp [List.mem_cons]

/-- Generic table builder: starting from `M`, iteratively build one gate per element `x ∈ xs`
(adding at most `B` gates per element), preserving all previously existing gates. -/
lemma buildTable {τ : Vtree V} {α : Type*} (B : ℕ) (M : GateSeq V τ) (xs : List α)
    (P : α → (V → Bool) → Bool)
    (hstep : ∀ x ∈ xs, ∀ (N : GateSeq V τ),
      (∀ g : Fin M.circ.numGates,
        ∃ g' : Fin N.circ.numGates, N.lam g' = M.lam g ∧ ∀ γ, N.eval γ g' = M.eval γ g) →
      ∃ (N' : GateSeq V τ) (g : Fin N'.circ.numGates),
        N'.circ.numGates ≤ N.circ.numGates + B ∧
        (N'.lam g).1 = [] ∧
        (∀ h : Fin N.circ.numGates,
          ∃ h' : Fin N'.circ.numGates, N'.lam h' = N.lam h ∧ ∀ γ, N'.eval γ h' = N.eval γ h) ∧
        (∀ γ, N'.eval γ g = P x γ)) :
    ∃ (M' : GateSeq V τ) (out : ∀ x, x ∈ xs → Fin M'.circ.numGates),
      M'.circ.numGates ≤ M.circ.numGates + xs.length * B ∧
      (∀ g : Fin M.circ.numGates,
        ∃ g' : Fin M'.circ.numGates, M'.lam g' = M.lam g ∧ ∀ γ, M'.eval γ g' = M.eval γ g) ∧
      (∀ x (hx : x ∈ xs), (M'.lam (out x hx)).1 = []) ∧
      (∀ x (hx : x ∈ xs) γ, M'.eval γ (out x hx) = P x γ) := by
  induction xs with
  | nil =>
    exact ⟨M, (fun _ h ↦ False.elim (List.not_mem_nil h)), by simp,
      fun g ↦ ⟨g, rfl, fun _ ↦ rfl⟩,
      (fun _ h ↦ False.elim (List.not_mem_nil h)),
      (fun _ h ↦ False.elim (List.not_mem_nil h))⟩
  | cons x rest ih =>
    obtain ⟨M₁, out₁, hsz₁, hlift₁, hlam₁, hev₁⟩ :=
      ih (fun y hy N hN ↦ hstep y (List.mem_cons_of_mem x hy) N hN)
    obtain ⟨M₂, gx, hsz₂, hlamx, hlift₂, hevx⟩ :=
      hstep x (List.mem_cons_self ..) M₁ hlift₁
    classical
    refine ⟨M₂, fun y hy ↦
      if h : y = x then gx
      else Classical.choose (hlift₂ (out₁ y ((List.mem_cons.mp hy).resolve_left h))),
      ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]; omega
    · intro g
      obtain ⟨g₁, hl₁, he₁⟩ := hlift₁ g
      obtain ⟨g₂, hl₂, he₂⟩ := hlift₂ g₁
      exact ⟨g₂, hl₂.trans hl₁, fun γ ↦ (he₂ γ).trans (he₁ γ)⟩
    · intro y hy
      by_cases h : y = x
      · subst h; simpa using hlamx
      · simp only [h, ↓reduceDIte]
        have hspec := Classical.choose_spec (hlift₂ (out₁ y ((List.mem_cons.mp hy).resolve_left h)))
        rw [hspec.1, hlam₁]
    · intro y hy γ
      by_cases h : y = x
      · subst h; simpa using hevx γ
      · simp only [h, ↓reduceDIte]
        have hspec := Classical.choose_spec (hlift₂ (out₁ y ((List.mem_cons.mp hy).resolve_left h)))
        rw [hspec.2, hev₁]

end GateSeq

end MultiDSDNNF

end Papers.arxiv_2502_00434
