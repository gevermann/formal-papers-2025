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

public import Papers.arxiv_2502_00434.TseitinEncoding

import Mathlib.Data.Finset.Sort

/-!
# Circuit Trimming, Tseitin Variable Forgetting, and Tree-Decomposition Merging

Formalization of linear-time d-SDNNF trimming, `\label{lemma:forget_Tseitin_variables}`, and
`\label{lemma:mergeTD}` from Section 4 of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`):

1. **Linear-time d-SDNNF trimming**: `NNFCircuit.gateSat`, `NNFCircuit.canonRep`,
   `NNFCircuit.trim`, `NNFCircuit.trimEmbed`, and `NNFCircuit.trim_spec`.
2. **Forgetting Tseitin variables (`\label{lemma:forget_Tseitin_variables}`)**:
   `forget_tseitin_variables`.
3. **Tree decompositions on vertex subsets and merging (`\label{lemma:mergeTD}`)**:
   `SimpleGraph.IsTreeDecompositionOn`, `SimpleGraph.isTreeDecompositionOn_univ_iff`,
   `SimpleGraph.IsTreeDecomposition.toIsTreeDecompositionOn_map`, and `SimpleGraph.mergeTD`.
4. **Concrete nontrivial witnesses**: `deadBranchCircuit` and `untrimmed_existForget_not_det`
   demonstrating why trimming dead `or`-branches is needed before `existForget`.

## Main declarations

- `Papers.«arxiv-2502.00434».NNFCircuit.gateSat`,
  `Papers.«arxiv-2502.00434».NNFCircuit.gateSat_eq_true_iff`,
  `Papers.«arxiv-2502.00434».NNFCircuit.canonRep`, `Papers.«arxiv-2502.00434».NNFCircuit.CanonStep`,
  `Papers.«arxiv-2502.00434».NNFCircuit.trim`, `Papers.«arxiv-2502.00434».NNFCircuit.trimEmbed`,
  `Papers.«arxiv-2502.00434».NNFCircuit.trim_spec`
- `Papers.«arxiv-2502.00434».forget_tseitin_variables`
- `SimpleGraph.IsTreeDecompositionOn`, `SimpleGraph.isTreeDecompositionOn_univ_iff`,
  `SimpleGraph.IsTreeDecomposition.toIsTreeDecompositionOn_map`, `SimpleGraph.mergeTD`
- `Papers.«arxiv-2502.00434».deadBranchCircuit`,
  `Papers.«arxiv-2502.00434».untrimmed_existForget_not_det`

## Source correspondence

Corresponds to `main.tex` §4.1
(`\label{lemma:forget_Tseitin_variables}`) and §4.2 (`\label{lemma:mergeTD}`).

## Formalization notes

- In `\label{lemma:forget_Tseitin_variables}` (line 680), replacing `Z`-literals by `1` can break
  determinism at dead unsatisfiable or unreachable `or`-gates (`untrimmed_existForget_not_det`);
  composing with linear-time `NNFCircuit.trim` removes dead branches while preserving `(τ, lam)`
  and size.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Linear-Time Trimming of Decomposable NNF Circuits -/

section TrimConstruction

variable {V : Type*}

/-- Bottom-up satisfiability flag of gate `g` in a decomposable NNF circuit `C`. -/
def NNFCircuit.gateSat (C : NNFCircuit V) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .const b => b
  | .lit _ _ => true
  | .and g₁ g₂ =>
    C.gateSat ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ && C.gateSat ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
  | .or g₁ g₂ =>
    C.gateSat ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ || C.gateSat ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
termination_by g.val

lemma NNFCircuit.gateSat_const {C : NNFCircuit V} {g : Fin C.numGates} {b : Bool}
    (hg : C.gates g = .const b) : C.gateSat g = b := by rw [gateSat, hg]

lemma NNFCircuit.gateSat_lit {C : NNFCircuit V} {g : Fin C.numGates} {v : V} {pos : Bool}
    (hg : C.gates g = .lit v pos) : C.gateSat g = true := by rw [gateSat, hg]

lemma NNFCircuit.gateSat_and {C : NNFCircuit V} {g : Fin C.numGates} {g₁ g₂ : Fin g.1}
    (hg : C.gates g = .and g₁ g₂) :
    C.gateSat g =
      (C.gateSat ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ && C.gateSat ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) := by
  conv_lhs => rw [gateSat, hg]

lemma NNFCircuit.gateSat_or {C : NNFCircuit V} {g : Fin C.numGates} {g₁ g₂ : Fin g.1}
    (hg : C.gates g = .or g₁ g₂) :
    C.gateSat g =
      (C.gateSat ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ || C.gateSat ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) := by
  conv_lhs => rw [gateSat, hg]

/-- On a decomposable NNF circuit `C`, `C.gateSat g = true` iff `g` is satisfiable. -/
theorem NNFCircuit.gateSat_eq_true_iff {C : NNFCircuit V} (hdec : C.IsDecomposable)
    (g : Fin C.numGates) :
    C.gateSat g = true ↔ ∃ γ : V → Bool, C.evalGate γ g = true := by
  classical
  have hstrong : ∀ k : ℕ, ∀ g' : Fin C.numGates, g'.val < k →
      (C.gateSat g' = true ↔ ∃ γ : V → Bool, C.evalGate γ g' = true) := by
    intro k
    induction k with
    | zero => intro g' hg'; omega
    | succ k ih =>
      intro g' hg'
      cases hcg : C.gates g' with
      | const b => rw [gateSat_const hcg]; simp_rw [evalGate_const hcg]; simp
      | lit v pos =>
        rw [gateSat_lit hcg]; simp_rw [evalGate_lit hcg]
        exact ⟨fun _ ↦ ⟨fun _ ↦ pos, by cases pos <;> simp⟩, fun _ ↦ by simp⟩
      | and g₁ g₂ =>
        let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩
        let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩
        rw [gateSat_and hcg, Bool.and_eq_true, ih g₁' (by dsimp [g₁']; omega),
          ih g₂' (by dsimp [g₂']; omega)]
        simp_rw [evalGate_and hcg, Bool.and_eq_true]
        constructor
        · rintro ⟨⟨γ₁, h₁⟩, ⟨γ₂, h₂⟩⟩
          let γ : V → Bool := fun u ↦ if u ∈ C.subcircuitVars g₁' then γ₁ u else γ₂ u
          refine ⟨γ, ?_, ?_⟩
          · rw [← h₁]; exact C.evalGate_congr_on_subcircuitVars g₁' fun u hu ↦ by simp [γ, hu]
          · rw [← h₂]; refine C.evalGate_congr_on_subcircuitVars g₂' fun u hu ↦ ?_
            have hnot : u ∉ C.subcircuitVars g₁' :=
              Set.disjoint_right.mp ((isDecomposable_iff.mp hdec) g' g₁ g₂ hcg) hu
            simp only [γ, hnot, ↓reduceIte]
        · rintro ⟨γ, h₁, h₂⟩; exact ⟨⟨γ, h₁⟩, ⟨γ, h₂⟩⟩
      | or g₁ g₂ =>
        let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩
        let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩
        rw [gateSat_or hcg, Bool.or_eq_true, ih g₁' (by dsimp [g₁']; omega),
          ih g₂' (by dsimp [g₂']; omega)]
        simp_rw [evalGate_or hcg, Bool.or_eq_true]
        exact ⟨fun h ↦ h.elim (fun ⟨γ, hγ⟩ ↦ ⟨γ, .inl hγ⟩) (fun ⟨γ, hβ⟩ ↦ ⟨γ, .inr hβ⟩),
          fun ⟨γ, hγ⟩ ↦ hγ.elim (fun h₁ ↦ .inl ⟨γ, h₁⟩) (fun h₂ ↦ .inr ⟨γ, h₂⟩)⟩
  exact hstrong (C.numGates + 1) g (Nat.lt_succ_of_lt g.isLt)

/-- Canonical representative map eliminating dead `or`-branches. -/
def NNFCircuit.canonRep (C : NNFCircuit V) (g : Fin C.numGates) : Fin C.numGates :=
  match C.gates g with
  | .const _ => g
  | .lit _ _ => g
  | .and _ _ => g
  | .or g₁ g₂ =>
    let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
    let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
    if C.gateSat g₁' then
      if C.gateSat g₂' then g else C.canonRep g₁'
    else
      C.canonRep g₂'
termination_by g.val

lemma NNFCircuit.canonRep_le (C : NNFCircuit V) (g : Fin C.numGates) :
    (C.canonRep g).val ≤ g.val := by
  have hstrong : ∀ k : ℕ, ∀ g' : Fin C.numGates, g'.val < k → (C.canonRep g').val ≤ g'.val := by
    intro k
    induction k with
    | zero => intro g' hg'; omega
    | succ k ih =>
      intro g' hg'; rw [canonRep]
      cases C.gates g' with
      | const _ => simp
      | lit _ _ => simp
      | and _ _ => simp
      | or g₁ g₂ =>
        dsimp only; split_ifs
        · exact le_rfl
        · exact (ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega)).trans (Nat.le_of_lt g₁.2)
        · exact (ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega)).trans (Nat.le_of_lt g₂.2)
  exact hstrong (C.numGates + 1) g (Nat.lt_succ_of_lt g.isLt)

private lemma canonRep_evalGate_eq {C : NNFCircuit V} (hdec : C.IsDecomposable)
    (g : Fin C.numGates) (hsat : C.gateSat g = true) (γ : V → Bool) :
    C.evalGate γ (C.canonRep g) = C.evalGate γ g := by
  have hstrong : ∀ k : ℕ, ∀ g' : Fin C.numGates, g'.val < k → C.gateSat g' = true →
      C.evalGate γ (C.canonRep g') = C.evalGate γ g' := by
    intro k
    induction k with
    | zero => intro g' hg'; omega
    | succ k ih =>
      intro g' hg' hs; rw [NNFCircuit.canonRep]
      cases hcg : C.gates g' with
      | const _ => rfl
      | lit _ _ => rfl
      | and _ _ => rfl
      | or g₁ g₂ =>
        let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩
        let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩
        dsimp only
        by_cases h₁ : C.gateSat g₁' = true
        · by_cases h₂ : C.gateSat g₂' = true
          · dsimp only [g₁', g₂'] at h₁ h₂; simp [h₁, h₂]
          · dsimp only [g₁', g₂'] at h₁ h₂
            simp only [h₁, Bool.eq_false_iff.mpr h₂, Bool.false_eq_true, ↓reduceIte]
            rw [ih g₁' (by dsimp [g₁']; omega) h₁, NNFCircuit.evalGate_or hcg]
            have hf₂ : C.evalGate γ g₂' = false := by
              cases hev : C.evalGate γ g₂' with
              | false => rfl
              | true =>
                exact (h₂ ((C.gateSat_eq_true_iff hdec g₂').mpr ⟨γ, hev⟩)).elim
            change C.evalGate γ g₁' = (C.evalGate γ g₁' || C.evalGate γ g₂')
            rw [hf₂, Bool.or_false]
        · have h₂ : C.gateSat g₂' = true := by
            rw [NNFCircuit.gateSat_or hcg, Bool.or_eq_true] at hs; exact hs.resolve_left h₁
          dsimp only [g₁', g₂'] at h₁ h₂
          simp only [Bool.eq_false_iff.mpr h₁, Bool.false_eq_true, ↓reduceIte]
          rw [ih g₂' (by dsimp [g₂']; omega) h₂, NNFCircuit.evalGate_or hcg]
          have hf₁ : C.evalGate γ g₁' = false := by
            cases hev : C.evalGate γ g₁' with
            | false => rfl
            | true =>
              exact (h₁ ((C.gateSat_eq_true_iff hdec g₁').mpr ⟨γ, hev⟩)).elim
          change C.evalGate γ g₂' = (C.evalGate γ g₁' || C.evalGate γ g₂')
          rw [hf₁, Bool.false_or]
  exact hstrong (C.numGates + 1) g (Nat.lt_succ_of_lt g.isLt) hsat

private lemma canonRep_gateSat_eq_true {C : NNFCircuit V} (g : Fin C.numGates)
    (hsat : C.gateSat g = true) : C.gateSat (C.canonRep g) = true := by
  have hstrong : ∀ k : ℕ, ∀ g' : Fin C.numGates, g'.val < k → C.gateSat g' = true →
      C.gateSat (C.canonRep g') = true := by
    intro k
    induction k with
    | zero => intro g' hg'; omega
    | succ k ih =>
      intro g' hg' hs; rw [NNFCircuit.canonRep]
      cases hcg : C.gates g' with
      | const _ => exact hs
      | lit _ _ => exact hs
      | and _ _ => exact hs
      | or g₁ g₂ =>
        let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩
        let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩
        dsimp only
        by_cases h₁ : C.gateSat g₁' = true
        · by_cases h₂ : C.gateSat g₂' = true
          · dsimp only [g₁', g₂'] at h₁ h₂; simp [h₁, h₂, hs]
          · dsimp only [g₁', g₂'] at h₁ h₂
            simp only [h₁, Bool.eq_false_iff.mpr h₂, Bool.false_eq_true, ↓reduceIte]
            exact ih g₁' (by dsimp [g₁']; omega) h₁
        · have h₂ : C.gateSat g₂' = true := by
            rw [NNFCircuit.gateSat_or hcg, Bool.or_eq_true] at hs; exact hs.resolve_left h₁
          dsimp only [g₁', g₂'] at h₁ h₂
          simp only [Bool.eq_false_iff.mpr h₁, Bool.false_eq_true, ↓reduceIte]
          exact ih g₂' (by dsimp [g₂']; omega) h₂
  exact hstrong (C.numGates + 1) g (Nat.lt_succ_of_lt g.isLt) hsat

private lemma canonRep_lam_eq {C : NNFCircuit V} {τ : Vtree V}
    {lam : Fin C.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (hstr : C.IsStructuredBy τ lam) (g : Fin C.numGates) :
    lam (C.canonRep g) = lam g := by
  have hstrong : ∀ k : ℕ, ∀ g' : Fin C.numGates, g'.val < k → lam (C.canonRep g') = lam g' := by
    intro k
    induction k with
    | zero => intro g' hg'; omega
    | succ k ih =>
      intro g' hg'; rw [NNFCircuit.canonRep]
      cases hcg : C.gates g' with
      | const _ => rfl
      | lit _ _ => rfl
      | and _ _ => rfl
      | or g₁ g₂ =>
        obtain ⟨heq₁, heq₂⟩ := (NNFCircuit.isStructuredBy_iff.mp hstr).2.1 g' g₁ g₂ hcg
        dsimp only; split_ifs
        · rfl
        · exact (ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega)).trans heq₁.symm
        · exact (ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega)).trans heq₂.symm
  exact hstrong (C.numGates + 1) g (Nat.lt_succ_of_lt g.isLt)

private lemma canonRep_subcircuitVars_subset (C : NNFCircuit V) (g : Fin C.numGates) :
    C.subcircuitVars (C.canonRep g) ⊆ C.subcircuitVars g := by
  have hstrong : ∀ k : ℕ, ∀ g' : Fin C.numGates, g'.val < k →
      C.subcircuitVars (C.canonRep g') ⊆ C.subcircuitVars g' := by
    intro k
    induction k with
    | zero => intro g' hg'; omega
    | succ k ih =>
      intro g' hg'; rw [NNFCircuit.canonRep]
      cases hcg : C.gates g' with
      | const _ => exact Set.Subset.rfl
      | lit _ _ => exact Set.Subset.rfl
      | and _ _ => exact Set.Subset.rfl
      | or g₁ g₂ =>
        dsimp only; split_ifs
        · exact Set.Subset.rfl
        · refine (ih ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩ (by dsimp; omega)).trans ?_
          rw [NNFCircuit.subcircuitVars_or hcg]; exact Set.subset_union_left
        · refine (ih ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩ (by dsimp; omega)).trans ?_
          rw [NNFCircuit.subcircuitVars_or hcg]; exact Set.subset_union_right
  exact hstrong (C.numGates + 1) g (Nat.lt_succ_of_lt g.isLt)

private def GateChildrenSat (C : NNFCircuit V) (g : Fin C.numGates) : Prop :=
  (∀ b, C.gates g = .const b → b = true) ∧
  (∀ g₁ g₂, C.gates g = .and g₁ g₂ →
    C.gateSat ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ = true ∧
    C.gateSat ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ = true) ∧
  (∀ g₁ g₂, C.gates g = .or g₁ g₂ →
    C.gateSat ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ = true ∧
    C.gateSat ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ = true)

private lemma canonRep_children_sat {C : NNFCircuit V} {g : Fin C.numGates}
    (hs : C.gateSat g = true) : GateChildrenSat C (C.canonRep g) := by
  have hstrong : ∀ k : ℕ, ∀ g' : Fin C.numGates, g'.val < k → C.gateSat g' = true →
      GateChildrenSat C (C.canonRep g') := by
    intro k
    induction k with
    | zero => intro g' hg'; omega
    | succ k ih =>
      intro g' hg' hsat'
      rw [NNFCircuit.canonRep]
      cases hcg : C.gates g' with
      | const b =>
        dsimp only [GateChildrenSat]
        refine ⟨fun b' hb' ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩
        · rw [hcg] at hb'; injection hb' with hb_eq; subst hb_eq
          simpa [NNFCircuit.gateSat_const hcg] using hsat'
        · rw [hcg] at h; cases h
        · rw [hcg] at h; cases h
      | lit _ _ =>
        dsimp only [GateChildrenSat]
        refine ⟨fun _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩
        · rw [hcg] at h; cases h
        · rw [hcg] at h; cases h
        · rw [hcg] at h; cases h
      | and g₁ g₂ =>
        dsimp only [GateChildrenSat]
        refine ⟨fun _ h ↦ ?_, fun a₁ a₂ ha ↦ ?_, fun _ _ h ↦ ?_⟩
        · rw [hcg] at h; cases h
        · rw [hcg] at ha; injection ha with e₁ e₂; subst e₁; subst e₂
          simpa [NNFCircuit.gateSat_and hcg, Bool.and_eq_true] using hsat'
        · rw [hcg] at h; cases h
      | or g₁ g₂ =>
        let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g'.2⟩
        let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g'.2⟩
        dsimp only
        by_cases h₁ : C.gateSat g₁' = true
        · by_cases h₂ : C.gateSat g₂' = true
          · dsimp only [g₁', g₂'] at h₁ h₂
            simp only [h₁, h₂, ↓reduceIte]
            dsimp only [GateChildrenSat]
            refine ⟨fun _ h ↦ ?_, fun _ _ h ↦ ?_, fun a₁ a₂ ha ↦ ?_⟩
            · rw [hcg] at h; cases h
            · rw [hcg] at h; cases h
            · rw [hcg] at ha; injection ha with e₁ e₂; subst e₁; subst e₂
              exact ⟨h₁, h₂⟩
          · dsimp only [g₁', g₂'] at h₁ h₂
            simp only [h₁, Bool.eq_false_iff.mpr h₂, Bool.false_eq_true, ↓reduceIte]
            exact ih g₁' (by dsimp [g₁']; omega) h₁
        · have h₂ : C.gateSat g₂' = true := by
            rw [NNFCircuit.gateSat_or hcg, Bool.or_eq_true] at hsat'
            exact hsat'.resolve_left h₁
          dsimp only [g₁', g₂'] at h₁ h₂
          simp only [Bool.eq_false_iff.mpr h₁, Bool.false_eq_true, ↓reduceIte]
          exact ih g₂' (by dsimp [g₂']; omega) h₂
  exact hstrong (C.numGates + 1) g (Nat.lt_succ_of_lt g.isLt) hs

/-- Step relation in the canonical simplified DAG where `or`-gates with a dead child have been
redirected via `canonRep`. -/
def NNFCircuit.CanonStep (C : NNFCircuit V) (h c : Fin C.numGates) : Prop :=
  ∃ g₁ g₂, (C.gates h = .and g₁ g₂ ∨ C.gates h = .or g₁ g₂) ∧
    (c = C.canonRep ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩ ∨
     c = C.canonRep ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩)

/-- In a strictly increasing list of `Fin n`, any member strictly smaller than `L[i]` appears at
a strictly smaller index than `i`. -/
lemma idxOf_lt_of_sortedLT {n : ℕ} {L : List (Fin n)} (hsorted : L.SortedLT)
    {i : Fin L.length} {c : Fin n} (hcL : c ∈ L) (hlt : c.val < L[i].val) :
    L.idxOf c < i.val := by
  by_contra hge
  have hle : i.val ≤ L.idxOf c := by omega
  have hc_lt : L.idxOf c < L.length := List.idxOf_lt_length_of_mem hcL
  have hget_c : L[L.idxOf c]'hc_lt = c := List.getElem_idxOf hc_lt
  rcases eq_or_lt_of_le hle with heq | hlt_i
  · have h1 : L[i.val]'i.isLt = L[L.idxOf c]'hc_lt := by simp [heq]
    rw [hget_c] at h1
    change c.val < (L[i.val]'i.isLt).val at hlt
    rw [h1] at hlt; omega
  · have hrel : L[i.val] < L[L.idxOf c]'hc_lt :=
      hsorted.pairwise.rel_getElem_of_lt i.isLt hc_lt hlt_i
    rw [hget_c] at hrel
    exact absurd hrel (by change ¬ L[i].val < c.val; omega)

/-- Rebuilt NNF circuit on a strictly increasing `CanonStep`-closed list `L` of gate indices of `C`
containing `r₀`. -/
noncomputable def NNFCircuit.trimOfList (C : NNFCircuit V) (L : List (Fin C.numGates))
    (r₀ : Fin C.numGates) (hr₀ : r₀ ∈ L) (hsorted : L.SortedLT)
    (hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L) : NNFCircuit V where
  numGates := L.length
  output := ⟨L.idxOf r₀, List.idxOf_lt_length_of_mem hr₀⟩
  gates i :=
    let g := L[i]
    have hgL : g ∈ L := List.getElem_mem i.isLt
    match hcg : C.gates g with
    | .const b => .const b
    | .lit v pos => .lit v pos
    | .and g₁ g₂ =>
      let c₁ := C.canonRep ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
      let c₂ := C.canonRep ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
      have hc₁L : c₁ ∈ L := hclosed g hgL c₁ ⟨g₁, g₂, .inl hcg, .inl rfl⟩
      have hc₂L : c₂ ∈ L := hclosed g hgL c₂ ⟨g₁, g₂, .inl hcg, .inr rfl⟩
      .and ⟨L.idxOf c₁, idxOf_lt_of_sortedLT hsorted hc₁L
              (Nat.lt_of_le_of_lt (C.canonRep_le _) g₁.2)⟩
           ⟨L.idxOf c₂, idxOf_lt_of_sortedLT hsorted hc₂L
              (Nat.lt_of_le_of_lt (C.canonRep_le _) g₂.2)⟩
    | .or g₁ g₂ =>
      let c₁ := C.canonRep ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
      let c₂ := C.canonRep ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
      have hc₁L : c₁ ∈ L := hclosed g hgL c₁ ⟨g₁, g₂, .inr hcg, .inl rfl⟩
      have hc₂L : c₂ ∈ L := hclosed g hgL c₂ ⟨g₁, g₂, .inr hcg, .inr rfl⟩
      .or ⟨L.idxOf c₁, idxOf_lt_of_sortedLT hsorted hc₁L
             (Nat.lt_of_le_of_lt (C.canonRep_le _) g₁.2)⟩
          ⟨L.idxOf c₂, idxOf_lt_of_sortedLT hsorted hc₂L
             (Nat.lt_of_le_of_lt (C.canonRep_le _) g₂.2)⟩

private lemma trimOfList_gates_const {C : NNFCircuit V} {L : List (Fin C.numGates)}
    {r₀ : Fin C.numGates} {hr₀ : r₀ ∈ L} {hsorted : L.SortedLT}
    {hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L}
    (j : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates) {b : Bool}
    (hcg : C.gates (L[j.1]'j.2) = .const b) :
    (C.trimOfList L r₀ hr₀ hsorted hclosed).gates j = .const b := by
  dsimp [NNFCircuit.trimOfList]
  split
  · rename_i b' heq
    have h := hcg.symm.trans heq; injection h with e; exact congrArg NNFGate.const e.symm
  · rename_i _ _ heq; exact absurd (hcg.symm.trans heq) (by simp)
  · rename_i _ _ heq; exact absurd (hcg.symm.trans heq) (by simp)
  · rename_i _ _ heq; exact absurd (hcg.symm.trans heq) (by simp)

private lemma trimOfList_gates_lit {C : NNFCircuit V} {L : List (Fin C.numGates)}
    {r₀ : Fin C.numGates} {hr₀ : r₀ ∈ L} {hsorted : L.SortedLT}
    {hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L}
    (j : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates) {v : V} {pos : Bool}
    (hcg : C.gates (L[j.1]'j.2) = .lit v pos) :
    (C.trimOfList L r₀ hr₀ hsorted hclosed).gates j = .lit v pos := by
  dsimp [NNFCircuit.trimOfList]
  split
  · rename_i _ heq; exact absurd (hcg.symm.trans heq) (by simp)
  · rename_i v' pos' heq
    have h := hcg.symm.trans heq; injection h with e₁ e₂; rw [e₁, e₂]
  · rename_i _ _ heq; exact absurd (hcg.symm.trans heq) (by simp)
  · rename_i _ _ heq; exact absurd (hcg.symm.trans heq) (by simp)

private lemma trimOfList_gates_and {C : NNFCircuit V} {L : List (Fin C.numGates)}
    {r₀ : Fin C.numGates} {hr₀ : r₀ ∈ L} {hsorted : L.SortedLT}
    {hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L}
    (j : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates)
    {g : Fin C.numGates} (hLg : L[j.1]'j.2 = g)
    {g₁ g₂ : Fin g.1} (hcg : C.gates g = .and g₁ g₂) :
    ∃ (u₁ u₂ : Fin j.1),
      (C.trimOfList L r₀ hr₀ hsorted hclosed).gates j = .and u₁ u₂ ∧
      u₁.val = L.idxOf (C.canonRep ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩) ∧
      u₂.val = L.idxOf (C.canonRep ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) := by
  dsimp [NNFCircuit.trimOfList]
  have hLg' : L[j.1]'j.2 = g := hLg
  split
  · rename_i b' heq
    have h : C.gates g = .const b' := by
      generalize hx : L[j.1]'j.2 = x at hLg' heq; subst hLg'; exact heq
    rw [hcg] at h; cases h
  · rename_i v' p' heq
    have h : C.gates g = .lit v' p' := by
      generalize hx : L[j.1]'j.2 = x at hLg' heq; subst hLg'; exact heq
    rw [hcg] at h; cases h
  · rename_i a₁ a₂ heq
    have hval : a₁.val = g₁.val ∧ a₂.val = g₂.val := by
      generalize hx : L[j.1]'j.2 = x at hLg' a₁ a₂ heq
      subst hLg'; rw [hcg] at heq; injection heq with e₁ e₂
      exact ⟨congrArg Fin.val e₁.symm, congrArg Fin.val e₂.symm⟩
    refine ⟨_, _, rfl, ?_, ?_⟩
    · exact congrArg (L.idxOf ∘ C.canonRep) (Fin.ext hval.1)
    · exact congrArg (L.idxOf ∘ C.canonRep) (Fin.ext hval.2)
  · rename_i a₁ a₂ heq
    have h : ∃ b₁ b₂, C.gates g = .or b₁ b₂ := by
      generalize hx : L[j.1]'j.2 = x at hLg' a₁ a₂ heq; subst hLg'; exact ⟨a₁, a₂, heq⟩
    rcases h with ⟨_, _, h⟩; rw [hcg] at h; cases h

private lemma trimOfList_gates_or {C : NNFCircuit V} {L : List (Fin C.numGates)}
    {r₀ : Fin C.numGates} {hr₀ : r₀ ∈ L} {hsorted : L.SortedLT}
    {hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L}
    (j : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates)
    {g : Fin C.numGates} (hLg : L[j.1]'j.2 = g)
    {g₁ g₂ : Fin g.1} (hcg : C.gates g = .or g₁ g₂) :
    ∃ (u₁ u₂ : Fin j.1),
      (C.trimOfList L r₀ hr₀ hsorted hclosed).gates j = .or u₁ u₂ ∧
      u₁.val = L.idxOf (C.canonRep ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩) ∧
      u₂.val = L.idxOf (C.canonRep ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) := by
  dsimp [NNFCircuit.trimOfList]
  have hLg' : L[j.1]'j.2 = g := hLg
  split
  · rename_i b' heq
    have h : C.gates g = .const b' := by
      generalize hx : L[j.1]'j.2 = x at hLg' heq; subst hLg'; exact heq
    rw [hcg] at h; cases h
  · rename_i v' p' heq
    have h : C.gates g = .lit v' p' := by
      generalize hx : L[j.1]'j.2 = x at hLg' heq; subst hLg'; exact heq
    rw [hcg] at h; cases h
  · rename_i a₁ a₂ heq
    have h : ∃ b₁ b₂, C.gates g = .and b₁ b₂ := by
      generalize hx : L[j.1]'j.2 = x at hLg' a₁ a₂ heq; subst hLg'; exact ⟨a₁, a₂, heq⟩
    rcases h with ⟨_, _, h⟩; rw [hcg] at h; cases h
  · rename_i a₁ a₂ heq
    have hval : a₁.val = g₁.val ∧ a₂.val = g₂.val := by
      generalize hx : L[j.1]'j.2 = x at hLg' a₁ a₂ heq
      subst hLg'; rw [hcg] at heq; injection heq with e₁ e₂
      exact ⟨congrArg Fin.val e₁.symm, congrArg Fin.val e₂.symm⟩
    refine ⟨_, _, rfl, ?_, ?_⟩
    · exact congrArg (L.idxOf ∘ C.canonRep) (Fin.ext hval.1)
    · exact congrArg (L.idxOf ∘ C.canonRep) (Fin.ext hval.2)

private lemma trimOfList_evalGate (C : NNFCircuit V) (hdec : C.IsDecomposable)
    (L : List (Fin C.numGates)) (r₀ : Fin C.numGates) (hr₀ : r₀ ∈ L) (hsorted : L.SortedLT)
    (hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L)
    (hL_sat : ∀ g ∈ L, GateChildrenSat C g) (γ : V → Bool)
    (i : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates) :
    (C.trimOfList L r₀ hr₀ hsorted hclosed).evalGate γ i = C.evalGate γ (L[i.1]'i.2) := by
  let M := C.trimOfList L r₀ hr₀ hsorted hclosed
  suffices hrec : ∀ k : ℕ, ∀ j : Fin M.numGates, j.val < k →
      M.evalGate γ j = C.evalGate γ (L[j.1]'j.2) from
    hrec (M.numGates + 1) i (Nat.lt_succ_of_lt i.isLt)
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    let g := L[j.1]'j.2
    have hgL : g ∈ L := List.getElem_mem j.2
    have hs := hL_sat g hgL
    cases hcg : C.gates g with
    | const b =>
      rw [NNFCircuit.evalGate_const (trimOfList_gates_const j hcg), NNFCircuit.evalGate_const hcg]
    | lit v pos =>
      rw [NNFCircuit.evalGate_lit (trimOfList_gates_lit j hcg), NNFCircuit.evalGate_lit hcg]
    | and g₁ g₂ =>
      obtain ⟨hs₁, hs₂⟩ := hs.2.1 g₁ g₂ hcg
      obtain ⟨u₁, u₂, hmg, hu₁, hu₂⟩ := trimOfList_gates_and j rfl hcg
      let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
      let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
      have hget₁ : L[u₁.1]'(Nat.lt_trans u₁.2 j.2) = C.canonRep g₁' := by simp [hu₁, g₁']
      have hget₂ : L[u₂.1]'(Nat.lt_trans u₂.2 j.2) = C.canonRep g₂' := by simp [hu₂, g₂']
      rw [NNFCircuit.evalGate_and hmg, NNFCircuit.evalGate_and hcg,
        ih ⟨u₁.1, Nat.lt_trans u₁.2 j.2⟩ (by dsimp; omega),
        ih ⟨u₂.1, Nat.lt_trans u₂.2 j.2⟩ (by dsimp; omega),
        hget₁, hget₂, canonRep_evalGate_eq hdec g₁' hs₁, canonRep_evalGate_eq hdec g₂' hs₂]
    | or g₁ g₂ =>
      obtain ⟨hs₁, hs₂⟩ := hs.2.2 g₁ g₂ hcg
      obtain ⟨u₁, u₂, hmg, hu₁, hu₂⟩ := trimOfList_gates_or j rfl hcg
      let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
      let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
      have hget₁ : L[u₁.1]'(Nat.lt_trans u₁.2 j.2) = C.canonRep g₁' := by simp [hu₁, g₁']
      have hget₂ : L[u₂.1]'(Nat.lt_trans u₂.2 j.2) = C.canonRep g₂' := by simp [hu₂, g₂']
      rw [NNFCircuit.evalGate_or hmg, NNFCircuit.evalGate_or hcg,
        ih ⟨u₁.1, Nat.lt_trans u₁.2 j.2⟩ (by dsimp; omega),
        ih ⟨u₂.1, Nat.lt_trans u₂.2 j.2⟩ (by dsimp; omega),
        hget₁, hget₂, canonRep_evalGate_eq hdec g₁' hs₁, canonRep_evalGate_eq hdec g₂' hs₂]

private lemma trimOfList_subcircuitVars (C : NNFCircuit V) (L : List (Fin C.numGates))
    (r₀ : Fin C.numGates) (hr₀ : r₀ ∈ L) (hsorted : L.SortedLT)
    (hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L)
    (i : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates) :
    (C.trimOfList L r₀ hr₀ hsorted hclosed).subcircuitVars i ⊆ C.subcircuitVars (L[i.1]'i.2) := by
  let M := C.trimOfList L r₀ hr₀ hsorted hclosed
  suffices hrec : ∀ k : ℕ, ∀ j : Fin M.numGates, j.val < k →
      M.subcircuitVars j ⊆ C.subcircuitVars (L[j.1]'j.2) from
    hrec (M.numGates + 1) i (Nat.lt_succ_of_lt i.isLt)
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    let g := L[j.1]'j.2
    cases hcg : C.gates g with
    | const b =>
      rw [NNFCircuit.subcircuitVars_const (trimOfList_gates_const j hcg),
        NNFCircuit.subcircuitVars_const hcg]
    | lit v pos =>
      rw [NNFCircuit.subcircuitVars_lit (trimOfList_gates_lit j hcg),
        NNFCircuit.subcircuitVars_lit hcg]
    | and g₁ g₂ =>
      obtain ⟨u₁, u₂, hmg, hu₁, hu₂⟩ := trimOfList_gates_and j rfl hcg
      let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
      let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
      rw [NNFCircuit.subcircuitVars_and hmg, NNFCircuit.subcircuitVars_and hcg]
      have s₁ := ih ⟨u₁.1, Nat.lt_trans u₁.2 j.2⟩ (by dsimp; omega)
      have s₂ := ih ⟨u₂.1, Nat.lt_trans u₂.2 j.2⟩ (by dsimp; omega)
      have hget₁ : L[u₁.1]'(Nat.lt_trans u₁.2 j.2) = C.canonRep g₁' := by simp [hu₁, g₁']
      have hget₂ : L[u₂.1]'(Nat.lt_trans u₂.2 j.2) = C.canonRep g₂' := by simp [hu₂, g₂']
      rw [hget₁] at s₁; rw [hget₂] at s₂
      exact Set.union_subset_union (s₁.trans (canonRep_subcircuitVars_subset C g₁'))
        (s₂.trans (canonRep_subcircuitVars_subset C g₂'))
    | or g₁ g₂ =>
      obtain ⟨u₁, u₂, hmg, hu₁, hu₂⟩ := trimOfList_gates_or j rfl hcg
      let g₁' : Fin C.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩
      let g₂' : Fin C.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
      rw [NNFCircuit.subcircuitVars_or hmg, NNFCircuit.subcircuitVars_or hcg]
      have s₁ := ih ⟨u₁.1, Nat.lt_trans u₁.2 j.2⟩ (by dsimp; omega)
      have s₂ := ih ⟨u₂.1, Nat.lt_trans u₂.2 j.2⟩ (by dsimp; omega)
      have hget₁ : L[u₁.1]'(Nat.lt_trans u₁.2 j.2) = C.canonRep g₁' := by simp [hu₁, g₁']
      have hget₂ : L[u₂.1]'(Nat.lt_trans u₂.2 j.2) = C.canonRep g₂' := by simp [hu₂, g₂']
      rw [hget₁] at s₁; rw [hget₂] at s₂
      exact Set.union_subset_union (s₁.trans (canonRep_subcircuitVars_subset C g₁'))
        (s₂.trans (canonRep_subcircuitVars_subset C g₂'))

private lemma trimOfList_reachable (C : NNFCircuit V) (L : List (Fin C.numGates))
    (r₀ : Fin C.numGates) (hr₀ : r₀ ∈ L) (hsorted : L.SortedLT)
    (hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L)
    (hmem_iff : ∀ g, g ∈ L ↔ Relation.ReflTransGen C.CanonStep r₀ g)
    (i : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates) :
    Relation.ReflTransGen (C.trimOfList L r₀ hr₀ hsorted hclosed).ChildStep
      (C.trimOfList L r₀ hr₀ hsorted hclosed).output i := by
  let M := C.trimOfList L r₀ hr₀ hsorted hclosed
  suffices hstep_all : ∀ g, Relation.ReflTransGen C.CanonStep r₀ g → ∀ (hgL : g ∈ L),
      Relation.ReflTransGen M.ChildStep M.output ⟨L.idxOf g, List.idxOf_lt_length_of_mem hgL⟩ by
    have hi_eq : (⟨L.idxOf (L[i.1]'i.2),
        List.idxOf_lt_length_of_mem (List.getElem_mem i.2)⟩ : Fin M.numGates) = i :=
      Fin.ext (List.Nodup.idxOf_getElem hsorted.nodup i.1 i.2)
    rw [← hi_eq]
    exact hstep_all (L[i.1]'i.2) ((hmem_iff _).mp (List.getElem_mem i.2)) (List.getElem_mem i.2)
  intro g hrg
  induction hrg with
  | refl => intro _; exact .refl
  | @tail b c hrb hstep ih =>
    intro hcL
    have hbL : b ∈ L := (hmem_iff b).mpr hrb
    let jb : Fin M.numGates := ⟨L.idxOf b, List.idxOf_lt_length_of_mem hbL⟩
    have hLb : L[jb.1]'jb.2 = b := List.getElem_idxOf (List.idxOf_lt_length_of_mem hbL)
    have ih_b := ih hbL
    rcases hstep with ⟨g₁, g₂, hgate | hgate, rfl | rfl⟩
    · obtain ⟨u₁, u₂, hmg, hu₁, _⟩ := trimOfList_gates_and jb hLb hgate
      exact ih_b.tail ⟨u₁, u₂, .inl hmg, .inl hu₁.symm⟩
    · obtain ⟨u₁, u₂, hmg, _, hu₂⟩ := trimOfList_gates_and jb hLb hgate
      exact ih_b.tail ⟨u₁, u₂, .inl hmg, .inr hu₂.symm⟩
    · obtain ⟨u₁, u₂, hmg, hu₁, _⟩ := trimOfList_gates_or jb hLb hgate
      exact ih_b.tail ⟨u₁, u₂, .inr hmg, .inl hu₁.symm⟩
    · obtain ⟨u₁, u₂, hmg, _, hu₂⟩ := trimOfList_gates_or jb hLb hgate
      exact ih_b.tail ⟨u₁, u₂, .inr hmg, .inr hu₂.symm⟩

private lemma trimOfList_eq_and_inv {C : NNFCircuit V} {L : List (Fin C.numGates)}
    {r₀ : Fin C.numGates} {hr₀ : r₀ ∈ L} {hsorted : L.SortedLT}
    {hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L}
    {j : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates} {u₁ u₂ : Fin j.1}
    (hmg : (C.trimOfList L r₀ hr₀ hsorted hclosed).gates j = .and u₁ u₂) :
    ∃ (g₁ g₂ : Fin (L[j.1]'j.2).1),
      C.gates (L[j.1]'j.2) = .and g₁ g₂ ∧
      L[u₁.1]'(Nat.lt_trans u₁.2 j.2) = C.canonRep ⟨g₁.1, Nat.lt_trans g₁.2 (L[j.1]'j.2).2⟩ ∧
      L[u₂.1]'(Nat.lt_trans u₂.2 j.2) = C.canonRep ⟨g₂.1, Nat.lt_trans g₂.2 (L[j.1]'j.2).2⟩ := by
  cases hcg : C.gates (L[j.1]'j.2) with
  | const b => rw [trimOfList_gates_const j hcg] at hmg; cases hmg
  | lit v pos => rw [trimOfList_gates_lit j hcg] at hmg; cases hmg
  | or g₁ g₂ =>
    obtain ⟨_, _, hmg', _, _⟩ := trimOfList_gates_or j rfl hcg; rw [hmg'] at hmg; cases hmg
  | and g₁ g₂ =>
    obtain ⟨v₁, v₂, hmg', hv₁, hv₂⟩ := trimOfList_gates_and j rfl hcg
    rw [hmg'] at hmg; injection hmg with e₁ e₂; subst e₁; subst e₂
    exact ⟨g₁, g₂, rfl, by simp [hv₁], by simp [hv₂]⟩

private lemma trimOfList_eq_or_inv {C : NNFCircuit V} {L : List (Fin C.numGates)}
    {r₀ : Fin C.numGates} {hr₀ : r₀ ∈ L} {hsorted : L.SortedLT}
    {hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L}
    {j : Fin (C.trimOfList L r₀ hr₀ hsorted hclosed).numGates} {u₁ u₂ : Fin j.1}
    (hmg : (C.trimOfList L r₀ hr₀ hsorted hclosed).gates j = .or u₁ u₂) :
    ∃ (g₁ g₂ : Fin (L[j.1]'j.2).1),
      C.gates (L[j.1]'j.2) = .or g₁ g₂ ∧
      L[u₁.1]'(Nat.lt_trans u₁.2 j.2) = C.canonRep ⟨g₁.1, Nat.lt_trans g₁.2 (L[j.1]'j.2).2⟩ ∧
      L[u₂.1]'(Nat.lt_trans u₂.2 j.2) = C.canonRep ⟨g₂.1, Nat.lt_trans g₂.2 (L[j.1]'j.2).2⟩ := by
  cases hcg : C.gates (L[j.1]'j.2) with
  | const b => rw [trimOfList_gates_const j hcg] at hmg; cases hmg
  | lit v pos => rw [trimOfList_gates_lit j hcg] at hmg; cases hmg
  | and g₁ g₂ =>
    obtain ⟨_, _, hmg', _, _⟩ := trimOfList_gates_and j rfl hcg; rw [hmg'] at hmg; cases hmg
  | or g₁ g₂ =>
    obtain ⟨v₁, v₂, hmg', hv₁, hv₂⟩ := trimOfList_gates_or j rfl hcg
    rw [hmg'] at hmg; injection hmg with e₁ e₂; subst e₁; subst e₂
    exact ⟨g₁, g₂, rfl, by simp [hv₁], by simp [hv₂]⟩

private lemma trimOfList_isDecomposable (C : NNFCircuit V) (hdec : C.IsDecomposable)
    (L : List (Fin C.numGates)) (r₀ : Fin C.numGates) (hr₀ : r₀ ∈ L) (hsorted : L.SortedLT)
    (hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L) :
    (C.trimOfList L r₀ hr₀ hsorted hclosed).IsDecomposable := by
  rw [NNFCircuit.isDecomposable_iff]
  intro j u₁ u₂ hmg
  obtain ⟨g₁, g₂, hcg, hget₁, hget₂⟩ := trimOfList_eq_and_inv hmg
  have s₁ : (C.trimOfList L r₀ hr₀ hsorted hclosed).subcircuitVars
      ⟨u₁.1, Nat.lt_trans u₁.2 j.2⟩ ⊆ C.subcircuitVars ⟨g₁.1, Nat.lt_trans g₁.2 (L[j.1]'j.2).2⟩ :=
    (trimOfList_subcircuitVars C L r₀ hr₀ hsorted hclosed _).trans
      (by rw [hget₁]; exact canonRep_subcircuitVars_subset C _)
  have s₂ : (C.trimOfList L r₀ hr₀ hsorted hclosed).subcircuitVars
      ⟨u₂.1, Nat.lt_trans u₂.2 j.2⟩ ⊆ C.subcircuitVars ⟨g₂.1, Nat.lt_trans g₂.2 (L[j.1]'j.2).2⟩ :=
    (trimOfList_subcircuitVars C L r₀ hr₀ hsorted hclosed _).trans
      (by rw [hget₂]; exact canonRep_subcircuitVars_subset C _)
  exact ((NNFCircuit.isDecomposable_iff.mp hdec) (L[j.1]'j.2) g₁ g₂ hcg).mono s₁ s₂

private lemma trimOfList_isDeterministic (C : NNFCircuit V) (hdec : C.IsDecomposable)
    (hdet : C.IsDeterministic) (L : List (Fin C.numGates)) (r₀ : Fin C.numGates) (hr₀ : r₀ ∈ L)
    (hsorted : L.SortedLT) (hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L)
    (hL_sat : ∀ g ∈ L, GateChildrenSat C g) :
    (C.trimOfList L r₀ hr₀ hsorted hclosed).IsDeterministic := by
  rw [NNFCircuit.isDeterministic_iff]
  intro j u₁ u₂ hmg γ ⟨h₁, h₂⟩
  obtain ⟨g₁, g₂, hcg, hget₁, hget₂⟩ := trimOfList_eq_or_inv hmg
  obtain ⟨hs₁, hs₂⟩ := (hL_sat (L[j.1]'j.2) (List.getElem_mem j.2)).2.2 g₁ g₂ hcg
  rw [trimOfList_evalGate C hdec L r₀ hr₀ hsorted hclosed hL_sat γ
    ⟨u₁.1, Nat.lt_trans u₁.2 j.2⟩, hget₁, canonRep_evalGate_eq hdec _ hs₁] at h₁
  rw [trimOfList_evalGate C hdec L r₀ hr₀ hsorted hclosed hL_sat γ
    ⟨u₂.1, Nat.lt_trans u₂.2 j.2⟩, hget₂, canonRep_evalGate_eq hdec _ hs₂] at h₂
  exact (NNFCircuit.isDeterministic_iff.mp hdet) (L[j.1]'j.2) g₁ g₂ hcg γ ⟨h₁, h₂⟩

private lemma trimOfList_isStructuredBy (C : NNFCircuit V) {τ : Vtree V}
    {lam : Fin C.numGates → {p : List Bool // p ∈ τ.ValidPos}} (hstr : C.IsStructuredBy τ lam)
    (L : List (Fin C.numGates)) (r₀ : Fin C.numGates) (hr₀ : r₀ ∈ L) (hsorted : L.SortedLT)
    (hclosed : ∀ g ∈ L, ∀ c, C.CanonStep g c → c ∈ L) :
    (C.trimOfList L r₀ hr₀ hsorted hclosed).IsStructuredBy τ (fun i ↦ lam (L[i.1]'i.2)) := by
  rw [NNFCircuit.isStructuredBy_iff]
  refine ⟨fun i ↦ (trimOfList_subcircuitVars C L r₀ hr₀ hsorted hclosed i).trans
    ((NNFCircuit.isStructuredBy_iff.mp hstr).1 (L[i.1]'i.2)), ?_, ?_⟩
  · intro j u₁ u₂ hmg
    obtain ⟨g₁, g₂, hcg, hget₁, hget₂⟩ := trimOfList_eq_or_inv hmg
    dsimp only
    rw [hget₁, hget₂, canonRep_lam_eq hstr, canonRep_lam_eq hstr]
    exact (NNFCircuit.isStructuredBy_iff.mp hstr).2.1 (L[j.1]'j.2) g₁ g₂ hcg
  · intro j u₁ u₂ hmg
    obtain ⟨g₁, g₂, hcg, hget₁, hget₂⟩ := trimOfList_eq_and_inv hmg
    dsimp only
    rw [hget₁, hget₂, canonRep_lam_eq hstr, canonRep_lam_eq hstr]
    exact (NNFCircuit.isStructuredBy_iff.mp hstr).2.2 (L[j.1]'j.2) g₁ g₂ hcg

/-- Sorted list of gates reachable from `C.canonRep C.output` under `CanonStep`. -/
noncomputable def NNFCircuit.trimReachList (C : NNFCircuit V) : List (Fin C.numGates) := by
  classical
  exact (Finset.univ.filter fun g ↦
    Relation.ReflTransGen C.CanonStep (C.canonRep C.output) g).sort (· ≤ ·)

lemma NNFCircuit.mem_trimReachList_iff (C : NNFCircuit V) (g : Fin C.numGates) :
    g ∈ C.trimReachList ↔ Relation.ReflTransGen C.CanonStep (C.canonRep C.output) g := by
  classical
  dsimp [NNFCircuit.trimReachList]; rw [Finset.mem_sort, Finset.mem_filter]; simp

lemma NNFCircuit.sortedLT_trimReachList (C : NNFCircuit V) : C.trimReachList.SortedLT := by
  classical
  exact Finset.sortedLT_sort _

lemma NNFCircuit.closed_trimReachList (C : NNFCircuit V) :
    ∀ g ∈ C.trimReachList, ∀ c, C.CanonStep g c → c ∈ C.trimReachList :=
  fun g hg c hs ↦ (C.mem_trimReachList_iff c).mpr (((C.mem_trimReachList_iff g).mp hg).tail hs)

/-- Linear-time trimming of a decomposable NNF circuit `C`: returns the 1-gate `const false`
circuit when `C.output` is unsatisfiable, and otherwise eliminates dead `or`-branches and
unreachable gates via `trimOfList`. -/
noncomputable def NNFCircuit.trim (C : NNFCircuit V) : NNFCircuit V :=
  if C.gateSat C.output = true then
    C.trimOfList C.trimReachList (C.canonRep C.output)
      ((C.mem_trimReachList_iff _).mpr .refl) C.sortedLT_trimReachList C.closed_trimReachList
  else
    { numGates := 1, output := ⟨0, Nat.zero_lt_one⟩, gates := fun _ ↦ .const false }

/-- Embedding of gates of `C.trim` back into `Fin C.numGates` (pulling back `(τ, lam)`). -/
noncomputable def NNFCircuit.trimEmbed (C : NNFCircuit V) :
    Fin C.trim.numGates → Fin C.numGates :=
  if C.gateSat C.output = true then
    fun i ↦ C.trimReachList.getD i.1 C.output
  else
    fun _ ↦ C.output

/-- Complete specification of `NNFCircuit.trim` on decomposable NNF circuits. -/
theorem NNFCircuit.trim_spec (C : NNFCircuit V) (hdec : C.IsDecomposable) :
    C.trim.IsTrimmed ∧
    C.trim.IsDecomposable ∧
    (C.IsDeterministic → C.trim.IsDeterministic) ∧
    (∀ γ : V → Bool, C.trim.eval γ = C.eval γ) ∧
    C.trim.numGates ≤ C.numGates ∧
    (∀ (τ : Vtree V) (lam : Fin C.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      C.IsStructuredBy τ lam →
      C.trim.IsStructuredBy τ (fun i ↦ lam (C.trimEmbed i)) ∧
      C.trim.sdnnfWidth τ (fun i ↦ lam (C.trimEmbed i)) ≤ max 1 (C.sdnnfWidth τ lam)) := by
  have hpos : 1 ≤ C.numGates := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) C.output.isLt)
  by_cases hsat : C.gateSat C.output = true
  · let L := C.trimReachList
    let r₀ := C.canonRep C.output
    have hr₀ : r₀ ∈ L := (C.mem_trimReachList_iff _).mpr .refl
    have hsorted := C.sortedLT_trimReachList
    have hclosed := C.closed_trimReachList
    have htrim_eq : C.trim = C.trimOfList L r₀ hr₀ hsorted hclosed := by
      dsimp [NNFCircuit.trim]; simp [hsat, L, r₀]
    have hL_both : ∀ g ∈ L, C.gateSat g = true ∧ GateChildrenSat C g := by
      intro g hg
      have hr := (C.mem_trimReachList_iff g).mp hg
      induction hr with
      | refl => exact ⟨canonRep_gateSat_eq_true C.output hsat, canonRep_children_sat hsat⟩
      | @tail b c hrb hstep ih =>
        obtain ⟨_, hch⟩ := ih ((C.mem_trimReachList_iff b).mpr hrb)
        rcases hstep with ⟨g₁, g₂, hgate | hgate, rfl | rfl⟩
        · have hs := (hch.2.1 g₁ g₂ hgate).1
          exact ⟨canonRep_gateSat_eq_true _ hs, canonRep_children_sat hs⟩
        · have hs := (hch.2.1 g₁ g₂ hgate).2
          exact ⟨canonRep_gateSat_eq_true _ hs, canonRep_children_sat hs⟩
        · have hs := (hch.2.2 g₁ g₂ hgate).1
          exact ⟨canonRep_gateSat_eq_true _ hs, canonRep_children_sat hs⟩
        · have hs := (hch.2.2 g₁ g₂ hgate).2
          exact ⟨canonRep_gateSat_eq_true _ hs, canonRep_children_sat hs⟩
    have hL_sat := fun g hg ↦ (hL_both g hg).2
    let M := C.trimOfList L r₀ hr₀ hsorted hclosed
    have hM_trim : M.IsTrimmed := .inr ⟨fun i ↦
        trimOfList_reachable C L r₀ hr₀ hsorted hclosed C.mem_trimReachList_iff i,
      fun i ↦ by
        obtain ⟨γ, hγ⟩ := (C.gateSat_eq_true_iff hdec (L[i.1]'i.2)).mp
          (hL_both _ (List.getElem_mem i.2)).1
        exact ⟨γ, (trimOfList_evalGate C hdec L r₀ hr₀ hsorted hclosed hL_sat γ i).trans hγ⟩⟩
    have hM_eval : ∀ γ, M.eval γ = C.eval γ := fun γ ↦ by
      rw [NNFCircuit.eval_def, trimOfList_evalGate C hdec L r₀ hr₀ hsorted hclosed hL_sat γ]
      have hout_get : L[M.output.1]'M.output.2 = r₀ := by
        dsimp [M, NNFCircuit.trimOfList]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hr₀)
      rw [hout_get, canonRep_evalGate_eq hdec C.output hsat γ, NNFCircuit.eval_def]
    have hM_len : M.numGates ≤ C.numGates := by
      classical
      dsimp [M, NNFCircuit.trimOfList, L, NNFCircuit.trimReachList]
      rw [Finset.length_sort]
      exact (Finset.card_le_univ _).trans (by simp)
    refine ⟨htrim_eq ▸ hM_trim, htrim_eq ▸ trimOfList_isDecomposable C hdec L r₀ hr₀ hsorted
      hclosed, fun hd ↦ htrim_eq ▸ trimOfList_isDeterministic C hdec hd L r₀ hr₀ hsorted hclosed
      hL_sat, fun γ ↦ by rw [htrim_eq]; exact hM_eval γ, htrim_eq ▸ hM_len, fun τ lam hstr ↦ ?_⟩
    have hemb : ∀ i : Fin C.trim.numGates,
        C.trimEmbed i = L.getD i.1 C.output := fun i ↦ by
      dsimp [NNFCircuit.trimEmbed, L]; simp only [hsat, ↓reduceIte]
    have hM_str := trimOfList_isStructuredBy C hstr L r₀ hr₀ hsorted hclosed
    have hM_width : M.sdnnfWidth τ (fun i ↦ lam (L[i.1]'i.2)) ≤ C.sdnnfWidth τ lam := by
      rw [NNFCircuit.sdnnfWidth_def]
      refine Finset.sup_le fun p _ ↦ ?_
      refine (Finset.card_le_card_of_injOn (fun i : Fin M.numGates ↦ L[i.1]'i.2)
        (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_)).trans (C.card_fiber_le_sdnnfWidth τ lam p)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hsorted.nodup).mp hij)
    have hpair : ∀ (T : NNFCircuit V) (_ : T = M) (emb : Fin T.numGates → Fin C.numGates),
        (∀ i : Fin T.numGates, emb i = L.getD i.1 C.output) →
        T.IsStructuredBy τ (fun i ↦ lam (emb i)) ∧
        T.sdnnfWidth τ (fun i ↦ lam (emb i)) ≤ max 1 (C.sdnnfWidth τ lam) := by
      rintro _ rfl emb hemb'
      have hlam_eq : (fun i : Fin M.numGates ↦ lam (emb i)) = (fun i ↦ lam (L[i.1]'i.2)) :=
        funext fun i ↦ congrArg lam
          ((hemb' i).trans (by simp [List.getD, List.getElem?_eq_getElem i.2]))
      rw [hlam_eq]
      exact ⟨hM_str, hM_width.trans (le_max_right 1 _)⟩
    exact hpair C.trim htrim_eq C.trimEmbed hemb
  · let F0 : NNFCircuit V :=
      { numGates := 1, output := ⟨0, Nat.zero_lt_one⟩, gates := fun _ ↦ .const false }
    have htrim_eq : C.trim = F0 := by dsimp [NNFCircuit.trim]; simp [hsat, F0]
    have hF0_trim : F0.IsTrimmed := .inl ⟨rfl, Nat.zero_lt_one, rfl⟩
    have hF0_dec : F0.IsDecomposable := by
      rw [NNFCircuit.isDecomposable_iff]; intro g _ _ hg; cases hg
    have hF0_det : F0.IsDeterministic := by
      rw [NNFCircuit.isDeterministic_iff]; intro g _ _ hg; cases hg
    have hF0_eval : ∀ γ, F0.eval γ = C.eval γ := fun γ ↦ by
      have hf : C.eval γ = false := by
        rw [NNFCircuit.eval_def]
        cases hev : C.evalGate γ C.output with
        | false => rfl
        | true => exact (hsat ((C.gateSat_eq_true_iff hdec C.output).mpr ⟨γ, hev⟩)).elim
      rw [hf, NNFCircuit.eval_def]
      exact NNFCircuit.evalGate_const (D := F0) rfl
    have hF0_str : ∀ (τ : Vtree V) (lam' : Fin F0.numGates → {p : List Bool // p ∈ τ.ValidPos}),
        F0.IsStructuredBy τ lam' ∧ F0.sdnnfWidth τ lam' ≤ 1 := by
      intro τ lam'
      refine ⟨?_, ?_⟩
      · rw [NNFCircuit.isStructuredBy_iff]
        refine ⟨fun g ↦ ?_, ?_, ?_⟩
        · rw [NNFCircuit.subcircuitVars_const (D := F0) (b := false) rfl]
          exact Set.empty_subset _
        · intro _ _ _ hg; cases hg
        · intro _ _ _ hg; cases hg
      · rw [NNFCircuit.sdnnfWidth_def]
        refine Finset.sup_le fun p _ ↦ ?_
        exact (Finset.card_le_univ _).trans (by simp [F0])
    refine ⟨htrim_eq ▸ hF0_trim, htrim_eq ▸ hF0_dec, fun _ ↦ htrim_eq ▸ hF0_det,
      fun γ ↦ by rw [htrim_eq]; exact hF0_eval γ, htrim_eq ▸ hpos, fun τ lam _ ↦ ?_⟩
    have hpair : ∀ (T : NNFCircuit V) (_ : T = F0) (emb : Fin T.numGates → Fin C.numGates),
        T.IsStructuredBy τ (fun i ↦ lam (emb i)) ∧
        T.sdnnfWidth τ (fun i ↦ lam (emb i)) ≤ max 1 (C.sdnnfWidth τ lam) := by
      rintro _ rfl emb
      exact ⟨(hF0_str τ _).1, (hF0_str τ _).2.trans (le_max_left 1 _)⟩
    exact hpair C.trim htrim_eq C.trimEmbed

end TrimConstruction

/-! ### 2. Forgetting Tseitin Variables (`\label{lemma:forget_Tseitin_variables}`) -/

section ForgetTseitinLemma

/-- **Forgetting Tseitin Auxiliary Variables (`\label{lemma:forget_Tseitin_variables}`)**:
Let `f : (X → Bool) → Bool` be a Boolean function and `D : I → NNFCircuit X` a finite family of
circuits over a nonempty decidable variable type `X`. Given any d-SDNNF circuit `C` structured by
`(τ, lam)` over `X ⊕ Σ i : I, Fin (D i).numGates` computing
`f(X) ∧ ⋀_i H^{Tseitin}_{D i}(X, Z_i)`, trimming `C` and applying `existForgetZ` (and `existForget`
over `X`) yields a d-SDNNF `C.trim.existForgetZ` over `τ` of size at most `C.numGates` and a
d-DNNF `C.trim.existForget` over `X` of size at most `C.numGates`, both computing
`f(X) ∧ ⋀_i (D i)(X)`. -/
theorem forget_tseitin_variables {X I : Type*} [DecidableEq X] [DecidableEq I] [Fintype I]
    (f : (X → Bool) → Bool) (D : I → NNFCircuit X)
    (C : NNFCircuit (X ⊕ Σ i : I, Fin (D i).numGates))
    (τ : Vtree (X ⊕ Σ i : I, Fin (D i).numGates)) (hτ : τ.IsValid)
    (lam : Fin C.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (hds : C.IsDSDNNF τ lam)
    (hcomp : ∀ (α : X → Bool) (β : (Σ i : I, Fin (D i).numGates) → Bool),
      C.eval (Sum.elim α β) = true ↔
        (f α = true ∧ (familyTseitinCNF D).satisfies (Sum.elim α β))) :
    let C_X : NNFCircuit X := C.trim.existForget
    let C_Z : NNFCircuit (X ⊕ Σ i : I, Fin (D i).numGates) := C.trim.existForgetZ
    let lam' : Fin C_Z.numGates → {p : List Bool // p ∈ τ.ValidPos} :=
      fun g ↦ lam (C.trimEmbed ⟨g.1, g.2⟩)
    C_X.IsDDNNF ∧
    C_X.numGates ≤ C.numGates ∧
    (∀ α : X → Bool, C_X.eval α = (f α && decide (∀ i : I, (D i).eval α = true))) ∧
    C_Z.IsDSDNNF τ lam' ∧
    C_Z.numGates ≤ C.numGates ∧
    (∀ (α : X → Bool) (β : (Σ i : I, Fin (D i).numGates) → Bool),
      C_Z.eval (Sum.elim α β) = (f α && decide (∀ i : I, (D i).eval α = true))) := by
  have hddnnf : C.IsDDNNF := hds.isDDNNF hτ
  obtain ⟨htrim, ht_dec, ht_det_imp, ht_eval, ht_size, ht_str⟩ := C.trim_spec hddnnf.1
  have ht_ddnnf : C.trim.IsDDNNF := ⟨ht_dec, ht_det_imp hddnnf.2⟩
  have hfunc : ∀ (α : X → Bool) (β₁ β₂ : (Σ i : I, Fin (D i).numGates) → Bool),
      C.trim.eval (Sum.elim α β₁) = true → C.trim.eval (Sum.elim α β₂) = true → β₁ = β₂ := by
    intro α β₁ β₂ h₁ h₂
    rw [ht_eval, hcomp] at h₁ h₂
    exact familyTseitinCNF_unique_aux D α h₁.2 h₂.2
  have hdet_X : C.trim.existForget.IsDeterministic :=
    NNFCircuit.existForget_isDeterministic_of_trimmed htrim ht_ddnnf hfunc
  have hdec_X : C.trim.existForget.IsDecomposable :=
    NNFCircuit.existForget_isDecomposable ht_dec
  have hev_X : ∀ α : X → Bool,
      C.trim.existForget.eval α = (f α && decide (∀ i : I, (D i).eval α = true)) := by
    intro α
    refine Bool.eq_iff_iff.mpr ?_
    rw [NNFCircuit.existForget_eval ht_dec, Bool.and_eq_true, decide_eq_true_eq]
    simp_rw [ht_eval, hcomp]
    rw [← exists_satisfies_familyTseitinCNF_iff D α]
    exact ⟨fun ⟨β, hf, hH⟩ ↦ ⟨hf, β, hH⟩, fun ⟨hf, β, hH⟩ ↦ ⟨β, hf, hH⟩⟩
  have hstr_Z : C.trim.existForgetZ.IsStructuredBy τ
      (fun g ↦ lam (C.trimEmbed ⟨g.1, g.2⟩)) :=
    NNFCircuit.existForgetZ_isStructuredBy (ht_str τ lam hds.1).1
  have hdet_Z : C.trim.existForgetZ.IsDeterministic :=
    NNFCircuit.existForgetZ_isDeterministic_of_existForget hdet_X
  refine ⟨⟨hdec_X, hdet_X⟩, ht_size, hev_X, ⟨hstr_Z, hdet_Z⟩, ht_size, fun α β ↦ ?_⟩
  rw [NNFCircuit.existForgetZ_eval_eq, hev_X]

end ForgetTseitinLemma

/-! ### 3. Tree Decompositions on Vertex Subsets and `lemma:mergeTD` -/

section MergeTD

variable {U I : Type*}

/-- `(T, b)` is a *tree decomposition of `G` on active vertex set `V ⊆ U`* if `T` is a tree,
the bags `b t` cover precisely `V`, every edge of `G` has both endpoints in some bag `b t`,
and for every `v ∈ V` the fiber `{t : I | v ∈ b t}` induces a preconnected subgraph of `T`. -/
@[expose] def IsTreeDecompositionOn (G : SimpleGraph U) (V : Set U) (T : SimpleGraph I)
    (b : I → Set U) : Prop :=
  T.IsTree ∧ (⋃ t, b t) = V ∧
    (∀ ⦃u v : U⦄, G.Adj u v → ∃ t : I, u ∈ b t ∧ v ∈ b t) ∧
    (∀ v ∈ V, (T.induce {t : I | v ∈ b t}).Preconnected)

/-- Definitional expansion of `IsTreeDecompositionOn`. -/
lemma isTreeDecompositionOn_def (G : SimpleGraph U) (V : Set U) (T : SimpleGraph I)
    (b : I → Set U) :
    IsTreeDecompositionOn G V T b = (T.IsTree ∧ (⋃ t, b t) = V ∧
      (∀ ⦃u v : U⦄, G.Adj u v → ∃ t : I, u ∈ b t ∧ v ∈ b t) ∧
      (∀ v ∈ V, (T.induce {t : I | v ∈ b t}).Preconnected)) := by rfl

@[simp, grind =]
lemma isTreeDecompositionOn_iff {G : SimpleGraph U} {V : Set U} {T : SimpleGraph I}
    {b : I → Set U} :
    IsTreeDecompositionOn G V T b ↔ T.IsTree ∧ (⋃ t, b t) = V ∧
      (∀ ⦃u v : U⦄, G.Adj u v → ∃ t : I, u ∈ b t ∧ v ∈ b t) ∧
      (∀ v ∈ V, (T.induce {t : I | v ∈ b t}).Preconnected) := by rfl

/-- On `Set.univ`, `IsTreeDecompositionOn` coincides with `SimpleGraph.IsTreeDecomposition`. -/
theorem isTreeDecompositionOn_univ_iff {G : SimpleGraph U} {T : SimpleGraph I}
    {b : I → Set U} :
    IsTreeDecompositionOn G Set.univ T b ↔ G.IsTreeDecomposition T b := by
  simp [isTreeDecompositionOn_iff, SimpleGraph.isTreeDecomposition_iff]

/-- Embedding a full tree decomposition of `G : SimpleGraph W` along an injective map `f : W → U`
yields a tree decomposition of `G.map (Function.Embedding.mk f hf)` on `Set.range f`. -/
theorem isTreeDecompositionOn_map {W : Type*} {G : SimpleGraph W}
    {T : SimpleGraph I} {X : I → Set W} (h : G.IsTreeDecomposition T X)
    {f : W → U} (hf : Function.Injective f) :
    IsTreeDecompositionOn (G.map (Function.Embedding.mk f hf)) (Set.range f) T
      (fun t ↦ f '' X t) := by
  refine ⟨h.isTree, ?_, ?_, ?_⟩
  · ext u; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, w, _, hfw⟩ ↦ ⟨w, hfw⟩,
      fun ⟨w, hfw⟩ ↦ let ⟨t, ht⟩ := h.exists_mem_of_vertex w; ⟨t, w, ht, hfw⟩⟩
  · rintro u v ⟨_, w₁, w₂, hadj, rfl, rfl⟩
    obtain ⟨t, h₁, h₂⟩ := h.exists_bag_of_adj hadj
    exact ⟨t, ⟨w₁, h₁, rfl⟩, ⟨w₂, h₂, rfl⟩⟩
  · rintro _ ⟨w, rfl⟩
    have hset : {t : I | f w ∈ f '' X t} = {t : I | w ∈ X t} := by ext t; simp [hf.eq_iff]
    rw [hset]; exact h.preconnected_fiber w

/-- **Merging Tree Decompositions (`\label{lemma:mergeTD}`)**:
Let `G` and `G'` be graphs on active vertex sets `V₁` and `V₂` in `U`, with `V_s = V₁ ∩ V₂`.
If `(T, b)` and `(T, b')` are tree decompositions of `G` on `V₁` and `G'` on `V₂` over the same
tree `T`, and `b t ∩ (V₁ ∩ V₂) ⊆ b' t ∩ (V₁ ∩ V₂)` for all `t`, then `(T, fun t ↦ b t ∪ b' t)`
is a tree decomposition of `G ⊔ G'` on `V₁ ∪ V₂`. -/
theorem mergeTD {G G' : SimpleGraph U} {V₁ V₂ : Set U} {T : SimpleGraph I}
    {b b' : I → Set U}
    (h₁ : IsTreeDecompositionOn G V₁ T b)
    (h₂ : IsTreeDecompositionOn G' V₂ T b')
    (hsub : ∀ t : I, b t ∩ (V₁ ∩ V₂) ⊆ b' t ∩ (V₁ ∩ V₂)) :
    IsTreeDecompositionOn (G ⊔ G') (V₁ ∪ V₂) T (fun t ↦ b t ∪ b' t) := by
  refine ⟨h₁.1, ?_, ?_, ?_⟩
  · rw [Set.iUnion_union_distrib, h₁.2.1, h₂.2.1]
  · intro u v hadj
    rcases hadj with hadj | hadj
    · obtain ⟨t, hu, hv⟩ := h₁.2.2.1 hadj; exact ⟨t, .inl hu, .inl hv⟩
    · obtain ⟨t, hu, hv⟩ := h₂.2.2.1 hadj; exact ⟨t, .inr hu, .inr hv⟩
  · intro v hv
    have not_mem₁ : v ∉ V₁ → ∀ t, v ∉ b t := fun hnv t hbt ↦
      hnv (h₁.2.1 ▸ Set.mem_iUnion.mpr ⟨t, hbt⟩)
    have not_mem₂ : v ∉ V₂ → ∀ t, v ∉ b' t := fun hnv t hbt ↦
      hnv (h₂.2.1 ▸ Set.mem_iUnion.mpr ⟨t, hbt⟩)
    by_cases hv₁ : v ∈ V₁
    · by_cases hv₂ : v ∈ V₂
      · obtain ⟨t₀, ht₀⟩ := Set.mem_iUnion.mp (h₁.2.1.symm ▸ hv₁)
        have ht₀' : v ∈ b' t₀ := (hsub t₀ ⟨ht₀, hv₁, hv₂⟩).1
        let F := {t : I | v ∈ b t ∪ b' t}
        let φ₁ : T.induce {t : I | v ∈ b t} →g T.induce F :=
          { toFun := fun z ↦ ⟨z.1, .inl z.2⟩, map_rel' := id }
        let φ₂ : T.induce {t : I | v ∈ b' t} →g T.induce F :=
          { toFun := fun z ↦ ⟨z.1, .inr z.2⟩, map_rel' := id }
        have to_t₀ : ∀ z : F, (T.induce F).Reachable ⟨t₀, .inl ht₀⟩ z := by
          rintro ⟨s, hs | hs⟩
          · obtain ⟨p⟩ := h₁.2.2.2 v hv₁ ⟨t₀, ht₀⟩ ⟨s, hs⟩
            exact ⟨p.map φ₁⟩
          · obtain ⟨p⟩ := h₂.2.2.2 v hv₂ ⟨t₀, ht₀'⟩ ⟨s, hs⟩
            exact ⟨p.map φ₂⟩
        exact fun x y ↦ (to_t₀ x).symm.trans (to_t₀ y)
      · have hset : {t : I | v ∈ b t ∪ b' t} = {t : I | v ∈ b t} := by
          ext t; simp [not_mem₂ hv₂ t]
        rw [hset]; exact h₁.2.2.2 v hv₁
    · have hv₂ : v ∈ V₂ := hv.resolve_left hv₁
      have hset : {t : I | v ∈ b t ∪ b' t} = {t : I | v ∈ b' t} := by
        ext t; simp [not_mem₁ hv₁ t]
      rw [hset]; exact h₂.2.2.2 v hv₂

end MergeTD

/-! ### 4. Concrete Nontrivial Witness -/

section Witnesses

/-- Gate table of a 5-gate d-DNNF over `Unit ⊕ Unit` computing `false ∧ (z ∨ ¬z)`, demonstrating
that raw `existForget` without `trim` can break determinism at dead `or`-gates. -/
def deadBranchGates (i : Fin 5) : NNFGate (Unit ⊕ Unit) (Fin i.val) :=
  if h0 : i.val = 0 then .lit (.inr ()) true
  else if h1 : i.val = 1 then .lit (.inr ()) false
  else if h2 : i.val = 2 then .or ⟨0, by omega⟩ ⟨1, by omega⟩
  else if h3 : i.val = 3 then .const false
  else .and ⟨3, by have := i.isLt; omega⟩ ⟨2, by have := i.isLt; omega⟩

/-- Concrete 5-gate d-DNNF circuit `false ∧ (z ∨ ¬z)` over `Unit ⊕ Unit`. -/
def deadBranchCircuit : NNFCircuit (Unit ⊕ Unit) :=
  { numGates := 5, gates := deadBranchGates, output := ⟨4, by decide⟩ }

/-- Counterexample witness: `deadBranchCircuit` is a d-DNNF whose `Z`-variables are vacuously
functionally determined on models, yet `deadBranchCircuit.existForget` is NOT deterministic, while
`deadBranchCircuit.trim.existForget` IS a deterministic d-DNNF. -/
theorem untrimmed_existForget_not_det :
    deadBranchCircuit.IsDDNNF ∧
    (∀ (α : Unit → Bool) (β₁ β₂ : Unit → Bool),
      deadBranchCircuit.eval (Sum.elim α β₁) = true →
      deadBranchCircuit.eval (Sum.elim α β₂) = true → β₁ = β₂) ∧
    ¬ deadBranchCircuit.existForget.IsDeterministic ∧
    deadBranchCircuit.trim.existForget.IsDDNNF := by
  have hg0 : deadBranchCircuit.gates ⟨0, by decide⟩ = .lit (.inr ()) true := by rfl
  have hg1 : deadBranchCircuit.gates ⟨1, by decide⟩ = .lit (.inr ()) false := by rfl
  have hg2 : deadBranchCircuit.gates ⟨2, by decide⟩ = .or ⟨0, by decide⟩ ⟨1, by decide⟩ := by rfl
  have hg3 : deadBranchCircuit.gates ⟨3, by decide⟩ = .const false := by rfl
  have hg4 : deadBranchCircuit.gates ⟨4, by decide⟩ = .and ⟨3, by decide⟩ ⟨2, by decide⟩ := by rfl
  have hdec : deadBranchCircuit.IsDecomposable := by
    rw [NNFCircuit.isDecomposable_iff]
    intro g g₁ g₂ hg
    fin_cases g
    · rw [hg0] at hg; cases hg
    · rw [hg1] at hg; cases hg
    · rw [hg2] at hg; cases hg
    · rw [hg3] at hg; cases hg
    · rw [hg4] at hg; injection hg with e₁ e₂; subst e₁; subst e₂
      change Disjoint (deadBranchCircuit.subcircuitVars ⟨3, by decide⟩) _
      rw [NNFCircuit.subcircuitVars_const hg3]
      exact Set.empty_disjoint _
  have hdet : deadBranchCircuit.IsDeterministic := by
    rw [NNFCircuit.isDeterministic_iff]
    intro g g₁ g₂ hg γ ⟨h₁, h₂⟩
    fin_cases g
    · rw [hg0] at hg; cases hg
    · rw [hg1] at hg; cases hg
    · rw [hg2] at hg; injection hg with e₁ e₂; subst e₁; subst e₂
      have e₁' : deadBranchCircuit.evalGate γ ⟨0, by decide⟩ = true := h₁
      have e₂' : deadBranchCircuit.evalGate γ ⟨1, by decide⟩ = true := h₂
      rw [NNFCircuit.evalGate_lit hg0] at e₁'
      rw [NNFCircuit.evalGate_lit hg1] at e₂'
      cases γ (.inr ()) <;> simp_all
    · rw [hg3] at hg; cases hg
    · rw [hg4] at hg; cases hg
  have hfunc : ∀ (α : Unit → Bool) (β₁ β₂ : Unit → Bool),
      deadBranchCircuit.eval (Sum.elim α β₁) = true →
      deadBranchCircuit.eval (Sum.elim α β₂) = true → β₁ = β₂ := by
    intro α β₁ _ h₁ _
    rw [NNFCircuit.eval_def] at h₁
    change deadBranchCircuit.evalGate (Sum.elim α β₁) ⟨4, by decide⟩ = true at h₁
    rw [NNFCircuit.evalGate_and hg4, NNFCircuit.evalGate_const hg3] at h₁
    cases h₁
  have hnot_det : ¬ deadBranchCircuit.existForget.IsDeterministic := by
    intro hd
    have hfg0 : deadBranchCircuit.existForget.gates ⟨0, by decide⟩ = .const true := by rfl
    have hfg1 : deadBranchCircuit.existForget.gates ⟨1, by decide⟩ = .const true := by rfl
    have hfg2 : deadBranchCircuit.existForget.gates ⟨2, by decide⟩ =
        .or ⟨0, by decide⟩ ⟨1, by decide⟩ := by rfl
    refine hd ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ hfg2 (fun _ ↦ true) ⟨?_, ?_⟩
    · exact NNFCircuit.evalGate_const hfg0
    · exact NNFCircuit.evalGate_const hfg1
  obtain ⟨htrim, ht_dec, ht_det_imp, ht_ev, _, _⟩ := deadBranchCircuit.trim_spec hdec
  have ht_func : ∀ (α : Unit → Bool) (β₁ β₂ : Unit → Bool),
      deadBranchCircuit.trim.eval (Sum.elim α β₁) = true →
      deadBranchCircuit.trim.eval (Sum.elim α β₂) = true → β₁ = β₂ := by
    intro α β₁ β₂ h₁ h₂; rw [ht_ev] at h₁ h₂; exact hfunc α β₁ β₂ h₁ h₂
  refine ⟨⟨hdec, hdet⟩, hfunc, hnot_det, NNFCircuit.existForget_isDecomposable ht_dec,
    NNFCircuit.existForget_isDeterministic_of_trimmed htrim ⟨ht_dec, ht_det_imp hdet⟩ ht_func⟩

end Witnesses

end Papers.arxiv_2502_00434
