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

public import Papers.arxiv_2505_20069.SequentG
import Mathlib.Tactic.Linarith

/-!
# Lemma 9 (`lem:LK`, `mainlncs.tex:1790`): Propositional LK Rules in `IndExtFrege + ∀red`

This module defines the clausal sequent encoding `sequentClause` and proves **Lemma 9** (`lem_LK`,
`mainlncs.tex:1790`): all 14 propositional rules of the sequent calculus **G** are p-simulated on
Definition 8 extension-variable encodings by `IndExtFrege + ∀red`.

## Main definitions

- `Papers.arxiv_2505_20069.sequentClause`: clausal encoding `¬Γ ∨ Σ` of a sequent `Γ ⊢ Σ`.

## Main results

- `Papers.arxiv_2505_20069.indExtGrows_clause_res_weaken`,
  `Papers.arxiv_2505_20069.indExtGrows_clause_weaken`: clausal resolution and weakening helpers.
- `Papers.arxiv_2505_20069.lem_LK`: **Lemma 9 (`mainlncs.tex:1790`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-! ### 4. Lemma 9 (`lem:LK`, `mainlncs.tex:1790`): Propositional LK rules -/

/-- Clause representing a sequent `Γ ⊢ Σ` via extension variables `enc : QBF ℕ → ℕ`
(`mainlncs.tex:1785`): `¬a₁ ∨ … ∨ ¬aₙ ∨ b₁ ∨ … ∨ bₘ`. -/
@[expose] def sequentClause (enc : QBF ℕ → ℕ) (s : GSequent ℕ) : Clause ℕ :=
  s.1.map (fun A => (enc A, false)) ++ s.2.map (fun B => (enc B, true))

theorem sequentClause_eq_append (enc : QBF ℕ → ℕ) (s : GSequent ℕ) :
    sequentClause enc s = s.1.map (fun A => (enc A, false)) ++ s.2.map (fun B => (enc B, true)) :=
  rfl

private theorem sch_lk_bot :
    IsTautology (Proposition.imp (.imp Proposition.verum (propIff (.atom (0 : Fin 1)) .falsum))
      (.or (Proposition.neg (.atom 0)) .falsum)) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

private theorem sch_lk_top :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 1)) Proposition.verum))
      (.or (.atom 0) .falsum)) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

private theorem sch_lk_not_pos :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 2)) (.and (Proposition.neg (.atom 1)) Proposition.verum)))
      (.or (.atom 0) (.or (.atom 1) .falsum))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_lk_not_neg :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 2)) (.and (Proposition.neg (.atom 1)) Proposition.verum)))
      (.or (Proposition.neg (.atom 0)) (.or (Proposition.neg (.atom 1)) .falsum))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_lk_and_neg1 :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.or (Proposition.neg (.atom 0)) (.or (.atom 1) .falsum))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_lk_and_neg2 :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.or (Proposition.neg (.atom 0)) (.or (.atom 2) .falsum))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_lk_and_pos :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.or (.atom 0)
        (.or (Proposition.neg (.atom 1)) (.or (Proposition.neg (.atom 2)) .falsum)))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_lk_or_pos1 :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.or (.atom 0) (.or (Proposition.neg (.atom 1)) .falsum))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_lk_or_pos2 :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.or (.atom 0) (.or (Proposition.neg (.atom 2)) .falsum))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_lk_or_neg :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.or (Proposition.neg (.atom 0)) (.or (.atom 1) (.or (.atom 2) .falsum)))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

/-- Helper: resolve two clauses `C₁`, `C₂` on `v` inside `IndExtGrows` and weaken to `D`. -/
theorem indExtGrows_clause_res_weaken :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      (C₁ C₂ D : Clause ℕ) (v : ℕ),
      clauseToProp C₁ ∈ L₁ → clauseToProp C₂ ∈ L₁ →
      (∀ l ∈ C₁, l.1 ∈ pfx1.allVars) → (∀ l ∈ C₂, l.1 ∈ pfx1.allVars) →
      (∀ l ∈ D, l.1 ∈ pfx1.allVars) →
      C₁.resolvent C₂ v ⊆ D →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
          (k * (C₁.length + C₂.length + D.length + 1) ^ 2)
          (B * (C₁.length + C₂.length + D.length + 1)) ∧
        clauseToProp D ∈ L₂ := by
  obtain ⟨cR, BR, hR⟩ := frege_clause_res (V := ℕ)
  obtain ⟨cW, BW, hW⟩ := frege_clause_weaken
  refine ⟨4 * (cR + cW + 4), 16 * (BR + BW + 12),
    fun {pfx0 pfx1 φ L₁} C₁ C₂ D v h1 h2 hv1 hv2 hvD hsub => ?_⟩
  have hF1 := hR [clauseToProp C₁, clauseToProp C₂] C₁ C₂ v List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have hF2 := (hW [clauseToProp C₁, clauseToProp C₂] (C₁.resolvent C₂ v) D hsub).mp hF1
  have hlenR : (C₁.resolvent C₂ v).length ≤ C₁.length + C₂.length := by
    simp only [Clause.resolvent, List.length_append]
    exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)
  have hDv : propVars (clauseToProp D) ⊆ pfx1.allVars := fun w hw => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset D hw))
    exact hvD l hl
  have hΔv : ∀ δ ∈ [clauseToProp C₁, clauseToProp C₂], propVars δ ⊆ pfx1.allVars := by
    intro δ hδ w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1
        (List.mem_toFinset.1 (propVars_clauseToProp_subset C₁ hw))
      exact hv1 l hl
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1
        (List.mem_toFinset.1 (propVars_clauseToProp_subset C₂ hw))
      exact hv2 l hl
  obtain ⟨L₂, hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₁) (fun δ hδ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl <;> assumption) hΔv hDv hF2
  refine ⟨L₂, hg.mono ?_ ?_, hmem⟩
  · set M := C₁.length + C₂.length + D.length + 1
    have h1' : (C₁.resolvent C₂ v).length + 1 ≤ M := by omega
    have h2' : D.length + 1 ≤ M := by omega
    have hmul : ((C₁.resolvent C₂ v).length + 1) * (D.length + 1) ≤ M ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul h1' h2'
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hcR : cR * (C₁.length + C₂.length + 1) ≤ cR * M ^ 2 :=
      Nat.mul_le_mul_left cR ((by omega : C₁.length + C₂.length + 1 ≤ M).trans hM2)
    have hcW : cW * ((C₁.resolvent C₂ v).length + 1) * (D.length + 1) ≤ cW * M ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cW hmul
    nlinarith
  · have hszD := propSize_clauseToProp_le D
    have h1' : BW * ((C₁.resolvent C₂ v).length + D.length + 1) ≤
        BW * (C₁.length + C₂.length + D.length + 1) :=
      Nat.mul_le_mul_left BW (by omega)
    have h2' : BR * (C₁.length + C₂.length + 1) ≤
        BR * (C₁.length + C₂.length + D.length + 1) :=
      Nat.mul_le_mul_left BR (by omega)
    exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)

/-- Helper: weaken a clause `C` to `D` (`C ⊆ D`) inside `IndExtGrows`. -/
theorem indExtGrows_clause_weaken :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      (C D : Clause ℕ),
      clauseToProp C ∈ L₁ →
      (∀ l ∈ C, l.1 ∈ pfx1.allVars) → (∀ l ∈ D, l.1 ∈ pfx1.allVars) → C ⊆ D →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
          (k * (C.length + 1) * (D.length + 1)) (B * (C.length + D.length + 1)) ∧
        clauseToProp D ∈ L₂ := by
  obtain ⟨cW, BW, hW⟩ := frege_clause_weaken
  refine ⟨cW + 2, 8 * (BW + 4), fun {pfx0 pfx1 φ L₁} C D hC hvC hvD hsub => ?_⟩
  have hF := (hW [clauseToProp C] C D hsub).mp (FregeBounded.hyp List.mem_cons_self)
  have hCv : propVars (clauseToProp C) ⊆ pfx1.allVars := fun w hw => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
    exact hvC l hl
  have hDv : propVars (clauseToProp D) ⊆ pfx1.allVars := fun w hw => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset D hw))
    exact hvD l hl
  obtain ⟨L₂, hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₁) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hC)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hCv) hDv hF
  have hszC := propSize_clauseToProp_le C
  have hszD := propSize_clauseToProp_le D
  refine ⟨L₂, hg.mono (by nlinarith) ?_, hmem⟩
  exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)

private theorem sequentClause_vars {pfx1 : DQBFPrefix ℕ} (enc : QBF ℕ → ℕ)
    (Γ Ψ : List (QBF ℕ))
    (hΓ : ∀ F ∈ Γ, enc F ∈ pfx1.allVars) (hΨ : ∀ F ∈ Ψ, enc F ∈ pfx1.allVars) :
    ∀ l ∈ sequentClause enc (Γ, Ψ), l.1 ∈ pfx1.allVars := fun l hl => by
  simp only [sequentClause, List.mem_append, List.mem_map] at hl
  rcases hl with ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
  · exact hΓ F hF
  · exact hΨ F hF

private theorem sequentClause_length (enc : QBF ℕ → ℕ) (Γ Ψ : List (QBF ℕ)) :
    (sequentClause enc (Γ, Ψ)).length = Γ.length + Ψ.length := by
  simp [sequentClause]

private theorem indExtGrows_derive_small {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
    {defF : Proposition ℕ} {C : Clause ℕ} {n0 B0 : ℕ}
    (hdef : defF ∈ L₁) (hvDef : propVars defF ⊆ pfx1.allVars)
    (hvC : ∀ l ∈ C, l.1 ∈ pfx1.allVars) (hFB : FregeBounded [defF] (clauseToProp C) n0 B0) :
    ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ n0 B0 ∧ clauseToProp C ∈ L₂ :=
  IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₁)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hvDef)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
      exact hvC l hl) hFB

private theorem lem_LK_basic :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)} (enc : QBF ℕ → ℕ),
      (∀ A, enc A ∈ pfx1.allVars →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ k B ∧
          clauseToProp (sequentClause enc ([A], [A])) ∈ L₂) ∧
      (∀ c, QBFExtEnc pfx1 L₁ .bot c → enc .bot = c →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ k B ∧
          clauseToProp (sequentClause enc ([.bot], [])) ∈ L₂) ∧
      (∀ c, QBFExtEnc pfx1 L₁ .top c → enc .top = c →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ k B ∧
          clauseToProp (sequentClause enc ([], [.top])) ∈ L₂) ∧
      (∀ Γ Γ' Ψ Ψ',
        clauseToProp (sequentClause enc (Γ, Ψ)) ∈ L₁ → Γ ⊆ Γ' → Ψ ⊆ Ψ' →
        (∀ F ∈ Γ', enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ', enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ'.length + Ψ'.length + Γ.length + Ψ.length + 1) ^ 2)
            (B * (Γ'.length + Ψ'.length + Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ', Ψ')) ∈ L₂) := by
  obtain ⟨cT, BT, hT⟩ := frege_clause_taut
  obtain ⟨cW, BW, hW⟩ := indExtGrows_clause_weaken
  obtain ⟨nBot, BBot, hBot⟩ := frege_taut1 _ sch_lk_bot
  obtain ⟨nTop, BTop, hTop⟩ := frege_taut1 _ sch_lk_top
  let k := 16 * (cT + cW + nBot + nTop + 8)
  let B := 32 * (BT + BW + BBot + BTop + 24)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} enc => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro A hA
    have hF := hT [] [(enc A, false), (enc A, true)] (enc A)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    obtain ⟨L₂, hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := L₁) (by simp) (by simp)
      (fun w hw => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1
          (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact hA) hF
    exact ⟨L₂, hg.mono (by dsimp only [k]; simp; omega) (by dsimp only [B]; simp; omega), hmem⟩
  · intro c hc henc
    cases hc with
    | bot _ hcE _ hdef =>
      have hf_eq : indExtOrFormula [] c [] =
          .imp Proposition.verum (propIff (.atom c) .falsum) := by
        simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_nil]
      have hcl_eq : clauseToProp [(c, false)] = .or (Proposition.neg (.atom c)) .falsum := by
        simp [clauseToProp_cons, clauseToProp_nil, litToProp_false]
      have hFB := hBot [indExtOrFormula [] c []] (.atom c)
      change FregeBounded _ (.imp (.imp Proposition.verum (propIff (.atom c) .falsum))
        (.or (Proposition.neg (.atom c)) .falsum)) _ _ at hFB
      rw [← hf_eq, ← hcl_eq] at hFB
      have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
      have hcA : c ∈ pfx1.allVars := Finset.mem_union_right _ hcE
      have hvD : propVars (indExtOrFormula [] c []) ⊆ pfx1.allVars := fun w hw => by
        have := propVars_indExtOrFormula_subset [] c [] hw
        simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
          Finset.notMem_empty, or_false] at this
        subst this; exact hcA
      obtain ⟨L₂, hg, hmem⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
        (C := [(c, false)]) hdef hvD
        (fun l hl => by rw [List.mem_singleton.1 hl]; exact hcA) hFB'
      refine ⟨L₂, hg.mono (by dsimp only [k]; omega) ?_, by simpa [sequentClause, henc] using hmem⟩
      have hszd : propSize (indExtOrFormula [] c []) ≤ 20 := by
        simpa using propSize_indExtOrFormula_le [] c []
      have hszc : propSize (clauseToProp [(c, false)]) ≤ 5 :=
        (propSize_clauseToProp_le [(c, false)]).trans (by simp)
      simp only [propSize_atom, one_mul]
      refine max_le (max_le (by dsimp only [B]; omega) (by dsimp only [B]; omega))
        (by dsimp only [B]; omega)
  · intro c hc henc
    cases hc with
    | top _ hcE _ hdef =>
      have hf_eq : indExtAndFormula [] c [] =
          .imp Proposition.verum (propIff (.atom c) Proposition.verum) := by
        simp [indExtAndFormula_eq_imp, propConj_nil]
      have hcl_eq : clauseToProp [(c, true)] = .or (.atom c) .falsum := by
        simp [clauseToProp_cons, clauseToProp_nil, litToProp_true]
      have hFB := hTop [indExtAndFormula [] c []] (.atom c)
      change FregeBounded _ (.imp (.imp Proposition.verum (propIff (.atom c) Proposition.verum))
        (.or (.atom c) .falsum)) _ _ at hFB
      rw [← hf_eq, ← hcl_eq] at hFB
      have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
      have hcA : c ∈ pfx1.allVars := Finset.mem_union_right _ hcE
      have hvD : propVars (indExtAndFormula [] c []) ⊆ pfx1.allVars := fun w hw => by
        have := propVars_indExtAndFormula_subset [] c [] hw
        simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
          Finset.notMem_empty, or_false] at this
        subst this; exact hcA
      obtain ⟨L₂, hg, hmem⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
        (C := [(c, true)]) hdef hvD
        (fun l hl => by rw [List.mem_singleton.1 hl]; exact hcA) hFB'
      refine ⟨L₂, hg.mono (by dsimp only [k]; omega) ?_, by simpa [sequentClause, henc] using hmem⟩
      have hszd : propSize (indExtAndFormula [] c []) ≤ 20 := by
        simpa using propSize_indExtAndFormula_le [] c []
      have hszc : propSize (clauseToProp [(c, true)]) ≤ 5 :=
        (propSize_clauseToProp_le [(c, true)]).trans (by simp)
      simp only [propSize_atom, one_mul]
      refine max_le (max_le (by dsimp only [B]; omega) (by dsimp only [B]; omega))
        (by dsimp only [B]; omega)
  · intro Γ Γ' Ψ Ψ' hmem hG hS hΓv hΨv
    have hsub : sequentClause enc (Γ, Ψ) ⊆ sequentClause enc (Γ', Ψ') := fun l hl => by
      rcases List.mem_append.1 hl with h1 | h2
      · exact List.mem_append_left _ (List.map_subset _ hG h1)
      · exact List.mem_append_right _ (List.map_subset _ hS h2)
    obtain ⟨L₂, hg, hout⟩ := hW (sequentClause enc (Γ, Ψ)) (sequentClause enc (Γ', Ψ')) hmem
      (sequentClause_vars enc Γ Ψ (fun F hF => hΓv F (hG hF)) (fun F hF => hΨv F (hS hF)))
      (sequentClause_vars enc Γ' Ψ' hΓv hΨv) hsub
    refine ⟨L₂, hg.mono ?_ ?_, hout⟩
    · simp only [sequentClause_length]
      set M := Γ'.length + Ψ'.length + Γ.length + Ψ.length + 1
      have h1 : (Γ.length + Ψ.length + 1) * (Γ'.length + Ψ'.length + 1) ≤ M ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      calc cW * (Γ.length + Ψ.length + 1) * (Γ'.length + Ψ'.length + 1)
          = cW * ((Γ.length + Ψ.length + 1) * (Γ'.length + Ψ'.length + 1)) := Nat.mul_assoc _ _ _
        _ ≤ cW * M ^ 2 := Nat.mul_le_mul_left cW h1
        _ ≤ k * M ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [k]; omega)
    · simp only [sequentClause_length]; dsimp only [B]; nlinarith

private theorem lem_LK_neg :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)} (enc : QBF ℕ → ℕ),
      (∀ Γ Ψ A c a,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        QBFExtEnc pfx1 L₁ (.not A) c → enc (.not A) = c → enc A = a →
        indExtAndFormula [] c [(a, false)] ∈ L₁ →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        a ∈ pfx1.allVars →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (.not A :: Γ, Ψ)) ∈ L₂) ∧
      (∀ Γ Ψ A c a,
        clauseToProp (sequentClause enc (A :: Γ, Ψ)) ∈ L₁ →
        QBFExtEnc pfx1 L₁ (.not A) c → enc (.not A) = c → enc A = a →
        indExtAndFormula [] c [(a, false)] ∈ L₁ →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        a ∈ pfx1.allVars →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ, .not A :: Ψ)) ∈ L₂) := by
  obtain ⟨cR, BR, hR⟩ := indExtGrows_clause_res_weaken
  obtain ⟨nNP, BNP, hNP⟩ := frege_taut2 _ sch_lk_not_pos
  obtain ⟨nNN, BNN, hNN⟩ := frege_taut2 _ sch_lk_not_neg
  let k := 64 * (cR + nNP + nNN + 8)
  let B := 64 * (BR + BNP + BNN + 24)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} enc => ⟨?_, ?_⟩⟩
  · intro Γ Ψ A c a hmem hc hencC hencA hdef hΓv hΨv haV
    have hcV : c ∈ pfx1.allVars := hc.var_in_allVars
    have hf_eq : indExtAndFormula [] c [(a, false)] =
        .imp Proposition.verum
          (propIff (.atom c) (.and (Proposition.neg (.atom a)) Proposition.verum)) := by
      simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_false]
    have hcl_eq : clauseToProp [(c, false), (a, false)] =
        .or (Proposition.neg (.atom c)) (.or (Proposition.neg (.atom a)) .falsum) := by
      simp [clauseToProp_cons, clauseToProp_nil, litToProp_false]
    have hFB := hNN [indExtAndFormula [] c [(a, false)]] (.atom c) (.atom a)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.and (Proposition.neg (.atom a)) Proposition.verum)))
      (.or (Proposition.neg (.atom c)) (.or (Proposition.neg (.atom a)) .falsum))) _ _ at hFB
    rw [← hf_eq, ← hcl_eq] at hFB
    have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
    have hvD : propVars (indExtAndFormula [] c [(a, false)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtAndFormula_subset [] c [(a, false)] hw
      simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
        Finset.notMem_empty, List.map_cons, List.toFinset_cons, false_or, or_false] at this
      rcases this with rfl | rfl <;> assumption
    obtain ⟨L₂, hg1, hcl⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
      (C := [(c, false), (a, false)]) hdef hvD
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption) hFB'
    have hsub : Clause.resolvent (sequentClause enc (Γ, A :: Ψ)) [(c, false), (a, false)] a ⊆
        sequentClause enc (.not A :: Γ, Ψ) := fun l hl => by
      simp only [Clause.resolvent, sequentClause, List.mem_append, List.mem_filter, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨F, hF, rfl⟩ | ⟨F, rfl | hF, rfl⟩, hne⟩ | ⟨rfl | rfl, hne⟩
      · exact Or.inl ⟨F, Or.inr hF, rfl⟩
      · exact absurd (by simp [hencA]) hne
      · exact Or.inr ⟨F, hF, rfl⟩
      · exact Or.inl ⟨.not A, Or.inl rfl, by simp [hencC]⟩
      · exact absurd rfl hne
    obtain ⟨L₃, hg2, hfin⟩ := hR (sequentClause enc (Γ, A :: Ψ)) [(c, false), (a, false)]
      (sequentClause enc (.not A :: Γ, Ψ)) a (hg1.subset hmem) hcl
      (sequentClause_vars enc Γ (A :: Ψ) hΓv fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencA]; exact haV
        · exact hΨv F hF)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
      (sequentClause_vars enc (.not A :: Γ) Ψ (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencC]; exact hcV
        · exact hΓv F hF) hΨv) hsub
    refine ⟨L₃, (hg1.trans hg2).mono ?_ ?_, hfin⟩
    · simp only [sequentClause_length, List.length_cons, List.length_nil]
      set M := Γ.length + Ψ.length + 1
      have h1 : Γ.length + (Ψ.length + 1) + 2 + (Γ.length + 1 + Ψ.length) + 1 ≤ 5 * M := by omega
      have hsq :
          (Γ.length + (Ψ.length + 1) + 2 + (Γ.length + 1 + Ψ.length) + 1) ^ 2 ≤ 25 * M ^ 2 := by
        nlinarith
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      dsimp only [k]; nlinarith
    · simp only [sequentClause_length, List.length_cons, List.length_nil, propSize_atom, max_self,
        one_mul]
      have hszd : propSize (indExtAndFormula [] c [(a, false)]) ≤ 30 := by
        simpa using propSize_indExtAndFormula_le [] c [(a, false)]
      have hszc : propSize (clauseToProp [(c, false), (a, false)]) ≤ 10 :=
        (propSize_clauseToProp_le [(c, false), (a, false)]).trans (by simp)
      refine max_le (max_le (max_le (by dsimp only [B]; nlinarith) (by dsimp only [B]; nlinarith))
        (by dsimp only [B]; nlinarith)) (by dsimp only [B]; nlinarith)
  · intro Γ Ψ A c a hmem hc hencC hencA hdef hΓv hΨv haV
    have hcV : c ∈ pfx1.allVars := hc.var_in_allVars
    have hf_eq : indExtAndFormula [] c [(a, false)] =
        .imp Proposition.verum
          (propIff (.atom c) (.and (Proposition.neg (.atom a)) Proposition.verum)) := by
      simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_false]
    have hcl_eq : clauseToProp [(c, true), (a, true)] =
        .or (.atom c) (.or (.atom a) .falsum) := by
      simp [clauseToProp_cons, clauseToProp_nil, litToProp_true]
    have hFB := hNP [indExtAndFormula [] c [(a, false)]] (.atom c) (.atom a)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.and (Proposition.neg (.atom a)) Proposition.verum)))
      (.or (.atom c) (.or (.atom a) .falsum))) _ _ at hFB
    rw [← hf_eq, ← hcl_eq] at hFB
    have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
    have hvD : propVars (indExtAndFormula [] c [(a, false)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtAndFormula_subset [] c [(a, false)] hw
      simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
        Finset.notMem_empty, List.map_cons, List.toFinset_cons, false_or, or_false] at this
      rcases this with rfl | rfl <;> assumption
    obtain ⟨L₂, hg1, hcl⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
      (C := [(c, true), (a, true)]) hdef hvD
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption) hFB'
    have hsub : Clause.resolvent [(c, true), (a, true)] (sequentClause enc (A :: Γ, Ψ)) a ⊆
        sequentClause enc (Γ, .not A :: Ψ) := fun l hl => by
      simp only [Clause.resolvent, sequentClause, List.mem_append, List.mem_filter, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨rfl | rfl, hne⟩ | ⟨⟨F, rfl | hF, rfl⟩ | ⟨F, hF, rfl⟩, hne⟩
      · exact Or.inr ⟨.not A, Or.inl rfl, by simp [hencC]⟩
      · exact absurd rfl hne
      · exact absurd (by simp [hencA]) hne
      · exact Or.inl ⟨F, hF, rfl⟩
      · exact Or.inr ⟨F, Or.inr hF, rfl⟩
    obtain ⟨L₃, hg2, hfin⟩ := hR [(c, true), (a, true)] (sequentClause enc (A :: Γ, Ψ))
      (sequentClause enc (Γ, .not A :: Ψ)) a hcl (hg1.subset hmem)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
      (sequentClause_vars enc (A :: Γ) Ψ (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencA]; exact haV
        · exact hΓv F hF) hΨv)
      (sequentClause_vars enc Γ (.not A :: Ψ) hΓv fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencC]; exact hcV
        · exact hΨv F hF) hsub
    refine ⟨L₃, (hg1.trans hg2).mono ?_ ?_, hfin⟩
    · simp only [sequentClause_length, List.length_cons, List.length_nil]
      set M := Γ.length + Ψ.length + 1
      have h1 : 2 + (Γ.length + 1 + Ψ.length) + (Γ.length + (Ψ.length + 1)) + 1 ≤ 5 * M := by omega
      have hsq :
          (2 + (Γ.length + 1 + Ψ.length) + (Γ.length + (Ψ.length + 1)) + 1) ^ 2 ≤ 25 * M ^ 2 := by
        nlinarith
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      dsimp only [k]; nlinarith
    · simp only [sequentClause_length, List.length_cons, List.length_nil, propSize_atom, max_self,
        one_mul]
      have hszd : propSize (indExtAndFormula [] c [(a, false)]) ≤ 30 := by
        simpa using propSize_indExtAndFormula_le [] c [(a, false)]
      have hszc : propSize (clauseToProp [(c, true), (a, true)]) ≤ 10 :=
        (propSize_clauseToProp_le [(c, true), (a, true)]).trans (by simp)
      refine max_le (max_le (max_le (by dsimp only [B]; nlinarith) (by dsimp only [B]; nlinarith))
        (by dsimp only [B]; nlinarith)) (by dsimp only [B]; nlinarith)

private theorem lem_LK_and :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)} (enc : QBF ℕ → ℕ),
      (∀ Γ Ψ A B' c a b,
        clauseToProp (sequentClause enc (A :: Γ, Ψ)) ∈ L₁ →
        enc (.and B' A) = c → enc B' = b → enc A = a →
        indExtAndFormula [] c [(b, true), (a, true)] ∈ L₁ →
        c ∈ pfx1.allVars → b ∈ pfx1.allVars → a ∈ pfx1.allVars →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (.and B' A :: Γ, Ψ)) ∈ L₂) ∧
      (∀ Γ Ψ A B' c a b,
        clauseToProp (sequentClause enc (A :: Γ, Ψ)) ∈ L₁ →
        enc (.and A B') = c → enc A = a → enc B' = b →
        indExtAndFormula [] c [(a, true), (b, true)] ∈ L₁ →
        c ∈ pfx1.allVars → a ∈ pfx1.allVars → b ∈ pfx1.allVars →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (.and A B' :: Γ, Ψ)) ∈ L₂) ∧
      (∀ Γ Λ Ψ Δ A B' c a b,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        clauseToProp (sequentClause enc (Λ, B' :: Δ)) ∈ L₁ →
        enc (.and A B') = c → enc A = a → enc B' = b →
        indExtAndFormula [] c [(a, true), (b, true)] ∈ L₁ →
        c ∈ pfx1.allVars → a ∈ pfx1.allVars → b ∈ pfx1.allVars →
        (∀ F ∈ Γ ++ Λ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ ++ Δ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2)
            (B * (Γ.length + Λ.length + Ψ.length + Δ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ ++ Λ, .and A B' :: (Ψ ++ Δ))) ∈ L₂) := by
  obtain ⟨cR, BR, hR⟩ := indExtGrows_clause_res_weaken
  obtain ⟨nAN1, BAN1, hAN1⟩ := frege_taut3 _ sch_lk_and_neg1
  obtain ⟨nAN2, BAN2, hAN2⟩ := frege_taut3 _ sch_lk_and_neg2
  obtain ⟨nAP, BAP, hAP⟩ := frege_taut3 _ sch_lk_and_pos
  let k := 128 * (cR + nAN1 + nAN2 + nAP + 8)
  let B := 64 * (BR + BAN1 + BAN2 + BAP + 24)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} enc => ⟨?_, ?_, ?_⟩⟩
  · intro Γ Ψ A B_ c a b hmem hencC hencB hencA hdef hcV hbV haV hΓv hΨv
    have hf_eq : indExtAndFormula [] c [(b, true), (a, true)] =
        .imp Proposition.verum
          (propIff (.atom c) (.and (.atom b) (.and (.atom a) Proposition.verum))) := by
      simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]
    have hcl_eq : clauseToProp [(c, false), (a, true)] =
        .or (Proposition.neg (.atom c)) (.or (.atom a) .falsum) := by
      simp [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have hFB := hAN2 [indExtAndFormula [] c [(b, true), (a, true)]] (.atom c) (.atom b) (.atom a)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.and (.atom b) (.and (.atom a) Proposition.verum))))
      (.or (Proposition.neg (.atom c)) (.or (.atom a) .falsum))) _ _ at hFB
    rw [← hf_eq, ← hcl_eq] at hFB
    have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
    have hvD :
        propVars (indExtAndFormula [] c [(b, true), (a, true)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtAndFormula_subset [] c [(b, true), (a, true)] hw
      simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
        Finset.notMem_empty, List.map_cons, List.toFinset_cons, false_or, or_false] at this
      rcases this with rfl | rfl | rfl <;> assumption
    obtain ⟨L₂, hg1, hcl⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
      (C := [(c, false), (a, true)]) hdef hvD
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption) hFB'
    have hsub : Clause.resolvent [(c, false), (a, true)] (sequentClause enc (A :: Γ, Ψ)) a ⊆
        sequentClause enc (.and B_ A :: Γ, Ψ) := fun l hl => by
      simp only [Clause.resolvent, sequentClause, List.mem_append, List.mem_filter, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨rfl | rfl, hne⟩ | ⟨⟨F, rfl | hF, rfl⟩ | ⟨F, hF, rfl⟩, hne⟩
      · exact Or.inl ⟨.and B_ A, Or.inl rfl, by simp [hencC]⟩
      · exact absurd rfl hne
      · exact absurd (by simp [hencA]) hne
      · exact Or.inl ⟨F, Or.inr hF, rfl⟩
      · exact Or.inr ⟨F, hF, rfl⟩
    obtain ⟨L₃, hg2, hfin⟩ := hR [(c, false), (a, true)] (sequentClause enc (A :: Γ, Ψ))
      (sequentClause enc (.and B_ A :: Γ, Ψ)) a hcl (hg1.subset hmem)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
      (sequentClause_vars enc (A :: Γ) Ψ (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencA]; exact haV
        · exact hΓv F hF) hΨv)
      (sequentClause_vars enc (.and B_ A :: Γ) Ψ (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencC]; exact hcV
        · exact hΓv F hF) hΨv) hsub
    refine ⟨L₃, (hg1.trans hg2).mono ?_ ?_, hfin⟩
    · simp only [sequentClause_length, List.length_cons, List.length_nil]
      set M := Γ.length + Ψ.length + 1
      have h1 : 2 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length) + 1 ≤ 5 * M := by omega
      have hsq :
          (2 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length) + 1) ^ 2 ≤ 25 * M ^ 2 := by
        nlinarith
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      dsimp only [k]; nlinarith
    · simp only [sequentClause_length, List.length_cons, List.length_nil, propSize_atom, max_self,
        one_mul]
      have hszd : propSize (indExtAndFormula [] c [(b, true), (a, true)]) ≤ 40 := by
        simpa using propSize_indExtAndFormula_le [] c [(b, true), (a, true)]
      have hszc : propSize (clauseToProp [(c, false), (a, true)]) ≤ 10 :=
        (propSize_clauseToProp_le [(c, false), (a, true)]).trans (by simp)
      refine max_le (max_le (max_le (by dsimp only [B]; nlinarith) (by dsimp only [B]; nlinarith))
        (by dsimp only [B]; nlinarith)) (by dsimp only [B]; nlinarith)
  · intro Γ Ψ A B_ c a b hmem hencC hencA hencB hdef hcV haV hbV hΓv hΨv
    have hf_eq : indExtAndFormula [] c [(a, true), (b, true)] =
        .imp Proposition.verum
          (propIff (.atom c) (.and (.atom a) (.and (.atom b) Proposition.verum))) := by
      simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]
    have hcl_eq : clauseToProp [(c, false), (a, true)] =
        .or (Proposition.neg (.atom c)) (.or (.atom a) .falsum) := by
      simp [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have hFB := hAN1 [indExtAndFormula [] c [(a, true), (b, true)]] (.atom c) (.atom a) (.atom b)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.and (.atom a) (.and (.atom b) Proposition.verum))))
      (.or (Proposition.neg (.atom c)) (.or (.atom a) .falsum))) _ _ at hFB
    rw [← hf_eq, ← hcl_eq] at hFB
    have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
    have hvD :
        propVars (indExtAndFormula [] c [(a, true), (b, true)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtAndFormula_subset [] c [(a, true), (b, true)] hw
      simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
        Finset.notMem_empty, List.map_cons, List.toFinset_cons, false_or, or_false] at this
      rcases this with rfl | rfl | rfl <;> assumption
    obtain ⟨L₂, hg1, hcl⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
      (C := [(c, false), (a, true)]) hdef hvD
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption) hFB'
    have hsub : Clause.resolvent [(c, false), (a, true)] (sequentClause enc (A :: Γ, Ψ)) a ⊆
        sequentClause enc (.and A B_ :: Γ, Ψ) := fun l hl => by
      simp only [Clause.resolvent, sequentClause, List.mem_append, List.mem_filter, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨rfl | rfl, hne⟩ | ⟨⟨F, rfl | hF, rfl⟩ | ⟨F, hF, rfl⟩, hne⟩
      · exact Or.inl ⟨.and A B_, Or.inl rfl, by simp [hencC]⟩
      · exact absurd rfl hne
      · exact absurd (by simp [hencA]) hne
      · exact Or.inl ⟨F, Or.inr hF, rfl⟩
      · exact Or.inr ⟨F, hF, rfl⟩
    obtain ⟨L₃, hg2, hfin⟩ := hR [(c, false), (a, true)] (sequentClause enc (A :: Γ, Ψ))
      (sequentClause enc (.and A B_ :: Γ, Ψ)) a hcl (hg1.subset hmem)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
      (sequentClause_vars enc (A :: Γ) Ψ (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencA]; exact haV
        · exact hΓv F hF) hΨv)
      (sequentClause_vars enc (.and A B_ :: Γ) Ψ (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencC]; exact hcV
        · exact hΓv F hF) hΨv) hsub
    refine ⟨L₃, (hg1.trans hg2).mono ?_ ?_, hfin⟩
    · simp only [sequentClause_length, List.length_cons, List.length_nil]
      set M := Γ.length + Ψ.length + 1
      have h1 : 2 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length) + 1 ≤ 5 * M := by omega
      have hsq :
          (2 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length) + 1) ^ 2 ≤ 25 * M ^ 2 := by
        nlinarith
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      dsimp only [k]; nlinarith
    · simp only [sequentClause_length, List.length_cons, List.length_nil, propSize_atom, max_self,
        one_mul]
      have hszd : propSize (indExtAndFormula [] c [(a, true), (b, true)]) ≤ 40 := by
        simpa using propSize_indExtAndFormula_le [] c [(a, true), (b, true)]
      have hszc : propSize (clauseToProp [(c, false), (a, true)]) ≤ 10 :=
        (propSize_clauseToProp_le [(c, false), (a, true)]).trans (by simp)
      refine max_le (max_le (max_le (by dsimp only [B]; nlinarith) (by dsimp only [B]; nlinarith))
        (by dsimp only [B]; nlinarith)) (by dsimp only [B]; nlinarith)
  · intro Γ Λ Ψ Δ A B_ c a b h1 h2 hencC hencA hencB hdef hcV haV hbV hGLv hSDv
    have hf_eq : indExtAndFormula [] c [(a, true), (b, true)] =
        .imp Proposition.verum
          (propIff (.atom c) (.and (.atom a) (.and (.atom b) Proposition.verum))) := by
      simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]
    have hcl_eq : clauseToProp [(c, true), (a, false), (b, false)] =
        .or (.atom c) (.or (Proposition.neg (.atom a)) (.or (Proposition.neg (.atom b)) .falsum)) :=
      by simp [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have hFB := hAP [indExtAndFormula [] c [(a, true), (b, true)]] (.atom c) (.atom a) (.atom b)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.and (.atom a) (.and (.atom b) Proposition.verum))))
      (.or (.atom c) (.or (Proposition.neg (.atom a)) (.or (Proposition.neg (.atom b)) .falsum))))
      _ _ at hFB
    rw [← hf_eq, ← hcl_eq] at hFB
    have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
    have hvD :
        propVars (indExtAndFormula [] c [(a, true), (b, true)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtAndFormula_subset [] c [(a, true), (b, true)] hw
      simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
        Finset.notMem_empty, List.map_cons, List.toFinset_cons, false_or, or_false] at this
      rcases this with rfl | rfl | rfl <;> assumption
    obtain ⟨L₂, hg1, hcl⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
      (C := [(c, true), (a, false), (b, false)])
      hdef hvD (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption) hFB'
    let mid : Clause ℕ := (b, false) :: sequentClause enc (Γ, .and A B_ :: Ψ)
    have hsub1 : Clause.resolvent (sequentClause enc (Γ, A :: Ψ))
        [(c, true), (a, false), (b, false)] a ⊆ mid := fun l hl => by
      simp only [Clause.resolvent, sequentClause, mid, List.mem_append, List.mem_filter,
        List.mem_map, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨F, hF, rfl⟩ | ⟨F, rfl | hF, rfl⟩, hne⟩ | ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inr (Or.inl ⟨F, hF, rfl⟩)
      · exact absurd (by simp [hencA]) hne
      · exact Or.inr (Or.inr ⟨F, Or.inr hF, rfl⟩)
      · exact Or.inr (Or.inr ⟨.and A B_, Or.inl rfl, by simp [hencC]⟩)
      · exact absurd rfl hne
      · exact Or.inl rfl
    have hmidV : ∀ l ∈ mid, l.1 ∈ pfx1.allVars := fun l hl => by
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hbV
      · exact sequentClause_vars enc Γ (.and A B_ :: Ψ)
          (fun F hF => hGLv F (List.mem_append_left _ hF))
          (fun F hF => by
            rcases List.mem_cons.1 hF with rfl | hF
            · rw [hencC]; exact hcV
            · exact hSDv F (List.mem_append_left _ hF)) l hl
    obtain ⟨L₃, hg2, hmid⟩ := hR (pfx0 := pfx0) (φ := φ) (sequentClause enc (Γ, A :: Ψ))
      [(c, true), (a, false), (b, false)] mid a (hg1.subset h1) hcl
      (sequentClause_vars enc Γ (A :: Ψ) (fun F hF => hGLv F (List.mem_append_left _ hF))
        fun F hF => by
          rcases List.mem_cons.1 hF with rfl | hF
          · rw [hencA]; exact haV
          · exact hSDv F (List.mem_append_left _ hF))
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption) hmidV hsub1
    have hsub2 : Clause.resolvent (sequentClause enc (Λ, B_ :: Δ)) mid b ⊆
        sequentClause enc (Γ ++ Λ, .and A B_ :: (Ψ ++ Δ)) := fun l hl => by
      simp only [Clause.resolvent, sequentClause, mid, List.mem_append, List.mem_filter,
        List.mem_map, List.mem_cons, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨F, hF, rfl⟩ | ⟨F, rfl | hF, rfl⟩, hne⟩ |
          ⟨rfl | ⟨F, hF, rfl⟩ | ⟨F, rfl | hF, rfl⟩, hne⟩
      · exact Or.inl ⟨F, Or.inr hF, rfl⟩
      · exact absurd (by simp [hencB]) hne
      · exact Or.inr ⟨F, Or.inr (Or.inr hF), rfl⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨F, Or.inl hF, rfl⟩
      · exact Or.inr ⟨.and A B_, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨F, Or.inr (Or.inl hF), rfl⟩
    obtain ⟨L₄, hg3, hfin⟩ := hR (pfx0 := pfx0) (φ := φ) (sequentClause enc (Λ, B_ :: Δ)) mid
      (sequentClause enc (Γ ++ Λ, .and A B_ :: (Ψ ++ Δ))) b
      (List.Subset.trans hg1.subset hg2.subset h2) hmid
      (sequentClause_vars enc Λ (B_ :: Δ) (fun F hF => hGLv F (List.mem_append_right _ hF))
        fun F hF => by
          rcases List.mem_cons.1 hF with rfl | hF
          · rw [hencB]; exact hbV
          · exact hSDv F (List.mem_append_right _ hF))
      hmidV
      (sequentClause_vars enc (Γ ++ Λ) (.and A B_ :: (Ψ ++ Δ)) hGLv fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencC]; exact hcV
        · exact hSDv F hF) hsub2
    refine ⟨L₄, ((hg1.trans hg2).trans hg3).mono ?_ ?_, hfin⟩
    · simp only [mid, sequentClause_length, List.length_cons, List.length_nil, List.length_append]
      set M := Γ.length + Λ.length + Ψ.length + Δ.length + 1
      have h1a : Γ.length + (Ψ.length + 1) + 3 + (Γ.length + (Ψ.length + 1) + 1) + 1 ≤ 7 * M := by
        omega
      have h2a : Λ.length + (Δ.length + 1) + (Γ.length + (Ψ.length + 1) + 1) +
          (Γ.length + Λ.length + (Ψ.length + Δ.length + 1)) + 1 ≤ 5 * M := by omega
      have hs1 : (Γ.length + (Ψ.length + 1) + 3 + (Γ.length + (Ψ.length + 1) + 1) + 1) ^ 2 ≤
          49 * M ^ 2 := by nlinarith
      have hs2 : (Λ.length + (Δ.length + 1) + (Γ.length + (Ψ.length + 1) + 1) +
          (Γ.length + Λ.length + (Ψ.length + Δ.length + 1)) + 1) ^ 2 ≤ 25 * M ^ 2 := by nlinarith
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      dsimp only [k]; nlinarith
    · simp only [mid, sequentClause_length, List.length_cons, List.length_nil, List.length_append,
        propSize_atom, max_self, one_mul]
      have hszd : propSize (indExtAndFormula [] c [(a, true), (b, true)]) ≤ 40 := by
        simpa using propSize_indExtAndFormula_le [] c [(a, true), (b, true)]
      have hszc : propSize (clauseToProp [(c, true), (a, false), (b, false)]) ≤ 15 :=
        (propSize_clauseToProp_le [(c, true), (a, false), (b, false)]).trans (by simp)
      set M := Γ.length + Λ.length + Ψ.length + Δ.length + 1
      have hM1 : 1 ≤ M := by omega
      have h1' : BAP ≤ B * M := (by dsimp only [B]; omega : BAP ≤ B).trans
        (Nat.le_mul_of_pos_right B hM1)
      have h2' : 40 ≤ B * M := (by dsimp only [B]; omega : 40 ≤ B).trans
        (Nat.le_mul_of_pos_right B hM1)
      have h3' : BR * (Γ.length + (Ψ.length + 1) + 3 + (Γ.length + (Ψ.length + 1) + 1) + 1) ≤
          B * M := by
        calc _ ≤ BR * (7 * M) := Nat.mul_le_mul_left BR (by omega)
          _ = (7 * BR) * M := by rw [← Nat.mul_assoc, Nat.mul_comm BR 7]
          _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
      have h4' : BR * (Λ.length + (Δ.length + 1) + (Γ.length + (Ψ.length + 1) + 1) +
          (Γ.length + Λ.length + (Ψ.length + Δ.length + 1)) + 1) ≤ B * M := by
        calc _ ≤ BR * (5 * M) := Nat.mul_le_mul_left BR (by omega)
          _ = (5 * BR) * M := by rw [← Nat.mul_assoc, Nat.mul_comm BR 5]
          _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
      exact max_le (max_le (max_le (max_le h1' (hszd.trans h2')) (hszc.trans (by omega))) h3') h4'

private theorem lem_LK_or :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)} (enc : QBF ℕ → ℕ),
      (∀ Γ Ψ A B' c a b,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        enc (.or B' A) = c → enc B' = b → enc A = a →
        indExtOrFormula [] c [(b, true), (a, true)] ∈ L₁ →
        c ∈ pfx1.allVars → b ∈ pfx1.allVars → a ∈ pfx1.allVars →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ, .or B' A :: Ψ)) ∈ L₂) ∧
      (∀ Γ Ψ A B' c a b,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        enc (.or A B') = c → enc A = a → enc B' = b →
        indExtOrFormula [] c [(a, true), (b, true)] ∈ L₁ →
        c ∈ pfx1.allVars → a ∈ pfx1.allVars → b ∈ pfx1.allVars →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ, .or A B' :: Ψ)) ∈ L₂) ∧
      (∀ Γ Λ Ψ Δ A B' c a b,
        clauseToProp (sequentClause enc (A :: Γ, Ψ)) ∈ L₁ →
        clauseToProp (sequentClause enc (B' :: Λ, Δ)) ∈ L₁ →
        enc (.or A B') = c → enc A = a → enc B' = b →
        indExtOrFormula [] c [(a, true), (b, true)] ∈ L₁ →
        c ∈ pfx1.allVars → a ∈ pfx1.allVars → b ∈ pfx1.allVars →
        (∀ F ∈ Γ ++ Λ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ ++ Δ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2)
            (B * (Γ.length + Λ.length + Ψ.length + Δ.length + 1)) ∧
          clauseToProp (sequentClause enc (.or A B' :: (Γ ++ Λ), Ψ ++ Δ)) ∈ L₂) := by
  obtain ⟨cR, BR, hR⟩ := indExtGrows_clause_res_weaken
  obtain ⟨nOP1, BOP1, hOP1⟩ := frege_taut3 _ sch_lk_or_pos1
  obtain ⟨nOP2, BOP2, hOP2⟩ := frege_taut3 _ sch_lk_or_pos2
  obtain ⟨nON, BON, hON⟩ := frege_taut3 _ sch_lk_or_neg
  let k := 128 * (cR + nOP1 + nOP2 + nON + 8)
  let B := 64 * (BR + BOP1 + BOP2 + BON + 24)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} enc => ⟨?_, ?_, ?_⟩⟩
  · intro Γ Ψ A B_ c a b hmem hencC hencB hencA hdef hcV hbV haV hΓv hΨv
    have hf_eq : indExtOrFormula [] c [(b, true), (a, true)] =
        .imp Proposition.verum (propIff (.atom c) (.or (.atom b) (.or (.atom a) .falsum))) := by
      simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]
    have hcl_eq : clauseToProp [(c, true), (a, false)] =
        .or (.atom c) (.or (Proposition.neg (.atom a)) .falsum) := by
      simp [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have hFB := hOP2 [indExtOrFormula [] c [(b, true), (a, true)]] (.atom c) (.atom b) (.atom a)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.or (.atom b) (.or (.atom a) .falsum))))
      (.or (.atom c) (.or (Proposition.neg (.atom a)) .falsum))) _ _ at hFB
    rw [← hf_eq, ← hcl_eq] at hFB
    have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
    have hvD :
        propVars (indExtOrFormula [] c [(b, true), (a, true)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtOrFormula_subset [] c [(b, true), (a, true)] hw
      simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
        Finset.notMem_empty, List.map_cons, List.toFinset_cons, false_or, or_false] at this
      rcases this with rfl | rfl | rfl <;> assumption
    obtain ⟨L₂, hg1, hcl⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
      (C := [(c, true), (a, false)]) hdef hvD
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption) hFB'
    have hsub : Clause.resolvent (sequentClause enc (Γ, A :: Ψ)) [(c, true), (a, false)] a ⊆
        sequentClause enc (Γ, .or B_ A :: Ψ) := fun l hl => by
      simp only [Clause.resolvent, sequentClause, List.mem_append, List.mem_filter, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨F, hF, rfl⟩ | ⟨F, rfl | hF, rfl⟩, hne⟩ | ⟨rfl | rfl, hne⟩
      · exact Or.inl ⟨F, hF, rfl⟩
      · exact absurd (by simp [hencA]) hne
      · exact Or.inr ⟨F, Or.inr hF, rfl⟩
      · exact Or.inr ⟨.or B_ A, Or.inl rfl, by simp [hencC]⟩
      · exact absurd rfl hne
    obtain ⟨L₃, hg2, hfin⟩ := hR (sequentClause enc (Γ, A :: Ψ)) [(c, true), (a, false)]
      (sequentClause enc (Γ, .or B_ A :: Ψ)) a (hg1.subset hmem) hcl
      (sequentClause_vars enc Γ (A :: Ψ) hΓv fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencA]; exact haV
        · exact hΨv F hF)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
      (sequentClause_vars enc Γ (.or B_ A :: Ψ) hΓv fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencC]; exact hcV
        · exact hΨv F hF) hsub
    refine ⟨L₃, (hg1.trans hg2).mono ?_ ?_, hfin⟩
    · simp only [sequentClause_length, List.length_cons, List.length_nil]
      set M := Γ.length + Ψ.length + 1
      have h1 : Γ.length + (Ψ.length + 1) + 2 + (Γ.length + (Ψ.length + 1)) + 1 ≤ 5 * M := by omega
      have hsq : (Γ.length + (Ψ.length + 1) + 2 + (Γ.length + (Ψ.length + 1)) + 1) ^ 2 ≤
          25 * M ^ 2 := by nlinarith
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      dsimp only [k]; nlinarith
    · simp only [sequentClause_length, List.length_cons, List.length_nil, propSize_atom, max_self,
        one_mul]
      have hszd : propSize (indExtOrFormula [] c [(b, true), (a, true)]) ≤ 40 := by
        simpa using propSize_indExtOrFormula_le [] c [(b, true), (a, true)]
      have hszc : propSize (clauseToProp [(c, true), (a, false)]) ≤ 10 :=
        (propSize_clauseToProp_le [(c, true), (a, false)]).trans (by simp)
      refine max_le (max_le (max_le (by dsimp only [B]; nlinarith) (by dsimp only [B]; nlinarith))
        (by dsimp only [B]; nlinarith)) (by dsimp only [B]; nlinarith)
  · intro Γ Ψ A B_ c a b hmem hencC hencA hencB hdef hcV haV hbV hΓv hΨv
    have hf_eq : indExtOrFormula [] c [(a, true), (b, true)] =
        .imp Proposition.verum (propIff (.atom c) (.or (.atom a) (.or (.atom b) .falsum))) := by
      simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]
    have hcl_eq : clauseToProp [(c, true), (a, false)] =
        .or (.atom c) (.or (Proposition.neg (.atom a)) .falsum) := by
      simp [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have hFB := hOP1 [indExtOrFormula [] c [(a, true), (b, true)]] (.atom c) (.atom a) (.atom b)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.or (.atom a) (.or (.atom b) .falsum))))
      (.or (.atom c) (.or (Proposition.neg (.atom a)) .falsum))) _ _ at hFB
    rw [← hf_eq, ← hcl_eq] at hFB
    have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
    have hvD :
        propVars (indExtOrFormula [] c [(a, true), (b, true)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtOrFormula_subset [] c [(a, true), (b, true)] hw
      simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
        Finset.notMem_empty, List.map_cons, List.toFinset_cons, false_or, or_false] at this
      rcases this with rfl | rfl | rfl <;> assumption
    obtain ⟨L₂, hg1, hcl⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
      (C := [(c, true), (a, false)]) hdef hvD
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption) hFB'
    have hsub : Clause.resolvent (sequentClause enc (Γ, A :: Ψ)) [(c, true), (a, false)] a ⊆
        sequentClause enc (Γ, .or A B_ :: Ψ) := fun l hl => by
      simp only [Clause.resolvent, sequentClause, List.mem_append, List.mem_filter, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨F, hF, rfl⟩ | ⟨F, rfl | hF, rfl⟩, hne⟩ | ⟨rfl | rfl, hne⟩
      · exact Or.inl ⟨F, hF, rfl⟩
      · exact absurd (by simp [hencA]) hne
      · exact Or.inr ⟨F, Or.inr hF, rfl⟩
      · exact Or.inr ⟨.or A B_, Or.inl rfl, by simp [hencC]⟩
      · exact absurd rfl hne
    obtain ⟨L₃, hg2, hfin⟩ := hR (sequentClause enc (Γ, A :: Ψ)) [(c, true), (a, false)]
      (sequentClause enc (Γ, .or A B_ :: Ψ)) a (hg1.subset hmem) hcl
      (sequentClause_vars enc Γ (A :: Ψ) hΓv fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencA]; exact haV
        · exact hΨv F hF)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
      (sequentClause_vars enc Γ (.or A B_ :: Ψ) hΓv fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencC]; exact hcV
        · exact hΨv F hF) hsub
    refine ⟨L₃, (hg1.trans hg2).mono ?_ ?_, hfin⟩
    · simp only [sequentClause_length, List.length_cons, List.length_nil]
      set M := Γ.length + Ψ.length + 1
      have h1 : Γ.length + (Ψ.length + 1) + 2 + (Γ.length + (Ψ.length + 1)) + 1 ≤ 5 * M := by omega
      have hsq : (Γ.length + (Ψ.length + 1) + 2 + (Γ.length + (Ψ.length + 1)) + 1) ^ 2 ≤
          25 * M ^ 2 := by nlinarith
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      dsimp only [k]; nlinarith
    · simp only [sequentClause_length, List.length_cons, List.length_nil, propSize_atom, max_self,
        one_mul]
      have hszd : propSize (indExtOrFormula [] c [(a, true), (b, true)]) ≤ 40 := by
        simpa using propSize_indExtOrFormula_le [] c [(a, true), (b, true)]
      have hszc : propSize (clauseToProp [(c, true), (a, false)]) ≤ 10 :=
        (propSize_clauseToProp_le [(c, true), (a, false)]).trans (by simp)
      refine max_le (max_le (max_le (by dsimp only [B]; nlinarith) (by dsimp only [B]; nlinarith))
        (by dsimp only [B]; nlinarith)) (by dsimp only [B]; nlinarith)
  · intro Γ Λ Ψ Δ A B_ c a b h1 h2 hencC hencA hencB hdef hcV haV hbV hGLv hSDv
    have hf_eq : indExtOrFormula [] c [(a, true), (b, true)] =
        .imp Proposition.verum (propIff (.atom c) (.or (.atom a) (.or (.atom b) .falsum))) := by
      simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]
    have hcl_eq : clauseToProp [(c, false), (a, true), (b, true)] =
        .or (Proposition.neg (.atom c)) (.or (.atom a) (.or (.atom b) .falsum)) := by
      simp [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have hFB := hON [indExtOrFormula [] c [(a, true), (b, true)]] (.atom c) (.atom a) (.atom b)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.or (.atom a) (.or (.atom b) .falsum))))
      (.or (Proposition.neg (.atom c)) (.or (.atom a) (.or (.atom b) .falsum)))) _ _ at hFB
    rw [← hf_eq, ← hcl_eq] at hFB
    have hFB' := hFB.mp (FregeBounded.hyp List.mem_cons_self)
    have hvD :
        propVars (indExtOrFormula [] c [(a, true), (b, true)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtOrFormula_subset [] c [(a, true), (b, true)] hw
      simp only [Finset.mem_insert, Finset.mem_union, List.map_nil, List.toFinset_nil,
        Finset.notMem_empty, List.map_cons, List.toFinset_cons, false_or, or_false] at this
      rcases this with rfl | rfl | rfl <;> assumption
    obtain ⟨L₂, hg1, hcl⟩ := indExtGrows_derive_small (pfx0 := pfx0) (φ := φ)
      (C := [(c, false), (a, true), (b, true)])
      hdef hvD (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption) hFB'
    let mid : Clause ℕ := (b, true) :: sequentClause enc (.or A B_ :: Γ, Ψ)
    have hsub1 : Clause.resolvent [(c, false), (a, true), (b, true)]
        (sequentClause enc (A :: Γ, Ψ)) a ⊆ mid := fun l hl => by
      simp only [Clause.resolvent, sequentClause, mid, List.mem_append, List.mem_filter,
        List.mem_map, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨rfl | rfl | rfl, hne⟩ | ⟨⟨F, rfl | hF, rfl⟩ | ⟨F, hF, rfl⟩, hne⟩
      · exact Or.inr (Or.inl ⟨.or A B_, Or.inl rfl, by simp [hencC]⟩)
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact absurd (by simp [hencA]) hne
      · exact Or.inr (Or.inl ⟨F, Or.inr hF, rfl⟩)
      · exact Or.inr (Or.inr ⟨F, hF, rfl⟩)
    have hmidV : ∀ l ∈ mid, l.1 ∈ pfx1.allVars := fun l hl => by
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hbV
      · exact sequentClause_vars enc (.or A B_ :: Γ) Ψ (fun F hF => by
          rcases List.mem_cons.1 hF with rfl | hF
          · rw [hencC]; exact hcV
          · exact hGLv F (List.mem_append_left _ hF))
          (fun F hF => hSDv F (List.mem_append_left _ hF)) l hl
    obtain ⟨L₃, hg2, hmid⟩ := hR (pfx0 := pfx0) (φ := φ) [(c, false), (a, true), (b, true)]
      (sequentClause enc (A :: Γ, Ψ)) mid a hcl (hg1.subset h1)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
      (sequentClause_vars enc (A :: Γ) Ψ (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencA]; exact haV
        · exact hGLv F (List.mem_append_left _ hF))
        (fun F hF => hSDv F (List.mem_append_left _ hF))) hmidV hsub1
    have hsub2 : Clause.resolvent mid (sequentClause enc (B_ :: Λ, Δ)) b ⊆
        sequentClause enc (.or A B_ :: (Γ ++ Λ), Ψ ++ Δ) := fun l hl => by
      simp only [Clause.resolvent, sequentClause, mid, List.mem_append, List.mem_filter,
        List.mem_map, List.mem_cons, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨rfl | ⟨F, rfl | hF, rfl⟩ | ⟨F, hF, rfl⟩, hne⟩ |
          ⟨⟨F, rfl | hF, rfl⟩ | ⟨F, hF, rfl⟩, hne⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨.or A B_, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨F, Or.inr (Or.inl hF), rfl⟩
      · exact Or.inr ⟨F, Or.inl hF, rfl⟩
      · exact absurd (by simp [hencB]) hne
      · exact Or.inl ⟨F, Or.inr (Or.inr hF), rfl⟩
      · exact Or.inr ⟨F, Or.inr hF, rfl⟩
    obtain ⟨L₄, hg3, hfin⟩ := hR (pfx0 := pfx0) (φ := φ) mid (sequentClause enc (B_ :: Λ, Δ))
      (sequentClause enc (.or A B_ :: (Γ ++ Λ), Ψ ++ Δ)) b
      hmid (List.Subset.trans hg1.subset hg2.subset h2) hmidV
      (sequentClause_vars enc (B_ :: Λ) Δ (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencB]; exact hbV
        · exact hGLv F (List.mem_append_right _ hF))
        (fun F hF => hSDv F (List.mem_append_right _ hF)))
      (sequentClause_vars enc (.or A B_ :: (Γ ++ Λ)) (Ψ ++ Δ) (fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [hencC]; exact hcV
        · exact hGLv F hF) hSDv)
      hsub2
    refine ⟨L₄, ((hg1.trans hg2).trans hg3).mono ?_ ?_, hfin⟩
    · simp only [mid, sequentClause_length, List.length_cons, List.length_nil, List.length_append]
      set M := Γ.length + Λ.length + Ψ.length + Δ.length + 1
      have h1a : 3 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length + 1) + 1 ≤ 7 * M := by
        omega
      have h2a : (Γ.length + 1 + Ψ.length + 1) + (Λ.length + 1 + Δ.length) +
          (Γ.length + Λ.length + 1 + (Ψ.length + Δ.length)) + 1 ≤ 5 * M := by omega
      have hs1 : (3 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length + 1) + 1) ^ 2 ≤
          49 * M ^ 2 := by nlinarith
      have hs2 : ((Γ.length + 1 + Ψ.length + 1) + (Λ.length + 1 + Δ.length) +
          (Γ.length + Λ.length + 1 + (Ψ.length + Δ.length)) + 1) ^ 2 ≤ 25 * M ^ 2 := by nlinarith
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      dsimp only [k]; nlinarith
    · simp only [mid, sequentClause_length, List.length_cons, List.length_nil, List.length_append,
        propSize_atom, max_self, one_mul]
      have hszd : propSize (indExtOrFormula [] c [(a, true), (b, true)]) ≤ 40 := by
        simpa using propSize_indExtOrFormula_le [] c [(a, true), (b, true)]
      have hszc : propSize (clauseToProp [(c, false), (a, true), (b, true)]) ≤ 15 :=
        (propSize_clauseToProp_le [(c, false), (a, true), (b, true)]).trans (by simp)
      set M := Γ.length + Λ.length + Ψ.length + Δ.length + 1
      have hM1 : 1 ≤ M := by omega
      have h1' : BON ≤ B * M := (by dsimp only [B]; omega : BON ≤ B).trans
        (Nat.le_mul_of_pos_right B hM1)
      have h2' : 40 ≤ B * M := (by dsimp only [B]; omega : 40 ≤ B).trans
        (Nat.le_mul_of_pos_right B hM1)
      have h3' : BR * (3 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length + 1) + 1) ≤
          B * M := by
        calc _ ≤ BR * (7 * M) := Nat.mul_le_mul_left BR (by omega)
          _ = (7 * BR) * M := by rw [← Nat.mul_assoc, Nat.mul_comm BR 7]
          _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
      have h4' : BR * ((Γ.length + 1 + Ψ.length + 1) + (Λ.length + 1 + Δ.length) +
          (Γ.length + Λ.length + 1 + (Ψ.length + Δ.length)) + 1) ≤ B * M := by
        calc _ ≤ BR * (5 * M) := Nat.mul_le_mul_left BR (by omega)
          _ = (5 * BR) * M := by rw [← Nat.mul_assoc, Nat.mul_comm BR 5]
          _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
      exact max_le (max_le (max_le (max_le h1' (hszd.trans h2')) (hszc.trans (by omega))) h3') h4'

private theorem lem_LK_cut :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)} (enc : QBF ℕ → ℕ)
      (Γ Λ Ψ Δ : List (QBF ℕ)) (A : QBF ℕ),
      clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
      clauseToProp (sequentClause enc (A :: Λ, Δ)) ∈ L₁ →
      enc A ∈ pfx1.allVars →
      (∀ F ∈ Γ ++ Λ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ ++ Δ, enc F ∈ pfx1.allVars) →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
          (k * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2)
          (B * (Γ.length + Λ.length + Ψ.length + Δ.length + 1)) ∧
        clauseToProp (sequentClause enc (Γ ++ Λ, Ψ ++ Δ)) ∈ L₂ := by
  obtain ⟨cR, BR, hR⟩ := indExtGrows_clause_res_weaken
  refine ⟨16 * (cR + 4), 16 * (BR + 4),
    fun {pfx0 pfx1 φ L₁} enc Γ Λ Ψ Δ A h1 h2 haV hGLv hSDv => ?_⟩
  have hsub : Clause.resolvent (sequentClause enc (Γ, A :: Ψ)) (sequentClause enc (A :: Λ, Δ))
      (enc A) ⊆ sequentClause enc (Γ ++ Λ, Ψ ++ Δ) := fun l hl => by
    simp only [Clause.resolvent, sequentClause, List.mem_append, List.mem_filter, List.mem_map,
      List.mem_cons, decide_eq_true_eq] at hl ⊢
    rcases hl with ⟨⟨F, hF, rfl⟩ | ⟨F, rfl | hF, rfl⟩, hne⟩ |
        ⟨⟨F, rfl | hF, rfl⟩ | ⟨F, hF, rfl⟩, hne⟩
    · exact Or.inl ⟨F, Or.inl hF, rfl⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨F, Or.inl hF, rfl⟩
    · exact absurd rfl hne
    · exact Or.inl ⟨F, Or.inr hF, rfl⟩
    · exact Or.inr ⟨F, Or.inr hF, rfl⟩
  obtain ⟨L₂, hg, hfin⟩ := hR (sequentClause enc (Γ, A :: Ψ)) (sequentClause enc (A :: Λ, Δ))
    (sequentClause enc (Γ ++ Λ, Ψ ++ Δ)) (enc A) h1 h2
    (sequentClause_vars enc Γ (A :: Ψ) (fun F hF => hGLv F (List.mem_append_left _ hF))
      fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · exact haV
        · exact hSDv F (List.mem_append_left _ hF))
    (sequentClause_vars enc (A :: Λ) Δ (fun F hF => by
      rcases List.mem_cons.1 hF with rfl | hF
      · exact haV
      · exact hGLv F (List.mem_append_right _ hF))
      (fun F hF => hSDv F (List.mem_append_right _ hF)))
    (sequentClause_vars enc (Γ ++ Λ) (Ψ ++ Δ) hGLv hSDv) hsub
  refine ⟨L₂, hg.mono ?_ ?_, hfin⟩
  · simp only [sequentClause_length, List.length_cons, List.length_append]
    set M := Γ.length + Λ.length + Ψ.length + Δ.length + 1
    have h1a : Γ.length + (Ψ.length + 1) + (Λ.length + 1 + Δ.length) +
        (Γ.length + Λ.length + (Ψ.length + Δ.length)) + 1 ≤ 4 * M := by omega
    have hsq : (Γ.length + (Ψ.length + 1) + (Λ.length + 1 + Δ.length) +
        (Γ.length + Λ.length + (Ψ.length + Δ.length)) + 1) ^ 2 ≤ 16 * M ^ 2 := by nlinarith
    nlinarith
  · simp only [sequentClause_length, List.length_cons, List.length_append]; nlinarith

/-- **Lemma 9 (`lem:LK`, `mainlncs.tex:1790`)**: all 14 propositional rules of the sequent calculus
**G** (LK fragment: `id`, `botL`, `topR`, `subL`, `subR`, `negL`, `negR`, `andL1`, `andL2`, `andR`,
`orR1`, `orR2`, `orL`, `cut`) are p-simulated on Definition 8 clausal encodings by `IndExtFrege +
∀red` in polynomial steps `O((W + 1)^2)` and formula size `O(W + 1)`. -/
theorem lem_LK :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      (enc : QBF ℕ → ℕ),
      -- (1) `id`: `[A] ⊢ [A]`
      (∀ A, enc A ∈ pfx1.allVars →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ k B ∧
          clauseToProp (sequentClause enc ([A], [A])) ∈ L₂) ∧
      -- (2) `botL`: `[.bot] ⊢ []`
      (∀ c, QBFExtEnc pfx1 L₁ .bot c → enc .bot = c →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ k B ∧
          clauseToProp (sequentClause enc ([.bot], [])) ∈ L₂) ∧
      -- (3) `topR`: `[] ⊢ [.top]`
      (∀ c, QBFExtEnc pfx1 L₁ .top c → enc .top = c →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ k B ∧
          clauseToProp (sequentClause enc ([], [.top])) ∈ L₂) ∧
      -- (4) `subL` / `subR` (weakening + exchange + contraction)
      (∀ Γ Γ' Ψ Ψ',
        clauseToProp (sequentClause enc (Γ, Ψ)) ∈ L₁ → Γ ⊆ Γ' → Ψ ⊆ Ψ' →
        (∀ F ∈ Γ', enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ', enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ'.length + Ψ'.length + Γ.length + Ψ.length + 1) ^ 2)
            (B * (Γ'.length + Ψ'.length + Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ', Ψ')) ∈ L₂) ∧
      -- (5) `negL`: `(Γ ⊢ A, Σ) → (¬A, Γ ⊢ Σ)`
      (∀ Γ Ψ A c a,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        QBFExtEnc pfx1 L₁ (.not A) c → enc (.not A) = c → enc A = a →
        indExtAndFormula [] c [(a, false)] ∈ L₁ →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        a ∈ pfx1.allVars →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (.not A :: Γ, Ψ)) ∈ L₂) ∧
      -- (6) `negR`: `(A, Γ ⊢ Σ) → (Γ ⊢ ¬A, Σ)`
      (∀ Γ Ψ A c a,
        clauseToProp (sequentClause enc (A :: Γ, Ψ)) ∈ L₁ →
        QBFExtEnc pfx1 L₁ (.not A) c → enc (.not A) = c → enc A = a →
        indExtAndFormula [] c [(a, false)] ∈ L₁ →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        a ∈ pfx1.allVars →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ, .not A :: Ψ)) ∈ L₂) ∧
      -- (7) `andL1`, `andL2`
      (∀ Γ Ψ A B' c a b,
        clauseToProp (sequentClause enc (A :: Γ, Ψ)) ∈ L₁ →
        enc (.and B' A) = c → enc B' = b → enc A = a →
        indExtAndFormula [] c [(b, true), (a, true)] ∈ L₁ →
        c ∈ pfx1.allVars → b ∈ pfx1.allVars → a ∈ pfx1.allVars →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (.and B' A :: Γ, Ψ)) ∈ L₂) ∧
      (∀ Γ Ψ A B' c a b,
        clauseToProp (sequentClause enc (A :: Γ, Ψ)) ∈ L₁ →
        enc (.and A B') = c → enc A = a → enc B' = b →
        indExtAndFormula [] c [(a, true), (b, true)] ∈ L₁ →
        c ∈ pfx1.allVars → a ∈ pfx1.allVars → b ∈ pfx1.allVars →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (.and A B' :: Γ, Ψ)) ∈ L₂) ∧
      -- (8) `andR`
      (∀ Γ Λ Ψ Δ A B' c a b,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        clauseToProp (sequentClause enc (Λ, B' :: Δ)) ∈ L₁ →
        enc (.and A B') = c → enc A = a → enc B' = b →
        indExtAndFormula [] c [(a, true), (b, true)] ∈ L₁ →
        c ∈ pfx1.allVars → a ∈ pfx1.allVars → b ∈ pfx1.allVars →
        (∀ F ∈ Γ ++ Λ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ ++ Δ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2)
            (B * (Γ.length + Λ.length + Ψ.length + Δ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ ++ Λ, .and A B' :: (Ψ ++ Δ))) ∈ L₂) ∧
      -- (9) `orR1`, `orR2`
      (∀ Γ Ψ A B' c a b,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        enc (.or B' A) = c → enc B' = b → enc A = a →
        indExtOrFormula [] c [(b, true), (a, true)] ∈ L₁ →
        c ∈ pfx1.allVars → b ∈ pfx1.allVars → a ∈ pfx1.allVars →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ, .or B' A :: Ψ)) ∈ L₂) ∧
      (∀ Γ Ψ A B' c a b,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        enc (.or A B') = c → enc A = a → enc B' = b →
        indExtOrFormula [] c [(a, true), (b, true)] ∈ L₁ →
        c ∈ pfx1.allVars → a ∈ pfx1.allVars → b ∈ pfx1.allVars →
        (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Ψ.length + 1) ^ 2) (B * (Γ.length + Ψ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ, .or A B' :: Ψ)) ∈ L₂) ∧
      -- (10) `orL`
      (∀ Γ Λ Ψ Δ A B' c a b,
        clauseToProp (sequentClause enc (A :: Γ, Ψ)) ∈ L₁ →
        clauseToProp (sequentClause enc (B' :: Λ, Δ)) ∈ L₁ →
        enc (.or A B') = c → enc A = a → enc B' = b →
        indExtOrFormula [] c [(a, true), (b, true)] ∈ L₁ →
        c ∈ pfx1.allVars → a ∈ pfx1.allVars → b ∈ pfx1.allVars →
        (∀ F ∈ Γ ++ Λ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ ++ Δ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2)
            (B * (Γ.length + Λ.length + Ψ.length + Δ.length + 1)) ∧
          clauseToProp (sequentClause enc (.or A B' :: (Γ ++ Λ), Ψ ++ Δ)) ∈ L₂) ∧
      -- (11) `cut`
      (∀ Γ Λ Ψ Δ A,
        clauseToProp (sequentClause enc (Γ, A :: Ψ)) ∈ L₁ →
        clauseToProp (sequentClause enc (A :: Λ, Δ)) ∈ L₁ →
        enc A ∈ pfx1.allVars →
        (∀ F ∈ Γ ++ Λ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ ++ Δ, enc F ∈ pfx1.allVars) →
        ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂
            (k * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2)
            (B * (Γ.length + Λ.length + Ψ.length + Δ.length + 1)) ∧
          clauseToProp (sequentClause enc (Γ ++ Λ, Ψ ++ Δ)) ∈ L₂) := by
  obtain ⟨k1, B1, h1⟩ := lem_LK_basic
  obtain ⟨k2, B2, h2⟩ := lem_LK_neg
  obtain ⟨k3, B3, h3⟩ := lem_LK_and
  obtain ⟨k4, B4, h4⟩ := lem_LK_or
  obtain ⟨k5, B5, h5⟩ := lem_LK_cut
  let k := k1 + k2 + k3 + k4 + k5
  let B := B1 + B2 + B3 + B4 + B5
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} enc => ?_⟩
  obtain ⟨hid, hbot, htop, hsub⟩ := h1 (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₁) enc
  obtain ⟨hnegL, hnegR⟩ := h2 (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₁) enc
  obtain ⟨handL1, handL2, handR⟩ := h3 (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₁) enc
  obtain ⟨horR1, horR2, horL⟩ := h4 (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₁) enc
  refine ⟨fun A hA => ?_, fun c hc he => ?_, fun c hc he => ?_,
    fun Γ Γ' Ψ Ψ' hm hG hS hGv hSv => ?_,
    fun Γ Ψ A c a hm hc hC hA hd hG hS ha => ?_,
    fun Γ Ψ A c a hm hc hC hA hd hG hS ha => ?_,
    fun Γ Ψ A B' c a b hm hC hB hA hd hc hb ha hG hS => ?_,
    fun Γ Ψ A B' c a b hm hC hA hB hd hc ha hb hG hS => ?_,
    fun Γ Λ Ψ Δ A B' c a b h1' h2' hC hA hB hd hc ha hb hG hS => ?_,
    fun Γ Ψ A B' c a b hm hC hB hA hd hc hb ha hG hS => ?_,
    fun Γ Ψ A B' c a b hm hC hA hB hd hc ha hb hG hS => ?_,
    fun Γ Λ Ψ Δ A B' c a b h1' h2' hC hA hB hd hc ha hb hG hS => ?_,
    fun Γ Λ Ψ Δ A h1' h2' ha hG hS => ?_⟩
  · obtain ⟨L₂, hg, hm⟩ := hid A hA
    exact ⟨L₂, hg.mono (by omega) (by omega), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := hbot c hc he
    exact ⟨L₂, hg.mono (by omega) (by omega), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := htop c hc he
    exact ⟨L₂, hg.mono (by omega) (by omega), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := hsub Γ Γ' Ψ Ψ' hm hG hS hGv hSv
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := hnegL Γ Ψ A c a hm hc hC hA hd hG hS ha
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := hnegR Γ Ψ A c a hm hc hC hA hd hG hS ha
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := handL1 Γ Ψ A B' c a b hm hC hB hA hd hc hb ha hG hS
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := handL2 Γ Ψ A B' c a b hm hC hA hB hd hc ha hb hG hS
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := handR Γ Λ Ψ Δ A B' c a b h1' h2' hC hA hB hd hc ha hb hG hS
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := horR1 Γ Ψ A B' c a b hm hC hB hA hd hc hb ha hG hS
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := horR2 Γ Ψ A B' c a b hm hC hA hB hd hc ha hb hG hS
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := horL Γ Λ Ψ Δ A B' c a b h1' h2' hC hA hB hd hc ha hb hG hS
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩
  · obtain ⟨L₂, hg, hm⟩ := h5 enc Γ Λ Ψ Δ A h1' h2' ha hG hS
    exact ⟨L₂, hg.mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), hm⟩

end Papers.arxiv_2505_20069
