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

public import Papers.arxiv_2505_20069.DRRSDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase 1 of Lemma 8 (`mainlncs.tex:1588–1597`): Eliminating Case-3 `D^{rrs}` Variables

This module proves `drrs_elim_group3`, replacing all symmetric Case-3 `D^{rrs}`-independent
variables (`x ∈ G3pos ∪ G3neg`) by fresh copies `x'` with `D_{x'} = D_x \ {u}` via
`x^{¬u} ∨ x^u` (for `G3pos`) and `x^{¬u} ∧ x^u` (for `G3neg`).

## Main definitions

- `Papers.arxiv_2505_20069.drrsGroup3Pos`, `Papers.arxiv_2505_20069.drrsGroup3Neg`.

## Main results

- `Papers.arxiv_2505_20069.drrs_elim_group3`: Phase 1 of repaired Lemma 8.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 4. Propositional Combinators and Phase 1 of Lemma 8 (`drrs_elim_group3`) -/

private theorem sch_or_def_pos_intro :
    IsTautology (Proposition.imp
      (.imp (.and (Proposition.neg (.atom (0 : Fin 4))) Proposition.verum)
        (propIff (.atom 1) (.and (.atom 2) Proposition.verum)))
      (.imp
        (.imp (.and (.atom 0) Proposition.verum)
          (propIff (.atom 3) (.and (.atom 2) Proposition.verum)))
        (.imp (.atom 2) (.or (.atom 1) (.or (.atom 3) .falsum))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_or_bool,
    eval_propIff, Proposition.eval_atom_bool, Proposition.eval_falsum_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_and_def_neg_intro :
    IsTautology (Proposition.imp
      (.imp (.and (Proposition.neg (.atom (0 : Fin 4))) Proposition.verum)
        (propIff (.atom 1) (.and (.atom 2) Proposition.verum)))
      (.imp
        (.imp (.and (.atom 0) Proposition.verum)
          (propIff (.atom 3) (.and (.atom 2) Proposition.verum)))
        (.imp (Proposition.neg (.atom 2))
          (Proposition.neg (.and (.atom 1) (.and (.atom 3) Proposition.verum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_verum_or_def_pos :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 4)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (.imp (.atom 3) (.or (.atom 1) (.or (.atom 2) .falsum)))
        (.imp (.atom 3) (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, eval_propIff,
    Proposition.eval_atom_bool, Proposition.eval_falsum_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_verum_or_def_neg :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (Proposition.neg (.atom 1))
        (.imp (Proposition.neg (.atom 2)) (Proposition.neg (.atom 0))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, eval_propIff,
    Proposition.eval_atom_bool, Proposition.eval_falsum_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_verum_and_def_neg :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 4)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.imp (.imp (Proposition.neg (.atom 3))
          (Proposition.neg (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
        (.imp (Proposition.neg (.atom 3)) (Proposition.neg (.atom 0))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_verum_and_def_pos :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.imp (.atom 1) (.imp (.atom 2) (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_lit_imp_pos :
    IsTautology (Proposition.imp
      (.imp (.and (.atom (0 : Fin 3)) Proposition.verum)
        (propIff (.atom 1) (.and (.atom 2) Proposition.verum)))
      (.imp (.atom 0) (.imp (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_cond_lit_imp_neg :
    IsTautology (Proposition.imp
      (.imp (.and (.atom (0 : Fin 3)) Proposition.verum)
        (propIff (.atom 1) (.and (.atom 2) Proposition.verum)))
      (.imp (.atom 0) (.imp (Proposition.neg (.atom 2)) (Proposition.neg (.atom 1))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_cond_map_head :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 4)) (.atom 3))
      (.imp (.imp (.atom 1) (.imp (.atom 0) (.atom 2)))
        (.imp (.atom 1) (.or (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_combine_two_clauses :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 4)) (.atom 3))
      (.imp (.or (.atom 1) (.atom 3))
        (.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
          (.or (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

/-- Case-3 positive group: `x ∈ L_u ∧ x ∈ L_{¬u} ∧ ¬x ∉ L_u ∧ ¬x ∉ L_{¬u}`. -/
@[expose] def drrsGroup3Pos [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V) (φ : CNF V)
    (u : V) : Finset V :=
  let S := depExistVarsIn pfx Eact u
  let Lu := drrsLitSet φ S (u, true)
  let Lnu := drrsLitSet φ S (u, false)
  S.filter (fun x => (x, true) ∈ Lu ∧ (x, true) ∈ Lnu ∧ (x, false) ∉ Lu ∧ (x, false) ∉ Lnu)

/-- Case-3 negative group: `¬x ∈ L_u ∧ ¬x ∈ L_{¬u} ∧ x ∉ L_u ∧ x ∉ L_{¬u}`. -/
@[expose] def drrsGroup3Neg [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V) (φ : CNF V)
    (u : V) : Finset V :=
  let S := depExistVarsIn pfx Eact u
  let Lu := drrsLitSet φ S (u, true)
  let Lnu := drrsLitSet φ S (u, false)
  S.filter (fun x => (x, false) ∈ Lu ∧ (x, false) ∈ Lnu ∧ (x, true) ∉ Lu ∧ (x, true) ∉ Lnu)

/-- Phase 1a helper: allocate `(nuVar x, uVar x, primeVar x)` and derive the 4 defining
implications for every `x` in a duplicate-free list `xs ⊆ G3 = G3p ∪ G3n`. -/
private theorem drrs_group3_alloc :
    ∃ kAlloc BAlloc : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {u : ℕ} (Eact : Finset ℕ) (xs : List ℕ),
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      Eact ⊆ pfx1.existVars →
      u ∈ pfx1.univVars →
      xs.Nodup →
      let G3p := drrsGroup3Pos pfx1 Eact φ u
      let G3n := drrsGroup3Neg pfx1 Eact φ u
      let G3 := G3p ∪ G3n
      (∀ x ∈ xs, x ∈ G3) →
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ)) (nuVar uVar primeVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂ (xs.length * kAlloc) BAlloc ∧
        pfx2.univVars = pfx1.univVars ∧
        (∀ x ∈ xs, primeVar x ∉ pfx1.allVars ∧ primeVar x ∈ pfx2.existVars ∧
          nuVar x ∈ pfx2.existVars ∧ uVar x ∈ pfx2.existVars ∧
          pfx2.deps (nuVar x) = pfx1.deps x \ {u} ∧
          pfx2.deps (uVar x) = pfx1.deps x \ {u} ∧
          pfx2.deps (primeVar x) = pfx1.deps x \ {u} ∧
          (x ∈ G3p →
            Proposition.imp (.atom x) (.atom (primeVar x)) ∈ L₂ ∧
            Proposition.imp (Proposition.neg (.atom u))
              (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom (nuVar x)))) ∈ L₂ ∧
            Proposition.imp (.atom u)
              (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom (uVar x)))) ∈ L₂ ∧
            Proposition.imp (Proposition.neg (.atom (nuVar x)))
              (.imp (Proposition.neg (.atom (uVar x))) (Proposition.neg (.atom (primeVar x))))
              ∈ L₂) ∧
          (x ∈ G3n →
            Proposition.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom (primeVar x)))
              ∈ L₂ ∧
            Proposition.imp (Proposition.neg (.atom u))
              (.imp (.atom x) (.atom (nuVar x))) ∈ L₂ ∧
            Proposition.imp (.atom u)
              (.imp (.atom x) (.atom (uVar x))) ∈ L₂ ∧
            Proposition.imp (.atom (nuVar x))
              (.imp (.atom (uVar x)) (.atom (primeVar x))) ∈ L₂)) ∧
        (∀ x ∈ xs, ∀ y ∈ xs, primeVar x = primeVar y → x = y) := by
  obtain ⟨nOP, BOP, hOP⟩ := frege_taut4 _ sch_or_def_pos_intro
  obtain ⟨nAN, BAN, hAN⟩ := frege_taut4 _ sch_and_def_neg_intro
  obtain ⟨nVOP, BVOP, hVOP⟩ := frege_taut4 _ sch_verum_or_def_pos
  obtain ⟨nVON, BVON, hVON⟩ := frege_taut3 _ sch_verum_or_def_neg
  obtain ⟨nVAN, BVAN, hVAN⟩ := frege_taut4 _ sch_verum_and_def_neg
  obtain ⟨nVAP, BVAP, hVAP⟩ := frege_taut3 _ sch_verum_and_def_pos
  obtain ⟨nCP, BCP, hCP⟩ := frege_taut3 _ sch_cond_lit_imp_pos
  obtain ⟨nCN, BCN, hCN⟩ := frege_taut3 _ sch_cond_lit_imp_neg
  let kAlloc := 2 * (nOP + nAN + nVOP + nVON + nVAN + nVAP + nCP + nCN) + 32
  let BAlloc := 64 * (BOP + BAN + BVOP + BVON + BVAN + BVAP + BCP + BCN + 16)
  refine ⟨kAlloc, BAlloc, fun {pfx0 pfx1 φ₀ L₁ φ u} Eact xs hφ₀ hL₁ hext0 hEact huU hnd => ?_⟩
  intro G3p G3n G3 hxs
  set S := depExistVarsIn pfx1 Eact u
  have hG3p_sub : G3p ⊆ S := Finset.filter_subset _ _
  have hG3n_sub : G3n ⊆ S := Finset.filter_subset _ _
  have hG3_sub : G3 ⊆ S := Finset.union_subset hG3p_sub hG3n_sub
  have hdisj_pn : Disjoint G3p G3n := by
    refine Finset.disjoint_left.2 fun x hxp hxn => ?_
    exact (Finset.mem_filter.1 hxp).2.2.2.1 (Finset.mem_filter.1 hxn).2.1
  induction xs with
  | nil =>
    exact ⟨pfx1, L₁, id, id, id, IndExtGrows.refl.mono (by simp) (Nat.zero_le _), rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons x rest ih =>
    obtain ⟨hx_not_rest, hnd_rest⟩ := List.nodup_cons.1 hnd
    obtain ⟨pfxR, LR, nuR, uR, pR, hgR, hUR, hinfoR, hinjR⟩ :=
      ih hnd_rest (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hxG3 : x ∈ G3 := hxs x List.mem_cons_self
    have hxS : x ∈ S := hG3_sub hxG3
    have hxE1 : x ∈ pfx1.existVars := hEact (Finset.mem_filter.1 hxS).1
    have hLRv : VarsInPrefix pfxR LR := hgR.varsInPrefix hL₁
    have hext0R : pfx0.Extends pfxR := hext0.trans hgR.1
    have huUR : u ∈ pfxR.univVars := hgR.1.1 huU
    have hxER : x ∈ pfxR.existVars := hgR.1.2.1 hxE1
    have hdxR : pfxR.deps x = pfx1.deps x := hgR.1.2.2 x hxE1
    -- Allocate `vnu` with `¬u → (vnu ↔ x)`.
    let vnu := pfxR.freshVar
    have hvnuU : vnu ∉ pfxR.univVars := pfxR.freshVar_not_mem_univ
    have hvnuE : vnu ∉ pfxR.existVars := pfxR.freshVar_not_mem_exist
    have hvnuAll : vnu ∉ pfxR.allVars := fun h => (Finset.mem_union.1 h).elim hvnuU hvnuE
    have hg1 := IndExtGrows.addIndExtAnd (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxR) (L₁ := LR)
      (α := [(u, false)]) (v := vnu) (Y := [(x, true)]) hφ₀ hLRv hext0R hvnuAll
      (fun l hl => by rw [List.mem_singleton.1 hl]; exact huUR)
      (fun l hl => by rw [List.mem_singleton.1 hl]; exact Finset.mem_union_right _ hxER)
    set pfxA := pfxR.addExist vnu (indExtDepSet pfxR [(u, false)] [(x, true)]) hvnuU hvnuE
      (indExtDepSet_subset_univ _ _ _)
    set LA := indExtAndFormula [(u, false)] vnu [(x, true)] :: LR
    have hLAv : VarsInPrefix pfxA LA := hg1.varsInPrefix hLRv
    have hext0A : pfx0.Extends pfxA := hext0R.trans hg1.1
    have hvnu_deps : pfxA.deps vnu = pfx1.deps x \ {u} := by
      ext w
      simp [pfxA, indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps,
        pfxR.depSet_exist hxER, hdxR]
    -- Allocate `vu` with `u → (vu ↔ x)`.
    let vu := pfxA.freshVar
    have hvuU : vu ∉ pfxA.univVars := pfxA.freshVar_not_mem_univ
    have hvuE : vu ∉ pfxA.existVars := pfxA.freshVar_not_mem_exist
    have hvuAll : vu ∉ pfxA.allVars := fun h => (Finset.mem_union.1 h).elim hvuU hvuE
    have huUA : u ∈ pfxA.univVars := hg1.1.1 huUR
    have hxEA : x ∈ pfxA.existVars := hg1.1.2.1 hxER
    have hg2 := IndExtGrows.addIndExtAnd (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxA) (L₁ := LA)
      (α := [(u, true)]) (v := vu) (Y := [(x, true)]) hφ₀ hLAv hext0A hvuAll
      (fun l hl => by rw [List.mem_singleton.1 hl]; exact huUA)
      (fun l hl => by rw [List.mem_singleton.1 hl]; exact Finset.mem_union_right _ hxEA)
    set pfxB := pfxA.addExist vu (indExtDepSet pfxA [(u, true)] [(x, true)]) hvuU hvuE
      (indExtDepSet_subset_univ _ _ _)
    set LB := indExtAndFormula [(u, true)] vu [(x, true)] :: LA
    have hLBv : VarsInPrefix pfxB LB := hg2.varsInPrefix hLAv
    have hext0B : pfx0.Extends pfxB := hext0A.trans hg2.1
    have hdxA : pfxA.deps x = pfx1.deps x := (hg1.1.2.2 x hxER).trans hdxR
    have hvu_deps : pfxB.deps vu = pfx1.deps x \ {u} := by
      ext w
      simp [pfxB, indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps,
        pfxA.depSet_exist hxEA, hdxA]
    have hvnuEB : vnu ∈ pfxB.existVars := hg2.1.2.1 (Finset.mem_insert_self _ _)
    have hvuEB : vu ∈ pfxB.existVars := Finset.mem_insert_self _ _
    have hvnu_depsB : pfxB.deps vnu = pfx1.deps x \ {u} :=
      (hg2.1.2.2 vnu (Finset.mem_insert_self _ _)).trans hvnu_deps
    -- Allocate `vp` via `∨` (if `x ∈ G3p`) or `∧` (if `x ∈ G3n`).
    let vp := pfxB.freshVar
    have hvpU : vp ∉ pfxB.univVars := pfxB.freshVar_not_mem_univ
    have hvpE : vp ∉ pfxB.existVars := pfxB.freshVar_not_mem_exist
    have hvpAll : vp ∉ pfxB.allVars := fun h => (Finset.mem_union.1 h).elim hvpU hvpE
    have hvp_not1 : vp ∉ pfx1.allVars := fun h =>
      (Finset.mem_union.1 ((Finset.union_subset_union (hgR.1.trans (hg1.1.trans hg2.1)).1
        (hgR.1.trans (hg1.1.trans hg2.1)).2.1) h)).elim hvpU hvpE
    have hvp_notR : ∀ y ∈ rest, pR y ≠ vp := fun y hy hEq =>
      hvpE (hEq ▸ (hg1.1.trans hg2.1).2.1 (hinfoR y hy).2.1)
    have hY_all : ∀ l ∈ ([(vnu, true), (vu, true)] : List (Literal ℕ)), l.1 ∈ pfxB.allVars := by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_union_right _ hvnuEB
      · exact Finset.mem_union_right _ hvuEB
    have hvp_dep_eq : indExtDepSet pfxB [] [(vnu, true), (vu, true)] = pfx1.deps x \ {u} := by
      ext w
      simp only [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps, List.map_nil, List.toFinset_nil,
        Finset.sdiff_empty, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨l, rfl | rfl, hw⟩
        · rwa [pfxB.depSet_exist hvnuEB, hvnu_depsB] at hw
        · rwa [pfxB.depSet_exist hvuEB, hvu_deps] at hw
      · intro hw
        exact ⟨(vnu, true), Or.inl rfl, by rwa [pfxB.depSet_exist hvnuEB, hvnu_depsB]⟩
    have hdef_nu_in : indExtAndFormula [(u, false)] vnu [(x, true)] ∈ LB :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have hdef_u_in : indExtAndFormula [(u, true)] vu [(x, true)] ∈ LB := List.mem_cons_self
    have hdef_nu_eq : indExtAndFormula [(u, false)] vnu [(x, true)] =
        .imp (.and (Proposition.neg (.atom u)) Proposition.verum)
          (propIff (.atom vnu) (.and (.atom x) Proposition.verum)) := by
      simp [indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_false, litToProp_true]
    have hdef_u_eq : indExtAndFormula [(u, true)] vu [(x, true)] =
        .imp (.and (.atom u) Proposition.verum)
          (propIff (.atom vu) (.and (.atom x) Proposition.verum)) := by
      simp [indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]
    have hnu_v : vnu ∈ pfxB.allVars := Finset.mem_union_right _ hvnuEB
    have hvu_v : vu ∈ pfxB.allVars := Finset.mem_union_right _ hvuEB
    have hx_v : x ∈ pfxB.allVars := Finset.mem_union_right _ ((hg1.1.trans hg2.1).2.1 hxER)
    have hu_v : u ∈ pfxB.allVars := Finset.mem_union_left _ ((hg1.1.trans hg2.1).1 huUR)
    have hsz1 : propSize (indExtAndFormula [(u, false)] vnu [(x, true)]) ≤ 40 := by
      have := propSize_indExtAndFormula_le [(u, false)] vnu [(x, true)]
      simp only [List.length_cons, List.length_nil] at this; omega
    have hsz2 : propSize (indExtAndFormula [(u, true)] vu [(x, true)]) ≤ 40 := by
      have := propSize_indExtAndFormula_le [(u, true)] vu [(x, true)]
      simp only [List.length_cons, List.length_nil] at this; omega
    have hmax3 : max 3 (max 1 1) = 3 := rfl
    have hmax1 : max 1 (max 1 1) = 1 := rfl
    by_cases hxp : x ∈ G3p
    · have hg3 := IndExtGrows.addIndExtOr (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxB) (L₁ := LB)
        (α := []) (v := vp) (Y := [(vnu, true), (vu, true)]) hφ₀ hLBv hext0B hvpAll
        (by simp) hY_all
      set pfxC := pfxB.addExist vp (indExtDepSet pfxB [] [(vnu, true), (vu, true)]) hvpU hvpE
        (indExtDepSet_subset_univ _ _ _)
      set LC := indExtOrFormula [] vp [(vnu, true), (vu, true)] :: LB
      have hLCv : VarsInPrefix pfxC LC := hg3.varsInPrefix hLBv
      have hvp_v : vp ∈ pfxC.allVars := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hvp_def_eq : indExtOrFormula [] vp [(vnu, true), (vu, true)] =
          .imp Proposition.verum (propIff (.atom vp) (.or (.atom vnu) (.or (.atom vu) .falsum))) :=
        by simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]
      have hsz3 : propSize (indExtOrFormula [] vp [(vnu, true), (vu, true)]) ≤ 40 := by
        have := propSize_indExtOrFormula_le [] vp [(vnu, true), (vu, true)]
        simp only [List.length_cons, List.length_nil] at this; omega
      have hFB1 : FregeBounded LC (.imp (.atom x) (.atom vp)) (nOP + nVOP + 7)
          (max (max BOP BVOP) 64) := by
        have h1 := hOP LC (.atom u) (.atom vnu) (.atom x) (.atom vu)
        change FregeBounded LC (.imp
          (.imp (.and (Proposition.neg (.atom u)) Proposition.verum)
            (propIff (.atom vnu) (.and (.atom x) Proposition.verum)))
          (.imp (.imp (.and (.atom u) Proposition.verum)
              (propIff (.atom vu) (.and (.atom x) Proposition.verum)))
            (.imp (.atom x) (.or (.atom vnu) (.or (.atom vu) .falsum))))) _ _ at h1
        rw [← hdef_nu_eq, ← hdef_u_eq] at h1
        have h1m := (h1.mp (FregeBounded.hyp (List.mem_cons_of_mem _ hdef_nu_in))).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ hdef_u_in))
        have h2 := hVOP LC (.atom vp) (.atom vnu) (.atom vu) (.atom x)
        change FregeBounded LC (.imp
          (.imp Proposition.verum
            (propIff (.atom vp) (.or (.atom vnu) (.or (.atom vu) .falsum))))
          (.imp (.imp (.atom x) (.or (.atom vnu) (.or (.atom vu) .falsum)))
            (.imp (.atom x) (.atom vp)))) _ _ at h2
        rw [← hvp_def_eq] at h2
        refine ((h2.mp (FregeBounded.hyp List.mem_cons_self)).mp h1m).mono (fun _ h => h)
          (by omega) ?_
        simp only [propSize_atom, propSize_imp, propSize_or, propSize_falsum, max_self, one_mul,
          Nat.reduceAdd]
        omega
      have hFB2 : FregeBounded LC (.imp (Proposition.neg (.atom u))
          (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom vnu))))
          (nCN + 2) (max (3 * BCN) 64) := by
        have h := hCN LC (Proposition.neg (.atom u)) (.atom vnu) (.atom x)
        change FregeBounded LC (.imp
          (.imp (.and (Proposition.neg (.atom u)) Proposition.verum)
            (propIff (.atom vnu) (.and (.atom x) Proposition.verum)))
          (.imp (Proposition.neg (.atom u))
            (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom vnu))))) _ _ at h
        rw [← hdef_nu_eq] at h
        refine (h.mp (FregeBounded.hyp (List.mem_cons_of_mem _ hdef_nu_in))).mono (fun _ h' => h')
          (by omega) ?_
        simp only [propSize_atom, propSize_imp, propSize_bot, Nat.reduceAdd, hmax3]
        omega
      have hFB3 : FregeBounded LC (.imp (.atom u)
          (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom vu))))
          (nCN + 2) (max (3 * BCN) 64) := by
        have h := hCN LC (.atom u) (.atom vu) (.atom x)
        change FregeBounded LC (.imp
          (.imp (.and (.atom u) Proposition.verum)
            (propIff (.atom vu) (.and (.atom x) Proposition.verum)))
          (.imp (.atom u)
            (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom vu))))) _ _ at h
        rw [← hdef_u_eq] at h
        refine (h.mp (FregeBounded.hyp (List.mem_cons_of_mem _ hdef_u_in))).mono (fun _ h' => h')
          (by omega) ?_
        simp only [propSize_atom, propSize_imp, propSize_bot, Nat.reduceAdd, hmax1, one_mul]
        omega
      have hFB4 : FregeBounded LC (.imp (Proposition.neg (.atom vnu))
          (.imp (Proposition.neg (.atom vu)) (Proposition.neg (.atom vp))))
          (nVON + 2) (max (3 * BVON) 64) := by
        have h := hVON LC (.atom vp) (.atom vnu) (.atom vu)
        change FregeBounded LC (.imp
          (.imp Proposition.verum
            (propIff (.atom vp) (.or (.atom vnu) (.or (.atom vu) .falsum))))
          (.imp (Proposition.neg (.atom vnu))
            (.imp (Proposition.neg (.atom vu)) (Proposition.neg (.atom vp))))) _ _ at h
        rw [← hvp_def_eq] at h
        refine (h.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h' => h') (by omega) ?_
        simp only [propSize_atom, propSize_imp, propSize_bot, Nat.reduceAdd, hmax1, one_mul]
        omega
      have hAllC : pfxB.allVars ⊆ pfxC.allVars := Finset.union_subset_union hg3.1.1 hg3.1.2.1
      obtain ⟨LD1, hgd1, hm1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := LC) (fun _ h => h) hLCv
        (by intro w hw; simp only [propVars_imp, propVars_atom, Finset.mem_union,
              Finset.mem_singleton] at hw
            exact hw.elim (fun h => h ▸ hAllC hx_v) (fun h => h ▸ hvp_v)) hFB1
      obtain ⟨LD2, hgd2, hm2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := LD1) (fun _ h => hgd1.subset h) hLCv
        (by intro w hw; simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact hAllC hu_v
            · exact hAllC hx_v
            · exact hAllC hnu_v) hFB2
      obtain ⟨LD3, hgd3, hm3⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := LD2) (fun _ h => hgd2.subset (hgd1.subset h)) hLCv
        (by intro w hw; simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact hAllC hu_v
            · exact hAllC hx_v
            · exact hAllC hvu_v) hFB3
      obtain ⟨LD4, hgd4, hm4⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := LD3) (fun _ h => hgd3.subset (hgd2.subset (hgd1.subset h))) hLCv
        (by intro w hw; simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact hAllC hnu_v
            · exact hAllC hvu_v
            · exact hvp_v) hFB4
      have hgStep := (((hg1.trans hg2).trans hg3).trans ((hgd1.trans hgd2).trans (hgd3.trans hgd4)))
      refine ⟨pfxC, LD4, Function.update nuR x vnu, Function.update uR x vu,
        Function.update pR x vp, (hgR.trans hgStep).mono ?_ ?_,
        by simp [pfxC, pfxB, pfxA, hUR], ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; dsimp only [kAlloc]; omega
      · simp only [List.length_cons, List.length_nil]
        repeat' apply max_le
        all_goals (dsimp only [BAlloc]; omega)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · simp only [Function.update_self]
          refine ⟨hvp_not1, Finset.mem_insert_self _ _, hg3.1.2.1 hvnuEB, hg3.1.2.1 hvuEB,
            (hg3.1.2.2 vnu hvnuEB).trans hvnu_depsB, (hg3.1.2.2 vu hvuEB).trans hvu_deps,
            by simp [pfxC, hvp_dep_eq],
            fun _ => ⟨hgd4.subset (hgd3.subset (hgd2.subset hm1)),
              hgd4.subset (hgd3.subset hm2), hgd4.subset hm3, hm4⟩,
            fun hxn => absurd hxn (Finset.disjoint_left.1 hdisj_pn hxp)⟩
        · have hne : y ≠ x := fun h => hx_not_rest (h ▸ hy')
          simp only [Function.update_of_ne hne]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hinfoR y hy'
          have hextRC : pfxR.Extends pfxC := (hg1.1.trans hg2.1).trans hg3.1
          have hsubRC : ∀ δ ∈ LR, δ ∈ LD4 := fun δ hδ => hgStep.subset hδ
          refine ⟨h1, hextRC.2.1 h2, hextRC.2.1 h3, hextRC.2.1 h4,
            (hextRC.2.2 _ h3).trans h5, (hextRC.2.2 _ h4).trans h6, (hextRC.2.2 _ h2).trans h7,
            fun hyp => ⟨hsubRC _ (h8 hyp).1, hsubRC _ (h8 hyp).2.1, hsubRC _ (h8 hyp).2.2.1,
              hsubRC _ (h8 hyp).2.2.2⟩,
            fun hyn => ⟨hsubRC _ (h9 hyn).1, hsubRC _ (h9 hyn).2.1, hsubRC _ (h9 hyn).2.2.1,
              hsubRC _ (h9 hyn).2.2.2⟩⟩
      · intro a ha b hb hEq
        rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
        · rfl
        · have hne : b ≠ a := fun h => hx_not_rest (h ▸ hb')
          simp only [Function.update_self, Function.update_of_ne hne] at hEq
          exact absurd hEq.symm (hvp_notR b hb')
        · have hne : a ≠ b := fun h => hx_not_rest (h ▸ ha')
          simp only [Function.update_self, Function.update_of_ne hne] at hEq
          exact absurd hEq (hvp_notR a ha')
        · have hnea : a ≠ x := fun h => hx_not_rest (h ▸ ha')
          have hneb : b ≠ x := fun h => hx_not_rest (h ▸ hb')
          simp only [Function.update_of_ne hnea, Function.update_of_ne hneb] at hEq
          exact hinjR a ha' b hb' hEq
    · -- Symmetric case: `x ∈ G3n`.
      have hxn : x ∈ G3n := (Finset.mem_union.1 hxG3).resolve_left hxp
      have hg3 := IndExtGrows.addIndExtAnd (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxB) (L₁ := LB)
        (α := []) (v := vp) (Y := [(vnu, true), (vu, true)]) hφ₀ hLBv hext0B hvpAll
        (by simp) hY_all
      set pfxC := pfxB.addExist vp (indExtDepSet pfxB [] [(vnu, true), (vu, true)]) hvpU hvpE
        (indExtDepSet_subset_univ _ _ _)
      set LC := indExtAndFormula [] vp [(vnu, true), (vu, true)] :: LB
      have hLCv : VarsInPrefix pfxC LC := hg3.varsInPrefix hLBv
      have hvp_v : vp ∈ pfxC.allVars := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hvp_def_eq : indExtAndFormula [] vp [(vnu, true), (vu, true)] =
          .imp Proposition.verum
            (propIff (.atom vp) (.and (.atom vnu) (.and (.atom vu) Proposition.verum))) := by
        simp [indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]
      have hsz3 : propSize (indExtAndFormula [] vp [(vnu, true), (vu, true)]) ≤ 40 := by
        have := propSize_indExtAndFormula_le [] vp [(vnu, true), (vu, true)]
        simp only [List.length_cons, List.length_nil] at this; omega
      have hFB1 : FregeBounded LC (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom vp)))
          (nAN + nVAN + 7) (max (max BAN BVAN) 64) := by
        have h1 := hAN LC (.atom u) (.atom vnu) (.atom x) (.atom vu)
        change FregeBounded LC (.imp
          (.imp (.and (Proposition.neg (.atom u)) Proposition.verum)
            (propIff (.atom vnu) (.and (.atom x) Proposition.verum)))
          (.imp (.imp (.and (.atom u) Proposition.verum)
              (propIff (.atom vu) (.and (.atom x) Proposition.verum)))
            (.imp (Proposition.neg (.atom x))
              (Proposition.neg (.and (.atom vnu) (.and (.atom vu) Proposition.verum)))))) _ _
          at h1
        rw [← hdef_nu_eq, ← hdef_u_eq] at h1
        have h1m := (h1.mp (FregeBounded.hyp (List.mem_cons_of_mem _ hdef_nu_in))).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ hdef_u_in))
        have h2 := hVAN LC (.atom vp) (.atom vnu) (.atom vu) (.atom x)
        change FregeBounded LC (.imp
          (.imp Proposition.verum
            (propIff (.atom vp) (.and (.atom vnu) (.and (.atom vu) Proposition.verum))))
          (.imp (.imp (Proposition.neg (.atom x))
              (Proposition.neg (.and (.atom vnu) (.and (.atom vu) Proposition.verum))))
            (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom vp))))) _ _ at h2
        rw [← hvp_def_eq] at h2
        refine ((h2.mp (FregeBounded.hyp List.mem_cons_self)).mp h1m).mono (fun _ h => h)
          (by omega) ?_
        simp only [propSize_atom, propSize_imp, propSize_and, propSize_bot, Proposition.verum,
          max_self, one_mul, Nat.reduceAdd]
        omega
      have hFB2 : FregeBounded LC (.imp (Proposition.neg (.atom u)) (.imp (.atom x) (.atom vnu)))
          (nCP + 2) (max (3 * BCP) 64) := by
        have h := hCP LC (Proposition.neg (.atom u)) (.atom vnu) (.atom x)
        change FregeBounded LC (.imp
          (.imp (.and (Proposition.neg (.atom u)) Proposition.verum)
            (propIff (.atom vnu) (.and (.atom x) Proposition.verum)))
          (.imp (Proposition.neg (.atom u)) (.imp (.atom x) (.atom vnu)))) _ _ at h
        rw [← hdef_nu_eq] at h
        refine (h.mp (FregeBounded.hyp (List.mem_cons_of_mem _ hdef_nu_in))).mono (fun _ h' => h')
          (by omega) ?_
        simp only [propSize_atom, propSize_imp, propSize_bot, Nat.reduceAdd, hmax3]
        omega
      have hFB3 : FregeBounded LC (.imp (.atom u) (.imp (.atom x) (.atom vu)))
          (nCP + 2) (max (3 * BCP) 64) := by
        have h := hCP LC (.atom u) (.atom vu) (.atom x)
        change FregeBounded LC (.imp
          (.imp (.and (.atom u) Proposition.verum)
            (propIff (.atom vu) (.and (.atom x) Proposition.verum)))
          (.imp (.atom u) (.imp (.atom x) (.atom vu)))) _ _ at h
        rw [← hdef_u_eq] at h
        refine (h.mp (FregeBounded.hyp (List.mem_cons_of_mem _ hdef_u_in))).mono (fun _ h' => h')
          (by omega) ?_
        simp only [propSize_atom, propSize_imp, Nat.reduceAdd, hmax1, one_mul]
        omega
      have hFB4 : FregeBounded LC (.imp (.atom vnu) (.imp (.atom vu) (.atom vp)))
          (nVAP + 2) (max (3 * BVAP) 64) := by
        have h := hVAP LC (.atom vp) (.atom vnu) (.atom vu)
        change FregeBounded LC (.imp
          (.imp Proposition.verum
            (propIff (.atom vp) (.and (.atom vnu) (.and (.atom vu) Proposition.verum))))
          (.imp (.atom vnu) (.imp (.atom vu) (.atom vp)))) _ _ at h
        rw [← hvp_def_eq] at h
        refine (h.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h' => h') (by omega) ?_
        simp only [propSize_atom, propSize_imp, Nat.reduceAdd, hmax1, one_mul]
        omega
      have hAllC : pfxB.allVars ⊆ pfxC.allVars := Finset.union_subset_union hg3.1.1 hg3.1.2.1
      obtain ⟨LD1, hgd1, hm1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := LC) (fun _ h => h) hLCv
        (by intro w hw; simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
            exact hw.elim (fun h => h ▸ hAllC hx_v) (fun h => h ▸ hvp_v)) hFB1
      obtain ⟨LD2, hgd2, hm2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := LD1) (fun _ h => hgd1.subset h) hLCv
        (by intro w hw; simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact hAllC hu_v
            · exact hAllC hx_v
            · exact hAllC hnu_v) hFB2
      obtain ⟨LD3, hgd3, hm3⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := LD2) (fun _ h => hgd2.subset (hgd1.subset h)) hLCv
        (by intro w hw; simp only [propVars_imp, propVars_atom, Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact hAllC hu_v
            · exact hAllC hx_v
            · exact hAllC hvu_v) hFB3
      obtain ⟨LD4, hgd4, hm4⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfxC) (L₁ := LD3) (fun _ h => hgd3.subset (hgd2.subset (hgd1.subset h))) hLCv
        (by intro w hw; simp only [propVars_imp, propVars_atom, Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact hAllC hnu_v
            · exact hAllC hvu_v
            · exact hvp_v) hFB4
      have hgStep := (((hg1.trans hg2).trans hg3).trans ((hgd1.trans hgd2).trans (hgd3.trans hgd4)))
      refine ⟨pfxC, LD4, Function.update nuR x vnu, Function.update uR x vu,
        Function.update pR x vp, (hgR.trans hgStep).mono ?_ ?_,
        by simp [pfxC, pfxB, pfxA, hUR], ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; dsimp only [kAlloc]; omega
      · simp only [List.length_cons, List.length_nil]
        repeat' apply max_le
        all_goals (dsimp only [BAlloc]; omega)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · simp only [Function.update_self]
          refine ⟨hvp_not1, Finset.mem_insert_self _ _, hg3.1.2.1 hvnuEB, hg3.1.2.1 hvuEB,
            (hg3.1.2.2 vnu hvnuEB).trans hvnu_depsB, (hg3.1.2.2 vu hvuEB).trans hvu_deps,
            by simp [pfxC, hvp_dep_eq],
            fun hyp => absurd hyp hxp,
            fun _ => ⟨hgd4.subset (hgd3.subset (hgd2.subset hm1)),
              hgd4.subset (hgd3.subset hm2), hgd4.subset hm3, hm4⟩⟩
        · have hne : y ≠ x := fun h => hx_not_rest (h ▸ hy')
          simp only [Function.update_of_ne hne]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hinfoR y hy'
          have hextRC : pfxR.Extends pfxC := (hg1.1.trans hg2.1).trans hg3.1
          have hsubRC : ∀ δ ∈ LR, δ ∈ LD4 := fun δ hδ => hgStep.subset hδ
          refine ⟨h1, hextRC.2.1 h2, hextRC.2.1 h3, hextRC.2.1 h4,
            (hextRC.2.2 _ h3).trans h5, (hextRC.2.2 _ h4).trans h6, (hextRC.2.2 _ h2).trans h7,
            fun hyp => ⟨hsubRC _ (h8 hyp).1, hsubRC _ (h8 hyp).2.1, hsubRC _ (h8 hyp).2.2.1,
              hsubRC _ (h8 hyp).2.2.2⟩,
            fun hyn => ⟨hsubRC _ (h9 hyn).1, hsubRC _ (h9 hyn).2.1, hsubRC _ (h9 hyn).2.2.1,
              hsubRC _ (h9 hyn).2.2.2⟩⟩
      · intro a ha b hb hEq
        rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
        · rfl
        · have hne : b ≠ a := fun h => hx_not_rest (h ▸ hb')
          simp only [Function.update_self, Function.update_of_ne hne] at hEq
          exact absurd hEq.symm (hvp_notR b hb')
        · have hne : a ≠ b := fun h => hx_not_rest (h ▸ ha')
          simp only [Function.update_self, Function.update_of_ne hne] at hEq
          exact absurd hEq (hvp_notR a ha')
        · have hnea : a ≠ x := fun h => hx_not_rest (h ▸ ha')
          have hneb : b ≠ x := fun h => hx_not_rest (h ▸ hb')
          simp only [Function.update_of_ne hnea, Function.update_of_ne hneb] at hEq
          exact hinjR a ha' b hb' hEq

/-- Phase 1 of Lemma 8 (`mainlncs.tex:1588–1597`): replace every `x ∈ G3 = G3pos ∪ G3neg` with
a fresh pairwise-distinct variable `primeVar x` having `deps (primeVar x) = deps x \ {u}` (defined
via `x^{¬u} ∨ x^u` for `G3pos` and `x^{¬u} ∧ x^u` for `G3neg`) and derive every clause of
`φ.map (substClauseVars f3)` in `O(M^3)` steps and `O(M)` max formula size. -/
theorem drrs_elim_group3 :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {u : ℕ} (Eact : Finset ℕ) (Ubound : ℕ),
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      Eact ⊆ pfx1.existVars →
      u ∈ pfx1.univVars →
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      let G3p := drrsGroup3Pos pfx1 Eact φ u
      let G3n := drrsGroup3Neg pfx1 Eact φ u
      let G3 := G3p ∪ G3n
      let M := cnfSize φ + Eact.card + Ubound + 1
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ)) (primeVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂ (k * M ^ 3) (B * M) ∧
        pfx2.univVars = pfx1.univVars ∧
        (∀ x ∈ G3, primeVar x ∉ pfx1.allVars ∧ primeVar x ∈ pfx2.existVars ∧
          pfx2.deps (primeVar x) = pfx1.deps x \ {u}) ∧
        (∀ x ∈ G3, ∀ y ∈ G3, primeVar x = primeVar y → x = y) ∧
        let f3 := fun v => if v ∈ G3 then primeVar v else v
        ∀ D ∈ φ, clauseToProp (substClauseVars f3 D) ∈ L₂ := by
  obtain ⟨kAlloc, BAlloc, hAlloc⟩ := drrs_group3_alloc
  obtain ⟨kRU, BRU, hRedU⟩ := mixedred_reduce_u_from_imp
  obtain ⟨kUS, BUS, hUS⟩ := frege_clause_subst
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨kCT, BCT, hCT⟩ := frege_clause_taut
  obtain ⟨nMH, BMH, hMH⟩ := frege_taut4 _ sch_or_cond_map_head
  obtain ⟨nCB, BCB, hCB⟩ := frege_taut4 _ sch_combine_two_clauses
  let kClause := 32 * (kRU + kUS + kCW + kCT + nMH + nCB + 16)
  let BClause := 64 * (BRU + BUS + BCW + BCT + BMH + BCB + 16)
  refine ⟨kAlloc + kClause + 8, BAlloc + BClause + 8,
    fun {pfx0 pfx1 φ₀ L₁ φ u} Eact Ubound hφ₀ hL₁ hext0 hEact huU hφL hφV hφE => ?_⟩
  intro G3p G3n G3 M
  set S := depExistVarsIn pfx1 Eact u
  set Lu := drrsLitSet φ S (u, true)
  set Lnu := drrsLitSet φ S (u, false)
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hG3p_sub : G3p ⊆ S := Finset.filter_subset _ _
  have hG3n_sub : G3n ⊆ S := Finset.filter_subset _ _
  have hG3_sub : G3 ⊆ S := Finset.union_subset hG3p_sub hG3n_sub
  have hS_sub_E : S ⊆ Eact := Finset.filter_subset _ _
  have hG3_card : G3.card ≤ M :=
    ((Finset.card_le_card (hG3_sub.trans hS_sub_E))).trans (by omega)
  have hφ_len : φ.length ≤ M := (length_le_cnfSize φ).trans (by omega)
  have hD_len : ∀ D ∈ φ, D.length ≤ M := fun D hD => (clause_length_le_cnfSize hD).trans (by omega)
  have hdisj_pn : Disjoint G3p G3n := by
    refine Finset.disjoint_left.2 fun x hxp hxn => ?_
    exact (Finset.mem_filter.1 hxp).2.2.2.1 (Finset.mem_filter.1 hxn).2.1
  obtain ⟨pfx2, L₂, nuVar, uVar, primeVar, hgA, hU2, hinfo, hinj⟩ :=
    hAlloc (φ := φ) Eact G3.toList hφ₀ hL₁ hext0 hEact huU G3.nodup_toList
      (fun _ h => Finset.mem_toList.1 h)
  have hinfoG3 : ∀ x ∈ G3, _ := fun x hx => hinfo x (Finset.mem_toList.2 hx)
  let f3 : ℕ → ℕ := fun v => if v ∈ G3 then primeVar v else v
  have hall12 : pfx1.allVars ⊆ pfx2.allVars := Finset.union_subset_union hgA.1.1 hgA.1.2.1
  have huU2 : u ∈ pfx2.univVars := hgA.1.1 huU
  have hL₂v : VarsInPrefix pfx2 L₂ := hgA.varsInPrefix hL₁
  -- Predicate for "hard" literals of `G3`: `(x, false)` for `x ∈ G3p`, `(x, true)` for `x ∈ G3n`.
  let isHard : Literal ℕ → Prop := fun l => (l.1 ∈ G3p ∧ l.2 = false) ∨ (l.1 ∈ G3n ∧ l.2 = true)
  -- Key resolution-path property of hard literals in a non-tautological clause `D ∈ φ`.
  have hfp_u := rpath_fixpoint φ (clausesWithLit φ (u, true)) S
  have hfp_nu := rpath_fixpoint φ (clausesWithLit φ (u, false)) S
  have hhard_prop : ∀ D ∈ φ, (∀ w, ¬ ((w, true) ∈ D ∧ (w, false) ∈ D)) →
      ∀ l₀ ∈ D, isHard l₀ →
        (u, true) ∉ D ∧ (u, false) ∉ D ∧
        ∀ r ∈ D, r ≠ l₀ → r.1 ∈ S → r.1 ∈ G3 ∧ ¬ isHard r := by
    intro D hDφ hnt l₀ hl₀D hh0
    have hl0S : l₀.1 ∈ S := by
      rcases hh0 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hG3p_sub h
      · exact hG3n_sub h
    have hl0_not_Lu : l₀ ∉ Lu := by
      rcases hh0 with ⟨hp, hb⟩ | ⟨hn, hb⟩
      · have := (Finset.mem_filter.1 hp).2.2.2.1
        rcases l₀ with ⟨v, b⟩; dsimp only at hb; subst hb; exact this
      · have := (Finset.mem_filter.1 hn).2.2.2.1
        rcases l₀ with ⟨v, b⟩; dsimp only at hb; subst hb; exact this
    have hl0_not_Lnu : l₀ ∉ Lnu := by
      rcases hh0 with ⟨hp, hb⟩ | ⟨hn, hb⟩
      · have := (Finset.mem_filter.1 hp).2.2.2.2
        rcases l₀ with ⟨v, b⟩; dsimp only at hb; subst hb; exact this
      · have := (Finset.mem_filter.1 hn).2.2.2.2
        rcases l₀ with ⟨v, b⟩; dsimp only at hb; subst hb; exact this
    have hl0n_Lu : l₀.negate ∈ Lu := by
      rcases hh0 with ⟨hp, hb⟩ | ⟨hn, hb⟩
      · have := (Finset.mem_filter.1 hp).2.1
        rcases l₀ with ⟨v, b⟩; dsimp only at hb; subst hb; simpa [Std.Sat.Literal.negate] using this
      · have := (Finset.mem_filter.1 hn).2.1
        rcases l₀ with ⟨v, b⟩; dsimp only at hb; subst hb; simpa [Std.Sat.Literal.negate] using this
    have hl0n_Lnu : l₀.negate ∈ Lnu := by
      rcases hh0 with ⟨hp, hb⟩ | ⟨hn, hb⟩
      · have := (Finset.mem_filter.1 hp).2.2.1
        rcases l₀ with ⟨v, b⟩; dsimp only at hb; subst hb; simpa [Std.Sat.Literal.negate] using this
      · have := (Finset.mem_filter.1 hn).2.2.1
        rcases l₀ with ⟨v, b⟩; dsimp only at hb; subst hb; simpa [Std.Sat.Literal.negate] using this
    refine ⟨fun huD => hl0_not_Lu (hfp_u.2.1 D (List.mem_filter.2 ⟨hDφ, decide_eq_true huD⟩)
        l₀ hl₀D hl0S),
      fun hnuD => hl0_not_Lnu (hfp_nu.2.1 D (List.mem_filter.2 ⟨hDφ, decide_eq_true hnuD⟩)
        l₀ hl₀D hl0S), fun r hrD hrne hrS => ?_⟩
    have hl0_eq_nn : l₀.negate.negate = l₀ := by cases l₀; simp [Std.Sat.Literal.negate]
    have hr_Lu : r ∈ Lu :=
      (hfp_u.2.2.1 l₀.negate hl0n_Lu D hDφ (by rwa [hl0_eq_nn])).2 r hrD (by rwa [hl0_eq_nn]) hrS
    have hr_Lnu : r ∈ Lnu :=
      (hfp_nu.2.2.1 l₀.negate hl0n_Lnu D hDφ (by rwa [hl0_eq_nn])).2 r hrD (by rwa [hl0_eq_nn]) hrS
    have hrn_eq_nn : r.negate.negate = r := by cases r; simp [Std.Sat.Literal.negate]
    have hrn_not_Lu : r.negate ∉ Lu := fun h =>
      hl0_not_Lu ((hfp_u.2.2.1 r.negate h D hDφ (by rwa [hrn_eq_nn])).2 l₀ hl₀D
        (by rw [hrn_eq_nn]; exact hrne.symm) hl0S)
    have hrn_not_Lnu : r.negate ∉ Lnu := fun h =>
      hl0_not_Lnu ((hfp_nu.2.2.1 r.negate h D hDφ (by rwa [hrn_eq_nn])).2 l₀ hl₀D
        (by rw [hrn_eq_nn]; exact hrne.symm) hl0S)
    rcases r with ⟨rv, rb⟩; cases rb
    · have hrvn : rv ∈ G3n := Finset.mem_filter.2 ⟨hrS, hr_Lu, hr_Lnu,
        by simpa [Std.Sat.Literal.negate] using hrn_not_Lu,
        by simpa [Std.Sat.Literal.negate] using hrn_not_Lnu⟩
      refine ⟨Finset.mem_union_right _ hrvn, fun hh => ?_⟩
      rcases hh with ⟨hp, _⟩ | ⟨_, htrue⟩
      · exact Finset.disjoint_left.1 hdisj_pn hp hrvn
      · exact Bool.noConfusion htrue
    · have hrvp : rv ∈ G3p := Finset.mem_filter.2 ⟨hrS, hr_Lu, hr_Lnu,
        by simpa [Std.Sat.Literal.negate] using hrn_not_Lu,
        by simpa [Std.Sat.Literal.negate] using hrn_not_Lnu⟩
      refine ⟨Finset.mem_union_left _ hrvp, fun hh => ?_⟩
      rcases hh with ⟨_, hfalse⟩ | ⟨hn, _⟩
      · exact Bool.noConfusion hfalse
      · exact Finset.disjoint_left.1 hdisj_pn hrvp hn
  -- Step 2: derive `clauseToProp (substClauseVars f3 D)` for each `D ∈ φ`.
  have hf3_vars : ∀ D ∈ φ, propVars (clauseToProp (substClauseVars f3 D)) ⊆ pfx2.allVars := by
    intro D hD w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    by_cases hlG : l.1 ∈ G3
    · simp only [f3, hlG, ↓reduceIte]; exact Finset.mem_union_right _ (hinfoG3 l.1 hlG).2.1
    · simp only [f3, hlG, ↓reduceIte]; exact hall12 (hφV D hD l hl)
  have hnonhard_imp : ∀ (l : Literal ℕ), l.1 ∈ G3 → ¬ isHard l →
      Proposition.imp (litToProp l) (litToProp (primeVar l.1, l.2)) ∈ L₂ := by
    intro l hlG hnh
    rcases Finset.mem_union.1 hlG with hp | hn
    · rcases l with ⟨v, b⟩; cases b
      · exact absurd (Or.inl ⟨hp, rfl⟩) hnh
      · simpa only [litToProp_true] using ((hinfoG3 v hlG).2.2.2.2.2.2.2.1 hp).1
    · rcases l with ⟨v, b⟩; cases b
      · simpa only [litToProp_false] using ((hinfoG3 v hlG).2.2.2.2.2.2.2.2 hn).1
      · exact absurd (Or.inr ⟨hn, rfl⟩) hnh
  have hderive_D : ∀ (L : List (Proposition ℕ)),
      VarsInPrefix pfx2 L → (∀ δ ∈ L₂, δ ∈ L) →
      ∀ D ∈ φ,
      ∃ L', IndExtGrows pfx0 φ₀ pfx2 L pfx2 L' (kClause * M ^ 2) (BClause * M) ∧
        clauseToProp (substClauseVars f3 D) ∈ L' := by
    intro L hLv hsub D hDφ
    have hDlen : D.length ≤ M := hD_len D hDφ
    by_cases htaut : ∃ w, (w, true) ∈ D ∧ (w, false) ∈ D
    · obtain ⟨w, hwT, hwF⟩ := htaut
      have hFB := hCT [] (substClauseVars f3 D) (f3 w)
        (List.mem_map.2 ⟨(w, true), hwT, rfl⟩) (List.mem_map.2 ⟨(w, false), hwF, rfl⟩)
      obtain ⟨L', hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx2)
        (L₁ := L) (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        (hf3_vars D hDφ) hFB
      refine ⟨L', hg.mono ?_ ?_, hm⟩
      · rw [substClauseVars_length]
        calc kCT * (D.length + 1) ≤ kCT * (2 * M) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * kCT) * M := by ring
          _ ≤ kClause * M := Nat.mul_le_mul_right M (by dsimp only [kClause]; omega)
          _ ≤ kClause * M ^ 2 := Nat.mul_le_mul_left _ hM2
      · rw [substClauseVars_length]
        calc BCT * (D.length + 1) ≤ BCT * (2 * M) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * BCT) * M := by ring
          _ ≤ BClause * M := Nat.mul_le_mul_right M (by dsimp only [BClause]; omega)
    · push Not at htaut
      by_cases hhasH : ∃ l₀ ∈ D, isHard l₀
      · obtain ⟨l₀, hl₀D, hh0⟩ := hhasH
        obtain ⟨hu_not, hnu_not, hother⟩ :=
          hhard_prop D hDφ (fun w ⟨h1, h2⟩ => htaut w h1 h2) l₀ hl₀D hh0
        set x := l₀.1
        have hxG3 : x ∈ G3 := by
          rcases hh0 with ⟨hp, _⟩ | ⟨hn, _⟩
          · exact Finset.mem_union_left _ hp
          · exact Finset.mem_union_right _ hn
        let R := D.filter (· ≠ l₀)
        let Rp := substClauseVars f3 R
        have hR_len : R.length ≤ M := (List.length_filter_le _ _).trans hDlen
        have hRp_len : Rp.length ≤ M := by simp only [Rp, substClauseVars_length]; exact hR_len
        have hR_ne_x : ∀ r ∈ R, r.1 ≠ x := fun r hr hrx => by
          obtain ⟨hrD, hrne⟩ := List.mem_filter.1 hr
          have hrne' : r ≠ l₀ := of_decide_eq_true hrne
          rcases r with ⟨rv, rb⟩; rcases l₀ with ⟨lv, lb⟩
          dsimp only [x] at hrx; subst hrx
          cases rb <;> cases lb
          · exact hrne' rfl
          · exact htaut rv hl₀D hrD
          · exact htaut rv hrD hl₀D
          · exact hrne' rfl
        have hl0_nu_in : Proposition.imp (Proposition.neg (.atom u))
            (.imp (litToProp l₀) (litToProp (nuVar x, l₀.2))) ∈ L := by
          rcases hh0 with ⟨hp, hb⟩ | ⟨hn, hb⟩
          · rcases l₀ with ⟨v, b⟩; dsimp only [x] at hb ⊢; subst hb
            simpa only [litToProp_false] using hsub _ ((hinfoG3 v hxG3).2.2.2.2.2.2.2.1 hp).2.1
          · rcases l₀ with ⟨v, b⟩; dsimp only [x] at hb ⊢; subst hb
            simpa only [litToProp_true] using hsub _ ((hinfoG3 v hxG3).2.2.2.2.2.2.2.2 hn).2.1
        have hl0_u_in : Proposition.imp (.atom u)
            (.imp (litToProp l₀) (litToProp (uVar x, l₀.2))) ∈ L := by
          rcases hh0 with ⟨hp, hb⟩ | ⟨hn, hb⟩
          · rcases l₀ with ⟨v, b⟩; dsimp only [x] at hb ⊢; subst hb
            simpa only [litToProp_false] using hsub _ ((hinfoG3 v hxG3).2.2.2.2.2.2.2.1 hp).2.2.1
          · rcases l₀ with ⟨v, b⟩; dsimp only [x] at hb ⊢; subst hb
            simpa only [litToProp_true] using hsub _ ((hinfoG3 v hxG3).2.2.2.2.2.2.2.2 hn).2.2.1
        have hl0_comb_in : Proposition.imp (litToProp (nuVar x, l₀.2))
            (.imp (litToProp (uVar x, l₀.2)) (litToProp (primeVar x, l₀.2))) ∈ L := by
          rcases hh0 with ⟨hp, hb⟩ | ⟨hn, hb⟩
          · rcases l₀ with ⟨v, b⟩; dsimp only [x] at hb ⊢; subst hb
            simpa only [litToProp_false] using hsub _ ((hinfoG3 v hxG3).2.2.2.2.2.2.2.1 hp).2.2.2
          · rcases l₀ with ⟨v, b⟩; dsimp only [x] at hb ⊢; subst hb
            simpa only [litToProp_true] using hsub _ ((hinfoG3 v hxG3).2.2.2.2.2.2.2.2 hn).2.2.2
        -- Step 2a: replace all `r ∈ R` with `f3 r` unconditionally to derive `l₀ :: Rp`.
        let fMid : ℕ → ℕ := fun v => if v ∈ G3 ∧ v ≠ x then primeVar v else v
        have hMid_sub : substClauseVars fMid D ⊆ l₀ :: Rp := by
          intro r hr
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
          by_cases hll : l = l₀
          · subst hll; simp only [fMid, x, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
            exact List.mem_cons_self
          · have hlR : l ∈ R := List.mem_filter.2 ⟨hl, by simp [hll]⟩
            have hlne : l.1 ≠ x := hR_ne_x l hlR
            refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hlR, ?_⟩)
            by_cases hlG : l.1 ∈ G3 <;> simp [fMid, f3, hlG, hlne]
        have hsubst_id : substClauseVars id D = D := by simp [substClauseVars_eq_map]
        have hUS_mid : FregeBounded L
            (.imp (clauseToProp D) (clauseToProp (substClauseVars fMid D)))
            (kUS * (D.length + 1)) (BUS * (D.length + 1)) := by
          have h := hUS L D id fMid fun l hl => by
            by_cases hll : l = l₀
            · left; subst hll; simp [fMid, x]
            · have hlR : l ∈ R := List.mem_filter.2 ⟨hl, by simp [hll]⟩
              have hlne : l.1 ≠ x := hR_ne_x l hlR
              by_cases hlG : l.1 ∈ G3
              · right
                have h1 : fMid l.1 = primeVar l.1 := by simp [fMid, hlG, hlne]
                rw [id_eq, h1]
                exact hsub _ (hnonhard_imp l hlG (hother l hl hll (hG3_sub hlG)).2)
              · left; simp [fMid, hlG]
          rwa [hsubst_id] at h
        have hD_mid_FB : FregeBounded L (clauseToProp (l₀ :: Rp))
            (kUS * (D.length + 1) + kCW * (D.length + 1) * (Rp.length + 2) + 3)
            (max (max (BUS * (D.length + 1)) (BCW * (D.length + Rp.length + 2))) (16 * M)) := by
          have h1 := hUS_mid.mp (FregeBounded.hyp (hsub _ (hgA.subset (hφL D hDφ))))
          have h2 := (hCW L (substClauseVars fMid D) (l₀ :: Rp) hMid_sub).mp h1
          have hszD : propSize (clauseToProp D) ≤ 4 * M + 1 :=
            (propSize_clauseToProp_le D).trans (by omega)
          have hszMid : propSize (clauseToProp (substClauseVars fMid D)) ≤ 4 * M + 1 := by
            have := propSize_clauseToProp_le (substClauseVars fMid D)
            rw [substClauseVars_length] at this; omega
          have hszL0R : propSize (clauseToProp (l₀ :: Rp)) ≤ 4 * (M + 1) + 1 := by
            have := propSize_clauseToProp_le (l₀ :: Rp)
            simp only [List.length_cons] at this; omega
          refine h2.mono (fun _ h => h) ?_ ?_
          · simp only [substClauseVars_length, List.length_cons, Nat.add_assoc, Nat.reduceAdd]
            omega
          · simp only [substClauseVars_length, List.length_cons]
            exact max_le (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
              (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                (le_trans (by omega : _ ≤ 16 * M) (le_max_right _ _)))
                (le_trans (by omega : _ ≤ 16 * M) (le_max_right _ _))))
              (le_trans (by omega : _ ≤ 16 * M) (le_max_right _ _))
        -- Step 2b: derive `¬u → ((nuVar x, l₀.2) :: Rp)` and reduce `u` via `hRedU`.
        have hszRp : propSize (clauseToProp Rp) ≤ 4 * M + 1 :=
          (propSize_clauseToProp_le Rp).trans (by omega)
        have hszL0 : propSize (litToProp l₀) ≤ 3 := propSize_litToProp_le l₀
        have hszNu : propSize (litToProp (nuVar x, l₀.2)) ≤ 3 := propSize_litToProp_le _
        have hszU : propSize (litToProp (uVar x, l₀.2)) ≤ 3 := propSize_litToProp_le _
        have hszP : propSize (litToProp (primeVar x, l₀.2)) ≤ 3 := propSize_litToProp_le _
        have hRp_all : ∀ r ∈ Rp, r.1 ∈ pfx2.allVars := fun r hr => by
          obtain ⟨l, hlR, rfl⟩ := List.mem_map.1 hr
          have hlD := (List.mem_filter.1 hlR).1
          by_cases hlG : l.1 ∈ G3
          · simp only [f3, hlG, ↓reduceIte]; exact Finset.mem_union_right _ (hinfoG3 l.1 hlG).2.1
          · simp only [f3, hlG, ↓reduceIte]; exact hall12 (hφV D hDφ l hlD)
        have hRp_no_u : ∀ b : Bool, (u, b) ∉ Rp := fun b hmem => by
          obtain ⟨l, hlR, hEq⟩ := List.mem_map.1 hmem
          have hlD := (List.mem_filter.1 hlR).1
          have h1 : f3 l.1 = u := (Prod.mk.inj hEq).1
          have h2 : l.2 = b := (Prod.mk.inj hEq).2
          by_cases hlG : l.1 ∈ G3
          · simp only [f3, hlG, ↓reduceIte] at h1
            exact absurd (h1 ▸ (hinfoG3 l.1 hlG).2.1) (Finset.disjoint_left.1 pfx2.disjoint huU2)
          · simp only [f3, hlG, ↓reduceIte] at h1
            rcases l with ⟨lv, lb⟩; dsimp only at h1 h2; subst h1; subst h2
            cases lb
            · exact hnu_not hlD
            · exact hu_not hlD
        have hRp_nd : ∀ r ∈ Rp, r.1 ∈ pfx2.existVars → u ∉ pfx2.deps r.1 := fun r hr hrE => by
          obtain ⟨l, hlR, rfl⟩ := List.mem_map.1 hr
          obtain ⟨hlD, hlne⟩ := List.mem_filter.1 hlR
          have hlne' : l ≠ l₀ := of_decide_eq_true hlne
          by_cases hlG : l.1 ∈ G3
          · simp only [f3, hlG, ↓reduceIte] at hrE ⊢
            rw [(hinfoG3 l.1 hlG).2.2.2.2.2.2.1]; simp
          · simp only [f3, hlG, ↓reduceIte] at hrE ⊢
            have hlE1 : l.1 ∈ pfx1.existVars := by
              rcases Finset.mem_union.1 (hφV D hDφ l hlD) with hU | hE
              · exact absurd (hgA.1.1 hU) (Finset.disjoint_right.1 pfx2.disjoint hrE)
              · exact hE
            rw [hgA.1.2.2 l.1 hlE1]
            intro huD
            exact hlG (hother l hlD hlne' (Finset.mem_filter.2 ⟨hφE D hDφ l hlD hlE1, huD⟩)).1
        have hmap_head : ∀ (Lcur : List (Proposition ℕ)) (P : Proposition ℕ) (v : ℕ),
            (∀ δ ∈ L, δ ∈ Lcur) →
            propSize P ≤ 3 →
            Proposition.imp P (.imp (litToProp l₀) (litToProp (v, l₀.2))) ∈ Lcur →
            FregeBounded Lcur (.imp P (clauseToProp ((v, l₀.2) :: Rp)))
              (nMH + kUS * (D.length + 1) + kCW * (D.length + 1) * (Rp.length + 2) + 8)
              (max (5 * BMH * M)
                (max (BUS * (D.length + 1))
                  (max (BCW * (D.length + Rp.length + 2)) (32 * M)))) := by
          intro Lcur P v hLL hszP' hPv
          have hmh := hMH Lcur (litToProp l₀) P (litToProp (v, l₀.2)) (clauseToProp Rp)
          change FregeBounded Lcur (.imp (.or (litToProp l₀) (clauseToProp Rp))
            (.imp (.imp P (.imp (litToProp l₀) (litToProp (v, l₀.2))))
              (.imp P (.or (litToProp (v, l₀.2)) (clauseToProp Rp))))) _ _ at hmh
          rw [← clauseToProp_cons, ← clauseToProp_cons] at hmh
          have hFB := (hmh.mp (hD_mid_FB.mono hLL le_rfl le_rfl)).mp (FregeBounded.hyp hPv)
          have hszv : propSize (litToProp (v, l₀.2)) ≤ 3 := propSize_litToProp_le _
          have hBMH_le : max (max (propSize (litToProp l₀)) (propSize P))
              (max (propSize (litToProp (v, l₀.2))) (propSize (clauseToProp Rp))) * BMH ≤
              5 * BMH * M := by
            calc _ ≤ (5 * M) * BMH := Nat.mul_le_mul_right BMH (by omega)
              _ = 5 * BMH * M := by ring
          refine hFB.mono (fun _ h => h) (by omega) ?_
          simp only [clauseToProp_cons, propSize_imp, propSize_or]
          repeat' apply max_le
          all_goals
            first
            | exact hBMH_le.trans (le_max_left _ _)
            | exact (le_max_left _ _).trans (le_max_right _ _)
            | exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            | exact (by omega : _ ≤ 32 * M).trans
                ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have hnu_imp := hmap_head L (Proposition.neg (.atom u)) (nuVar x) (fun _ h => h)
          (by simp only [propSize_imp, propSize_atom, propSize_bot]; omega) hl0_nu_in
        have hnu_imp' := hnu_imp
        rw [← litToProp_false (v := u)] at hnu_imp'
        have hnu_all : ∀ r ∈ (nuVar x, l₀.2) :: Rp, r.1 ∈ pfx2.allVars := fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact Finset.mem_union_right _ (hinfoG3 x hxG3).2.2.1
          · exact hRp_all r hr
        have hnu_nd : ∀ r ∈ (nuVar x, l₀.2) :: Rp, r.1 ∈ pfx2.existVars → u ∉ pfx2.deps r.1 :=
          fun r hr hrE => by
            rcases List.mem_cons.1 hr with rfl | hr
            · rw [(hinfoG3 x hxG3).2.2.2.2.1]; simp
            · exact hRp_nd r hr hrE
        have hnu_no_neg : (u, !true) ∉ (nuVar x, l₀.2) :: Rp := fun h => by
          rcases List.mem_cons.1 h with hEq | hR
          · exact Finset.disjoint_left.1 pfx2.disjoint huU2
              ((Prod.mk.inj hEq).1 ▸ (hinfoG3 x hxG3).2.2.1)
          · exact hRp_no_u (!true) hR
        obtain ⟨La, hga, hDnu_in⟩ := hRedU (pfx0 := pfx0) (φ₀ := φ₀) (b := true) (M := M + 1)
          hLv huU2 (by omega) hnu_imp' hnu_no_neg hnu_all hnu_nd
          (by simp only [List.length_cons]; omega)
        -- Step 2c: derive `u → ((uVar x, l₀.2) :: Rp)` and reduce `¬u` via `hRedU`.
        have hLav : VarsInPrefix pfx2 La := hga.varsInPrefix hLv
        have hu_imp := hmap_head La (.atom u) (uVar x) hga.subset
          (by simp only [propSize_atom]; omega) (hga.subset hl0_u_in)
        have hu_imp' := hu_imp
        rw [← litToProp_true (v := u)] at hu_imp'
        have hu_all : ∀ r ∈ (uVar x, l₀.2) :: Rp, r.1 ∈ pfx2.allVars := fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact Finset.mem_union_right _ (hinfoG3 x hxG3).2.2.2.1
          · exact hRp_all r hr
        have hu_nd : ∀ r ∈ (uVar x, l₀.2) :: Rp, r.1 ∈ pfx2.existVars → u ∉ pfx2.deps r.1 :=
          fun r hr hrE => by
            rcases List.mem_cons.1 hr with rfl | hr
            · rw [(hinfoG3 x hxG3).2.2.2.2.2.1]; simp
            · exact hRp_nd r hr hrE
        have hu_no_neg : (u, !false) ∉ (uVar x, l₀.2) :: Rp := fun h => by
          rcases List.mem_cons.1 h with hEq | hR
          · exact Finset.disjoint_left.1 pfx2.disjoint huU2
              ((Prod.mk.inj hEq).1 ▸ (hinfoG3 x hxG3).2.2.2.1)
          · exact hRp_no_u (!false) hR
        obtain ⟨Lb, hgb, hDu_in⟩ := hRedU (pfx0 := pfx0) (φ₀ := φ₀) (b := false) (M := M + 1)
          hLav huU2 (by omega) hu_imp' hu_no_neg hu_all hu_nd
          (by simp only [List.length_cons]; omega)
        -- Step 2d: combine `D_nu` and `D_u` via `hCB`, then weaken `(primeVar x, l₀.2) :: Rp`.
        have hLbv : VarsInPrefix pfx2 Lb := hgb.varsInPrefix hLav
        have hcb := hCB Lb (litToProp (nuVar x, l₀.2)) (litToProp (uVar x, l₀.2))
          (litToProp (primeVar x, l₀.2)) (clauseToProp Rp)
        change FregeBounded Lb (.imp (.or (litToProp (nuVar x, l₀.2)) (clauseToProp Rp))
          (.imp (.or (litToProp (uVar x, l₀.2)) (clauseToProp Rp))
            (.imp (.imp (litToProp (nuVar x, l₀.2))
                (.imp (litToProp (uVar x, l₀.2)) (litToProp (primeVar x, l₀.2))))
              (.or (litToProp (primeVar x, l₀.2)) (clauseToProp Rp))))) _ _ at hcb
        rw [← clauseToProp_cons, ← clauseToProp_cons, ← clauseToProp_cons] at hcb
        have hcomb_FB := ((hcb.mp (FregeBounded.hyp (hgb.subset hDnu_in))).mp
          (FregeBounded.hyp hDu_in)).mp (FregeBounded.hyp (hgb.subset (hga.subset hl0_comb_in)))
        have hsub_fin : (primeVar x, l₀.2) :: Rp ⊆ substClauseVars f3 D := by
          intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · exact List.mem_map.2 ⟨l₀, hl₀D, by simp [f3, x, hxG3]⟩
          · obtain ⟨l, hlR, rfl⟩ := List.mem_map.1 hr
            exact List.mem_map.2 ⟨l, (List.mem_filter.1 hlR).1, rfl⟩
        have hfin_FB := (hCW Lb ((primeVar x, l₀.2) :: Rp) (substClauseVars f3 D) hsub_fin).mp
          hcomb_FB
        obtain ⟨Lc, hgc, hD'_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
          (pfx1 := pfx2) (L₁ := Lb) (fun _ h => h) hLbv (hf3_vars D hDφ) hfin_FB
        refine ⟨Lc, ((hga.trans hgb).trans hgc).mono ?_ ?_, hD'_in⟩
        · have hM2p : (M + 1) ^ 2 ≤ 4 * M ^ 2 := by
            have : M + 1 ≤ 2 * M := by omega
            calc (M + 1) ^ 2 ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left this 2
              _ = 4 * M ^ 2 := by ring
          have h1 : kRU * (M + 1) ^ 2 ≤ 4 * kRU * M ^ 2 := by
            calc _ ≤ kRU * (4 * M ^ 2) := Nat.mul_le_mul_left _ hM2p
              _ = 4 * kRU * M ^ 2 := by ring
          have h2 : kUS * (D.length + 1) ≤ 2 * kUS * M ^ 2 := by
            calc _ ≤ kUS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * kUS * M := by ring
              _ ≤ 2 * kUS * M ^ 2 := Nat.mul_le_mul_left _ hM2
          have h3 : kCW * (D.length + 1) * (Rp.length + 2) ≤ 6 * kCW * M ^ 2 := by
            calc _ ≤ kCW * (2 * M) * (3 * M) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
              _ = 6 * kCW * M ^ 2 := by ring
          have h4 : kCW * (Rp.length + 2) * (D.length + 1) ≤ 6 * kCW * M ^ 2 := by
            calc _ ≤ kCW * (3 * M) * (2 * M) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
              _ = 6 * kCW * M ^ 2 := by ring
          have h5 : 2 * nMH + nCB + 24 ≤ (2 * nMH + nCB + 24) * M ^ 2 :=
            Nat.le_mul_of_pos_right _ (hM1.trans hM2)
          have hsum : (8 * kRU + 4 * kUS + 18 * kCW + (2 * nMH + nCB + 24)) * M ^ 2 ≤
              kClause * M ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [kClause]; omega)
          have hq2 : 2 * (4 * kRU * M ^ 2) = 8 * kRU * M ^ 2 := by ring
          have hs2 : 2 * (2 * kUS * M ^ 2) = 4 * kUS * M ^ 2 := by ring
          have hv3 : 3 * (6 * kCW * M ^ 2) = 18 * kCW * M ^ 2 := by ring
          simp only [substClauseVars_length, List.length_cons, Nat.add_assoc, Nat.reduceAdd] at h4 ⊢
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hsum
          omega
        · have hBM : ∀ c : ℕ, c ≤ BClause → c * M ≤ BClause * M :=
            fun c hc => Nat.mul_le_mul_right M hc
          have hBRU_le : BRU * (M + 1) ≤ BClause * M := by
            calc _ ≤ BRU * (2 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = (2 * BRU) * M := by ring
              _ ≤ BClause * M := hBM _ (by dsimp only [BClause]; omega)
          have hBUS_le : BUS * (D.length + 1) ≤ BClause * M := by
            calc _ ≤ BUS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = (2 * BUS) * M := by ring
              _ ≤ BClause * M := hBM _ (by dsimp only [BClause]; omega)
          have hBCW1 : BCW * (D.length + Rp.length + 2) ≤ BClause * M := by
            calc _ ≤ BCW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = (4 * BCW) * M := by ring
              _ ≤ BClause * M := hBM _ (by dsimp only [BClause]; omega)
          have hBCW2 : BCW * (Rp.length + 1 + D.length + 1) ≤ BClause * M := by
            calc _ ≤ BCW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = (4 * BCW) * M := by ring
              _ ≤ BClause * M := hBM _ (by dsimp only [BClause]; omega)
          have hBCB_le : max (max (propSize (litToProp (nuVar x, l₀.2)))
              (propSize (litToProp (uVar x, l₀.2))))
              (max (propSize (litToProp (primeVar x, l₀.2))) (propSize (clauseToProp Rp))) * BCB ≤
              BClause * M := by
            calc _ ≤ (5 * M) * BCB := Nat.mul_le_mul_right BCB (by omega)
              _ = (5 * BCB) * M := by ring
              _ ≤ BClause * M := hBM _ (by dsimp only [BClause]; omega)
          have hszD' : propSize (clauseToProp (substClauseVars f3 D)) ≤ 5 * M := by
            have := propSize_clauseToProp_le (substClauseVars f3 D)
            rw [substClauseVars_length] at this; omega
          have h5BMH : 5 * BMH * M ≤ BClause * M := hBM (5 * BMH) (by dsimp only [BClause]; omega)
          have h32M : 32 * M ≤ BClause * M := hBM 32 (by dsimp only [BClause]; omega)
          have h64 := hBM 64 (by dsimp only [BClause]; omega)
          simp only [clauseToProp_cons, substClauseVars_length, List.length_cons,
            propSize_or, propSize_imp]
          repeat' apply max_le
          all_goals
            first
            | exact hBRU_le
            | exact hBUS_le
            | exact hBCW1
            | exact hBCW2
            | exact hBCB_le
            | exact h5BMH
            | exact h32M
            | omega
      · -- No hard literal in `D`: apply unconditional `frege_clause_subst` directly!
        push Not at hhasH
        have hsubst_id : substClauseVars id D = D := by simp [substClauseVars_eq_map]
        have hUS_D : FregeBounded L (.imp (clauseToProp D) (clauseToProp (substClauseVars f3 D)))
            (kUS * (D.length + 1)) (BUS * (D.length + 1)) := by
          have h := hUS L D id f3 fun l hl => by
            by_cases hlG : l.1 ∈ G3
            · right; simp only [id_eq, f3, hlG, ↓reduceIte]
              exact hsub _ (hnonhard_imp l hlG (hhasH l hl))
            · left; simp [f3, hlG]
          rwa [hsubst_id] at h
        have hFB := hUS_D.mp (FregeBounded.hyp (hsub _ (hgA.subset (hφL D hDφ))))
        obtain ⟨L', hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx2)
          (L₁ := L) (fun _ h => h) hLv (hf3_vars D hDφ) hFB
        refine ⟨L', hg.mono ?_ ?_, hm⟩
        · calc kUS * (D.length + 1) + 1 + 1 ≤ (2 * kUS + 2) * M := by
                have := Nat.mul_le_mul_left kUS (by omega : D.length + 1 ≤ 2 * M)
                have h2M : 2 ≤ 2 * M := by omega
                have : kUS * (2 * M) = 2 * kUS * M := by ring
                rw [Nat.add_mul]; omega
            _ ≤ kClause * M := Nat.mul_le_mul_right M (by dsimp only [kClause]; omega)
            _ ≤ kClause * M ^ 2 := Nat.mul_le_mul_left _ hM2
        · have hBUS_le : BUS * (D.length + 1) ≤ BClause * M := by
            calc _ ≤ BUS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = (2 * BUS) * M := by ring
              _ ≤ BClause * M := Nat.mul_le_mul_right M (by dsimp only [BClause]; omega)
          have hszD := (propSize_clauseToProp_le D).trans (by omega : _ ≤ 5 * M)
          have hszD' : propSize (clauseToProp (substClauseVars f3 D)) ≤ 5 * M := by
            have := propSize_clauseToProp_le (substClauseVars f3 D)
            rw [substClauseVars_length] at this; omega
          have h64 : 64 * M ≤ BClause * M := Nat.mul_le_mul_right M (by dsimp only [BClause]; omega)
          exact max_le (max_le hBUS_le (by omega)) (by omega)
  -- Fold `hderive_D` over all `D ∈ φ`.
  have hfold : ∀ (xs : CNF ℕ), (∀ D ∈ xs, D ∈ φ) →
      ∃ L', IndExtGrows pfx0 φ₀ pfx2 L₂ pfx2 L' (xs.length * (kClause * M ^ 2)) (BClause * M) ∧
        ∀ D ∈ xs, clauseToProp (substClauseVars f3 D) ∈ L' := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨L₂, IndExtGrows.refl.mono (by simp) (Nat.zero_le _),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons D rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmemr⟩ := ih fun E hE => hxs E (List.mem_cons_of_mem _ hE)
      obtain ⟨LD, hgD, hDin⟩ := hderive_D Lr (hgr.varsInPrefix hL₂v) hgr.subset D
        (hxs D List.mem_cons_self)
      refine ⟨LD, (hgr.trans hgD).mono
        (by have hrhs : (D :: rest).length * (kClause * M ^ 2) =
              rest.length * (kClause * M ^ 2) + kClause * M ^ 2 := by
              simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
            rw [hrhs])
        (max_le le_rfl le_rfl), fun E hE => ?_⟩
      rcases List.mem_cons.1 hE with rfl | hE'
      · exact hDin
      · exact hgD.subset (hmemr E hE')
  obtain ⟨L₃, hgF, hφ_new⟩ := hfold φ (fun _ h => h)
  refine ⟨pfx2, L₃, primeVar, (hgA.trans hgF).mono ?_ ?_, hU2,
    fun x hx => ⟨(hinfoG3 x hx).1, (hinfoG3 x hx).2.1, (hinfoG3 x hx).2.2.2.2.2.2.1⟩,
    fun x hx y hy => hinj x (Finset.mem_toList.2 hx) y (Finset.mem_toList.2 hy), hφ_new⟩
  · have h1 : G3.toList.length * kAlloc ≤ kAlloc * M ^ 3 := by
      rw [Finset.length_toList]
      calc G3.card * kAlloc ≤ M * kAlloc := Nat.mul_le_mul_right _ hG3_card
        _ = kAlloc * M := by ring
        _ ≤ kAlloc * M ^ 3 := Nat.mul_le_mul_left _ (hM2.trans hM3)
    have h2 : φ.length * (kClause * M ^ 2) ≤ kClause * M ^ 3 := by
      calc _ ≤ M * (kClause * M ^ 2) := Nat.mul_le_mul_right _ hφ_len
        _ = kClause * M ^ 3 := by ring
    rw [Nat.add_mul, Nat.add_mul]; omega
  · have h1 : BAlloc ≤ BAlloc * M := Nat.le_mul_of_pos_right _ hM1
    refine max_le (h1.trans (Nat.mul_le_mul_right M
        (Nat.le_trans (Nat.le_add_right BAlloc BClause) (Nat.le_add_right _ 8))))
      (Nat.mul_le_mul_right M
        (Nat.le_trans (Nat.le_add_left BClause BAlloc) (Nat.le_add_right _ 8)))

end Papers.arxiv_2505_20069
