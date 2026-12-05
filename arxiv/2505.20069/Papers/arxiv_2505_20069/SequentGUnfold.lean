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

public import Papers.arxiv_2505_20069.SequentGEncTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Lemmas 14 and 15 (`lem:Aunfold`, `lem:Eunfold`, `mainlncs.tex:2035–2085`)

This module proves **Lemma 14** (`lem_Aunfold`, `mainlncs.tex:2035`) and **Lemma 15**
(`lem_Eunfold`, `mainlncs.tex:2065`) for unfolding universal and existential prefix quantifiers
during the **G** p-simulation (Theorem 4).

## Main results

- `Papers.arxiv_2505_20069.lem_Aunfold`: **Lemma 14 (`mainlncs.tex:2035`)**.
- `Papers.arxiv_2505_20069.lem_Eunfold`: **Lemma 15 (`mainlncs.tex:2065`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

private theorem indExtAndFormula_single_pos (v u a : ℕ) :
    indExtAndFormula [(v, true)] u [(a, true)] =
      .imp (.and (.atom v) Proposition.verum)
        (propIff (.atom u) (.and (.atom a) Proposition.verum)) := by
  simp [indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]

private theorem indExtAndFormula_single_neg (v u a : ℕ) :
    indExtAndFormula [(v, false)] u [(a, true)] =
      .imp (.and (Proposition.neg (.atom v)) Proposition.verum)
        (propIff (.atom u) (.and (.atom a) Proposition.verum)) := by
  simp [indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true, litToProp_false]

private theorem indExtAndFormula_pair_a (c a b : ℕ) :
    indExtAndFormula [] c [(a, true), (b, true)] =
      .imp Proposition.verum
        (propIff (.atom c) (.and (.atom a) (.and (.atom b) Proposition.verum))) := by
  simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]

private theorem indExtOrFormula_pair_a (c a b : ℕ) :
    indExtOrFormula [] c [(a, true), (b, true)] =
      .imp Proposition.verum
        (propIff (.atom c) (.or (.atom a) (.or (.atom b) .falsum))) := by
  simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]

private def vec5U {W : Type*} (A B C D E : Proposition W) : Fin 5 → Proposition W
  | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => C | ⟨3, _⟩ => D | ⟨4, _⟩ => E

private theorem frege_taut5U (S : Proposition (Fin 5)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W))
      (A B' C D E : Proposition W) (M : ℕ),
      propSize A ≤ M → propSize B' ≤ M → propSize C ≤ M →
      propSize D ≤ M → propSize E ≤ M → 1 ≤ M →
      FregeBounded Γ (S.subst (vec5U A B' C D E)) n (M * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C D E M hA hB hC hD hE hM => h Γ (vec5U A B' C D E) M
    (fun i => match i with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC | ⟨3, _⟩ => hD | ⟨4, _⟩ => hE) hM⟩


private theorem sch_unfold_pos :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.imp (.and (.atom 0) Proposition.verum)
          (propIff (.atom 4) (.and (.atom 2) Proposition.verum)))
        (.or (Proposition.neg (.atom 1))
          (.or (Proposition.neg (.atom 0))
            (.or (.atom 4) (.or (Proposition.neg (.atom 3)) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_unfold_neg :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.imp (.and (Proposition.neg (.atom 0)) Proposition.verum)
          (propIff (.atom 4) (.and (.atom 2) Proposition.verum)))
        (.or (.atom 1)
          (.or (.atom 0)
            (.or (.atom 4) (.or (Proposition.neg (.atom 3)) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_aunfold_fin :
    IsTautology (Proposition.imp
      (.or (Proposition.neg (.atom (0 : Fin 5)))
        (.or (.atom 2) (.or (Proposition.neg (.atom 1)) .falsum)))
      (.imp (.or (.atom 0) (.or (.atom 3) (.or (Proposition.neg (.atom 1)) .falsum)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.and (.atom 3) (.and (.atom 2) Proposition.verum))))
          (.imp (.and (Proposition.neg (.atom 4)) (propIff (.atom 0) (Proposition.neg (.atom 2))))
            (Proposition.neg (.atom 1)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_eunfold_fin :
    IsTautology (Proposition.imp
      (.or (Proposition.neg (.atom (0 : Fin 5)))
        (.or (.atom 2) (.or (Proposition.neg (.atom 1)) .falsum)))
      (.imp (.or (.atom 0) (.or (.atom 3) (.or (Proposition.neg (.atom 1)) .falsum)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.or (.atom 3) (.or (.atom 2) .falsum))))
          (.imp (Proposition.neg (.atom 4)) (Proposition.neg (.atom 1)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl


/-! ### 6. Lemmas 14 and 15 (`lem:Aunfold`, `lem:Eunfold`, `mainlncs.tex:2035–2085`) -/

/-- Shared core of Lemmas 14 and 15: given `y ∈ pfx1.univVars`, `x ∈ pfx1.allVars`
  (`y ∉ pfx1.depSet x`),
`s_y` encoding `ψ[x/y]`, `s_x` encoding `ψ`, and `sy_y`/`sy_ny` conditional on `y`/`¬y`, derive the
two clauses `[¬x, sy_y, ¬s_x]` and `[x, sy_ny, ¬s_x]` in `O(ψ.size)` steps. -/
private theorem unfold_pair :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {ψ : QBF ℕ} {x y s_x s_y sy_y sy_ny : ℕ},
      y ∈ pfx1.univVars → x ∈ pfx1.allVars →
      y ∉ pfx1.depSet x → y ∉ ψ.freeVars → y ∉ qbfBoundVars ψ →
      Disjoint (qbfBoundVars ψ) (pfx1.depSet x) →
      y ∉ pfx1.depSet s_x →
      QBFExtEnc pfx1 L₁ (qbfSubst x (.var y) ψ) s_y →
      QBFExtEnc pfx1 L₁ ψ s_x →
      sy_y ∈ pfx1.existVars → sy_ny ∈ pfx1.existVars →
      y ∉ pfx1.deps sy_y → y ∉ pfx1.deps sy_ny →
      indExtAndFormula [(y, true)] sy_y [(s_y, true)] ∈ L₁ →
      indExtAndFormula [(y, false)] sy_ny [(s_y, true)] ∈ L₁ →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (k * ψ.size) B ∧
        clauseToProp [(x, false), (sy_y, true), (s_x, false)] ∈ L₂ ∧
        clauseToProp [(x, true), (sy_ny, true), (s_x, false)] ∈ L₂ := by
  obtain ⟨cS, BS, hS⟩ := qbfExtEnc_subst_equiv
  obtain ⟨nP, BP, hP⟩ := frege_taut5U _ sch_unfold_pos
  obtain ⟨nN, BN, hN⟩ := frege_taut5U _ sch_unfold_neg
  obtain ⟨kRed, BRed, hRed⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  let k := cS + nP + nN + 10 * kRed + 16
  let B := 64 * (BS + BP + BN + BRed + 32)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁ ψ x y s_x s_y sy_y sy_ny} hyU hxAll hyDx hyFree hyBound
      hdisjX hyDsx hSy hSx hsyyE hsynyE hy_not_yy hy_not_yny fp fn => ?_⟩
  have hψ1 : 1 ≤ ψ.size := qbfSize_pos_g ψ
  have hback : qbfSubst y (.var x) (qbfSubst x (.var y) ψ) = ψ := by
    rw [qbfSubst_subst_fresh hyFree hyBound, qbfSubst_var_self]
  have hdisj_y : Disjoint (qbfBoundVars (qbfSubst x (.var y) ψ)) (insert y (pfx1.depSet x)) := by
    rw [qbfBoundVars_subst_var]
    exact Finset.disjoint_right.2 fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hwx
      · exact hyBound
      · exact Finset.disjoint_right.1 hdisjX hwx
  obtain ⟨L₂, hgS, himp⟩ := hS (pfx0 := pfx0) (φ := φ) hyU (.var x hxAll) hSy (hback.symm ▸ hSx)
    hdisj_y
  rw [qbfSize_subst_var] at hgS; simp only [QBF.size, mul_one] at hgS
  obtain ⟨hx_ney, hx_ndy⟩ := ne_and_not_dep_of_not_mem_depSet hyU hyDx
  obtain ⟨hsx_ney, hsx_ndy⟩ := ne_and_not_dep_of_not_mem_depSet hyU hyDsx
  have hsyy_ney : sy_y ≠ y := fun h => Finset.disjoint_left.1 pfx1.disjoint hyU (h ▸ hsyyE)
  have hsyny_ney : sy_ny ≠ y := fun h => Finset.disjoint_left.1 pfx1.disjoint hyU (h ▸ hsynyE)
  have hyAll : y ∈ pfx1.allVars := Finset.mem_union_left _ hyU
  have hsyAll : s_y ∈ pfx1.allVars := hSy.var_in_allVars
  have hsxAll : s_x ∈ pfx1.allVars := hSx.var_in_allVars
  have hsyyAll : sy_y ∈ pfx1.allVars := Finset.mem_union_right _ hsyyE
  have hsynyAll : sy_ny ∈ pfx1.allVars := Finset.mem_union_right _ hsynyE
  have himpv : propVars (.imp (propIff (.atom y) (.atom x))
      (propIff (.atom s_y) (.atom s_x))) ⊆ pfx1.allVars := fun w hw => by
    simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
      Finset.mem_singleton] at hw
    rcases hw with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> assumption
  have hfpv : propVars (indExtAndFormula [(y, true)] sy_y [(s_y, true)]) ⊆ pfx1.allVars := by
    intro w hw
    have := propVars_indExtAndFormula_subset [(y, true)] sy_y [(s_y, true)] hw
    simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hfnv : propVars (indExtAndFormula [(y, false)] sy_ny [(s_y, true)]) ⊆ pfx1.allVars := by
    intro w hw
    have := propVars_indExtAndFormula_subset [(y, false)] sy_ny [(s_y, true)] hw
    simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hF1 : FregeBounded [.imp (propIff (.atom y) (.atom x)) (propIff (.atom s_y) (.atom s_x)),
        indExtAndFormula [(y, true)] sy_y [(s_y, true)]]
      (clauseToProp [(x, false), (y, false), (sy_y, true), (s_x, false)])
      (nP + 4) (32 * (BP + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hP [.imp (propIff (.atom y) (.atom x)) (propIff (.atom s_y) (.atom s_x)),
      indExtAndFormula [(y, true)] sy_y [(s_y, true)]]
      (.atom y) (.atom x) (.atom s_y) (.atom s_x) (.atom sy_y) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp
      (propIff (.atom y) (.atom x)) (propIff (.atom s_y) (.atom s_x)))
      (.imp (.imp (.and (.atom y) Proposition.verum)
          (propIff (.atom sy_y) (.and (.atom s_y) Proposition.verum)))
        (.or (Proposition.neg (.atom x)) (.or (Proposition.neg (.atom y))
          (.or (.atom sy_y) (.or (Proposition.neg (.atom s_x)) .falsum)))))) _ _ at h
    rw [← indExtAndFormula_single_pos y sy_y s_y] at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    have hsz1 : propSize (indExtAndFormula [(y, true)] sy_y [(s_y, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(y, true)] sy_y [(s_y, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₃, hg1, hc1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₂)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp
                    · rw [List.mem_singleton.1 hδ]; exact hgS.subset fp)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himpv
                    · rw [List.mem_singleton.1 hδ]; exact hfpv)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF1
  obtain ⟨L₄, hgR1, hr1⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₃)
    [(x, false), (y, false), (sy_y, true), (s_x, false)] y false hc1 hyU
    (by simp [hsyy_ney.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact hx_ndy hlE
        · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hyU)
        · exact hy_not_yy
        · exact hsx_ndy hlE)
  have hfilt1 : ([(x, false), (y, false), (sy_y, true), (s_x, false)].filter (· ≠ (y, false))) =
      [(x, false), (sy_y, true), (s_x, false)] := by simp [hx_ney, hsyy_ney, hsx_ney]
  rw [hfilt1] at hr1
  have hF2 : FregeBounded [.imp (propIff (.atom y) (.atom x)) (propIff (.atom s_y) (.atom s_x)),
        indExtAndFormula [(y, false)] sy_ny [(s_y, true)]]
      (clauseToProp [(x, true), (y, true), (sy_ny, true), (s_x, false)])
      (nN + 4) (32 * (BN + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hN [.imp (propIff (.atom y) (.atom x)) (propIff (.atom s_y) (.atom s_x)),
      indExtAndFormula [(y, false)] sy_ny [(s_y, true)]]
      (.atom y) (.atom x) (.atom s_y) (.atom s_x) (.atom sy_ny) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp
      (propIff (.atom y) (.atom x)) (propIff (.atom s_y) (.atom s_x)))
      (.imp (.imp (.and (Proposition.neg (.atom y)) Proposition.verum)
          (propIff (.atom sy_ny) (.and (.atom s_y) Proposition.verum)))
        (.or (.atom x) (.or (.atom y)
          (.or (.atom sy_ny) (.or (Proposition.neg (.atom s_x)) .falsum)))))) _ _ at h
    rw [← indExtAndFormula_single_neg y sy_ny s_y] at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    have hsz2 : propSize (indExtAndFormula [(y, false)] sy_ny [(s_y, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(y, false)] sy_ny [(s_y, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₅, hg2, hc2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₄)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact (hg1.trans hgR1).subset himp
                    · rw [List.mem_singleton.1 hδ]; exact ((hgS.trans hg1).trans hgR1).subset fn)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himpv
                    · rw [List.mem_singleton.1 hδ]; exact hfnv)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF2
  obtain ⟨L₆, hgR2, hr2⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₅)
    [(x, true), (y, true), (sy_ny, true), (s_x, false)] y true hc2 hyU
    (by simp [hsx_ney.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact hx_ndy hlE
        · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hyU)
        · exact hy_not_yny
        · exact hsx_ndy hlE)
  have hfilt2 : ([(x, true), (y, true), (sy_ny, true), (s_x, false)].filter (· ≠ (y, true))) =
      [(x, true), (sy_ny, true), (s_x, false)] := by simp [hx_ney, hsyny_ney, hsx_ney]
  rw [hfilt2] at hr2
  refine ⟨L₆, ((((hgS.trans hg1).trans hgR1).trans hg2).trans hgR2).mono ?_ ?_,
    (hg2.trans hgR2).subset hr1, hr2⟩
  · simp only [List.length_cons, List.length_nil]
    have h1 : nP + 4 + kRed * 5 + (nN + 4) + kRed * 5 ≤ (nP + nN + 10 * kRed + 16) * ψ.size :=
      (by omega : _ ≤ nP + nN + 10 * kRed + 16).trans (Nat.le_mul_of_pos_right _ hψ1)
    dsimp only [k]; simp only [Nat.add_mul] at h1 ⊢; omega
  · simp only [List.length_cons, List.length_nil]; dsimp only [B]; omega

/-- **Lemma 14 (`lem:Aunfold`, `mainlncs.tex:2035`)**: universal quantifier unfolding:
`(¬s_y^{∀y} ∧ (x ↔ ¬s_y^y)) → ¬s_x` is derivable in `IndExtFrege + ∀red` in `O(ψ.size)` steps
and `O(1)` formula size. -/
theorem lem_Aunfold :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {ψ : QBF ℕ} {x y s_x s_y sy_y sy_ny sy_all : ℕ},
      x ∈ pfx1.univVars → y ∈ pfx1.univVars → x ≠ y →
      y ∉ ψ.freeVars → x ∉ qbfBoundVars ψ → y ∉ qbfBoundVars ψ →
      y ∉ pfx1.depSet s_x →
      QBFExtEnc pfx1 L₁ (qbfSubst x (.var y) ψ) s_y →
      QBFExtEnc pfx1 L₁ ψ s_x →
      sy_y ∈ pfx1.existVars → sy_ny ∈ pfx1.existVars → sy_all ∈ pfx1.existVars →
      y ∉ pfx1.deps sy_y → y ∉ pfx1.deps sy_ny →
      indExtAndFormula [(y, true)] sy_y [(s_y, true)] ∈ L₁ →
      indExtAndFormula [(y, false)] sy_ny [(s_y, true)] ∈ L₁ →
      indExtAndFormula [] sy_all [(sy_ny, true), (sy_y, true)] ∈ L₁ →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (k * ψ.size) B ∧
        Proposition.imp
          (.and (Proposition.neg (.atom sy_all)) (propIff (.atom x) (Proposition.neg (.atom sy_y))))
          (Proposition.neg (.atom s_x)) ∈ L₂ := by
  obtain ⟨kU, BU, hU⟩ := unfold_pair
  obtain ⟨nF, BF, hF⟩ := frege_taut5U _ sch_aunfold_fin
  refine ⟨kU + nF + 8, max BU (32 * (BF + 16)),
    fun {pfx0 pfx1 φ L₁ ψ x y s_x s_y sy_y sy_ny sy_all} hxU hyU hxy hyFree hxBound hyBound
      hyDsx hSy hSx hsyyE hsynyE hsyaE hy_not_yy hy_not_yny fp fn fall => ?_⟩
  have hψ1 : 1 ≤ ψ.size := qbfSize_pos_g ψ
  have hxAll : x ∈ pfx1.allVars := Finset.mem_union_left _ hxU
  have hsxAll : s_x ∈ pfx1.allVars := hSx.var_in_allVars
  have hsyyAll : sy_y ∈ pfx1.allVars := Finset.mem_union_right _ hsyyE
  have hsynyAll : sy_ny ∈ pfx1.allVars := Finset.mem_union_right _ hsynyE
  have hsyaAll : sy_all ∈ pfx1.allVars := Finset.mem_union_right _ hsyaE
  have hyDx : y ∉ pfx1.depSet x := by rw [pfx1.depSet_univ hxU]; simp [hxy.symm]
  have hdisjX : Disjoint (qbfBoundVars ψ) (pfx1.depSet x) := by
    rw [pfx1.depSet_univ hxU]; simp [hxBound]
  obtain ⟨L₂, hg1, hcl1, hcl2⟩ := hU (pfx0 := pfx0) (φ := φ) hyU hxAll hyDx hyFree hyBound hdisjX
    hyDsx hSy hSx hsyyE hsynyE hy_not_yy hy_not_yny fp fn
  let Γ := [clauseToProp [(x, false), (sy_y, true), (s_x, false)],
    clauseToProp [(x, true), (sy_ny, true), (s_x, false)],
    indExtAndFormula [] sy_all [(sy_ny, true), (sy_y, true)]]
  have hFB : FregeBounded Γ
      (.imp (.and (Proposition.neg (.atom sy_all))
        (propIff (.atom x) (Proposition.neg (.atom sy_y))))
        (Proposition.neg (.atom s_x))) (nF + 6) (32 * (BF + 16)) := by
    dsimp only [Γ]
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hF [(.or (Proposition.neg (.atom x))
        (.or (.atom sy_y) (.or (Proposition.neg (.atom s_x)) .falsum))),
      (.or (.atom x) (.or (.atom sy_ny) (.or (Proposition.neg (.atom s_x)) .falsum))),
      indExtAndFormula [] sy_all [(sy_ny, true), (sy_y, true)]]
      (.atom x) (.atom s_x) (.atom sy_y) (.atom sy_ny) (.atom sy_all) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp
      (.or (Proposition.neg (.atom x))
        (.or (.atom sy_y) (.or (Proposition.neg (.atom s_x)) .falsum)))
      (.imp (.or (.atom x) (.or (.atom sy_ny) (.or (Proposition.neg (.atom s_x)) .falsum)))
        (.imp (.imp Proposition.verum
            (propIff (.atom sy_all) (.and (.atom sy_ny) (.and (.atom sy_y) Proposition.verum))))
          (.imp (.and (Proposition.neg (.atom sy_all))
              (propIff (.atom x) (Proposition.neg (.atom sy_y))))
            (Proposition.neg (.atom s_x)))))) _ _ at h
    rw [← indExtAndFormula_pair_a sy_all sy_ny sy_y] at h
    refine (((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mono
      (fun _ z => z) (by omega) ?_
    have hsz : propSize (indExtAndFormula [] sy_all [(sy_ny, true), (sy_y, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [] sy_all [(sy_ny, true), (sy_y, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_and, propSize_propIff, propSize_atom,
      propSize_falsum, propSize_bot,
      propSize_or]
    omega
  obtain ⟨L₃, hg2, hgoal⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₂)
    (fun δ hδ => by
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact hcl1
      · exact hcl2
      · exact hg1.subset fall)
    (fun δ hδ => by
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · intro w hw
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      · intro w hw
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      · intro w hw
        have := propVars_indExtAndFormula_subset [] sy_all [(sy_ny, true), (sy_y, true)] hw
        simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
        rcases this with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      simp only [propVars_imp, propVars_and, propIff_eq_and_imp, propVars_atom, propVars_bot,
        Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
      rcases hw with (rfl | ((rfl | rfl) | (rfl | rfl))) | rfl <;> assumption) hFB
  refine ⟨L₃, (hg1.trans hg2).mono ?_ le_rfl, hgoal⟩
  have h1 : nF + 6 ≤ (nF + 8) * ψ.size := (by omega : nF + 6 ≤ nF + 8).trans
    (Nat.le_mul_of_pos_right _ hψ1)
  simp only [Nat.add_mul] at h1 ⊢; omega

/-- **Lemma 15 (`lem:Eunfold`, `mainlncs.tex:2065`)**: existential quantifier unfolding:
`¬s_y^{∃y} → ¬s_x` is derivable in `IndExtFrege + ∀red` in `O(ψ.size)` steps and `O(1)` formula
size. -/
theorem lem_Eunfold :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {ψ : QBF ℕ} {x y s_x s_y sy_y sy_ny sy_ex : ℕ},
      x ∈ pfx1.existVars → y ∈ pfx1.univVars →
      y ∉ pfx1.deps x → y ∉ ψ.freeVars → y ∉ qbfBoundVars ψ →
      Disjoint (qbfBoundVars ψ) (pfx1.deps x) →
      y ∉ pfx1.depSet s_x →
      QBFExtEnc pfx1 L₁ (qbfSubst x (.var y) ψ) s_y →
      QBFExtEnc pfx1 L₁ ψ s_x →
      sy_y ∈ pfx1.existVars → sy_ny ∈ pfx1.existVars → sy_ex ∈ pfx1.existVars →
      y ∉ pfx1.deps sy_y → y ∉ pfx1.deps sy_ny →
      indExtAndFormula [(y, true)] sy_y [(s_y, true)] ∈ L₁ →
      indExtAndFormula [(y, false)] sy_ny [(s_y, true)] ∈ L₁ →
      indExtOrFormula [] sy_ex [(sy_ny, true), (sy_y, true)] ∈ L₁ →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (k * ψ.size) B ∧
        Proposition.imp (Proposition.neg (.atom sy_ex)) (Proposition.neg (.atom s_x)) ∈ L₂ := by
  obtain ⟨kU, BU, hU⟩ := unfold_pair
  obtain ⟨nF, BF, hF⟩ := frege_taut5U _ sch_eunfold_fin
  refine ⟨kU + nF + 8, max BU (32 * (BF + 16)),
    fun {pfx0 pfx1 φ L₁ ψ x y s_x s_y sy_y sy_ny sy_ex} hxE hyU hyDx hyFree hyBound hdisjX
      hyDsx hSy hSx hsyyE hsynyE hsyeE hy_not_yy hy_not_yny fp fn fex => ?_⟩
  have hψ1 : 1 ≤ ψ.size := qbfSize_pos_g ψ
  have hxAll : x ∈ pfx1.allVars := Finset.mem_union_right _ hxE
  have hsxAll : s_x ∈ pfx1.allVars := hSx.var_in_allVars
  have hsyyAll : sy_y ∈ pfx1.allVars := Finset.mem_union_right _ hsyyE
  have hsynyAll : sy_ny ∈ pfx1.allVars := Finset.mem_union_right _ hsynyE
  have hsyeAll : sy_ex ∈ pfx1.allVars := Finset.mem_union_right _ hsyeE
  have hyDx' : y ∉ pfx1.depSet x := by rwa [pfx1.depSet_exist hxE]
  have hdisjX' : Disjoint (qbfBoundVars ψ) (pfx1.depSet x) := by rwa [pfx1.depSet_exist hxE]
  obtain ⟨L₂, hg1, hcl1, hcl2⟩ := hU (pfx0 := pfx0) (φ := φ) hyU hxAll hyDx' hyFree hyBound hdisjX'
    hyDsx hSy hSx hsyyE hsynyE hy_not_yy hy_not_yny fp fn
  let Γ := [clauseToProp [(x, false), (sy_y, true), (s_x, false)],
    clauseToProp [(x, true), (sy_ny, true), (s_x, false)],
    indExtOrFormula [] sy_ex [(sy_ny, true), (sy_y, true)]]
  have hFB : FregeBounded Γ
      (.imp (Proposition.neg (.atom sy_ex)) (Proposition.neg (.atom s_x)))
      (nF + 6) (32 * (BF + 16)) := by
    dsimp only [Γ]
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hF [(.or (Proposition.neg (.atom x))
        (.or (.atom sy_y) (.or (Proposition.neg (.atom s_x)) .falsum))),
      (.or (.atom x) (.or (.atom sy_ny) (.or (Proposition.neg (.atom s_x)) .falsum))),
      indExtOrFormula [] sy_ex [(sy_ny, true), (sy_y, true)]]
      (.atom x) (.atom s_x) (.atom sy_y) (.atom sy_ny) (.atom sy_ex) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp
      (.or (Proposition.neg (.atom x))
        (.or (.atom sy_y) (.or (Proposition.neg (.atom s_x)) .falsum)))
      (.imp (.or (.atom x) (.or (.atom sy_ny) (.or (Proposition.neg (.atom s_x)) .falsum)))
        (.imp (.imp Proposition.verum
          (propIff (.atom sy_ex) (.or (.atom sy_ny) (.or (.atom sy_y) .falsum))))
          (.imp (Proposition.neg (.atom sy_ex)) (Proposition.neg (.atom s_x)))))) _ _ at h
    rw [← indExtOrFormula_pair_a sy_ex sy_ny sy_y] at h
    refine (((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mono
      (fun _ z => z) (by omega) ?_
    have hsz : propSize (indExtOrFormula [] sy_ex [(sy_ny, true), (sy_y, true)]) ≤ 40 :=
      (propSize_indExtOrFormula_le [] sy_ex [(sy_ny, true), (sy_y, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_atom, propSize_falsum, propSize_bot, propSize_or]
    omega
  obtain ⟨L₃, hg2, hgoal⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₂)
    (fun δ hδ => by
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact hcl1
      · exact hcl2
      · exact hg1.subset fex)
    (fun δ hδ => by
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · intro w hw
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      · intro w hw
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      · intro w hw
        have := propVars_indExtOrFormula_subset [] sy_ex [(sy_ny, true), (sy_y, true)] hw
        simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
        rcases this with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      simp only [propVars_imp, propVars_atom, propVars_bot,
        Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
      rcases hw with rfl | rfl <;> assumption) hFB
  refine ⟨L₃, (hg1.trans hg2).mono ?_ le_rfl, hgoal⟩
  have h1 : nF + 6 ≤ (nF + 8) * ψ.size := (by omega : nF + 6 ≤ nF + 8).trans
    (Nat.le_mul_of_pos_right _ hψ1)
  simp only [Nat.add_mul] at h1 ⊢; omega

end Papers.arxiv_2505_20069
