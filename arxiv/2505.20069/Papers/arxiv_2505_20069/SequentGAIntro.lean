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
# Lemma 11 (`lem:Aintro`, `mainlncs.tex:1954`): `(⊢ ∀)` and `(∃ ⊢)` in `IndExtFrege + ∀red`

This module proves **Lemma 11** (`lem_Aintro_allR` and `lem_Aintro_exL`, `mainlncs.tex:1954`):
`IndExtFrege + ∀red` p-simulates the right universal `(⊢ ∀)` and left existential `(∃ ⊢)` rules
of the QBF sequent calculus **G**.

## Main results

- `Papers.arxiv_2505_20069.lem_Aintro_allR`
- `Papers.arxiv_2505_20069.lem_Aintro_exL`
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

private theorem indExtAndFormula_single_a (l : Literal ℕ) (u a : ℕ) :
    indExtAndFormula [l] u [(a, true)] =
      .imp (.and (litToProp l) Proposition.verum)
        (propIff (.atom u) (.and (.atom a) Proposition.verum)) := by
  simp [indExtAndFormula_eq_imp, propConj_cons, propConj_nil, litToProp_true]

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

private def vec5A {W : Type*} (A B C D E : Proposition W) : Fin 5 → Proposition W
  | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => C | ⟨3, _⟩ => D | ⟨4, _⟩ => E

private theorem frege_taut5A (S : Proposition (Fin 5)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W))
      (A B' C D E : Proposition W) (M : ℕ),
      propSize A ≤ M → propSize B' ≤ M → propSize C ≤ M →
      propSize D ≤ M → propSize E ≤ M → 1 ≤ M →
      FregeBounded Γ (S.subst (vec5A A B' C D E)) n (M * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C D E M hA hB hC hD hE hM => h Γ (vec5A A B' C D E) M
    (fun i => match i with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC | ⟨3, _⟩ => hD | ⟨4, _⟩ => hE) hM⟩

private theorem sch_ai_pos_iff :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.imp (.and (.atom 0) Proposition.verum)
          (propIff (.atom 4) (.and (.atom 2) Proposition.verum)))
        (.or (Proposition.neg (.atom 1))
          (.or (Proposition.neg (.atom 0))
            (.or (Proposition.neg (.atom 3)) (.or (.atom 4) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_ai_neg_iff :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.imp (.and (Proposition.neg (.atom 0)) Proposition.verum)
          (propIff (.atom 4) (.and (.atom 2) Proposition.verum)))
        (.or (.atom 1)
          (.or (.atom 0)
            (.or (Proposition.neg (.atom 3)) (.or (.atom 4) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_ai_pos_eq :
    IsTautology (Proposition.imp (propIff (.atom (1 : Fin 4)) (.atom 2))
      (.imp (.imp (.and (.atom 0) Proposition.verum)
          (propIff (.atom 3) (.and (.atom 1) Proposition.verum)))
        (.or (Proposition.neg (.atom 0))
          (.or (Proposition.neg (.atom 2)) (.or (.atom 3) .falsum))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_ai_neg_eq :
    IsTautology (Proposition.imp (propIff (.atom (1 : Fin 4)) (.atom 2))
      (.imp (.imp (.and (Proposition.neg (.atom 0)) Proposition.verum)
          (propIff (.atom 3) (.and (.atom 1) Proposition.verum)))
        (.or (.atom 0)
          (.or (Proposition.neg (.atom 2)) (.or (.atom 3) .falsum))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_ei_pos_iff :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.imp (.and (.atom 0) Proposition.verum)
          (propIff (.atom 4) (.and (.atom 2) Proposition.verum)))
        (.or (Proposition.neg (.atom 1))
          (.or (Proposition.neg (.atom 0))
            (.or (.atom 3) (.or (Proposition.neg (.atom 4)) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_ei_neg_iff :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.imp (.and (Proposition.neg (.atom 0)) Proposition.verum)
          (propIff (.atom 4) (.and (.atom 2) Proposition.verum)))
        (.or (.atom 1)
          (.or (.atom 0)
            (.or (.atom 3) (.or (Proposition.neg (.atom 4)) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_ei_pos_eq :
    IsTautology (Proposition.imp (propIff (.atom (1 : Fin 4)) (.atom 2))
      (.imp (.imp (.and (.atom 0) Proposition.verum)
          (propIff (.atom 3) (.and (.atom 1) Proposition.verum)))
        (.or (Proposition.neg (.atom 0))
          (.or (.atom 2) (.or (Proposition.neg (.atom 3)) .falsum))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_ei_neg_eq :
    IsTautology (Proposition.imp (propIff (.atom (1 : Fin 4)) (.atom 2))
      (.imp (.imp (.and (Proposition.neg (.atom 0)) Proposition.verum)
          (propIff (.atom 3) (.and (.atom 1) Proposition.verum)))
        (.or (.atom 0)
          (.or (.atom 2) (.or (Proposition.neg (.atom 3)) .falsum))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_all_comb :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.or (.atom 0)
        (.or (Proposition.neg (.atom 1)) (.or (Proposition.neg (.atom 2)) .falsum)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_ex_comb :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 3)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.or (Proposition.neg (.atom 0)) (.or (.atom 1) (.or (.atom 2) .falsum)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl


/-- **Lemma 11, `(⊢ ∀)` case (`mainlncs.tex:1954`)**: p-simulation of the right universal rule
`(Γ ⊢ A[x/p], Ψ) ⟹ (Γ ⊢ ∀ x. A, Ψ)` in `IndExtFrege + ∀red`. -/
theorem lem_Aintro_allR :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {enc : QBF ℕ → ℕ} {Γ Ψ : List (QBF ℕ)} {x p : ℕ} {A : QBF ℕ} {a ax anx c a' : ℕ},
      clauseToProp (sequentClause enc (Γ, qbfSubst x (.var p) A :: Ψ)) ∈ L₁ →
      x ∈ pfx1.univVars → p ∈ pfx1.univVars →
      p ∉ qbfBoundVars A → x ∉ qbfBoundVars A →
      (∀ F ∈ Γ, p ∉ F.freeVars ∧ F.freeVars ⊆ pfx1.univVars ∧ QBFExtEnc pfx1 L₁ F (enc F)) →
      (∀ F ∈ Ψ, p ∉ F.freeVars ∧ F.freeVars ⊆ pfx1.univVars ∧ QBFExtEnc pfx1 L₁ F (enc F)) →
      p ∉ (QBF.all x A).freeVars → A.freeVars ⊆ pfx1.univVars →
      QBFExtEnc pfx1 L₁ A a →
      QBFExtEnc pfx1 L₁ (qbfSubst x (.var p) A) a' → enc (qbfSubst x (.var p) A) = a' →
      ax ∈ pfx1.existVars → anx ∈ pfx1.existVars → c ∈ pfx1.existVars → enc (.all x A) = c →
      pfx1.deps ax = pfx1.depSet a \ {x} → pfx1.deps anx = pfx1.depSet a \ {x} →
      pfx1.deps c = pfx1.depSet a \ {x} →
      indExtAndFormula [(x, true)] ax [(a, true)] ∈ L₁ →
      indExtAndFormula [(x, false)] anx [(a, true)] ∈ L₁ →
      indExtAndFormula [] c [(anx, true), (ax, true)] ∈ L₁ →
      let M := Γ.length + Ψ.length + A.size + 1
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (k * M ^ 2) (B * M) ∧
        clauseToProp (sequentClause enc (Γ, .all x A :: Ψ)) ∈ L₂ := by
  obtain ⟨cU, BU, hU⟩ := qbfExtEnc_unique
  obtain ⟨cS, BS, hS⟩ := qbfExtEnc_subst_equiv
  obtain ⟨nPI, BPI, hPI⟩ := frege_taut5A _ sch_ai_pos_iff
  obtain ⟨nNI, BNI, hNI⟩ := frege_taut5A _ sch_ai_neg_iff
  obtain ⟨nPE, BPE, hPE⟩ := frege_taut4 _ sch_ai_pos_eq
  obtain ⟨nNE, BNE, hNE⟩ := frege_taut4 _ sch_ai_neg_eq
  obtain ⟨nC, BC, hC⟩ := frege_taut3 _ sch_all_comb
  obtain ⟨kRed, BRed, hRed⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  obtain ⟨kRW, BRW, hRW⟩ := indExtGrows_clause_res_weaken
  let k := 64 * (cU + cS + nPI + nNI + nPE + nNE + nC + kRed + kRW + 16)
  let B := 64 * (BU + BS + BPI + BNI + BPE + BNE + BC + BRed + BRW + 48)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁ enc Γ Ψ x p A a ax anx c a'} hprem hxU hpU hpB hxB
      hΓ hΨ hpAll hAU hA hA' hencA' haxE hanxE hcE hencC dax danx dc f1 f2 f3 => ?_⟩
  intro M
  have hA1 : 1 ≤ A.size := qbfSize_pos_g A
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have haAll : a ∈ pfx1.allVars := hA.var_in_allVars
  have ha'All : a' ∈ pfx1.allVars := hA'.var_in_allVars
  have haxAll : ax ∈ pfx1.allVars := Finset.mem_union_right _ haxE
  have hanxAll : anx ∈ pfx1.allVars := Finset.mem_union_right _ hanxE
  have hcAll : c ∈ pfx1.allVars := Finset.mem_union_right _ hcE
  have hpAllv : p ∈ pfx1.allVars := Finset.mem_union_left _ hpU
  have hxAllv : x ∈ pfx1.allVars := Finset.mem_union_left _ hxU
  have hA'U : (qbfSubst x (.var p) A).freeVars ⊆ pfx1.univVars := by
    refine (qbfFreeVars_subst_subset x (.var p) A).trans ?_
    exact Finset.union_subset ((Finset.erase_subset _ _).trans hAU) (by simpa)
  have hda : pfx1.depSet a = A.freeVars := defExtQBF_depSet_eq_freeVars hA hAU
  have hda' : pfx1.depSet a' = (qbfSubst x (.var p) A).freeVars :=
    defExtQBF_depSet_eq_freeVars hA' hA'U
  have hpx_not_ax : p ∉ pfx1.deps ax := by
    rw [dax, hda, Finset.sdiff_singleton_eq_erase]; simpa [QBF.freeVars_all] using hpAll
  have hpx_not_anx : p ∉ pfx1.deps anx := by
    rw [danx, hda, Finset.sdiff_singleton_eq_erase]; simpa [QBF.freeVars_all] using hpAll
  -- Step 1: derive `[(p, false), (a', false), (ax, true)]` and `[(p, true), (a', false), (anx,
  -- true)]`.
  have hpair : ∃ L₂,
      IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ ((cU + cS + nPI + nNI + nPE + nNE + 10 * kRed + 24) * M)
          (32 * (BU + BS + BPI + BNI + BPE + BNE + BRed + 32)) ∧
        clauseToProp [(p, false), (a', false), (ax, true)] ∈ L₂ ∧
        clauseToProp [(p, true), (a', false), (anx, true)] ∈ L₂ := by
    by_cases hpx : p = x
    · subst hpx
      have hA'_eq : qbfSubst p (.var p) A = A := qbfSubst_var_self p A
      obtain ⟨L₂, hgU, hiff⟩ := hU (pfx0 := pfx0) (φ := φ) hA (hA'_eq ▸ hA')
      have hf1v : propVars (indExtAndFormula [(p, true)] ax [(a, true)]) ⊆ pfx1.allVars := by
        intro w hw
        have := propVars_indExtAndFormula_subset [(p, true)] ax [(a, true)] hw
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hf2v : propVars (indExtAndFormula [(p, false)] anx [(a, true)]) ⊆ pfx1.allVars := by
        intro w hw
        have := propVars_indExtAndFormula_subset [(p, false)] anx [(a, true)] hw
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hiffv : propVars (propIff (.atom a) (.atom a')) ⊆ pfx1.allVars := fun w hw => by
        simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption
      have hF1 : FregeBounded [propIff (.atom a) (.atom a'),
            indExtAndFormula [(p, true)] ax [(a, true)]]
          (clauseToProp [(p, false), (a', false), (ax, true)]) (nPE + 4) (32 * (BPE + 8)) := by
        simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
        have h := hPE [propIff (.atom a) (.atom a'), indExtAndFormula [(p, true)] ax [(a, true)]]
          (.atom p) (.atom a) (.atom a') (.atom ax)
        change FregeBounded _ (.imp (propIff (.atom a) (.atom a'))
          (.imp (.imp (.and (.atom p) Proposition.verum)
            (propIff (.atom ax) (.and (.atom a) Proposition.verum)))
            (.or (Proposition.neg (.atom p))
              (.or (Proposition.neg (.atom a')) (.or (.atom ax) .falsum))))) _ _ at h
        rw [show (.imp (.and (.atom p) Proposition.verum)
          (propIff (.atom ax) (.and (.atom a) Proposition.verum))) =
            indExtAndFormula [(p, true)] ax [(a, true)] by
              simpa [litToProp_true] using (indExtAndFormula_single_a (p, true) ax a).symm] at h
        refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ x => x)
          (by omega) ?_
        have hsz1 : propSize (indExtAndFormula [(p, true)] ax [(a, true)]) ≤ 40 :=
          (propSize_indExtAndFormula_le [(p, true)] ax [(a, true)]).trans (by simp)
        simp only [propSize_atom, max_self, one_mul, propSize_imp, propSize_propIff,
          propSize_or, propSize_falsum, propSize_bot]
        omega
      have hF2 : FregeBounded [propIff (.atom a) (.atom a'),
            indExtAndFormula [(p, false)] anx [(a, true)]]
          (clauseToProp [(p, true), (a', false), (anx, true)]) (nNE + 4) (32 * (BNE + 8)) := by
        simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
        have h := hNE [propIff (.atom a) (.atom a'), indExtAndFormula [(p, false)] anx [(a, true)]]
          (.atom p) (.atom a) (.atom a') (.atom anx)
        change FregeBounded _ (.imp (propIff (.atom a) (.atom a'))
          (.imp (.imp (.and (Proposition.neg (.atom p)) Proposition.verum)
            (propIff (.atom anx) (.and (.atom a) Proposition.verum)))
            (.or (.atom p) (.or (Proposition.neg (.atom a')) (.or (.atom anx) .falsum))))) _ _ at h
        rw [show (.imp (.and (Proposition.neg (.atom p)) Proposition.verum)
          (propIff (.atom anx) (.and (.atom a) Proposition.verum))) =
            indExtAndFormula [(p, false)] anx [(a, true)] by
              simpa [litToProp_false] using (indExtAndFormula_single_a (p, false) anx a).symm] at h
        refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ x => x)
          (by omega) ?_
        have hsz2 : propSize (indExtAndFormula [(p, false)] anx [(a, true)]) ≤ 40 :=
          (propSize_indExtAndFormula_le [(p, false)] anx [(a, true)]).trans (by simp)
        simp only [propSize_atom, max_self, one_mul, propSize_imp, propSize_propIff,
          propSize_or, propSize_falsum, propSize_bot]
        omega
      obtain ⟨L₃, hg1, hm1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₂)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hiff
                        · rw [List.mem_singleton.1 hδ]; exact hgU.subset f1)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hiffv
                        · rw [List.mem_singleton.1 hδ]; exact hf1v)
        (fun w hw => by
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> assumption) hF1
      obtain ⟨L₄, hg2, hm2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₃)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hg1.subset hiff
                        · rw [List.mem_singleton.1 hδ]; exact (hgU.trans hg1).subset f2)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hiffv
                        · rw [List.mem_singleton.1 hδ]; exact hf2v)
        (fun w hw => by
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> assumption) hF2
      refine ⟨L₄, ((hgU.trans hg1).trans hg2).mono ?_ ?_, hg2.subset hm1, hm2⟩
      · have h1 : cU * A.size ≤ cU * M := Nat.mul_le_mul_left cU (by omega)
        have h2 : nPE + 4 + (nNE + 4) ≤ (nPE + nNE + 24) * M :=
          (by omega : nPE + 4 + (nNE + 4) ≤ nPE + nNE + 24).trans (Nat.le_mul_of_pos_right _ hM1)
        simp only [Nat.add_mul] at *; omega
      · omega
    · -- Case `p ≠ x`: use `qbfExtEnc_subst_equiv`, then reduce `x`.
      have hdisj : Disjoint (qbfBoundVars A) (insert x (pfx1.depSet p)) := by
        rw [pfx1.depSet_univ hpU]
        exact Finset.disjoint_right.2 fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
      obtain ⟨L₂, hgS, himp⟩ := hS (pfx0 := pfx0) (φ := φ) hxU (.var p hpAllv) hA hA' hdisj
      simp only [QBF.size, mul_one] at hgS
      have hx_not_a' : x ∉ pfx1.depSet a' := by
        rw [hda']
        intro hx'
        have := qbfFreeVars_subst_subset x (.var p) A hx'
        simp only [Finset.mem_union, Finset.mem_erase, QBF.freeVars_var,
          Finset.mem_singleton] at this
        rcases this with ⟨hne, _⟩ | heq
        · exact hne rfl
        · exact hpx heq.symm
      obtain ⟨ha'nex, ha'nd⟩ := ne_and_not_dep_of_not_mem_depSet hxU hx_not_a'
      have hx_not_ax : x ∉ pfx1.deps ax := by rw [dax]; simp
      have hx_not_anx : x ∉ pfx1.deps anx := by rw [danx]; simp
      have hax_nex : ax ≠ x := fun h => Finset.disjoint_left.1 pfx1.disjoint hxU (h ▸ haxE)
      have hanx_nex : anx ≠ x := fun h => Finset.disjoint_left.1 pfx1.disjoint hxU (h ▸ hanxE)
      have himpv : propVars (.imp (propIff (.atom x) (.atom p))
          (propIff (.atom a) (.atom a'))) ⊆ pfx1.allVars := fun w hw => by
        simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> assumption
      have hf1v : propVars (indExtAndFormula [(x, true)] ax [(a, true)]) ⊆ pfx1.allVars := by
        intro w hw
        have := propVars_indExtAndFormula_subset [(x, true)] ax [(a, true)] hw
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hf2v : propVars (indExtAndFormula [(x, false)] anx [(a, true)]) ⊆ pfx1.allVars := by
        intro w hw
        have := propVars_indExtAndFormula_subset [(x, false)] anx [(a, true)] hw
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hF1 : FregeBounded [.imp (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')),
            indExtAndFormula [(x, true)] ax [(a, true)]]
          (clauseToProp [(p, false), (x, false), (a', false), (ax, true)])
          (nPI + 4) (32 * (BPI + 8)) := by
        simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
        have h := hPI [.imp (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')),
          indExtAndFormula [(x, true)] ax [(a, true)]]
          (.atom x) (.atom p) (.atom a) (.atom a') (.atom ax) 1
          (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
        change FregeBounded _ (.imp (.imp
          (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')))
          (.imp (.imp (.and (.atom x) Proposition.verum)
            (propIff (.atom ax) (.and (.atom a) Proposition.verum)))
            (.or (Proposition.neg (.atom p)) (.or (Proposition.neg (.atom x))
              (.or (Proposition.neg (.atom a')) (.or (.atom ax) .falsum)))))) _ _ at h
        rw [show (.imp (.and (.atom x) Proposition.verum)
          (propIff (.atom ax) (.and (.atom a) Proposition.verum))) =
            indExtAndFormula [(x, true)] ax [(a, true)] by
              simpa [litToProp_true] using (indExtAndFormula_single_a (x, true) ax a).symm] at h
        refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
          (by omega) ?_
        have hsz1 : propSize (indExtAndFormula [(x, true)] ax [(a, true)]) ≤ 40 :=
          (propSize_indExtAndFormula_le [(x, true)] ax [(a, true)]).trans (by simp)
        simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
          propSize_falsum, propSize_bot]
        omega
      have hF2 : FregeBounded [.imp (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')),
            indExtAndFormula [(x, false)] anx [(a, true)]]
          (clauseToProp [(p, true), (x, true), (a', false), (anx, true)])
          (nNI + 4) (32 * (BNI + 8)) := by
        simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
        have h := hNI [.imp (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')),
          indExtAndFormula [(x, false)] anx [(a, true)]]
          (.atom x) (.atom p) (.atom a) (.atom a') (.atom anx) 1
          (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
        change FregeBounded _ (.imp (.imp
          (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')))
          (.imp (.imp (.and (Proposition.neg (.atom x)) Proposition.verum)
            (propIff (.atom anx) (.and (.atom a) Proposition.verum)))
            (.or (.atom p) (.or (.atom x)
              (.or (Proposition.neg (.atom a')) (.or (.atom anx) .falsum)))))) _ _ at h
        rw [show (.imp (.and (Proposition.neg (.atom x)) Proposition.verum)
          (propIff (.atom anx) (.and (.atom a) Proposition.verum))) =
            indExtAndFormula [(x, false)] anx [(a, true)] by
              simpa [litToProp_false] using (indExtAndFormula_single_a (x, false) anx a).symm] at h
        refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
          (by omega) ?_
        have hsz2 : propSize (indExtAndFormula [(x, false)] anx [(a, true)]) ≤ 40 :=
          (propSize_indExtAndFormula_le [(x, false)] anx [(a, true)]).trans (by simp)
        simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
          propSize_falsum, propSize_bot]
        omega
      obtain ⟨L₃, hg1, hc1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₂)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact himp
                        · rw [List.mem_singleton.1 hδ]; exact hgS.subset f1)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact himpv
                        · rw [List.mem_singleton.1 hδ]; exact hf1v)
        (fun w hw => by
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF1
      obtain ⟨L₄, hgR1, hr1⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₃)
        [(p, false), (x, false), (a', false), (ax, true)] x false hc1 hxU
        (by simp [hax_nex.symm])
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl <;> assumption)
        (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl
            · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hpU)
            · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hxU)
            · exact ha'nd hlE
            · exact hx_not_ax)
      have hfilt1 : ([(p, false), (x, false), (a', false), (ax, true)].filter (· ≠ (x, false))) =
          [(p, false), (a', false), (ax, true)] := by simp [hpx, ha'nex, hax_nex]
      rw [hfilt1] at hr1
      obtain ⟨L₅, hg2, hc2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₄)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact (hg1.trans hgR1).subset himp
                        · rw [List.mem_singleton.1 hδ];
                          exact ((hgS.trans hg1).trans hgR1).subset f2)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact himpv
                        · rw [List.mem_singleton.1 hδ]; exact hf2v)
        (fun w hw => by
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF2
      obtain ⟨L₆, hgR2, hr2⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₅)
        [(p, true), (x, true), (a', false), (anx, true)] x true hc2 hxU
        (by simp [ha'nex.symm])
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl <;> assumption)
        (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl
            · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hpU)
            · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hxU)
            · exact ha'nd hlE
            · exact hx_not_anx)
      have hfilt2 : ([(p, true), (x, true), (a', false), (anx, true)].filter (· ≠ (x, true))) =
          [(p, true), (a', false), (anx, true)] := by simp [hpx, ha'nex, hanx_nex]
      rw [hfilt2] at hr2
      refine ⟨L₆, ((((hgS.trans hg1).trans hgR1).trans hg2).trans hgR2).mono ?_ ?_,
        (hg2.trans hgR2).subset hr1, hr2⟩
      · simp only [List.length_cons, List.length_nil]
        have h1 : cS * A.size ≤ cS * M := Nat.mul_le_mul_left cS (by omega)
        have h2 : nPI + 4 + kRed * 5 + (nNI + 4) + kRed * 5 ≤
            (nPI + nNI + 10 * kRed + 24) * M :=
          (by omega : _ ≤ nPI + nNI + 10 * kRed + 24).trans (Nat.le_mul_of_pos_right _ hM1)
        simp only [Nat.add_mul] at *; omega
      · simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨L₂, hgP, hcl1, hcl2⟩ := hpair
  -- Step 2: resolve both clauses with premise on `a'`, then reduce `p`.
  have hbase_v : ∀ l ∈ sequentClause enc (Γ, Ψ),
      l.1 ∈ pfx1.allVars ∧ l.1 ≠ p ∧ (l.1 ∈ pfx1.existVars → p ∉ pfx1.deps l.1) := by
    intro l hl
    simp only [sequentClause_eq_append, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
    · obtain ⟨hnp, hFU, hFE⟩ := hΓ F hF
      have hnd := not_mem_depSet_of_not_mem_freeVars hFE hFU hnp
      obtain ⟨hne, hnd'⟩ := ne_and_not_dep_of_not_mem_depSet hpU hnd
      exact ⟨hFE.var_in_allVars, hne, hnd'⟩
    · obtain ⟨hnp, hFU, hFE⟩ := hΨ F hF
      have hnd := not_mem_depSet_of_not_mem_freeVars hFE hFU hnp
      obtain ⟨hne, hnd'⟩ := ne_and_not_dep_of_not_mem_depSet hpU hnd
      exact ⟨hFE.var_in_allVars, hne, hnd'⟩
  have hprem_v : ∀ l ∈ sequentClause enc (Γ, qbfSubst x (.var p) A :: Ψ), l.1 ∈ pfx1.allVars := by
    intro l hl
    simp only [sequentClause_eq_append, List.map_cons, List.mem_append, List.mem_cons,
      List.mem_map] at hl
    rcases hl with ⟨F, hF, rfl⟩ | rfl | ⟨F, hF, rfl⟩
    · exact (hΓ F hF).2.2.var_in_allVars
    · exact hencA' ▸ ha'All
    · exact (hΨ F hF).2.2.var_in_allVars
  have hax_nep : ax ≠ p := fun h => Finset.disjoint_left.1 pfx1.disjoint hpU (h ▸ haxE)
  have hanx_nep : anx ≠ p := fun h => Finset.disjoint_left.1 pfx1.disjoint hpU (h ▸ hanxE)
  let R1 := (p, false) :: (ax, true) :: sequentClause enc (Γ, Ψ)
  let R2 := (p, true) :: (anx, true) :: sequentClause enc (Γ, Ψ)
  have hres1_sub : (sequentClause enc (Γ, qbfSubst x (.var p) A :: Ψ)).resolvent
      [(p, false), (a', false), (ax, true)] a' ⊆ R1 := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
    · simp only [sequentClause_eq_append, List.map_cons, List.mem_append, List.mem_cons] at h1
      rcases h1 with hG | rfl | hS
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hG))
      · exact absurd (by simp [hencA']) hne
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hS))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact absurd rfl hne
      · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hres2_sub : (sequentClause enc (Γ, qbfSubst x (.var p) A :: Ψ)).resolvent
      [(p, true), (a', false), (anx, true)] a' ⊆ R2 := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
    · simp only [sequentClause_eq_append, List.map_cons, List.mem_append, List.mem_cons] at h1
      rcases h1 with hG | rfl | hS
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hG))
      · exact absurd (by simp [hencA']) hne
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hS))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact absurd rfl hne
      · exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨L₃, hgW1, hR1⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₂)
    (sequentClause enc (Γ, qbfSubst x (.var p) A :: Ψ)) [(p, false), (a', false), (ax, true)] R1 a'
    (hgP.subset hprem) hcl1 hprem_v
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hpAllv
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact haxAll
          · exact (hbase_v l hl).1) hres1_sub
  obtain ⟨L₄, hgRed1, hRed1⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₃)
    R1 p false hR1 hpU
    (by intro h; rcases List.mem_cons.1 h with h | h
        · cases h
        · rcases List.mem_cons.1 h with h | h
          · exact hax_nep (congrArg Prod.fst h).symm
          · exact (hbase_v _ h).2.1 rfl)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hpAllv
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact haxAll
          · exact (hbase_v l hl).1)
    (by intro l hl hlE; rcases List.mem_cons.1 hl with rfl | hl
        · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hpU)
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hpx_not_ax
          · exact (hbase_v l hl).2.2 hlE)
  have hfiltR1 : R1.filter (· ≠ (p, false)) = (ax, true) :: sequentClause enc (Γ, Ψ) := by
    simp only [R1, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, Prod.mk.injEq, hax_nep, false_and, not_false_eq_true, decide_true,
        List.cons.injEq,
      true_and]
    exact List.filter_eq_self.2 fun l hl => decide_eq_true
      (fun h => (hbase_v l hl).2.1 (congrArg Prod.fst h))
  rw [hfiltR1] at hRed1
  obtain ⟨L₅, hgW2, hR2⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₄)
    (sequentClause enc (Γ, qbfSubst x (.var p) A :: Ψ)) [(p, true), (a', false), (anx, true)] R2 a'
    (((hgP.trans hgW1).trans hgRed1).subset hprem) ((hgW1.trans hgRed1).subset hcl2) hprem_v
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hpAllv
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hanxAll
          · exact (hbase_v l hl).1) hres2_sub
  obtain ⟨L₆, hgRed2, hRed2⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₅)
    R2 p true hR2 hpU
    (by intro h; rcases List.mem_cons.1 h with h | h
        · cases h
        · rcases List.mem_cons.1 h with h | h
          · exact hanx_nep (congrArg Prod.fst h).symm
          · exact (hbase_v _ h).2.1 rfl)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hpAllv
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hanxAll
          · exact (hbase_v l hl).1)
    (by intro l hl hlE; rcases List.mem_cons.1 hl with rfl | hl
        · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hpU)
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hpx_not_anx
          · exact (hbase_v l hl).2.2 hlE)
  have hfiltR2 : R2.filter (· ≠ (p, true)) = (anx, true) :: sequentClause enc (Γ, Ψ) := by
    simp only [R2, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, Prod.mk.injEq, hanx_nep, false_and, not_false_eq_true, decide_true,
        List.cons.injEq,
      true_and]
    exact List.filter_eq_self.2 fun l hl => decide_eq_true
      (fun h => (hbase_v l hl).2.1 (congrArg Prod.fst h))
  rw [hfiltR2] at hRed2
  -- Step 3: derive `[(c, true), (anx, false), (ax, false)]` and resolve with `hRed1`, `hRed2`.
  have hFC : FregeBounded [indExtAndFormula [] c [(anx, true), (ax, true)]]
      (clauseToProp [(c, true), (anx, false), (ax, false)]) (nC + 2) (32 * (BC + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hC [indExtAndFormula [] c [(anx, true), (ax, true)]] (.atom c) (.atom anx) (.atom ax)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.and (.atom anx) (.and (.atom ax) Proposition.verum))))
      (.or (.atom c) (.or (Proposition.neg (.atom anx))
        (.or (Proposition.neg (.atom ax)) .falsum)))) _ _ at h
    rw [← indExtAndFormula_pair_a c anx ax] at h
    refine (h.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ z => z) (by omega) ?_
    have hsz3 : propSize (indExtAndFormula [] c [(anx, true), (ax, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [] c [(anx, true), (ax, true)]).trans (by simp)
    simp only [propSize_atom, max_self, one_mul, propSize_imp, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₇, hgC, hCcl⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₆)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ]
      exact ((((hgP.trans hgW1).trans hgRed1).trans hgW2).trans hgRed2).subset f3)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ]
      intro w hw
      have := propVars_indExtAndFormula_subset [] c [(anx, true), (ax, true)] hw
      simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
        Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
      rcases this with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> assumption) hFC
  let mid := (c, true) :: (anx, false) :: sequentClause enc (Γ, Ψ)
  obtain ⟨L₈, hgW3, hmid⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₇)
    ((ax, true) :: sequentClause enc (Γ, Ψ)) [(c, true), (anx, false), (ax, false)] mid ax
    (((hgW2.trans hgRed2).trans hgC).subset hRed1) hCcl
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact haxAll
        · exact (hbase_v l hl).1)
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hcAll
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hanxAll
          · exact (hbase_v l hl).1)
    (by intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
        · rcases List.mem_cons.1 h1 with rfl | h1'
          · exact absurd rfl hne
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1')
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact absurd rfl hne)
  obtain ⟨L₉, hgW4, hfin⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₈)
    ((anx, true) :: sequentClause enc (Γ, Ψ)) mid (sequentClause enc (Γ, .all x A :: Ψ)) anx
    ((hgC.trans hgW3).subset hRed2) hmid
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hanxAll
        · exact (hbase_v l hl).1)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hcAll
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hanxAll
          · exact (hbase_v l hl).1)
    (by intro l hl
        simp only [sequentClause_eq_append, List.map_cons, List.mem_append, List.mem_cons] at hl
        rcases hl with hG | rfl | hS
        · exact (hbase_v l (List.mem_append_left _ hG)).1
        · exact hencC ▸ hcAll
        · exact (hbase_v l (List.mem_append_right _ hS)).1)
    (by intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
        · rcases List.mem_cons.1 h1 with rfl | h1'
          · exact absurd rfl hne
          · simp only [sequentClause_eq_append, List.map_cons, List.mem_append,
            List.mem_cons] at h1' ⊢
            rcases h1' with hG | hS
            · exact Or.inl hG
            · exact Or.inr (Or.inr hS)
        · rcases List.mem_cons.1 h2 with rfl | h2'
          · simp [sequentClause_eq_append, hencC]
          · rcases List.mem_cons.1 h2' with rfl | h2''
            · exact absurd rfl hne
            · simp only [sequentClause_eq_append, List.map_cons, List.mem_append,
              List.mem_cons] at h2'' ⊢
              rcases h2'' with hG | hS
              · exact Or.inl hG
              · exact Or.inr (Or.inr hS))
  have hseq_len : (sequentClause enc (Γ, Ψ)).length ≤ M := by
    simp only [sequentClause_eq_append, List.length_append, List.length_map]; omega
  have hgAll := ((((((hgP.trans hgW1).trans hgRed1).trans hgW2).trans hgRed2).trans hgC).trans
    hgW3).trans hgW4
  refine ⟨L₉, hgAll.mono ?_ ?_, hfin⟩
  · simp only [R1, R2, mid, sequentClause_eq_append, List.length_cons, List.length_append,
    List.length_map,
      List.length_nil, Nat.zero_add, Nat.reduceAdd] at *
    have hP_le : (cU + cS + nPI + nNI + nPE + nNE + 10 * kRed + 24) * M ≤
        (cU + cS + nPI + nNI + nPE + nNE + 10 * kRed + 24) * M ^ 2 :=
      Nat.mul_le_mul_left _ hM2
    have hW1_le : kRW * (Γ.length + (Ψ.length + 1) + 3 + (Γ.length + Ψ.length + 1 + 1) + 1) ^ 2 ≤
        16 * kRW * M ^ 2 := by
      calc _ ≤ kRW * (4 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * kRW * M ^ 2 := by ring
    have hW3_le : kRW * (Γ.length + Ψ.length + 1 + 3 + (Γ.length + Ψ.length + 1 + 1) + 1) ^ 2 ≤
        16 * kRW * M ^ 2 := by
      calc _ ≤ kRW * (4 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * kRW * M ^ 2 := by ring
    have hW4_le : kRW * (Γ.length + Ψ.length + 1 + (Γ.length + Ψ.length + 1 + 1) +
        (Γ.length + (Ψ.length + 1)) + 1) ^ 2 ≤ 16 * kRW * M ^ 2 := by
      calc _ ≤ kRW * (4 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * kRW * M ^ 2 := by ring
    have hR_le : kRed * (Γ.length + Ψ.length + 1 + 1 + 1) ≤ 3 * kRed * M ^ 2 := by
      calc _ ≤ kRed * (3 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * kRed * M := by ring
        _ ≤ 3 * kRed * M ^ 2 := Nat.mul_le_mul_left _ hM2
    have hC_le : nC + 2 ≤ (nC + 2) * M ^ 2 := Nat.le_mul_of_pos_right _ (hM1.trans hM2)
    have hsum : (cU + cS + nPI + nNI + nPE + nNE + 10 * kRed + 24) + 16 * kRW + 3 * kRed +
        16 * kRW + 3 * kRed + (nC + 2) + 16 * kRW + 16 * kRW ≤ k := by dsimp only [k]; omega
    have htot := Nat.mul_le_mul_right (M ^ 2) hsum
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.add_mul] at htot
    omega
  · simp only [R1, R2, mid, sequentClause_eq_append, List.length_cons, List.length_append,
    List.length_map,
      List.length_nil] at *
    have hB1 : 32 * (BU + BS + BPI + BNI + BPE + BNE + BRed + 32) ≤ B * M :=
      (by dsimp only [B]; omega : _ ≤ B).trans (Nat.le_mul_of_pos_right B hM1)
    have hB2 : 32 * (BC + 8) ≤ B * M :=
      (by dsimp only [B]; omega : _ ≤ B).trans (Nat.le_mul_of_pos_right B hM1)
    have hBRW1 : BRW * (Γ.length + (Ψ.length + 1) + 3 + (Γ.length + Ψ.length + 2) + 1) ≤ B * M := by
      calc _ ≤ BRW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 * BRW) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    have hBRW4 : BRW * (Γ.length + Ψ.length + 1 + (Γ.length + Ψ.length + 2) +
        (Γ.length + (Ψ.length + 1)) + 1) ≤ B * M := by
      calc _ ≤ BRW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 * BRW) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    have hBRed : BRed * (Γ.length + Ψ.length + 2 + 1) ≤ B * M := by
      calc _ ≤ BRed * (3 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (3 * BRed) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    repeat' apply max_le
    all_goals first | exact hB1 | exact hB2 | exact hBRW1 | exact hBRW4 | exact hBRed

/-- **Lemma 11, `(∃ ⊢)` case (`mainlncs.tex:1954`)**: p-simulation of the left existential rule
`(A[x/p], Γ ⊢ Ψ) ⟹ (∃ x. A, Γ ⊢ Ψ)` in `IndExtFrege + ∀red`. -/
theorem lem_Aintro_exL :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {enc : QBF ℕ → ℕ} {Γ Ψ : List (QBF ℕ)} {x p : ℕ} {A : QBF ℕ} {a ax anx c a' : ℕ},
      clauseToProp (sequentClause enc (qbfSubst x (.var p) A :: Γ, Ψ)) ∈ L₁ →
      x ∈ pfx1.univVars → p ∈ pfx1.univVars →
      p ∉ qbfBoundVars A → x ∉ qbfBoundVars A →
      (∀ F ∈ Γ, p ∉ F.freeVars ∧ F.freeVars ⊆ pfx1.univVars ∧ QBFExtEnc pfx1 L₁ F (enc F)) →
      (∀ F ∈ Ψ, p ∉ F.freeVars ∧ F.freeVars ⊆ pfx1.univVars ∧ QBFExtEnc pfx1 L₁ F (enc F)) →
      p ∉ (QBF.ex x A).freeVars → A.freeVars ⊆ pfx1.univVars →
      QBFExtEnc pfx1 L₁ A a →
      QBFExtEnc pfx1 L₁ (qbfSubst x (.var p) A) a' → enc (qbfSubst x (.var p) A) = a' →
      ax ∈ pfx1.existVars → anx ∈ pfx1.existVars → c ∈ pfx1.existVars → enc (.ex x A) = c →
      pfx1.deps ax = pfx1.depSet a \ {x} → pfx1.deps anx = pfx1.depSet a \ {x} →
      pfx1.deps c = pfx1.depSet a \ {x} →
      indExtAndFormula [(x, true)] ax [(a, true)] ∈ L₁ →
      indExtAndFormula [(x, false)] anx [(a, true)] ∈ L₁ →
      indExtOrFormula [] c [(anx, true), (ax, true)] ∈ L₁ →
      let M := Γ.length + Ψ.length + A.size + 1
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (k * M ^ 2) (B * M) ∧
        clauseToProp (sequentClause enc (.ex x A :: Γ, Ψ)) ∈ L₂ := by
  obtain ⟨cU, BU, hU⟩ := qbfExtEnc_unique
  obtain ⟨cS, BS, hS⟩ := qbfExtEnc_subst_equiv
  obtain ⟨nPI, BPI, hPI⟩ := frege_taut5A _ sch_ei_pos_iff
  obtain ⟨nNI, BNI, hNI⟩ := frege_taut5A _ sch_ei_neg_iff
  obtain ⟨nPE, BPE, hPE⟩ := frege_taut4 _ sch_ei_pos_eq
  obtain ⟨nNE, BNE, hNE⟩ := frege_taut4 _ sch_ei_neg_eq
  obtain ⟨nC, BC, hC⟩ := frege_taut3 _ sch_ex_comb
  obtain ⟨kRed, BRed, hRed⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  obtain ⟨kRW, BRW, hRW⟩ := indExtGrows_clause_res_weaken
  let k := 64 * (cU + cS + nPI + nNI + nPE + nNE + nC + kRed + kRW + 16)
  let B := 64 * (BU + BS + BPI + BNI + BPE + BNE + BC + BRed + BRW + 48)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁ enc Γ Ψ x p A a ax anx c a'} hprem hxU hpU hpB hxB
      hΓ hΨ hpEx hAU hA hA' hencA' haxE hanxE hcE hencC dax danx dc f1 f2 f3 => ?_⟩
  intro M
  have hA1 : 1 ≤ A.size := qbfSize_pos_g A
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have haAll : a ∈ pfx1.allVars := hA.var_in_allVars
  have ha'All : a' ∈ pfx1.allVars := hA'.var_in_allVars
  have haxAll : ax ∈ pfx1.allVars := Finset.mem_union_right _ haxE
  have hanxAll : anx ∈ pfx1.allVars := Finset.mem_union_right _ hanxE
  have hcAll : c ∈ pfx1.allVars := Finset.mem_union_right _ hcE
  have hpAllv : p ∈ pfx1.allVars := Finset.mem_union_left _ hpU
  have hxAllv : x ∈ pfx1.allVars := Finset.mem_union_left _ hxU
  have hA'U : (qbfSubst x (.var p) A).freeVars ⊆ pfx1.univVars := by
    refine (qbfFreeVars_subst_subset x (.var p) A).trans ?_
    exact Finset.union_subset ((Finset.erase_subset _ _).trans hAU) (by simpa)
  have hda : pfx1.depSet a = A.freeVars := defExtQBF_depSet_eq_freeVars hA hAU
  have hda' : pfx1.depSet a' = (qbfSubst x (.var p) A).freeVars :=
    defExtQBF_depSet_eq_freeVars hA' hA'U
  have hpx_not_ax : p ∉ pfx1.deps ax := by
    rw [dax, hda, Finset.sdiff_singleton_eq_erase]; simpa [QBF.freeVars_ex] using hpEx
  have hpx_not_anx : p ∉ pfx1.deps anx := by
    rw [danx, hda, Finset.sdiff_singleton_eq_erase]; simpa [QBF.freeVars_ex] using hpEx
  have hpair : ∃ L₂,
      IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ ((cU + cS + nPI + nNI + nPE + nNE + 10 * kRed + 24) * M)
          (32 * (BU + BS + BPI + BNI + BPE + BNE + BRed + 32)) ∧
        clauseToProp [(p, false), (a', true), (ax, false)] ∈ L₂ ∧
        clauseToProp [(p, true), (a', true), (anx, false)] ∈ L₂ := by
    by_cases hpx : p = x
    · subst hpx
      have hA'_eq : qbfSubst p (.var p) A = A := qbfSubst_var_self p A
      obtain ⟨L₂, hgU, hiff⟩ := hU (pfx0 := pfx0) (φ := φ) hA (hA'_eq ▸ hA')
      have hf1v : propVars (indExtAndFormula [(p, true)] ax [(a, true)]) ⊆ pfx1.allVars := by
        intro w hw
        have := propVars_indExtAndFormula_subset [(p, true)] ax [(a, true)] hw
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hf2v : propVars (indExtAndFormula [(p, false)] anx [(a, true)]) ⊆ pfx1.allVars := by
        intro w hw
        have := propVars_indExtAndFormula_subset [(p, false)] anx [(a, true)] hw
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hiffv : propVars (propIff (.atom a) (.atom a')) ⊆ pfx1.allVars := fun w hw => by
        simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption
      have hF1 : FregeBounded [propIff (.atom a) (.atom a'),
            indExtAndFormula [(p, true)] ax [(a, true)]]
          (clauseToProp [(p, false), (a', true), (ax, false)]) (nPE + 4) (32 * (BPE + 8)) := by
        simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
        have h := hPE [propIff (.atom a) (.atom a'), indExtAndFormula [(p, true)] ax [(a, true)]]
          (.atom p) (.atom a) (.atom a') (.atom ax)
        change FregeBounded _ (.imp (propIff (.atom a) (.atom a'))
          (.imp (.imp (.and (.atom p) Proposition.verum)
            (propIff (.atom ax) (.and (.atom a) Proposition.verum)))
            (.or (Proposition.neg (.atom p))
              (.or (.atom a') (.or (Proposition.neg (.atom ax)) .falsum))))) _ _ at h
        rw [show (.imp (.and (.atom p) Proposition.verum)
          (propIff (.atom ax) (.and (.atom a) Proposition.verum))) =
            indExtAndFormula [(p, true)] ax [(a, true)] by
              simpa [litToProp_true] using (indExtAndFormula_single_a (p, true) ax a).symm] at h
        refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
          (by omega) ?_
        have hsz1 : propSize (indExtAndFormula [(p, true)] ax [(a, true)]) ≤ 40 :=
          (propSize_indExtAndFormula_le [(p, true)] ax [(a, true)]).trans (by simp)
        simp only [propSize_atom, max_self, one_mul, propSize_imp, propSize_propIff,
          propSize_or, propSize_falsum, propSize_bot]
        omega
      have hF2 : FregeBounded [propIff (.atom a) (.atom a'),
            indExtAndFormula [(p, false)] anx [(a, true)]]
          (clauseToProp [(p, true), (a', true), (anx, false)]) (nNE + 4) (32 * (BNE + 8)) := by
        simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
        have h := hNE [propIff (.atom a) (.atom a'), indExtAndFormula [(p, false)] anx [(a, true)]]
          (.atom p) (.atom a) (.atom a') (.atom anx)
        change FregeBounded _ (.imp (propIff (.atom a) (.atom a'))
          (.imp (.imp (.and (Proposition.neg (.atom p)) Proposition.verum)
            (propIff (.atom anx) (.and (.atom a) Proposition.verum)))
            (.or (.atom p) (.or (.atom a') (.or (Proposition.neg (.atom anx)) .falsum))))) _ _ at h
        rw [show (.imp (.and (Proposition.neg (.atom p)) Proposition.verum)
          (propIff (.atom anx) (.and (.atom a) Proposition.verum))) =
            indExtAndFormula [(p, false)] anx [(a, true)] by
              simpa [litToProp_false] using (indExtAndFormula_single_a (p, false) anx a).symm] at h
        refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
          (by omega) ?_
        have hsz2 : propSize (indExtAndFormula [(p, false)] anx [(a, true)]) ≤ 40 :=
          (propSize_indExtAndFormula_le [(p, false)] anx [(a, true)]).trans (by simp)
        simp only [propSize_atom, max_self, one_mul, propSize_imp, propSize_propIff,
          propSize_or, propSize_falsum, propSize_bot]
        omega
      obtain ⟨L₃, hg1, hm1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₂)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hiff
                        · rw [List.mem_singleton.1 hδ]; exact hgU.subset f1)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hiffv
                        · rw [List.mem_singleton.1 hδ]; exact hf1v)
        (fun w hw => by
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> assumption) hF1
      obtain ⟨L₄, hg2, hm2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₃)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hg1.subset hiff
                        · rw [List.mem_singleton.1 hδ]; exact (hgU.trans hg1).subset f2)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact hiffv
                        · rw [List.mem_singleton.1 hδ]; exact hf2v)
        (fun w hw => by
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> assumption) hF2
      refine ⟨L₄, ((hgU.trans hg1).trans hg2).mono ?_ ?_, hg2.subset hm1, hm2⟩
      · have h1 : cU * A.size ≤ cU * M := Nat.mul_le_mul_left cU (by omega)
        have h2 : nPE + 4 + (nNE + 4) ≤ (nPE + nNE + 24) * M :=
          (by omega : nPE + 4 + (nNE + 4) ≤ nPE + nNE + 24).trans (Nat.le_mul_of_pos_right _ hM1)
        simp only [Nat.add_mul] at *; omega
      · omega
    · have hdisj : Disjoint (qbfBoundVars A) (insert x (pfx1.depSet p)) := by
        rw [pfx1.depSet_univ hpU]
        exact Finset.disjoint_right.2 fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
      obtain ⟨L₂, hgS, himp⟩ := hS (pfx0 := pfx0) (φ := φ) hxU (.var p hpAllv) hA hA' hdisj
      simp only [QBF.size, mul_one] at hgS
      have hx_not_a' : x ∉ pfx1.depSet a' := by
        rw [hda']
        intro hx'
        have := qbfFreeVars_subst_subset x (.var p) A hx'
        simp only [Finset.mem_union, Finset.mem_erase, QBF.freeVars_var,
          Finset.mem_singleton] at this
        rcases this with ⟨hne, _⟩ | heq
        · exact hne rfl
        · exact hpx heq.symm
      obtain ⟨ha'nex, ha'nd⟩ := ne_and_not_dep_of_not_mem_depSet hxU hx_not_a'
      have hx_not_ax : x ∉ pfx1.deps ax := by rw [dax]; simp
      have hx_not_anx : x ∉ pfx1.deps anx := by rw [danx]; simp
      have hax_nex : ax ≠ x := fun h => Finset.disjoint_left.1 pfx1.disjoint hxU (h ▸ haxE)
      have hanx_nex : anx ≠ x := fun h => Finset.disjoint_left.1 pfx1.disjoint hxU (h ▸ hanxE)
      have himpv : propVars (.imp (propIff (.atom x) (.atom p))
          (propIff (.atom a) (.atom a'))) ⊆ pfx1.allVars := fun w hw => by
        simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> assumption
      have hf1v : propVars (indExtAndFormula [(x, true)] ax [(a, true)]) ⊆ pfx1.allVars := by
        intro w hw
        have := propVars_indExtAndFormula_subset [(x, true)] ax [(a, true)] hw
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hf2v : propVars (indExtAndFormula [(x, false)] anx [(a, true)]) ⊆ pfx1.allVars := by
        intro w hw
        have := propVars_indExtAndFormula_subset [(x, false)] anx [(a, true)] hw
        simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hF1 : FregeBounded [.imp (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')),
            indExtAndFormula [(x, true)] ax [(a, true)]]
          (clauseToProp [(p, false), (x, false), (a', true), (ax, false)])
          (nPI + 4) (32 * (BPI + 8)) := by
        simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
        have h := hPI [.imp (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')),
          indExtAndFormula [(x, true)] ax [(a, true)]]
          (.atom x) (.atom p) (.atom a) (.atom a') (.atom ax) 1
          (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
        change FregeBounded _ (.imp (.imp
          (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')))
          (.imp (.imp (.and (.atom x) Proposition.verum)
            (propIff (.atom ax) (.and (.atom a) Proposition.verum)))
            (.or (Proposition.neg (.atom p)) (.or (Proposition.neg (.atom x))
              (.or (.atom a') (.or (Proposition.neg (.atom ax)) .falsum)))))) _ _ at h
        rw [show (.imp (.and (.atom x) Proposition.verum)
          (propIff (.atom ax) (.and (.atom a) Proposition.verum))) =
            indExtAndFormula [(x, true)] ax [(a, true)] by
              simpa [litToProp_true] using (indExtAndFormula_single_a (x, true) ax a).symm] at h
        refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
          (by omega) ?_
        have hsz1 : propSize (indExtAndFormula [(x, true)] ax [(a, true)]) ≤ 40 :=
          (propSize_indExtAndFormula_le [(x, true)] ax [(a, true)]).trans (by simp)
        simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
          propSize_falsum, propSize_bot]
        omega
      have hF2 : FregeBounded [.imp (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')),
            indExtAndFormula [(x, false)] anx [(a, true)]]
          (clauseToProp [(p, true), (x, true), (a', true), (anx, false)])
          (nNI + 4) (32 * (BNI + 8)) := by
        simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
        have h := hNI [.imp (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')),
          indExtAndFormula [(x, false)] anx [(a, true)]]
          (.atom x) (.atom p) (.atom a) (.atom a') (.atom anx) 1
          (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
        change FregeBounded _ (.imp (.imp
          (propIff (.atom x) (.atom p)) (propIff (.atom a) (.atom a')))
          (.imp (.imp (.and (Proposition.neg (.atom x)) Proposition.verum)
            (propIff (.atom anx) (.and (.atom a) Proposition.verum)))
            (.or (.atom p) (.or (.atom x)
              (.or (.atom a') (.or (Proposition.neg (.atom anx)) .falsum)))))) _ _ at h
        rw [show (.imp (.and (Proposition.neg (.atom x)) Proposition.verum)
          (propIff (.atom anx) (.and (.atom a) Proposition.verum))) =
            indExtAndFormula [(x, false)] anx [(a, true)] by
              simpa [litToProp_false] using (indExtAndFormula_single_a (x, false) anx a).symm] at h
        refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
          (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
          (by omega) ?_
        have hsz2 : propSize (indExtAndFormula [(x, false)] anx [(a, true)]) ≤ 40 :=
          (propSize_indExtAndFormula_le [(x, false)] anx [(a, true)]).trans (by simp)
        simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
          propSize_falsum, propSize_bot]
        omega
      obtain ⟨L₃, hg1, hc1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₂)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact himp
                        · rw [List.mem_singleton.1 hδ]; exact hgS.subset f1)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact himpv
                        · rw [List.mem_singleton.1 hδ]; exact hf1v)
        (fun w hw => by
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF1
      obtain ⟨L₄, hgR1, hr1⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₃)
        [(p, false), (x, false), (a', true), (ax, false)] x false hc1 hxU
        (by simp [ha'nex.symm])
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl <;> assumption)
        (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl
            · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hpU)
            · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hxU)
            · exact ha'nd hlE
            · exact hx_not_ax)
      have hfilt1 : ([(p, false), (x, false), (a', true), (ax, false)].filter (· ≠ (x, false))) =
          [(p, false), (a', true), (ax, false)] := by simp [hpx, ha'nex, hax_nex]
      rw [hfilt1] at hr1
      obtain ⟨L₅, hg2, hc2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
        (L₁ := L₄)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact (hg1.trans hgR1).subset himp
                        · rw [List.mem_singleton.1 hδ];
                          exact ((hgS.trans hg1).trans hgR1).subset f2)
        (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                        · exact himpv
                        · rw [List.mem_singleton.1 hδ]; exact hf2v)
        (fun w hw => by
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF2
      obtain ⟨L₆, hgR2, hr2⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₅)
        [(p, true), (x, true), (a', true), (anx, false)] x true hc2 hxU
        (by simp [hanx_nex.symm])
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl <;> assumption)
        (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl
            · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hpU)
            · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hxU)
            · exact ha'nd hlE
            · exact hx_not_anx)
      have hfilt2 : ([(p, true), (x, true), (a', true), (anx, false)].filter (· ≠ (x, true))) =
          [(p, true), (a', true), (anx, false)] := by simp [hpx, ha'nex, hanx_nex]
      rw [hfilt2] at hr2
      refine ⟨L₆, ((((hgS.trans hg1).trans hgR1).trans hg2).trans hgR2).mono ?_ ?_,
        (hg2.trans hgR2).subset hr1, hr2⟩
      · simp only [List.length_cons, List.length_nil]
        have h1 : cS * A.size ≤ cS * M := Nat.mul_le_mul_left cS (by omega)
        have h2 : nPI + 4 + kRed * 5 + (nNI + 4) + kRed * 5 ≤
            (nPI + nNI + 10 * kRed + 24) * M :=
          (by omega : _ ≤ nPI + nNI + 10 * kRed + 24).trans (Nat.le_mul_of_pos_right _ hM1)
        simp only [Nat.add_mul] at *; omega
      · simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨L₂, hgP, hcl1, hcl2⟩ := hpair
  have hbase_v : ∀ l ∈ sequentClause enc (Γ, Ψ),
      l.1 ∈ pfx1.allVars ∧ l.1 ≠ p ∧ (l.1 ∈ pfx1.existVars → p ∉ pfx1.deps l.1) := by
    intro l hl
    simp only [sequentClause_eq_append, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
    · obtain ⟨hnp, hFU, hFE⟩ := hΓ F hF
      have hnd := not_mem_depSet_of_not_mem_freeVars hFE hFU hnp
      obtain ⟨hne, hnd'⟩ := ne_and_not_dep_of_not_mem_depSet hpU hnd
      exact ⟨hFE.var_in_allVars, hne, hnd'⟩
    · obtain ⟨hnp, hFU, hFE⟩ := hΨ F hF
      have hnd := not_mem_depSet_of_not_mem_freeVars hFE hFU hnp
      obtain ⟨hne, hnd'⟩ := ne_and_not_dep_of_not_mem_depSet hpU hnd
      exact ⟨hFE.var_in_allVars, hne, hnd'⟩
  have hprem_v : ∀ l ∈ sequentClause enc (qbfSubst x (.var p) A :: Γ, Ψ), l.1 ∈ pfx1.allVars := by
    intro l hl
    simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
      List.mem_append,
      List.mem_map] at hl
    rcases hl with rfl | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
    · exact hencA' ▸ ha'All
    · exact (hΓ F hF).2.2.var_in_allVars
    · exact (hΨ F hF).2.2.var_in_allVars
  have hax_nep : ax ≠ p := fun h => Finset.disjoint_left.1 pfx1.disjoint hpU (h ▸ haxE)
  have hanx_nep : anx ≠ p := fun h => Finset.disjoint_left.1 pfx1.disjoint hpU (h ▸ hanxE)
  let R1 := (p, false) :: (ax, false) :: sequentClause enc (Γ, Ψ)
  let R2 := (p, true) :: (anx, false) :: sequentClause enc (Γ, Ψ)
  have hres1_sub : Clause.resolvent [(p, false), (a', true), (ax, false)]
      (sequentClause enc (qbfSubst x (.var p) A :: Γ, Ψ)) a' ⊆ R1 := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact absurd rfl hne
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
      List.mem_append] at h2
      rcases h2 with rfl | hG | hS
      · exact absurd (by simp [hencA']) hne
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hG))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hS))
  have hres2_sub : Clause.resolvent [(p, true), (a', true), (anx, false)]
      (sequentClause enc (qbfSubst x (.var p) A :: Γ, Ψ)) a' ⊆ R2 := by
    intro l hl
    rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact absurd rfl hne
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
      List.mem_append] at h2
      rcases h2 with rfl | hG | hS
      · exact absurd (by simp [hencA']) hne
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hG))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hS))
  obtain ⟨L₃, hgW1, hR1⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₂)
    [(p, false), (a', true), (ax, false)] (sequentClause enc (qbfSubst x (.var p) A :: Γ, Ψ)) R1 a'
    hcl1 (hgP.subset hprem)
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption) hprem_v
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hpAllv
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact haxAll
          · exact (hbase_v l hl).1) hres1_sub
  obtain ⟨L₄, hgRed1, hRed1⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₃)
    R1 p false hR1 hpU
    (by intro h; rcases List.mem_cons.1 h with h | h
        · cases h
        · rcases List.mem_cons.1 h with h | h
          · exact hax_nep (congrArg Prod.fst h).symm
          · exact (hbase_v _ h).2.1 rfl)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hpAllv
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact haxAll
          · exact (hbase_v l hl).1)
    (by intro l hl hlE; rcases List.mem_cons.1 hl with rfl | hl
        · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hpU)
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hpx_not_ax
          · exact (hbase_v l hl).2.2 hlE)
  have hfiltR1 : R1.filter (· ≠ (p, false)) = (ax, false) :: sequentClause enc (Γ, Ψ) := by
    simp only [R1, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, Prod.mk.injEq, hax_nep, false_and, not_false_eq_true, decide_true,
        List.cons.injEq,
      true_and]
    exact List.filter_eq_self.2 fun l hl => decide_eq_true
      (fun h => (hbase_v l hl).2.1 (congrArg Prod.fst h))
  rw [hfiltR1] at hRed1
  obtain ⟨L₅, hgW2, hR2⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₄)
    [(p, true), (a', true), (anx, false)] (sequentClause enc (qbfSubst x (.var p) A :: Γ, Ψ)) R2 a'
    ((hgW1.trans hgRed1).subset hcl2) (((hgP.trans hgW1).trans hgRed1).subset hprem)
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption) hprem_v
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hpAllv
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hanxAll
          · exact (hbase_v l hl).1) hres2_sub
  obtain ⟨L₆, hgRed2, hRed2⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₅)
    R2 p true hR2 hpU
    (by intro h; rcases List.mem_cons.1 h with h | h
        · cases h
        · rcases List.mem_cons.1 h with h | h
          · exact hanx_nep (congrArg Prod.fst h).symm
          · exact (hbase_v _ h).2.1 rfl)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hpAllv
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hanxAll
          · exact (hbase_v l hl).1)
    (by intro l hl hlE; rcases List.mem_cons.1 hl with rfl | hl
        · exact absurd hlE (Finset.disjoint_left.1 pfx1.disjoint hpU)
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hpx_not_anx
          · exact (hbase_v l hl).2.2 hlE)
  have hfiltR2 : R2.filter (· ≠ (p, true)) = (anx, false) :: sequentClause enc (Γ, Ψ) := by
    simp only [R2, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, Prod.mk.injEq, hanx_nep, false_and, not_false_eq_true, decide_true,
        List.cons.injEq,
      true_and]
    exact List.filter_eq_self.2 fun l hl => decide_eq_true
      (fun h => (hbase_v l hl).2.1 (congrArg Prod.fst h))
  rw [hfiltR2] at hRed2
  have hFC : FregeBounded [indExtOrFormula [] c [(anx, true), (ax, true)]]
      (clauseToProp [(c, false), (anx, true), (ax, true)]) (nC + 2) (32 * (BC + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hC [indExtOrFormula [] c [(anx, true), (ax, true)]] (.atom c) (.atom anx) (.atom ax)
    change FregeBounded _ (.imp (.imp Proposition.verum
      (propIff (.atom c) (.or (.atom anx) (.or (.atom ax) .falsum))))
      (.or (Proposition.neg (.atom c)) (.or (.atom anx) (.or (.atom ax) .falsum)))) _ _ at h
    rw [← indExtOrFormula_pair_a c anx ax] at h
    refine (h.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ z => z) (by omega) ?_
    have hsz3 : propSize (indExtOrFormula [] c [(anx, true), (ax, true)]) ≤ 40 :=
      (propSize_indExtOrFormula_le [] c [(anx, true), (ax, true)]).trans (by simp)
    simp only [propSize_atom, max_self, one_mul, propSize_imp, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₇, hgC, hCcl⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
    (L₁ := L₆)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ]
      exact ((((hgP.trans hgW1).trans hgRed1).trans hgW2).trans hgRed2).subset f3)
    (fun δ hδ => by
      rw [List.mem_singleton.1 hδ]
      intro w hw
      have := propVars_indExtOrFormula_subset [] c [(anx, true), (ax, true)] hw
      simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
        Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
      rcases this with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> assumption) hFC
  let mid := (c, false) :: (anx, true) :: sequentClause enc (Γ, Ψ)
  obtain ⟨L₈, hgW3, hmid⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₇)
    [(c, false), (anx, true), (ax, true)] ((ax, false) :: sequentClause enc (Γ, Ψ)) mid ax
    hCcl (((hgW2.trans hgRed2).trans hgC).subset hRed1)
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact haxAll
        · exact (hbase_v l hl).1)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hcAll
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hanxAll
          · exact (hbase_v l hl).1)
    (by intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact absurd rfl hne
        · rcases List.mem_cons.1 h2 with rfl | h2'
          · exact absurd rfl hne
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2'))
  obtain ⟨L₉, hgW4, hfin⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (L₁ := L₈)
    mid ((anx, false) :: sequentClause enc (Γ, Ψ)) (sequentClause enc (.ex x A :: Γ, Ψ)) anx
    hmid ((hgC.trans hgW3).subset hRed2)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hcAll
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact hanxAll
          · exact (hbase_v l hl).1)
    (by intro l hl; rcases List.mem_cons.1 hl with rfl | hl
        · exact hanxAll
        · exact (hbase_v l hl).1)
    (by intro l hl
        simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
          List.mem_append] at hl
        rcases hl with rfl | hG | hS
        · exact hencC ▸ hcAll
        · exact (hbase_v l (List.mem_append_left _ hG)).1
        · exact (hbase_v l (List.mem_append_right _ hS)).1)
    (by intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
        · rcases List.mem_cons.1 h1 with rfl | h1'
          · simp [sequentClause_eq_append, hencC]
          · rcases List.mem_cons.1 h1' with rfl | h1''
            · exact absurd rfl hne
            · simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
                List.mem_append] at h1'' ⊢
              rcases h1'' with hG | hS
              · exact Or.inr (Or.inl hG)
              · exact Or.inr (Or.inr hS)
        · rcases List.mem_cons.1 h2 with rfl | h2'
          · exact absurd rfl hne
          · simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
              List.mem_append] at h2' ⊢
            rcases h2' with hG | hS
            · exact Or.inr (Or.inl hG)
            · exact Or.inr (Or.inr hS))
  have hgAll := ((((((hgP.trans hgW1).trans hgRed1).trans hgW2).trans hgRed2).trans hgC).trans
    hgW3).trans hgW4
  refine ⟨L₉, hgAll.mono ?_ ?_, hfin⟩
  · simp only [R1, R2, mid, sequentClause_eq_append, List.length_cons, List.length_append,
    List.length_map,
      List.length_nil, Nat.zero_add, Nat.reduceAdd] at *
    have hP_le : (cU + cS + nPI + nNI + nPE + nNE + 10 * kRed + 24) * M ≤
        (cU + cS + nPI + nNI + nPE + nNE + 10 * kRed + 24) * M ^ 2 :=
      Nat.mul_le_mul_left _ hM2
    have hW1_le : kRW * (3 + (Γ.length + 1 + Ψ.length) + (Γ.length + Ψ.length + 1 + 1) + 1) ^ 2 ≤
        16 * kRW * M ^ 2 := by
      calc _ ≤ kRW * (4 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * kRW * M ^ 2 := by ring
    have hW3_le : kRW * (3 + (Γ.length + Ψ.length + 1) + (Γ.length + Ψ.length + 1 + 1) + 1) ^ 2 ≤
        16 * kRW * M ^ 2 := by
      calc _ ≤ kRW * (4 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * kRW * M ^ 2 := by ring
    have hW4_le : kRW * (Γ.length + Ψ.length + 1 + 1 + (Γ.length + Ψ.length + 1) +
        (Γ.length + 1 + Ψ.length) + 1) ^ 2 ≤ 16 * kRW * M ^ 2 := by
      calc _ ≤ kRW * (4 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * kRW * M ^ 2 := by ring
    have hR_le : kRed * (Γ.length + Ψ.length + 1 + 1 + 1) ≤ 3 * kRed * M ^ 2 := by
      calc _ ≤ kRed * (3 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * kRed * M := by ring
        _ ≤ 3 * kRed * M ^ 2 := Nat.mul_le_mul_left _ hM2
    have hC_le : nC + 2 ≤ (nC + 2) * M ^ 2 := Nat.le_mul_of_pos_right _ (hM1.trans hM2)
    have hsum : (cU + cS + nPI + nNI + nPE + nNE + 10 * kRed + 24) + 16 * kRW + 3 * kRed +
        16 * kRW + 3 * kRed + (nC + 2) + 16 * kRW + 16 * kRW ≤ k := by dsimp only [k]; omega
    have htot := Nat.mul_le_mul_right (M ^ 2) hsum
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.add_mul] at htot
    omega
  · simp only [R1, R2, mid, sequentClause_eq_append, List.length_cons, List.length_append,
    List.length_map,
      List.length_nil] at *
    have hB1 : 32 * (BU + BS + BPI + BNI + BPE + BNE + BRed + 32) ≤ B * M :=
      (by dsimp only [B]; omega : _ ≤ B).trans (Nat.le_mul_of_pos_right B hM1)
    have hB2 : 32 * (BC + 8) ≤ B * M :=
      (by dsimp only [B]; omega : _ ≤ B).trans (Nat.le_mul_of_pos_right B hM1)
    have hBRW1 : BRW * (3 + (Γ.length + 1 + Ψ.length) + (Γ.length + Ψ.length + 2) + 1) ≤ B * M := by
      calc _ ≤ BRW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 * BRW) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    have hBRW3 : BRW * (3 + (Γ.length + Ψ.length + 1) + (Γ.length + Ψ.length + 2) + 1) ≤ B * M := by
      calc _ ≤ BRW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 * BRW) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    have hBRW4 : BRW * (Γ.length + Ψ.length + 2 + (Γ.length + Ψ.length + 1) +
        (Γ.length + 1 + Ψ.length) + 1) ≤ B * M := by
      calc _ ≤ BRW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 * BRW) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    have hBRed : BRed * (Γ.length + Ψ.length + 2 + 1) ≤ B * M := by
      calc _ ≤ BRed * (3 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (3 * BRed) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    repeat' apply max_le
    all_goals first | exact hB1 | exact hB2 | exact hBRW1 | exact hBRW3 | exact hBRW4 | exact hBRed


end Papers.arxiv_2505_20069
