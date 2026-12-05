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
# Lemma 12 (`lem:Eintro`, `mainlncs.tex:1993`): `(⊢ ∃)` and `(∀ ⊢)`

This module proves **Lemma 12** (`lem_Eintro_exR`, `lem_Eintro_allL`, `mainlncs.tex:1993`) —
p-simulation of `(⊢ ∃)` and `(∀ ⊢)` uniformly handling `x ∈ B.freeVars` via a fresh universal
variable.

## Main results

- `Papers.arxiv_2505_20069.lem_Eintro_exR`, `Papers.arxiv_2505_20069.lem_Eintro_allL`:
  **Lemma 12 (`mainlncs.tex:1993`)**.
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

private def vec5E {W : Type*} (A B C D E : Proposition W) : Fin 5 → Proposition W
  | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => C | ⟨3, _⟩ => D | ⟨4, _⟩ => E

private theorem frege_taut5E (S : Proposition (Fin 5)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W))
      (A B' C D E : Proposition W) (M : ℕ),
      propSize A ≤ M → propSize B' ≤ M → propSize C ≤ M →
      propSize D ≤ M → propSize E ≤ M → 1 ≤ M →
      FregeBounded Γ (S.subst (vec5E A B' C D E)) n (M * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C D E M hA hB hC hD hE hM => h Γ (vec5E A B' C D E) M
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


private theorem sch_bridge_pos_exR :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.or (Proposition.neg (.atom 0))
        (.or (Proposition.neg (.atom 2)) (.or (.atom 4) .falsum)))
        (.or (Proposition.neg (.atom 1))
          (.or (Proposition.neg (.atom 0))
            (.or (Proposition.neg (.atom 3)) (.or (.atom 4) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_bridge_neg_exR :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.or (.atom 0) (.or (Proposition.neg (.atom 2)) (.or (.atom 4) .falsum)))
        (.or (.atom 1)
          (.or (.atom 0)
            (.or (Proposition.neg (.atom 3)) (.or (.atom 4) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_bridge_pos_allL :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.or (Proposition.neg (.atom 0))
        (.or (.atom 2) (.or (Proposition.neg (.atom 4)) .falsum)))
        (.or (Proposition.neg (.atom 1))
          (.or (Proposition.neg (.atom 0))
            (.or (.atom 3) (.or (Proposition.neg (.atom 4)) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_bridge_neg_allL :
    IsTautology (Proposition.imp
      (.imp (propIff (.atom (0 : Fin 5)) (.atom 1)) (propIff (.atom 2) (.atom 3)))
      (.imp (.or (.atom 0) (.or (.atom 2) (.or (Proposition.neg (.atom 4)) .falsum)))
        (.or (.atom 1)
          (.or (.atom 0)
            (.or (.atom 3) (.or (Proposition.neg (.atom 4)) .falsum)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_exR_finish :
    IsTautology (Proposition.imp
      (.or (Proposition.neg (.atom (0 : Fin 5)))
        (.or (Proposition.neg (.atom 1)) (.or (.atom 2) .falsum)))
      (.imp (.or (.atom 0) (.or (Proposition.neg (.atom 1)) (.or (.atom 3) .falsum)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.or (.atom 3) (.or (.atom 2) .falsum))))
          (.or (Proposition.neg (.atom 1)) (.or (.atom 4) .falsum))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_allL_finish :
    IsTautology (Proposition.imp
      (.or (Proposition.neg (.atom (0 : Fin 5)))
        (.or (.atom 1) (.or (Proposition.neg (.atom 2)) .falsum)))
      (.imp (.or (.atom 0) (.or (.atom 1) (.or (Proposition.neg (.atom 3)) .falsum)))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.and (.atom 3) (.and (.atom 2) Proposition.verum))))
          (.or (.atom 1) (.or (Proposition.neg (.atom 4)) .falsum))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_or_bool, Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl


/-! ### 4. Lemma 12 (`lem:Eintro`, `mainlncs.tex:1993`): `(⊢ ∃)` and `(∀ ⊢)` -/

/-- **Lemma 12, `(⊢ ∃)` case (`mainlncs.tex:1993`)**: p-simulation of the right existential rule
`(Γ ⊢ A[x/B], Ψ) ⟹ (Γ ⊢ ∃ x. A, Ψ)` in `IndExtFrege + ∀red` (uniformly handling `x ∈ B.freeVars`
via a fresh universal variable `y`). -/
theorem lem_Eintro_exR :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {enc : QBF ℕ → ℕ} {Γ Ψ : List (QBF ℕ)} {x : ℕ} {B_f A : QBF ℕ} {a ax anx c b a' : ℕ},
      VarsInPrefix pfx0 φ → VarsInPrefix pfx1 L₁ → pfx0.Extends pfx1 →
      clauseToProp (sequentClause enc (Γ, qbfSubst x B_f A :: Ψ)) ∈ L₁ →
      x ∈ pfx1.univVars →
      Disjoint B_f.freeVars (qbfBoundVars A) → x ∉ qbfBoundVars A →
      B_f.freeVars ⊆ pfx1.univVars → A.freeVars ⊆ pfx1.univVars →
      QBFExtEnc pfx1 L₁ B_f b →
      QBFExtEnc pfx1 L₁ A a →
      QBFExtEnc pfx1 L₁ (qbfSubst x B_f A) a' → enc (qbfSubst x B_f A) = a' →
      ax ∈ pfx1.existVars → anx ∈ pfx1.existVars → c ∈ pfx1.existVars → enc (.ex x A) = c →
      pfx1.deps ax = pfx1.depSet a \ {x} → pfx1.deps anx = pfx1.depSet a \ {x} →
      pfx1.deps c = pfx1.depSet a \ {x} →
      indExtAndFormula [(x, true)] ax [(a, true)] ∈ L₁ →
      indExtAndFormula [(x, false)] anx [(a, true)] ∈ L₁ →
      indExtOrFormula [] c [(anx, true), (ax, true)] ∈ L₁ →
      (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
      let M := Γ.length + Ψ.length + A.size + B_f.size + 1
      ∃ pfx2 L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (k * M ^ 2) (B * M) ∧
        clauseToProp (sequentClause enc (Γ, .ex x A :: Ψ)) ∈ L₂ := by
  obtain ⟨cS, BS, hS⟩ := qbfExtEnc_subst_equiv
  obtain ⟨nPI, BPI, hPI⟩ := frege_taut5E _ sch_ai_pos_iff
  obtain ⟨nNI, BNI, hNI⟩ := frege_taut5E _ sch_ai_neg_iff
  obtain ⟨nBP, BBP, hBP⟩ := frege_taut5E _ sch_bridge_pos_exR
  obtain ⟨nBN, BBN, hBN⟩ := frege_taut5E _ sch_bridge_neg_exR
  obtain ⟨nFin, BFin, hFin⟩ := frege_taut5E _ sch_exR_finish
  obtain ⟨kRed, BRed, hRed⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  obtain ⟨kRW, BRW, hRW⟩ := indExtGrows_clause_res_weaken
  let k := 64 * (cS + nPI + nNI + nBP + nBN + nFin + kRed + kRW + 16)
  let B := 64 * (BS + BPI + BNI + BBP + BBN + BFin + BRed + BRW + 48)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁ enc Γ Ψ x B_f A a ax anx c b a'} hφ hL₁ hext0 hprem hxU
      hdisjB hxB hBU hAU hB hA hA' hencA' haxE hanxE hcE hencC dax danx dc f1 f2 f3 hΓv hΨv => ?_⟩
  intro M
  have hA1 : 1 ≤ A.size := qbfSize_pos_g A
  have hB1 : 1 ≤ B_f.size := qbfSize_pos_g B_f
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  -- Step 1: allocate fresh universal `y ∉ pfx1.allVars` and encode `A_y := qbfSubst x (.var y) A`.
  let y := pfx1.freshVar
  have hy_fresh : y ∉ pfx1.allVars := pfx1.freshVar_not_mem
  have hy_not_E : y ∉ pfx1.existVars := fun h => hy_fresh (Finset.mem_union_right _ h)
  have hy_ne_x : y ≠ x := fun h => hy_fresh (Finset.mem_union_left _ (h ▸ hxU))
  have hy_not_Af : y ∉ A.freeVars := fun h => hy_fresh (Finset.mem_union_left _ (hAU h))
  have hy_not_Ab : y ∉ qbfBoundVars A := fun h =>
    hy_fresh (Finset.mem_union_left _ (hA.boundVars_subset h))
  let pfxY := pfx1.addUniv y hy_not_E
  have hgY : IndExtGrows pfx0 φ pfx1 L₁ pfxY L₁ 1 0 :=
    IndExtGrows.addWeakenUniv hφ hL₁ hext0 hy_fresh
  have hyY : y ∈ pfxY.univVars := Finset.mem_insert_self y _
  let Ay := qbfSubst x (.var y) A
  have hAy_freeU : Ay.freeVars ⊆ pfxY.univVars := by
    refine (qbfFreeVars_subst_subset x (.var y) A).trans ?_
    exact Finset.union_subset ((Finset.erase_subset _ _).trans (hAU.trans hgY.1.1)) (by simp [hyY])
  have hAy_boundU : qbfBoundVars Ay ⊆ pfxY.univVars := by
    rw [qbfBoundVars_subst_var]; exact hA.boundVars_subset.trans hgY.1.1
  obtain ⟨pfx2, L₂, ay, hgE, hU2, hAy_enc⟩ := encodeQBF Ay hφ (hgY.varsInPrefix hL₁)
    (hext0.trans hgY.1) (hAy_freeU.trans Finset.subset_union_left) hAy_boundU
  have hext12 : pfx1.Extends pfx2 := hgY.1.trans hgE.1
  have hy2 : y ∈ pfx2.univVars := hU2 ▸ hyY
  have hx2 : x ∈ pfx2.univVars := hext12.1 hxU
  have hB2 := hB.mono hext12 hgE.subset
  have hA2 := hA.mono hext12 hgE.subset
  have hA'2 := hA'.mono hext12 hgE.subset
  have haxE2 : ax ∈ pfx2.existVars := hext12.2.1 haxE
  have hanxE2 : anx ∈ pfx2.existVars := hext12.2.1 hanxE
  have hcE2 : c ∈ pfx2.existVars := hext12.2.1 hcE
  have hbAll : b ∈ pfx2.allVars := hB2.var_in_allVars
  have haAll : a ∈ pfx2.allVars := hA2.var_in_allVars
  have ha'All : a' ∈ pfx2.allVars := hA'2.var_in_allVars
  have hayAll : ay ∈ pfx2.allVars := hAy_enc.var_in_allVars
  have haxAll : ax ∈ pfx2.allVars := Finset.mem_union_right _ haxE2
  have hanxAll : anx ∈ pfx2.allVars := Finset.mem_union_right _ hanxE2
  have hcAll : c ∈ pfx2.allVars := Finset.mem_union_right _ hcE2
  have hxAll : x ∈ pfx2.allVars := Finset.mem_union_left _ hx2
  have hyAll : y ∈ pfx2.allVars := Finset.mem_union_left _ hy2
  have hda2 : pfx2.depSet a = pfx1.depSet a := by
    rcases Finset.mem_union.1 hA.var_in_allVars with hU | hE
    · rw [pfx1.depSet_univ hU, pfx2.depSet_univ (hext12.1 hU)]
    · rw [pfx1.depSet_exist hE, pfx2.depSet_exist (hext12.2.1 hE), hext12.2.2 a hE]
  have hdax2 : pfx2.deps ax = pfx1.depSet a \ {x} := (hext12.2.2 ax haxE).trans dax
  have hdanx2 : pfx2.deps anx = pfx1.depSet a \ {x} := (hext12.2.2 anx hanxE).trans danx
  -- Step 2: derive `(x ↔ y) → (a ↔ ay)` and `(y ↔ b) → (ay ↔ a')`.
  have hdisj_xy : Disjoint (qbfBoundVars A) (insert x (pfx2.depSet y)) := by
    rw [pfx2.depSet_univ hy2]
    exact Finset.disjoint_right.2 fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
  obtain ⟨L₃, hgS1, himp1⟩ := hS (pfx0 := pfx0) (φ := φ) hx2 (.var y hyAll) hA2 hAy_enc hdisj_xy
  simp only [QBF.size, mul_one] at hgS1
  have hAy_B : qbfSubst y B_f Ay = qbfSubst x B_f A := qbfSubst_subst_fresh hy_not_Af hy_not_Ab
  have hdisj_yb : Disjoint (qbfBoundVars Ay) (insert y (pfx2.depSet b)) := by
    rw [qbfBoundVars_subst_var, defExtQBF_depSet_eq_freeVars hB2 (hBU.trans hext12.1)]
    exact Finset.disjoint_right.2 fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hwB
      · exact hy_not_Ab
      · exact Finset.disjoint_left.1 hdisjB hwB
  obtain ⟨L₄, hgS2, himp2⟩ := hS (pfx0 := pfx0) (φ := φ) hy2
    (hB2.mono (DQBFPrefix.Extends.refl _) hgS1.subset)
    (hAy_enc.mono (DQBFPrefix.Extends.refl _) hgS1.subset)
    (hAy_B.symm ▸ hA'2.mono (DQBFPrefix.Extends.refl _) hgS1.subset) hdisj_yb
  rw [qbfSize_subst_var] at hgS2
  -- Step 3: derive `[¬y, ¬ay, ax]` and `[y, ¬ay, anx]` by reducing `x`.
  have hx_not_ay : x ∉ pfx2.depSet ay := by
    rw [defExtQBF_depSet_eq_freeVars hAy_enc (hAy_freeU.trans hgE.1.1)]
    intro hx'
    have := qbfFreeVars_subst_subset x (.var y) A hx'
    simp only [Finset.mem_union, Finset.mem_erase, QBF.freeVars_var, Finset.mem_singleton] at this
    rcases this with ⟨hne, _⟩ | heq
    · exact hne rfl
    · exact hy_ne_x heq.symm
  obtain ⟨hay_nex, hay_ndx⟩ := ne_and_not_dep_of_not_mem_depSet hx2 hx_not_ay
  have hax_nex : ax ≠ x := fun h => Finset.disjoint_left.1 pfx2.disjoint hx2 (h ▸ haxE2)
  have hanx_nex : anx ≠ x := fun h => Finset.disjoint_left.1 pfx2.disjoint hx2 (h ▸ hanxE2)
  have hx_not_ax : x ∉ pfx2.deps ax := by rw [hdax2]; simp
  have hx_not_anx : x ∉ pfx2.deps anx := by rw [hdanx2]; simp
  have himp1v : propVars (.imp (propIff (.atom x) (.atom y))
      (propIff (.atom a) (.atom ay))) ⊆ pfx2.allVars := fun w hw => by
    simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
      Finset.mem_singleton] at hw
    rcases hw with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> assumption
  have himp2v : propVars (.imp (propIff (.atom y) (.atom b))
      (propIff (.atom ay) (.atom a'))) ⊆ pfx2.allVars := fun w hw => by
    simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
      Finset.mem_singleton] at hw
    rcases hw with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> assumption
  have hf1v : propVars (indExtAndFormula [(x, true)] ax [(a, true)]) ⊆ pfx2.allVars :=
    fun w hw => by
    have := propVars_indExtAndFormula_subset [(x, true)] ax [(a, true)] hw
    simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hf2v : propVars (indExtAndFormula [(x, false)] anx [(a, true)]) ⊆ pfx2.allVars :=
    fun w hw => by
    have := propVars_indExtAndFormula_subset [(x, false)] anx [(a, true)] hw
    simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hF1 : FregeBounded [.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)),
        indExtAndFormula [(x, true)] ax [(a, true)]]
      (clauseToProp [(y, false), (x, false), (ay, false), (ax, true)])
      (nPI + 4) (32 * (BPI + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hPI [.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)),
      indExtAndFormula [(x, true)] ax [(a, true)]]
      (.atom x) (.atom y) (.atom a) (.atom ay) (.atom ax) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)))
      (.imp (.imp (.and (.atom x) Proposition.verum)
          (propIff (.atom ax) (.and (.atom a) Proposition.verum)))
        (.or (Proposition.neg (.atom y)) (.or (Proposition.neg (.atom x))
          (.or (Proposition.neg (.atom ay)) (.or (.atom ax) .falsum)))))) _ _ at h
    rw [← indExtAndFormula_single_pos x ax a] at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    have hsz1 : propSize (indExtAndFormula [(x, true)] ax [(a, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(x, true)] ax [(a, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₅, hg1, hc1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₄)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact hgS2.subset himp1
                    · rw [List.mem_singleton.1 hδ]; exact ((hgE.trans hgS1).trans hgS2).subset f1)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp1v
                    · rw [List.mem_singleton.1 hδ]; exact hf1v)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF1
  obtain ⟨L₆, hgR1, hr1⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₅)
    [(y, false), (x, false), (ay, false), (ax, true)] x false hc1 hx2
    (by simp [hax_nex.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hy2)
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hx2)
        · exact hay_ndx hlE
        · exact hx_not_ax)
  have hfilt1 : ([(y, false), (x, false), (ay, false), (ax, true)].filter (· ≠ (x, false))) =
      [(y, false), (ay, false), (ax, true)] := by simp [hy_ne_x, hay_nex, hax_nex]
  rw [hfilt1] at hr1
  have hF2 : FregeBounded [.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)),
        indExtAndFormula [(x, false)] anx [(a, true)]]
      (clauseToProp [(y, true), (x, true), (ay, false), (anx, true)])
      (nNI + 4) (32 * (BNI + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hNI [.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)),
      indExtAndFormula [(x, false)] anx [(a, true)]]
      (.atom x) (.atom y) (.atom a) (.atom ay) (.atom anx) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)))
      (.imp (.imp (.and (Proposition.neg (.atom x)) Proposition.verum)
          (propIff (.atom anx) (.and (.atom a) Proposition.verum)))
        (.or (.atom y) (.or (.atom x)
          (.or (Proposition.neg (.atom ay)) (.or (.atom anx) .falsum)))))) _ _ at h
    rw [← indExtAndFormula_single_neg x anx a] at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    have hsz2 : propSize (indExtAndFormula [(x, false)] anx [(a, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(x, false)] anx [(a, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₇, hg2, hc2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₆)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact ((hgS2.trans hg1).trans hgR1).subset himp1
                    · rw [List.mem_singleton.1 hδ]
                      exact ((((hgE.trans hgS1).trans hgS2).trans hg1).trans hgR1).subset f2)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp1v
                    · rw [List.mem_singleton.1 hδ]; exact hf2v)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF2
  obtain ⟨L₈, hgR2, hr2⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₇)
    [(y, true), (x, true), (ay, false), (anx, true)] x true hc2 hx2
    (by simp [hay_nex.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hy2)
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hx2)
        · exact hay_ndx hlE
        · exact hx_not_anx)
  have hfilt2 : ([(y, true), (x, true), (ay, false), (anx, true)].filter (· ≠ (x, true))) =
      [(y, true), (ay, false), (anx, true)] := by simp [hy_ne_x, hay_nex, hanx_nex]
  rw [hfilt2] at hr2
  -- Step 4: bridge via `himp2` and reduce `y` (fresh wrt `pfx1`, hence not in `depSet b, a', ax,
  -- anx`).
  have hy_not_in_old : ∀ v ∈ pfx1.allVars, v ≠ y ∧ (v ∈ pfx2.existVars → y ∉ pfx2.deps v) := by
    intro v hv
    refine ⟨fun h => hy_fresh (h ▸ hv), fun hvE2 => ?_⟩
    rcases Finset.mem_union.1 hv with hvU1 | hvE1
    · exact absurd hvE2 (Finset.disjoint_left.1 pfx2.disjoint (hext12.1 hvU1))
    · rw [hext12.2.2 v hvE1]
      exact fun hy' => hy_fresh (Finset.mem_union_left _ (pfx1.deps_subset v hy'))
  obtain ⟨hb_ney, hb_ndy⟩ := hy_not_in_old b hB.var_in_allVars
  obtain ⟨ha'_ney, ha'_ndy⟩ := hy_not_in_old a' hA'.var_in_allVars
  obtain ⟨hax_ney, hax_ndy⟩ := hy_not_in_old ax (Finset.mem_union_right _ haxE)
  obtain ⟨hanx_ney, hanx_ndy⟩ := hy_not_in_old anx (Finset.mem_union_right _ hanxE)
  have hF3 : FregeBounded [.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')),
        clauseToProp [(y, false), (ay, false), (ax, true)]]
      (clauseToProp [(b, false), (y, false), (a', false), (ax, true)])
      (nBP + 4) (32 * (BBP + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hBP [.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')),
      .or (Proposition.neg (.atom y)) (.or (Proposition.neg (.atom ay)) (.or (.atom ax) .falsum))]
      (.atom y) (.atom b) (.atom ay) (.atom a') (.atom ax) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')))
      (.imp (.or (Proposition.neg (.atom y))
          (.or (Proposition.neg (.atom ay)) (.or (.atom ax) .falsum)))
        (.or (Proposition.neg (.atom b)) (.or (Proposition.neg (.atom y))
          (.or (Proposition.neg (.atom a')) (.or (.atom ax) .falsum)))))) _ _ at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₉, hg3, hc3⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₈)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact (((hg1.trans hgR1).trans hg2).trans hgR2).subset himp2
                    · rw [List.mem_singleton.1 hδ]; exact (hg2.trans hgR2).subset hr1)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp2v
                    · rw [List.mem_singleton.1 hδ]; intro w hw
                      obtain ⟨l, hl, rfl⟩ :=
                        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF3
  obtain ⟨L₁₀, hgR3, hr3⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₉)
    [(b, false), (y, false), (a', false), (ax, true)] y false hc3 hy2
    (by simp [hax_ney.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact hb_ndy hlE
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hy2)
        · exact ha'_ndy hlE
        · exact hax_ndy hlE)
  have hfilt3 : ([(b, false), (y, false), (a', false), (ax, true)].filter (· ≠ (y, false))) =
      [(b, false), (a', false), (ax, true)] := by simp [hb_ney, ha'_ney, hax_ney]
  rw [hfilt3] at hr3
  have hF4 : FregeBounded [.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')),
        clauseToProp [(y, true), (ay, false), (anx, true)]]
      (clauseToProp [(b, true), (y, true), (a', false), (anx, true)])
      (nBN + 4) (32 * (BBN + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hBN [.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')),
      .or (.atom y) (.or (Proposition.neg (.atom ay)) (.or (.atom anx) .falsum))]
      (.atom y) (.atom b) (.atom ay) (.atom a') (.atom anx) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')))
      (.imp (.or (.atom y) (.or (Proposition.neg (.atom ay)) (.or (.atom anx) .falsum)))
        (.or (.atom b) (.or (.atom y)
          (.or (Proposition.neg (.atom a')) (.or (.atom anx) .falsum)))))) _ _ at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₁₁, hg4, hc4⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₁₀)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact (((((hg1.trans hgR1).trans hg2).trans hgR2).trans hg3).trans
                      hgR3).subset himp2
                    · rw [List.mem_singleton.1 hδ]; exact (hg3.trans hgR3).subset hr2)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp2v
                    · rw [List.mem_singleton.1 hδ]; intro w hw
                      obtain ⟨l, hl, rfl⟩ :=
                        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF4
  obtain ⟨L₁₂, hgR4, hr4⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₁₁)
    [(b, true), (y, true), (a', false), (anx, true)] y true hc4 hy2
    (by simp [ha'_ney.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact hb_ndy hlE
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hy2)
        · exact ha'_ndy hlE
        · exact hanx_ndy hlE)
  have hfilt4 : ([(b, true), (y, true), (a', false), (anx, true)].filter (· ≠ (y, true))) =
      [(b, true), (a', false), (anx, true)] := by simp [hb_ney, ha'_ney, hanx_ney]
  rw [hfilt4] at hr4
  -- Step 5: derive `[(a', false), (c, true)]`, resolve with premise on `a'`.
  let Γfin := [clauseToProp [(b, false), (a', false), (ax, true)],
    clauseToProp [(b, true), (a', false), (anx, true)],
    indExtOrFormula [] c [(anx, true), (ax, true)]]
  have hFFin : FregeBounded Γfin (clauseToProp [(a', false), (c, true)])
      (nFin + 6) (32 * (BFin + 12)) := by
    dsimp only [Γfin]
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hFin [.or (Proposition.neg (.atom b))
        (.or (Proposition.neg (.atom a')) (.or (.atom ax) .falsum)),
      .or (.atom b) (.or (Proposition.neg (.atom a')) (.or (.atom anx) .falsum)),
      indExtOrFormula [] c [(anx, true), (ax, true)]]
      (.atom b) (.atom a') (.atom ax) (.atom anx) (.atom c) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp
      (.or (Proposition.neg (.atom b))
        (.or (Proposition.neg (.atom a')) (.or (.atom ax) .falsum)))
      (.imp (.or (.atom b) (.or (Proposition.neg (.atom a')) (.or (.atom anx) .falsum)))
        (.imp (.imp Proposition.verum
          (propIff (.atom c) (.or (.atom anx) (.or (.atom ax) .falsum))))
          (.or (Proposition.neg (.atom a')) (.or (.atom c) .falsum))))) _ _ at h
    rw [← indExtOrFormula_pair_a c anx ax] at h
    refine (((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mono
      (fun _ z => z) (by omega) ?_
    have hsz3 : propSize (indExtOrFormula [] c [(anx, true), (ax, true)]) ≤ 40 :=
      (propSize_indExtOrFormula_le [] c [(anx, true), (ax, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_atom, propSize_or, propSize_falsum, propSize_bot]
    omega
  have hg_upto12 := ((((((((((hgY.trans hgE).trans hgS1).trans hgS2).trans hg1).trans hgR1).trans
    hg2).trans hgR2).trans hg3).trans hgR3).trans hg4).trans hgR4
  obtain ⟨L₁₃, hgFin, hcl_a'c⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₁₂)
    (fun δ hδ => by
      simp only [Γfin, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact (hg4.trans hgR4).subset hr3
      · exact hr4
      · exact hg_upto12.subset f3)
    (fun δ hδ => by
      simp only [Γfin, List.mem_cons, List.not_mem_nil, or_false] at hδ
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
        have := propVars_indExtOrFormula_subset [] c [(anx, true), (ax, true)] hw
        simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
        rcases this with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> assumption) hFFin
  have hall12 : pfx1.allVars ⊆ pfx2.allVars := Finset.union_subset_union hext12.1 hext12.2.1
  obtain ⟨L₁₄, hgRes, hgoal⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₁₃)
    (sequentClause enc (Γ, qbfSubst x B_f A :: Ψ)) [(a', false), (c, true)]
    (sequentClause enc (Γ, .ex x A :: Ψ)) a'
    ((hg_upto12.trans hgFin).subset hprem) hcl_a'c
    (by intro l hl
        simp only [sequentClause_eq_append, List.map_cons, List.mem_append, List.mem_cons,
          List.mem_map] at hl
        rcases hl with ⟨F, hF, rfl⟩ | rfl | ⟨F, hF, rfl⟩
        · exact hall12 (hΓv F hF)
        · exact hencA' ▸ ha'All
        · exact hall12 (hΨv F hF))
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
    (by intro l hl
        simp only [sequentClause_eq_append, List.map_cons, List.mem_append, List.mem_cons,
          List.mem_map] at hl
        rcases hl with ⟨F, hF, rfl⟩ | rfl | ⟨F, hF, rfl⟩
        · exact hall12 (hΓv F hF)
        · exact hencC ▸ hcAll
        · exact hall12 (hΨv F hF))
    (by intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
        · simp only [sequentClause_eq_append, List.map_cons, List.mem_append, List.mem_cons] at h1 ⊢
          rcases h1 with hG | rfl | hS
          · exact Or.inl hG
          · exact absurd (by simp [hencA']) hne
          · exact Or.inr (Or.inr hS)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · exact absurd rfl hne
          · simp [sequentClause_eq_append, hencC])
  refine ⟨pfx2, L₁₄, ((hg_upto12.trans hgFin).trans hgRes).mono ?_ ?_, hgoal⟩
  · simp only [Ay, qbfSize_subst_var, sequentClause_eq_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil, Nat.zero_add, Nat.reduceAdd] at *
    have hE_le : 3 * A.size ≤ 3 * M ^ 2 := by
      calc 3 * A.size ≤ 3 * M := Nat.mul_le_mul_left 3 (by omega)
        _ ≤ 3 * M ^ 2 := Nat.mul_le_mul_left 3 hM2
    have hS1_le : cS * A.size ≤ cS * M ^ 2 := (Nat.mul_le_mul_left cS (by omega)).trans
      (Nat.mul_le_mul_left cS hM2)
    have hS2_le : cS * A.size * B_f.size ≤ cS * M ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cS
        (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
    have hRes_le : kRW * (Γ.length + (Ψ.length + 1) + 2 + (Γ.length + (Ψ.length + 1)) + 1) ^ 2 ≤
        16 * kRW * M ^ 2 := by
      calc _ ≤ kRW * (4 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * kRW * M ^ 2 := by ring
    have hconst : 1 + (nPI + 4) + kRed * 5 + (nNI + 4) + kRed * 5 + (nBP + 4) + kRed * 5 +
        (nBN + 4) + kRed * 5 + (nFin + 6) ≤
        (nPI + nNI + nBP + nBN + nFin + 20 * kRed + 24) * M ^ 2 :=
      (by omega : _ ≤ nPI + nNI + nBP + nBN + nFin + 20 * kRed + 24).trans
        (Nat.le_mul_of_pos_right _ (hM1.trans hM2))
    have hsum : 3 + cS + cS + (nPI + nNI + nBP + nBN + nFin + 20 * kRed + 24) + 16 * kRW ≤ k := by
      dsimp only [k]; omega
    have htot := Nat.mul_le_mul_right (M ^ 2) hsum
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul] at htot
    omega
  · simp only [sequentClause_eq_append, List.length_cons, List.length_append, List.length_map,
      List.length_nil] at *
    have hB_le : ∀ x, x ≤ B → x ≤ B * M := fun x hx => hx.trans (Nat.le_mul_of_pos_right B hM1)
    have hBRW : BRW * (Γ.length + (Ψ.length + 1) + 2 + (Γ.length + (Ψ.length + 1)) + 1) ≤
      B * M := by
      calc _ ≤ BRW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 * BRW) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    repeat' apply max_le
    all_goals first | exact hBRW | exact hB_le _ (by dsimp only [B]; omega)

/-- **Lemma 12, `(∀ ⊢)` case (`mainlncs.tex:1993`)**: p-simulation of the left universal rule
`(A[x/B], Γ ⊢ Ψ) ⟹ (∀ x. A, Γ ⊢ Ψ)` in `IndExtFrege + ∀red`. -/
theorem lem_Eintro_allL :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {enc : QBF ℕ → ℕ} {Γ Ψ : List (QBF ℕ)} {x : ℕ} {B_f A : QBF ℕ} {a ax anx c b a' : ℕ},
      VarsInPrefix pfx0 φ → VarsInPrefix pfx1 L₁ → pfx0.Extends pfx1 →
      clauseToProp (sequentClause enc (qbfSubst x B_f A :: Γ, Ψ)) ∈ L₁ →
      x ∈ pfx1.univVars →
      Disjoint B_f.freeVars (qbfBoundVars A) → x ∉ qbfBoundVars A →
      B_f.freeVars ⊆ pfx1.univVars → A.freeVars ⊆ pfx1.univVars →
      QBFExtEnc pfx1 L₁ B_f b →
      QBFExtEnc pfx1 L₁ A a →
      QBFExtEnc pfx1 L₁ (qbfSubst x B_f A) a' → enc (qbfSubst x B_f A) = a' →
      ax ∈ pfx1.existVars → anx ∈ pfx1.existVars → c ∈ pfx1.existVars → enc (.all x A) = c →
      pfx1.deps ax = pfx1.depSet a \ {x} → pfx1.deps anx = pfx1.depSet a \ {x} →
      pfx1.deps c = pfx1.depSet a \ {x} →
      indExtAndFormula [(x, true)] ax [(a, true)] ∈ L₁ →
      indExtAndFormula [(x, false)] anx [(a, true)] ∈ L₁ →
      indExtAndFormula [] c [(anx, true), (ax, true)] ∈ L₁ →
      (∀ F ∈ Γ, enc F ∈ pfx1.allVars) → (∀ F ∈ Ψ, enc F ∈ pfx1.allVars) →
      let M := Γ.length + Ψ.length + A.size + B_f.size + 1
      ∃ pfx2 L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (k * M ^ 2) (B * M) ∧
        clauseToProp (sequentClause enc (.all x A :: Γ, Ψ)) ∈ L₂ := by
  obtain ⟨cS, BS, hS⟩ := qbfExtEnc_subst_equiv
  obtain ⟨nPI, BPI, hPI⟩ := frege_taut5E _ sch_ei_pos_iff
  obtain ⟨nNI, BNI, hNI⟩ := frege_taut5E _ sch_ei_neg_iff
  obtain ⟨nBP, BBP, hBP⟩ := frege_taut5E _ sch_bridge_pos_allL
  obtain ⟨nBN, BBN, hBN⟩ := frege_taut5E _ sch_bridge_neg_allL
  obtain ⟨nFin, BFin, hFin⟩ := frege_taut5E _ sch_allL_finish
  obtain ⟨kRed, BRed, hRed⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  obtain ⟨kRW, BRW, hRW⟩ := indExtGrows_clause_res_weaken
  let k := 64 * (cS + nPI + nNI + nBP + nBN + nFin + kRed + kRW + 16)
  let B := 64 * (BS + BPI + BNI + BBP + BBN + BFin + BRed + BRW + 48)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁ enc Γ Ψ x B_f A a ax anx c b a'} hφ hL₁ hext0 hprem hxU
      hdisjB hxB hBU hAU hB hA hA' hencA' haxE hanxE hcE hencC dax danx dc f1 f2 f3 hΓv hΨv => ?_⟩
  intro M
  have hA1 : 1 ≤ A.size := qbfSize_pos_g A
  have hB1 : 1 ≤ B_f.size := qbfSize_pos_g B_f
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  let y := pfx1.freshVar
  have hy_fresh : y ∉ pfx1.allVars := pfx1.freshVar_not_mem
  have hy_not_E : y ∉ pfx1.existVars := fun h => hy_fresh (Finset.mem_union_right _ h)
  have hy_ne_x : y ≠ x := fun h => hy_fresh (Finset.mem_union_left _ (h ▸ hxU))
  have hy_not_Af : y ∉ A.freeVars := fun h => hy_fresh (Finset.mem_union_left _ (hAU h))
  have hy_not_Ab : y ∉ qbfBoundVars A := fun h =>
    hy_fresh (Finset.mem_union_left _ (hA.boundVars_subset h))
  let pfxY := pfx1.addUniv y hy_not_E
  have hgY : IndExtGrows pfx0 φ pfx1 L₁ pfxY L₁ 1 0 :=
    IndExtGrows.addWeakenUniv hφ hL₁ hext0 hy_fresh
  have hyY : y ∈ pfxY.univVars := Finset.mem_insert_self y _
  let Ay := qbfSubst x (.var y) A
  have hAy_freeU : Ay.freeVars ⊆ pfxY.univVars := by
    refine (qbfFreeVars_subst_subset x (.var y) A).trans ?_
    exact Finset.union_subset ((Finset.erase_subset _ _).trans (hAU.trans hgY.1.1)) (by simp [hyY])
  have hAy_boundU : qbfBoundVars Ay ⊆ pfxY.univVars := by
    rw [qbfBoundVars_subst_var]; exact hA.boundVars_subset.trans hgY.1.1
  obtain ⟨pfx2, L₂, ay, hgE, hU2, hAy_enc⟩ := encodeQBF Ay hφ (hgY.varsInPrefix hL₁)
    (hext0.trans hgY.1) (hAy_freeU.trans Finset.subset_union_left) hAy_boundU
  have hext12 : pfx1.Extends pfx2 := hgY.1.trans hgE.1
  have hy2 : y ∈ pfx2.univVars := hU2 ▸ hyY
  have hx2 : x ∈ pfx2.univVars := hext12.1 hxU
  have hB2 := hB.mono hext12 hgE.subset
  have hA2 := hA.mono hext12 hgE.subset
  have hA'2 := hA'.mono hext12 hgE.subset
  have haxE2 : ax ∈ pfx2.existVars := hext12.2.1 haxE
  have hanxE2 : anx ∈ pfx2.existVars := hext12.2.1 hanxE
  have hcE2 : c ∈ pfx2.existVars := hext12.2.1 hcE
  have hbAll : b ∈ pfx2.allVars := hB2.var_in_allVars
  have haAll : a ∈ pfx2.allVars := hA2.var_in_allVars
  have ha'All : a' ∈ pfx2.allVars := hA'2.var_in_allVars
  have hayAll : ay ∈ pfx2.allVars := hAy_enc.var_in_allVars
  have haxAll : ax ∈ pfx2.allVars := Finset.mem_union_right _ haxE2
  have hanxAll : anx ∈ pfx2.allVars := Finset.mem_union_right _ hanxE2
  have hcAll : c ∈ pfx2.allVars := Finset.mem_union_right _ hcE2
  have hxAll : x ∈ pfx2.allVars := Finset.mem_union_left _ hx2
  have hyAll : y ∈ pfx2.allVars := Finset.mem_union_left _ hy2
  have hdax2 : pfx2.deps ax = pfx1.depSet a \ {x} := (hext12.2.2 ax haxE).trans dax
  have hdanx2 : pfx2.deps anx = pfx1.depSet a \ {x} := (hext12.2.2 anx hanxE).trans danx
  have hdisj_xy : Disjoint (qbfBoundVars A) (insert x (pfx2.depSet y)) := by
    rw [pfx2.depSet_univ hy2]
    exact Finset.disjoint_right.2 fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
  obtain ⟨L₃, hgS1, himp1⟩ := hS (pfx0 := pfx0) (φ := φ) hx2 (.var y hyAll) hA2 hAy_enc hdisj_xy
  simp only [QBF.size, mul_one] at hgS1
  have hAy_B : qbfSubst y B_f Ay = qbfSubst x B_f A := qbfSubst_subst_fresh hy_not_Af hy_not_Ab
  have hdisj_yb : Disjoint (qbfBoundVars Ay) (insert y (pfx2.depSet b)) := by
    rw [qbfBoundVars_subst_var, defExtQBF_depSet_eq_freeVars hB2 (hBU.trans hext12.1)]
    exact Finset.disjoint_right.2 fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hwB
      · exact hy_not_Ab
      · exact Finset.disjoint_left.1 hdisjB hwB
  obtain ⟨L₄, hgS2, himp2⟩ := hS (pfx0 := pfx0) (φ := φ) hy2
    (hB2.mono (DQBFPrefix.Extends.refl _) hgS1.subset)
    (hAy_enc.mono (DQBFPrefix.Extends.refl _) hgS1.subset)
    (hAy_B.symm ▸ hA'2.mono (DQBFPrefix.Extends.refl _) hgS1.subset) hdisj_yb
  rw [qbfSize_subst_var] at hgS2
  have hx_not_ay : x ∉ pfx2.depSet ay := by
    rw [defExtQBF_depSet_eq_freeVars hAy_enc (hAy_freeU.trans hgE.1.1)]
    intro hx'
    have := qbfFreeVars_subst_subset x (.var y) A hx'
    simp only [Finset.mem_union, Finset.mem_erase, QBF.freeVars_var, Finset.mem_singleton] at this
    rcases this with ⟨hne, _⟩ | heq
    · exact hne rfl
    · exact hy_ne_x heq.symm
  obtain ⟨hay_nex, hay_ndx⟩ := ne_and_not_dep_of_not_mem_depSet hx2 hx_not_ay
  have hax_nex : ax ≠ x := fun h => Finset.disjoint_left.1 pfx2.disjoint hx2 (h ▸ haxE2)
  have hanx_nex : anx ≠ x := fun h => Finset.disjoint_left.1 pfx2.disjoint hx2 (h ▸ hanxE2)
  have hx_not_ax : x ∉ pfx2.deps ax := by rw [hdax2]; simp
  have hx_not_anx : x ∉ pfx2.deps anx := by rw [hdanx2]; simp
  have himp1v : propVars (.imp (propIff (.atom x) (.atom y))
      (propIff (.atom a) (.atom ay))) ⊆ pfx2.allVars := fun w hw => by
    simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
      Finset.mem_singleton] at hw
    rcases hw with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> assumption
  have himp2v : propVars (.imp (propIff (.atom y) (.atom b))
      (propIff (.atom ay) (.atom a'))) ⊆ pfx2.allVars := fun w hw => by
    simp only [propVars_imp, propIff_eq_and_imp, propVars_and, propVars_atom, Finset.mem_union,
      Finset.mem_singleton] at hw
    rcases hw with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> assumption
  have hf1v : propVars (indExtAndFormula [(x, true)] ax [(a, true)]) ⊆ pfx2.allVars :=
    fun w hw => by
    have := propVars_indExtAndFormula_subset [(x, true)] ax [(a, true)] hw
    simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hf2v : propVars (indExtAndFormula [(x, false)] anx [(a, true)]) ⊆ pfx2.allVars :=
    fun w hw => by
    have := propVars_indExtAndFormula_subset [(x, false)] anx [(a, true)] hw
    simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hF1 : FregeBounded [.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)),
        indExtAndFormula [(x, true)] ax [(a, true)]]
      (clauseToProp [(y, false), (x, false), (ay, true), (ax, false)])
      (nPI + 4) (32 * (BPI + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hPI [.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)),
      indExtAndFormula [(x, true)] ax [(a, true)]]
      (.atom x) (.atom y) (.atom a) (.atom ay) (.atom ax) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)))
      (.imp (.imp (.and (.atom x) Proposition.verum)
          (propIff (.atom ax) (.and (.atom a) Proposition.verum)))
        (.or (Proposition.neg (.atom y)) (.or (Proposition.neg (.atom x))
          (.or (.atom ay) (.or (Proposition.neg (.atom ax)) .falsum)))))) _ _ at h
    rw [← indExtAndFormula_single_pos x ax a] at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    have hsz1 : propSize (indExtAndFormula [(x, true)] ax [(a, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(x, true)] ax [(a, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₅, hg1, hc1⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₄)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact hgS2.subset himp1
                    · rw [List.mem_singleton.1 hδ]; exact ((hgE.trans hgS1).trans hgS2).subset f1)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp1v
                    · rw [List.mem_singleton.1 hδ]; exact hf1v)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF1
  obtain ⟨L₆, hgR1, hr1⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₅)
    [(y, false), (x, false), (ay, true), (ax, false)] x false hc1 hx2
    (by simp [hay_nex.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hy2)
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hx2)
        · exact hay_ndx hlE
        · exact hx_not_ax)
  have hfilt1 : ([(y, false), (x, false), (ay, true), (ax, false)].filter (· ≠ (x, false))) =
      [(y, false), (ay, true), (ax, false)] := by simp [hy_ne_x, hay_nex, hax_nex]
  rw [hfilt1] at hr1
  have hF2 : FregeBounded [.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)),
        indExtAndFormula [(x, false)] anx [(a, true)]]
      (clauseToProp [(y, true), (x, true), (ay, true), (anx, false)])
      (nNI + 4) (32 * (BNI + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hNI [.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)),
      indExtAndFormula [(x, false)] anx [(a, true)]]
      (.atom x) (.atom y) (.atom a) (.atom ay) (.atom anx) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp (propIff (.atom x) (.atom y)) (propIff (.atom a) (.atom ay)))
      (.imp (.imp (.and (Proposition.neg (.atom x)) Proposition.verum)
          (propIff (.atom anx) (.and (.atom a) Proposition.verum)))
        (.or (.atom y) (.or (.atom x)
          (.or (.atom ay) (.or (Proposition.neg (.atom anx)) .falsum)))))) _ _ at h
    rw [← indExtAndFormula_single_neg x anx a] at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    have hsz2 : propSize (indExtAndFormula [(x, false)] anx [(a, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [(x, false)] anx [(a, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₇, hg2, hc2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₆)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact ((hgS2.trans hg1).trans hgR1).subset himp1
                    · rw [List.mem_singleton.1 hδ]
                      exact ((((hgE.trans hgS1).trans hgS2).trans hg1).trans hgR1).subset f2)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp1v
                    · rw [List.mem_singleton.1 hδ]; exact hf2v)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF2
  obtain ⟨L₈, hgR2, hr2⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₇)
    [(y, true), (x, true), (ay, true), (anx, false)] x true hc2 hx2
    (by simp [hanx_nex.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hy2)
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hx2)
        · exact hay_ndx hlE
        · exact hx_not_anx)
  have hfilt2 : ([(y, true), (x, true), (ay, true), (anx, false)].filter (· ≠ (x, true))) =
      [(y, true), (ay, true), (anx, false)] := by simp [hy_ne_x, hay_nex, hanx_nex]
  rw [hfilt2] at hr2
  have hy_not_in_old : ∀ v ∈ pfx1.allVars, v ≠ y ∧ (v ∈ pfx2.existVars → y ∉ pfx2.deps v) := by
    intro v hv
    refine ⟨fun h => hy_fresh (h ▸ hv), fun hvE2 => ?_⟩
    rcases Finset.mem_union.1 hv with hvU1 | hvE1
    · exact absurd hvE2 (Finset.disjoint_left.1 pfx2.disjoint (hext12.1 hvU1))
    · rw [hext12.2.2 v hvE1]
      exact fun hy' => hy_fresh (Finset.mem_union_left _ (pfx1.deps_subset v hy'))
  obtain ⟨hb_ney, hb_ndy⟩ := hy_not_in_old b hB.var_in_allVars
  obtain ⟨ha'_ney, ha'_ndy⟩ := hy_not_in_old a' hA'.var_in_allVars
  obtain ⟨hax_ney, hax_ndy⟩ := hy_not_in_old ax (Finset.mem_union_right _ haxE)
  obtain ⟨hanx_ney, hanx_ndy⟩ := hy_not_in_old anx (Finset.mem_union_right _ hanxE)
  have hF3 : FregeBounded [.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')),
        clauseToProp [(y, false), (ay, true), (ax, false)]]
      (clauseToProp [(b, false), (y, false), (a', true), (ax, false)])
      (nBP + 4) (32 * (BBP + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hBP [.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')),
      .or (Proposition.neg (.atom y)) (.or (.atom ay) (.or (Proposition.neg (.atom ax)) .falsum))]
      (.atom y) (.atom b) (.atom ay) (.atom a') (.atom ax) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')))
      (.imp (.or (Proposition.neg (.atom y))
          (.or (.atom ay) (.or (Proposition.neg (.atom ax)) .falsum)))
        (.or (Proposition.neg (.atom b)) (.or (Proposition.neg (.atom y))
          (.or (.atom a') (.or (Proposition.neg (.atom ax)) .falsum)))))) _ _ at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₉, hg3, hc3⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₈)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact (((hg1.trans hgR1).trans hg2).trans hgR2).subset himp2
                    · rw [List.mem_singleton.1 hδ]; exact (hg2.trans hgR2).subset hr1)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp2v
                    · rw [List.mem_singleton.1 hδ]; intro w hw
                      obtain ⟨l, hl, rfl⟩ :=
                        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF3
  obtain ⟨L₁₀, hgR3, hr3⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₉)
    [(b, false), (y, false), (a', true), (ax, false)] y false hc3 hy2
    (by simp [ha'_ney.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact hb_ndy hlE
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hy2)
        · exact ha'_ndy hlE
        · exact hax_ndy hlE)
  have hfilt3 : ([(b, false), (y, false), (a', true), (ax, false)].filter (· ≠ (y, false))) =
      [(b, false), (a', true), (ax, false)] := by simp [hb_ney, ha'_ney, hax_ney]
  rw [hfilt3] at hr3
  have hF4 : FregeBounded [.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')),
        clauseToProp [(y, true), (ay, true), (anx, false)]]
      (clauseToProp [(b, true), (y, true), (a', true), (anx, false)])
      (nBN + 4) (32 * (BBN + 8)) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hBN [.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')),
      .or (.atom y) (.or (.atom ay) (.or (Proposition.neg (.atom anx)) .falsum))]
      (.atom y) (.atom b) (.atom ay) (.atom a') (.atom anx) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp (.imp (propIff (.atom y) (.atom b)) (propIff (.atom ay) (.atom a')))
      (.imp (.or (.atom y) (.or (.atom ay) (.or (Proposition.neg (.atom anx)) .falsum)))
        (.or (.atom b) (.or (.atom y)
          (.or (.atom a') (.or (Proposition.neg (.atom anx)) .falsum)))))) _ _ at h
    refine ((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mono (fun _ z => z)
      (by omega) ?_
    simp only [one_mul, propSize_imp, propSize_propIff, propSize_atom, propSize_or,
      propSize_falsum, propSize_bot]
    omega
  obtain ⟨L₁₁, hg4, hc4⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₁₀)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact (((((hg1.trans hgR1).trans hg2).trans hgR2).trans hg3).trans
                      hgR3).subset himp2
                    · rw [List.mem_singleton.1 hδ]; exact (hg3.trans hgR3).subset hr2)
    (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                    · exact himp2v
                    · rw [List.mem_singleton.1 hδ]; intro w hw
                      obtain ⟨l, hl, rfl⟩ :=
                        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> assumption) hF4
  obtain ⟨L₁₂, hgR4, hr4⟩ := hRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₁₁)
    [(b, true), (y, true), (a', true), (anx, false)] y true hc4 hy2
    (by simp [hanx_ney.symm])
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> assumption)
    (by intro l hl hlE; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact hb_ndy hlE
        · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hy2)
        · exact ha'_ndy hlE
        · exact hanx_ndy hlE)
  have hfilt4 : ([(b, true), (y, true), (a', true), (anx, false)].filter (· ≠ (y, true))) =
      [(b, true), (a', true), (anx, false)] := by simp [hb_ney, ha'_ney, hanx_ney]
  rw [hfilt4] at hr4
  let Γfin := [clauseToProp [(b, false), (a', true), (ax, false)],
    clauseToProp [(b, true), (a', true), (anx, false)],
    indExtAndFormula [] c [(anx, true), (ax, true)]]
  have hFFin : FregeBounded Γfin (clauseToProp [(a', true), (c, false)])
      (nFin + 6) (32 * (BFin + 12)) := by
    dsimp only [Γfin]
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, litToProp_true]
    have h := hFin [.or (Proposition.neg (.atom b))
        (.or (.atom a') (.or (Proposition.neg (.atom ax)) .falsum)),
      .or (.atom b) (.or (.atom a') (.or (Proposition.neg (.atom anx)) .falsum)),
      indExtAndFormula [] c [(anx, true), (ax, true)]]
      (.atom b) (.atom a') (.atom ax) (.atom anx) (.atom c) 1
      (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
    change FregeBounded _ (.imp
      (.or (Proposition.neg (.atom b))
        (.or (.atom a') (.or (Proposition.neg (.atom ax)) .falsum)))
      (.imp (.or (.atom b) (.or (.atom a') (.or (Proposition.neg (.atom anx)) .falsum)))
        (.imp (.imp Proposition.verum
          (propIff (.atom c) (.and (.atom anx) (.and (.atom ax) Proposition.verum))))
          (.or (.atom a') (.or (Proposition.neg (.atom c)) .falsum))))) _ _ at h
    rw [← indExtAndFormula_pair_a c anx ax] at h
    refine (((h.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mono
      (fun _ z => z) (by omega) ?_
    have hsz3 : propSize (indExtAndFormula [] c [(anx, true), (ax, true)]) ≤ 40 :=
      (propSize_indExtAndFormula_le [] c [(anx, true), (ax, true)]).trans (by simp)
    simp only [one_mul, propSize_imp, propSize_atom, propSize_or, propSize_falsum, propSize_bot]
    omega
  have hg_upto12 := ((((((((((hgY.trans hgE).trans hgS1).trans hgS2).trans hg1).trans hgR1).trans
    hg2).trans hgR2).trans hg3).trans hgR3).trans hg4).trans hgR4
  obtain ⟨L₁₃, hgFin, hcl_a'c⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2)
    (L₁ := L₁₂)
    (fun δ hδ => by
      simp only [Γfin, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact (hg4.trans hgR4).subset hr3
      · exact hr4
      · exact hg_upto12.subset f3)
    (fun δ hδ => by
      simp only [Γfin, List.mem_cons, List.not_mem_nil, or_false] at hδ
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
        have := propVars_indExtAndFormula_subset [] c [(anx, true), (ax, true)] hw
        simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
        rcases this with rfl | rfl | rfl <;> assumption)
    (fun w hw => by
      obtain ⟨l, hl, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> assumption) hFFin
  have hall12 : pfx1.allVars ⊆ pfx2.allVars := Finset.union_subset_union hext12.1 hext12.2.1
  obtain ⟨L₁₄, hgRes, hgoal⟩ := hRW (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ := L₁₃)
    [(a', true), (c, false)] (sequentClause enc (qbfSubst x B_f A :: Γ, Ψ))
    (sequentClause enc (.all x A :: Γ, Ψ)) a'
    hcl_a'c ((hg_upto12.trans hgFin).subset hprem)
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
    (by intro l hl
        simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
          List.mem_append, List.mem_map] at hl
        rcases hl with rfl | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
        · exact hencA' ▸ ha'All
        · exact hall12 (hΓv F hF)
        · exact hall12 (hΨv F hF))
    (by intro l hl
        simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
          List.mem_append, List.mem_map] at hl
        rcases hl with rfl | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
        · exact hencC ▸ hcAll
        · exact hall12 (hΓv F hF)
        · exact hall12 (hΨv F hF))
    (by intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact absurd rfl hne
          · simp [sequentClause_eq_append, hencC]
        · simp only [sequentClause_eq_append, List.map_cons, List.cons_append, List.mem_cons,
            List.mem_append] at h2 ⊢
          rcases h2 with rfl | hG | hS
          · exact absurd (by simp [hencA']) hne
          · exact Or.inr (Or.inl hG)
          · exact Or.inr (Or.inr hS))
  refine ⟨pfx2, L₁₄, ((hg_upto12.trans hgFin).trans hgRes).mono ?_ ?_, hgoal⟩
  · simp only [Ay, qbfSize_subst_var, sequentClause_eq_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil, Nat.zero_add, Nat.reduceAdd] at *
    have hE_le : 3 * A.size ≤ 3 * M ^ 2 := by
      calc 3 * A.size ≤ 3 * M := Nat.mul_le_mul_left 3 (by omega)
        _ ≤ 3 * M ^ 2 := Nat.mul_le_mul_left 3 hM2
    have hS1_le : cS * A.size ≤ cS * M ^ 2 := (Nat.mul_le_mul_left cS (by omega)).trans
      (Nat.mul_le_mul_left cS hM2)
    have hS2_le : cS * A.size * B_f.size ≤ cS * M ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cS
        (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
    have hRes_le : kRW * (2 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length) + 1) ^ 2 ≤
        16 * kRW * M ^ 2 := by
      calc _ ≤ kRW * (4 * M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * kRW * M ^ 2 := by ring
    have hconst : 1 + (nPI + 4) + kRed * 5 + (nNI + 4) + kRed * 5 + (nBP + 4) + kRed * 5 +
        (nBN + 4) + kRed * 5 + (nFin + 6) ≤
        (nPI + nNI + nBP + nBN + nFin + 20 * kRed + 24) * M ^ 2 :=
      (by omega : _ ≤ nPI + nNI + nBP + nBN + nFin + 20 * kRed + 24).trans
        (Nat.le_mul_of_pos_right _ (hM1.trans hM2))
    have hsum : 3 + cS + cS + (nPI + nNI + nBP + nBN + nFin + 20 * kRed + 24) + 16 * kRW ≤ k := by
      dsimp only [k]; omega
    have htot := Nat.mul_le_mul_right (M ^ 2) hsum
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul] at htot
    omega
  · simp only [sequentClause_eq_append, List.length_cons, List.length_append, List.length_map,
      List.length_nil] at *
    have hB_le : ∀ x, x ≤ B → x ≤ B * M := fun x hx => hx.trans (Nat.le_mul_of_pos_right B hM1)
    have hBRW : BRW * (2 + (Γ.length + 1 + Ψ.length) + (Γ.length + 1 + Ψ.length) + 1) ≤ B * M := by
      calc _ ≤ BRW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 * BRW) * M := by ring
        _ ≤ B * M := Nat.mul_le_mul_right M (by dsimp only [B]; omega)
    repeat' apply max_le
    all_goals first | exact hBRW | exact hB_le _ (by dsimp only [B]; omega)


end Papers.arxiv_2505_20069
