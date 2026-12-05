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

public import Papers.arxiv_2505_20069.QRATMixedRedDerive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Deriving `C^*` for Lemma 6 (`lem:mixedred`, `mainlncs.tex:1268–1375`)

This module combines `mixedred_derive_phi_star` (Step 2a) with the unit-propagation derivation of
`C^*` (Step 2b) to establish `mixedred_derive_star` for an arbitrary active existential subset
`Eact ⊆ pfx1.existVars` and dependency-card bound `Ubound`.

## Main results

- `Papers.arxiv_2505_20069.mixedred_derive_star`: full Step 2 of **Lemma 6**
  (`mainlncs.tex:1268`).
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

private theorem sch_neg_imp_to_or :
    IsTautology (Proposition.imp (.imp (Proposition.neg (.atom (0 : Fin 2))) (.atom 1))
      (.or (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_pos_imp_to_or :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 2)) (.atom 1))
      (.or (Proposition.neg (.atom 0)) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_case_split_imp_mr :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 2)) (.atom 1))
      (.imp (.imp (Proposition.neg (.atom 0)) (.atom 1)) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_apply_2nd :
    IsTautology (Proposition.imp (.atom (0 : Fin 3))
      (.imp (.imp (.atom 1) (.imp (.atom 0) (.atom 2))) (.imp (.atom 1) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_lit_to_single_cl :
    IsTautology (Proposition.imp (.atom (0 : Fin 1)) (.or (.atom 0) .falsum)) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

private theorem sch_imp_trans_d :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.atom 0) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_imp_chain2_d :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2))) (.imp (.atom 0) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_elim_pos_d :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 2)) (.atom 1))
      (.imp (Proposition.neg (.atom 0)) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_or_elim_neg_d :
    IsTautology (Proposition.imp (.or (Proposition.neg (.atom (0 : Fin 2))) (.atom 1))
      (.imp (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_verum_iff_mp_d :
    IsTautology (Proposition.imp (.imp Proposition.verum (propIff (.atom (0 : Fin 2)) (.atom 1)))
      (.imp (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_verum_iff_mpr_d :
    IsTautology (Proposition.imp (.imp Proposition.verum (propIff (.atom (0 : Fin 2)) (.atom 1)))
      (.imp (.atom 1) (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_or_right_imp_d :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.or (.atom 2) (.atom 0)) (.or (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_dne_d :
    IsTautology (Proposition.imp (Proposition.neg (Proposition.neg (.atom (0 : Fin 1))))
      (.atom 0)) := by
  intro σ; simp

private theorem sch_type3_combine_d :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 4))
      (.imp (Proposition.neg (.atom 1)) (.atom 2)))
      (.imp (.imp (Proposition.neg (.atom 0)) (.atom 3))
        (.imp (.imp (.atom 1) (.atom 3))
          (.imp (.imp (.atom 2) (.atom 3)) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_c_or_to_cond_d :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 5)) (.atom 1))
      (.imp (.imp (.atom 0) (Proposition.neg (.atom 2)))
        (.imp (.or (.atom 3) (.atom 2))
          (.imp (.imp (.atom 1) (.imp (.atom 3) (.atom 4)))
            (.imp (.atom 0) (.atom 4)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl


/-- Helper for Step 2b: derive `clauseToProp C ∨ oVar D` for every `D ∈ Ds` via `frege_of_ata`. -/
private theorem mixedred_derive_oD_all :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 pfx2 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {u : Literal ℕ} (Eact : Finset ℕ) (Ubound : ℕ)
      (oVar : Clause ℕ → ℕ),
      VarsInPrefix pfx2 L₁ →
      pfx1.Extends pfx2 →
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      (∀ r ∈ C, r.1 ∈ pfx1.allVars) →
      let S := depExistVarsIn pfx1 Eact u.1
      let ψ := (u :: C) :: φ
      let χ₀ := rpathC ψ [u :: C] S
      let Ds := φ.filter (fun D => decide (D ∈ χ₀ ∧ u.negate ∈ D))
      let M := cnfSize φ + C.length + Eact.card + Ubound + 1
      (∀ D ∈ Ds, oVar D ∈ pfx2.existVars ∧
        indExtOrFormula [] (oVar D) (outerClauseDQBFUnivIn pfx1 Eact u D) ∈ L₁) →
      (∀ D ∈ Ds,
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFUnivIn pfx1 Eact u D).map (fun r => [r.negate]) ++ φ)) →
      ∃ Lo, IndExtGrows pfx0 φ₀ pfx2 L₁ pfx2 Lo (k * M ^ 4) (B * M ^ 2) ∧
        ∀ D ∈ Ds, Proposition.or (clauseToProp C) (.atom (oVar D)) ∈ Lo := by
  obtain ⟨kATA, BATA, hATA⟩ := frege_of_ata (V := ℕ)
  obtain ⟨kSp, BSp, hSp⟩ := frege_clause_split_qrat
  obtain ⟨nOR, BOR, hOR⟩ := frege_taut3 _ sch_or_right_imp_d
  obtain ⟨nVR, BVR, hVR⟩ := frege_taut2 _ sch_verum_iff_mpr_d
  let Kstep := 32 * (kATA + kSp + nOR + nVR + 16)
  let Bstep := 64 * (BATA + BSp + BOR + BVR + 16)
  refine ⟨Kstep, Bstep, fun {pfx0 pfx1 pfx2 φ₀ L₁ φ C u} Eact Ubound oVar
    hL₁ hext12 hφL hCV => ?_⟩
  intro S ψ χ₀ Ds M hDs_all hUP
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hφ_len : φ.length ≤ M := (length_le_cnfSize φ).trans (by omega)
  have hDs_len : Ds.length ≤ M := (List.length_filter_le _ _).trans hφ_len
  have hD_len : ∀ D ∈ φ, D.length ≤ M := fun D hD => (clause_length_le_cnfSize hD).trans (by omega)
  have hall12 : pfx1.allVars ⊆ pfx2.allVars := Finset.union_subset_union hext12.1 hext12.2.1
  have hCv2 : propVars (clauseToProp C) ⊆ pfx2.allVars := fun w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
    exact hall12 (hCV r hr)
  have hszC_cl : propSize (clauseToProp C) ≤ 5 * M :=
    (propSize_clauseToProp_le C).trans (by omega)
  have hderive_oD : ∀ (xs : List (Clause ℕ)), (∀ D ∈ xs, D ∈ Ds) →
      ∃ Lx, IndExtGrows pfx0 φ₀ pfx2 L₁ pfx2 Lx (xs.length * (Kstep * M ^ 3)) (Bstep * M ^ 2) ∧
        ∀ D ∈ xs, Proposition.or (clauseToProp C) (.atom (oVar D)) ∈ Lx := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨L₁, IndExtGrows.refl.mono (by simp) (Nat.zero_le _),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons D rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmemr⟩ := ih fun E hE => hxs E (List.mem_cons_of_mem _ hE)
      have hDDs : D ∈ Ds := hxs D List.mem_cons_self
      have hDφ : D ∈ φ := (List.mem_filter.1 hDDs).1
      let OD := outerClauseDQBFUnivIn pfx1 Eact u D
      have hOD_len : OD.length ≤ M := (List.length_filter_le _ _).trans (hD_len D hDφ)
      have hupD : UPRefutes (φ ++ clauseNegUnits (C ++ OD)) :=
        (hUP D hDDs).mono fun E hE => by
          simp only [clauseNegUnits_eq_map, List.map_append, List.mem_append] at hE ⊢
          rcases hE with (h1 | h2) | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl h3
      have hATA_FB := hATA φ (C ++ OD) hupD
      have hC_OD : FregeBounded (φ.map clauseToProp) (.or (clauseToProp C) (clauseToProp OD))
          ((27 * kATA + 2 * kSp + 4) * M ^ 3) ((3 * BATA + 3 * BSp + 16) * M) := by
        have hmp := (hSp (φ.map clauseToProp) C OD).mp hATA_FB
        have hsum_le : cnfSize φ + (C ++ OD).length + 1 ≤ 3 * M := by
          rw [List.length_append]; omega
        have hpow3 : (cnfSize φ + (C ++ OD).length + 1) ^ 3 ≤ 27 * M ^ 3 := by
          calc _ ≤ (3 * M) ^ 3 := Nat.pow_le_pow_left hsum_le 3
            _ = 27 * M ^ 3 := by ring
        have h1 : kSp * (C.length + 1) ≤ 2 * kSp * M ^ 3 := by
          calc _ ≤ kSp * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * kSp * M := by ring
            _ ≤ 2 * kSp * M ^ 3 := Nat.mul_le_mul_left _ (hM2.trans hM3)
        have h2 : kATA * (cnfSize φ + (C ++ OD).length + 1) ^ 3 ≤ 27 * kATA * M ^ 3 := by
          calc _ ≤ kATA * (27 * M ^ 3) := Nat.mul_le_mul_left _ hpow3
            _ = 27 * kATA * M ^ 3 := by ring
        have h1pos : 1 ≤ M ^ 3 := hM1.trans (hM2.trans hM3)
        have hszOD : propSize (clauseToProp OD) ≤ 5 * M :=
          (propSize_clauseToProp_le OD).trans (by omega)
        refine hmp.mono (fun _ h => h) ?_ ?_
        · simp only [Nat.add_mul] at *; omega
        · have hB1 : BSp * (C.length + OD.length + 1) ≤ (3 * BSp) * M := by
            calc _ ≤ BSp * (3 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = (3 * BSp) * M := by ring
          have hB2 : BATA * (cnfSize φ + (C ++ OD).length + 1) ≤ (3 * BATA) * M := by
            calc _ ≤ BATA * (3 * M) := Nat.mul_le_mul_left _ hsum_le
              _ = (3 * BATA) * M := by ring
          have h16 : 16 * M ≤ (3 * BATA + 3 * BSp + 16) * M := Nat.mul_le_mul_right M (by omega)
          simp only [propSize_or]
          exact max_le (max_le (hB1.trans (Nat.mul_le_mul_right M (by omega)))
            (hB2.trans (Nat.mul_le_mul_right M (by omega)))) (by omega)
      let ΓD := indExtOrFormula [] (oVar D) OD :: φ.map clauseToProp
      have hOD_to_oD : FregeBounded ΓD (.imp (clauseToProp OD) (.atom (oVar D)))
          (nVR + 2) ((5 * BVR + 32) * M) := by
        have hv := hVR ΓD (.atom (oVar D)) (clauseToProp OD)
        change FregeBounded ΓD (.imp (.imp Proposition.verum
          (propIff (.atom (oVar D)) (clauseToProp OD)))
          (.imp (clauseToProp OD) (.atom (oVar D)))) _ _ at hv
        have hdef_eq : indExtOrFormula [] (oVar D) OD =
            .imp Proposition.verum (propIff (.atom (oVar D)) (clauseToProp OD)) := by
          simp only [indExtOrFormula_eq_imp, List.map_nil, propConj_nil, propDisj_map_litToProp]
        rw [← hdef_eq] at hv
        have hszD := (propSize_indExtOrFormula_le [] (oVar D) OD).trans
          (by simp only [List.length_nil]; omega : _ ≤ 10 * (M + 2))
        have hszOD : propSize (clauseToProp OD) ≤ 5 * M :=
          (propSize_clauseToProp_le OD).trans (by omega)
        refine (hv.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h => h) (by omega) ?_
        have hBV : max 1 (propSize (clauseToProp OD)) * BVR ≤ (5 * BVR) * M := by
          calc _ ≤ (5 * M) * BVR := Nat.mul_le_mul_right BVR (by omega)
            _ = (5 * BVR) * M := by ring
        have h32 : 32 * M ≤ (5 * BVR + 32) * M := Nat.mul_le_mul_right M (by omega)
        simp only [propSize_atom, propSize_imp]
        exact max_le (max_le (hBV.trans (Nat.mul_le_mul_right M (by omega))) (by omega)) (by omega)
      have hor := hOR ΓD (clauseToProp OD) (.atom (oVar D)) (clauseToProp C)
      change FregeBounded ΓD (.imp (.imp (clauseToProp OD) (.atom (oVar D)))
        (.imp (.or (clauseToProp C) (clauseToProp OD))
          (.or (clauseToProp C) (.atom (oVar D))))) _ _ at hor
      have hFB_D := (hor.mp hOD_to_oD).mp
        (hC_OD.mono (List.subset_cons_of_subset _ (fun _ h => h)) le_rfl le_rfl)
      have hoD_v : oVar D ∈ pfx2.allVars := Finset.mem_union_right _ (hDs_all D hDDs).1
      obtain ⟨Lx, hgx, hxin⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
        (pfx1 := pfx2) (L₁ := Lr)
        (fun δ hδ => by
          rcases List.mem_cons.1 hδ with rfl | hδ
          · exact hgr.subset (hDs_all D hDDs).2
          · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hδ
            exact hgr.subset (hφL E hE))
        (fun δ hδ => by
          rcases List.mem_cons.1 hδ with rfl | hδ
          · exact hL₁ _ (hDs_all D hDDs).2
          · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hδ
            exact hL₁ _ (hφL E hE))
        (by intro v hv; simp only [propVars_or, propVars_atom, Finset.mem_union,
              Finset.mem_singleton] at hv
            exact hv.elim (hCv2 ·) (fun h => h ▸ hoD_v))
        hFB_D
      refine ⟨Lx, (hgr.trans hgx).mono ?_ ?_, fun E hE => ?_⟩
      · have hpos3 : 1 ≤ M ^ 3 := hM1.trans (hM2.trans hM3)
        have h1 : nOR + nVR + 4 ≤ (nOR + nVR + 4) * M ^ 3 := Nat.le_mul_of_pos_right _ hpos3
        have h2 : (27 * kATA + 2 * kSp + 4) * M ^ 3 + (nOR + nVR + 4) * M ^ 3 ≤ Kstep * M ^ 3 := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (by dsimp only [Kstep]; omega)
        have hrhs : (D :: rest).length * (Kstep * M ^ 3) =
            rest.length * (Kstep * M ^ 3) + Kstep * M ^ 3 := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        rw [hrhs]
        omega
      · have hszOD : propSize (clauseToProp OD) ≤ 5 * M :=
          (propSize_clauseToProp_le OD).trans (by omega)
        have hBO : max (propSize (clauseToProp OD)) (max 1 (propSize (clauseToProp C))) * BOR ≤
            Bstep * M ^ 2 := by
          calc _ ≤ (5 * M) * BOR := Nat.mul_le_mul_right BOR (by omega)
            _ = (5 * BOR) * M := by ring
            _ ≤ Bstep * M := Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
            _ ≤ Bstep * M ^ 2 := Nat.mul_le_mul_left _ hM2
        have hBM : ∀ c : ℕ, c ≤ Bstep → c * M ≤ Bstep * M ^ 2 := fun c hc =>
          (Nat.mul_le_mul_right M hc).trans (Nat.mul_le_mul_left _ hM2)
        have h64 := hBM 64 (by dsimp only [Bstep]; omega)
        simp only [propSize_atom, propSize_or, propSize_imp]
        repeat' apply max_le
        all_goals
          first
          | exact le_rfl
          | exact hBO
          | exact hBM _ (by dsimp only [Bstep]; omega)
          | omega
      · rcases List.mem_cons.1 hE with rfl | hE'
        · exact hxin
        · exact hgx.subset (hmemr E hE')
  obtain ⟨Lo, hgo, ho_mem⟩ := hderive_oD Ds (fun _ h => h)
  refine ⟨Lo, hgo.mono ?_ le_rfl, ho_mem⟩
  calc Ds.length * (Kstep * M ^ 3) ≤ M * (Kstep * M ^ 3) := Nat.mul_le_mul_right _ hDs_len
    _ = Kstep * M ^ 4 := by ring

/-- Step 2 of Lemma 6 (`mainlncs.tex:1268–1375`), parameterized by active existential subset
`Eact ⊆ pfx1.existVars` and dependency-card bound `Ubound`: given the allocations from
`mixedred_alloc_star`, derive `clauseToProp (substClauseVars fStar K)` for every `K ∈ φ ∩ χ₀` and
`clauseToProp (substClauseVars fStar C)`. -/
theorem mixedred_derive_star :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 pfx2 : DQBFPrefix ℕ} {φ₀ L₂ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {u : Literal ℕ} (Eact : Finset ℕ) (Ubound : ℕ)
      (nuVar uVar starVar : ℕ → ℕ) (oVar : Clause ℕ → ℕ) (noO cond : ℕ),
      VarsInPrefix pfx2 L₂ →
      pfx1.Extends pfx2 →
      Eact ⊆ pfx1.existVars →
      u.1 ∈ pfx1.univVars →
      u.negate ∉ C →
      (∀ D ∈ φ, clauseToProp D ∈ L₂) →
      clauseToProp (u :: C) ∈ L₂ →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ r ∈ C, r.1 ∈ pfx1.allVars) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      (∀ r ∈ C, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      let S := depExistVarsIn pfx1 Eact u.1
      let ψ := (u :: C) :: φ
      let χ₀ := rpathC ψ [u :: C] S
      let Ds := φ.filter (fun D => decide (D ∈ χ₀ ∧ u.negate ∈ D))
      let M := cnfSize φ + C.length + Eact.card + Ubound + 1
      let fStar := fun v => if v ∈ S then starVar v else v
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
            (.imp (litToProp (uVar x, b)) (litToProp (starVar x, b))) ∈ L₂)) →
      (∀ D ∈ Ds, oVar D ∈ pfx2.existVars ∧
        indExtOrFormula [] (oVar D) (outerClauseDQBFUnivIn pfx1 Eact u D) ∈ L₂) →
      indExtAndFormula [] noO (Ds.map (fun D => (oVar D, true))) ∈ L₂ →
      Proposition.imp (.atom cond) (litToProp u) ∈ L₂ →
      Proposition.imp (.atom cond) (Proposition.neg (.atom noO)) ∈ L₂ →
      Proposition.imp (litToProp u)
        (.imp (Proposition.neg (.atom noO)) (.atom cond)) ∈ L₂ →
      (∀ D ∈ Ds, UPRefutes (C.map (fun r => [r.negate]) ++
        (outerClauseDQBFUnivIn pfx1 Eact u D).map (fun r => [r.negate]) ++ φ)) →
      ∃ L₃, IndExtGrows pfx0 φ₀ pfx2 L₂ pfx2 L₃ (k * M ^ 4) (B * M ^ 2) ∧
        clauseToProp (substClauseVars fStar C) ∈ L₃ ∧
        ∀ K ∈ φ, K ∈ χ₀ → clauseToProp (substClauseVars fStar K) ∈ L₃ := by
  obtain ⟨kPhi, BPhi, hPhi⟩ := mixedred_derive_phi_star
  obtain ⟨kRU, BRU, hRedU⟩ := mixedred_reduce_u_from_imp
  obtain ⟨kOD, BOD, hODall⟩ := mixedred_derive_oD_all
  obtain ⟨kCS, BCS, hCS⟩ := frege_cond_clause_subst
  obtain ⟨kOCI, BOCI, hOCI⟩ := frege_or_conj_intro
  obtain ⟨nSp, BSp2, hSp2⟩ := frege_taut2 _ sch_case_split_imp_mr
  obtain ⟨nA2, BA2, hA2⟩ := frege_taut3 _ sch_apply_2nd
  obtain ⟨nCh, BCh, hCh⟩ := frege_taut3 _ sch_imp_chain2_d
  obtain ⟨nOP, BOP, hOP⟩ := frege_taut2 _ sch_or_elim_pos_d
  obtain ⟨nON, BON, hON⟩ := frege_taut2 _ sch_or_elim_neg_d
  obtain ⟨nVR, BVR, hVR⟩ := frege_taut2 _ sch_verum_iff_mpr_d
  obtain ⟨nOR, BOR, hOR⟩ := frege_taut3 _ sch_or_right_imp_d
  obtain ⟨nCO, BCO, hCO⟩ := frege_taut5 _ sch_c_or_to_cond_d
  let Kstep := 32 * (kPhi + kRU + kOD + kCS + kOCI + nSp + nA2 + nCh + nOP + nON + nVR +
    nOR + nCO + 24)
  let Bstep := 64 * (BPhi + BRU + BOD + BCS + BOCI + BSp2 + BA2 + BCh + BOP + BON + BVR +
    BOR + BCO + 24)
  refine ⟨16 * Kstep, 16 * Bstep, fun {pfx0 pfx1 pfx2 φ₀ L₂ φ C u} Eact Ubound nuVar uVar starVar
    oVar noO cond hL₂ hext12 hEact huU hC_no_neg hφL hCuL hφV hCV hφE hCE => ?_⟩
  intro S ψ χ₀ Ds M fStar hS_all hDs_all hnoO_def hcond_u hcond_nO hu_nO_cond hUP
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hM4 : M ^ 3 ≤ M ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 3) hM1
  have hφ_len : φ.length ≤ M := (length_le_cnfSize φ).trans (by omega)
  have hDs_len : Ds.length ≤ M := (List.length_filter_le _ _).trans hφ_len
  have hD_len : ∀ D ∈ φ, D.length ≤ M := fun D hD => (clause_length_le_cnfSize hD).trans (by omega)
  have hC_len : C.length ≤ M := by omega
  let fNu : ℕ → ℕ := fun v => if v ∈ S then nuVar v else v
  let fU : ℕ → ℕ := fun v => if v ∈ S then uVar v else v
  have hall12 : pfx1.allVars ⊆ pfx2.allVars := Finset.union_subset_union hext12.1 hext12.2.1
  have huU2 : u.1 ∈ pfx2.univVars := hext12.1 huU
  have hu_not_S : u.1 ∉ S := fun h =>
    Finset.disjoint_left.1 pfx1.disjoint huU (hEact (Finset.mem_filter.1 h).1)
  have hf_all : ∀ (h : ℕ → ℕ), (∀ x ∈ S, h x ∈ pfx2.existVars) →
      ∀ (K : Clause ℕ), (∀ r ∈ K, r.1 ∈ pfx1.allVars) →
      ∀ r ∈ substClauseVars (fun v => if v ∈ S then h v else v) K, r.1 ∈ pfx2.allVars :=
    fun h hh K hKV r hr => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      by_cases hlS : l.1 ∈ S
      · simp only [hlS, ↓reduceIte]; exact Finset.mem_union_right _ (hh l.1 hlS)
      · simp only [hlS, ↓reduceIte]; exact hall12 (hKV l hl)
  have hf_vars : ∀ (h : ℕ → ℕ), (∀ x ∈ S, h x ∈ pfx2.existVars) →
      ∀ (K : Clause ℕ), (∀ r ∈ K, r.1 ∈ pfx1.allVars) →
      propVars (clauseToProp (substClauseVars (fun v => if v ∈ S then h v else v) K)) ⊆
        pfx2.allVars := fun h hh K hKV w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
    exact hf_all h hh K hKV r hr
  have hf_mem_u : ∀ (h : ℕ → ℕ), (∀ x ∈ S, h x ∈ pfx2.existVars) →
      ∀ (K : Clause ℕ) (b : Bool),
      ((u.1, b) ∈ substClauseVars (fun v => if v ∈ S then h v else v) K ↔ (u.1, b) ∈ K) :=
    fun h hh K b => by
      constructor
      · intro hm
        obtain ⟨l, hl, hEq⟩ := List.mem_map.1 hm
        have h1 : (if l.1 ∈ S then h l.1 else l.1) = u.1 := (Prod.mk.inj hEq).1
        have h2 : l.2 = b := (Prod.mk.inj hEq).2
        by_cases hlS : l.1 ∈ S
        · simp only [hlS, ↓reduceIte] at h1
          exact absurd (h1 ▸ hh l.1 hlS) (Finset.disjoint_left.1 pfx2.disjoint huU2)
        · simp only [hlS, ↓reduceIte] at h1
          rcases l with ⟨lv, lb⟩; dsimp only at h1 h2; subst h1; subst h2; exact hl
      · intro hm
        exact List.mem_map.2 ⟨(u.1, b), hm, by simp [hu_not_S]⟩
  have hfNu_all := hf_all nuVar (fun x hx => (hS_all x hx).1)
  have hfStar_vars := hf_vars starVar (fun x hx => (hS_all x hx).2.2.1)
  have hfNu_mem_u := hf_mem_u nuVar (fun x hx => (hS_all x hx).1)
  have hno_dep_nu : ∀ (K : Clause ℕ), (∀ r ∈ K, r.1 ∈ pfx1.allVars) →
      (∀ r ∈ K, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      ∀ r ∈ substClauseVars fNu K, r.1 ∈ pfx2.existVars → u.1 ∉ pfx2.deps r.1 := by
    intro K hKV hKE r hr hrE
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    by_cases hlS : l.1 ∈ S
    · simp only [fNu, hlS, ↓reduceIte] at hrE ⊢; rw [(hS_all l.1 hlS).2.2.2.1]; simp
    · simp only [fNu, hlS, ↓reduceIte] at hrE ⊢
      have hlE1 : l.1 ∈ pfx1.existVars := by
        rcases Finset.mem_union.1 (hKV l hl) with hU | hE
        · exact absurd (hext12.1 hU) (Finset.disjoint_right.1 pfx2.disjoint hrE)
        · exact hE
      rw [hext12.2.2 l.1 hlE1]
      exact fun huD => hlS (Finset.mem_filter.2 ⟨hKE l hl hlE1, huD⟩)
  have hsubst_id : ∀ K : Clause ℕ, substClauseVars id K = K := fun K => by
    simp [substClauseVars_eq_map]
  have hsub_nu : ∀ (L : List (Proposition ℕ)), (∀ δ ∈ L₂, δ ∈ L) →
      ∀ (K : Clause ℕ), K.length ≤ M →
      FregeBounded L (.imp (litToProp u.negate)
        (.imp (clauseToProp K) (clauseToProp (substClauseVars fNu K))))
        (2 * kCS * M) (5 * BCS * M) := fun L hsub K hKlen => by
    have h := hCS L (litToProp u.negate) K id fNu fun l _ => by
      by_cases hlS : l.1 ∈ S
      · right; simp only [id_eq, fNu, hlS, ↓reduceIte]
        exact hsub _ ((hS_all l.1 hlS).2.2.2.2.2.2 l.2).1
      · left; simp [fNu, hlS]
    rw [hsubst_id] at h
    have hszu := propSize_litToProp_le u.negate
    refine h.mono (fun _ h' => h') ?_ ?_
    · calc kCS * (K.length + 1) ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * kCS * M := by ring
    · calc BCS * (propSize (litToProp u.negate) + K.length + 1) ≤ BCS * (5 * M) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 5 * BCS * M := by ring
  have hsub_u : ∀ (L : List (Proposition ℕ)), (∀ δ ∈ L₂, δ ∈ L) →
      ∀ (K : Clause ℕ), K.length ≤ M →
      FregeBounded L (.imp (litToProp u)
        (.imp (clauseToProp K) (clauseToProp (substClauseVars fU K))))
        (2 * kCS * M) (5 * BCS * M) := fun L hsub K hKlen => by
    have h := hCS L (litToProp u) K id fU fun l _ => by
      by_cases hlS : l.1 ∈ S
      · right; simp only [id_eq, fU, hlS, ↓reduceIte]
        exact hsub _ ((hS_all l.1 hlS).2.2.2.2.2.2 l.2).2.1
      · left; simp [fU, hlS]
    rw [hsubst_id] at h
    have hszu := propSize_litToProp_le u
    refine h.mono (fun _ h' => h') ?_ ?_
    · calc kCS * (K.length + 1) ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * kCS * M := by ring
    · calc BCS * (propSize (litToProp u) + K.length + 1) ≤ BCS * (5 * M) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 5 * BCS * M := by ring
  have hsub_nu_star : ∀ (L : List (Proposition ℕ)), (∀ δ ∈ L₂, δ ∈ L) →
      ∀ (K : Clause ℕ), K.length ≤ M →
      FregeBounded L (.imp (Proposition.neg (.atom cond))
        (.imp (clauseToProp (substClauseVars fNu K)) (clauseToProp (substClauseVars fStar K))))
        (2 * kCS * M) (5 * BCS * M) := fun L hsub K hKlen => by
    have h := hCS L (Proposition.neg (.atom cond)) K fNu fStar fun l _ => by
      by_cases hlS : l.1 ∈ S
      · right; simp only [fNu, fStar, hlS, ↓reduceIte]
        exact hsub _ ((hS_all l.1 hlS).2.2.2.2.2.2 l.2).2.2.1
      · left; simp [fNu, fStar, hlS]
    refine h.mono (fun _ h' => h') ?_ ?_
    · calc kCS * (K.length + 1) ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * kCS * M := by ring
    · calc BCS * (propSize (Proposition.neg (.atom cond)) + K.length + 1) ≤ BCS * (5 * M) :=
            Nat.mul_le_mul_left _ (by simp only [propSize_imp, propSize_atom, propSize_bot]; omega)
        _ = 5 * BCS * M := by ring
  have hsub_u_star : ∀ (L : List (Proposition ℕ)), (∀ δ ∈ L₂, δ ∈ L) →
      ∀ (K : Clause ℕ), K.length ≤ M →
      FregeBounded L (.imp (.atom cond)
        (.imp (clauseToProp (substClauseVars fU K)) (clauseToProp (substClauseVars fStar K))))
        (2 * kCS * M) (5 * BCS * M) := fun L hsub K hKlen => by
    have h := hCS L (.atom cond) K fU fStar fun l _ => by
      by_cases hlS : l.1 ∈ S
      · right; simp only [fU, fStar, hlS, ↓reduceIte]
        exact hsub _ ((hS_all l.1 hlS).2.2.2.2.2.2 l.2).2.2.2
      · left; simp [fU, fStar, hlS]
    refine h.mono (fun _ h' => h') ?_ ?_
    · calc kCS * (K.length + 1) ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * kCS * M := by ring
    · calc BCS * (propSize (.atom cond) + K.length + 1) ≤ BCS * (5 * M) :=
            Nat.mul_le_mul_left _ (by simp only [propSize_atom]; omega)
        _ = 5 * BCS * M := by ring
  have happly_2nd : ∀ (L : List (Proposition ℕ)) (A P B : Proposition ℕ) (nF BF : ℕ),
      A ∈ L → FregeBounded L (.imp P (.imp A B)) nF BF →
      propSize A ≤ 5 * M → propSize P ≤ 5 * M → propSize B ≤ 5 * M →
      FregeBounded L (.imp P B) (nF + nA2 + 3) (max BF ((5 * BA2 + 32) * M)) := by
    intro L A P B nF BF hA hPAB hszA hszP hszB
    have hs := hA2 L A P B
    change FregeBounded L (.imp A (.imp (.imp P (.imp A B)) (.imp P B))) _ _ at hs
    refine ((hs.mp (FregeBounded.hyp hA)).mp hPAB).mono (fun _ h => h) (by omega) ?_
    have hB1 : max (propSize A) (max (propSize P) (propSize B)) * BA2 ≤ (5 * BA2 + 32) * M := by
      calc _ ≤ (5 * M) * BA2 := Nat.mul_le_mul_right BA2 (by omega)
        _ = (5 * BA2) * M := by ring
        _ ≤ _ := Nat.mul_le_mul_right M (by omega)
    have h32 : 32 * M ≤ (5 * BA2 + 32) * M := Nat.mul_le_mul_right M (by omega)
    simp only [propSize_imp]
    repeat' apply max_le
    all_goals
      first
      | exact hB1.trans (le_max_right _ _)
      | exact le_max_left _ _
      | exact (by omega : _ ≤ 32 * M).trans (h32.trans (le_max_right _ _))
  let noOY : List (Literal ℕ) := Ds.map (fun D => (oVar D, true))
  have hnoOY_len : noOY.length ≤ M := by simp only [noOY, List.length_map]; exact hDs_len
  have hsz_noO_conj : propSize (propConj (noOY.map litToProp)) ≤ 4 * M + 3 := by
    have h := propSize_propConj_litToProp_le noOY
    omega
  obtain ⟨Lφ, hgφ, hφ_star⟩ := hPhi (pfx0 := pfx0) (pfx1 := pfx1) (pfx2 := pfx2) (φ₀ := φ₀)
    (L₂ := L₂) (φ := φ) (C := C) (u := u) Eact Ubound nuVar uVar starVar oVar noO cond
    hL₂ hext12 hEact huU hφL hφV hφE hS_all hDs_all hnoO_def hcond_u hu_nO_cond
  have hLφv : VarsInPrefix pfx2 Lφ := hgφ.varsInPrefix hL₂
  -- Step 2b: derive `clauseToProp (substClauseVars fStar C)`.
  have hszC_cl : propSize (clauseToProp C) ≤ 5 * M :=
    (propSize_clauseToProp_le C).trans (by omega)
  have hszCnu : propSize (clauseToProp (substClauseVars fNu C)) ≤ 5 * M := by
    have := propSize_clauseToProp_le (substClauseVars fNu C); rw [substClauseVars_length] at this
    omega
  have hszCu : propSize (clauseToProp (substClauseVars fU C)) ≤ 5 * M := by
    have := propSize_clauseToProp_le (substClauseVars fU C); rw [substClauseVars_length] at this
    omega
  have hszCs : propSize (clauseToProp (substClauseVars fStar C)) ≤ 5 * M := by
    have := propSize_clauseToProp_le (substClauseVars fStar C); rw [substClauseVars_length] at this
    omega
  have hszu : propSize (litToProp u) ≤ 5 * M := (propSize_litToProp_le u).trans (by omega)
  have hszun : propSize (litToProp u.negate) ≤ 5 * M :=
    (propSize_litToProp_le u.negate).trans (by omega)
  -- First derive `C^{¬u}` from `u :: C ∈ Lφ` and `hreduce_u_from_imp`.
  have hnu_to_C : FregeBounded Lφ (.imp (litToProp u.negate) (clauseToProp C))
      (nOP + nON + 2) ((5 * BOP + 5 * BON + 16) * M) := by
    have hhyp := FregeBounded.hyp (Γ := Lφ) (hgφ.subset hCuL)
    rw [clauseToProp_cons] at hhyp
    rcases u with ⟨uv, ub⟩; cases ub
    · simp only [Std.Sat.Literal.negate, Bool.not_false, litToProp_true]
      simp only [litToProp_false] at hhyp
      have hs := hON Lφ (.atom uv) (clauseToProp C)
      change FregeBounded Lφ (.imp (.or (Proposition.neg (.atom uv)) (clauseToProp C))
        (.imp (.atom uv) (clauseToProp C))) _ _ at hs
      refine (hs.mp hhyp).mono (fun _ h => h) (by omega) ?_
      have hB : max 1 (propSize (clauseToProp C)) * BON ≤ (5 * BON) * M := by
        calc _ ≤ (5 * M) * BON := Nat.mul_le_mul_right BON (by omega)
          _ = (5 * BON) * M := by ring
      have h16 : 16 * M ≤ (5 * BOP + 5 * BON + 16) * M := Nat.mul_le_mul_right M (by omega)
      simp only [propSize_or, propSize_imp, propSize_atom, propSize_bot]
      exact max_le (max_le (hB.trans (Nat.mul_le_mul_right M (by omega))) (by omega)) (by omega)
    · simp only [Std.Sat.Literal.negate, Bool.not_true, litToProp_false]
      simp only [litToProp_true] at hhyp
      have hs := hOP Lφ (.atom uv) (clauseToProp C)
      change FregeBounded Lφ (.imp (.or (.atom uv) (clauseToProp C))
        (.imp (Proposition.neg (.atom uv)) (clauseToProp C))) _ _ at hs
      refine (hs.mp hhyp).mono (fun _ h => h) (by omega) ?_
      have hB : max 1 (propSize (clauseToProp C)) * BOP ≤ (5 * BOP) * M := by
        calc _ ≤ (5 * M) * BOP := Nat.mul_le_mul_right BOP (by omega)
          _ = (5 * BOP) * M := by ring
      have h16 : 16 * M ≤ (5 * BOP + 5 * BON + 16) * M := Nat.mul_le_mul_right M (by omega)
      simp only [propSize_or, propSize_imp, propSize_atom, propSize_bot]
      exact max_le (max_le (hB.trans (Nat.mul_le_mul_right M (by omega))) (by omega)) (by omega)
  have hnu_to_Cnu : FregeBounded Lφ
      (.imp (litToProp u.negate) (clauseToProp (substClauseVars fNu C)))
      ((2 * kCS + nOP + nON + nCh + 6) * M) ((5 * BCS + 5 * BOP + 5 * BON + 5 * BCh + 32) * M) := by
    have hch := hCh Lφ (litToProp u.negate) (clauseToProp C) (clauseToProp (substClauseVars fNu C))
    change FregeBounded Lφ (.imp (.imp (litToProp u.negate) (clauseToProp C))
      (.imp (.imp (litToProp u.negate)
          (.imp (clauseToProp C) (clauseToProp (substClauseVars fNu C))))
        (.imp (litToProp u.negate) (clauseToProp (substClauseVars fNu C))))) _ _ at hch
    refine ((hch.mp hnu_to_C).mp (hsub_nu Lφ hgφ.subset C hC_len)).mono (fun _ h => h) ?_ ?_
    · have := Nat.le_mul_of_pos_right (nOP + nON + nCh + 6) hM1
      simp only [Nat.add_mul] at *; omega
    · have hBC : max (propSize (litToProp u.negate))
          (max (propSize (clauseToProp C)) (propSize (clauseToProp (substClauseVars fNu C)))) *
          BCh ≤ (5 * BCh) * M := by
        calc _ ≤ (5 * M) * BCh := Nat.mul_le_mul_right BCh (by omega)
          _ = (5 * BCh) * M := by ring
      have h32 : 32 * M ≤ (5 * BCS + 5 * BOP + 5 * BON + 5 * BCh + 32) * M :=
        Nat.mul_le_mul_right M (by omega)
      simp only [propSize_imp]
      repeat' apply max_le
      all_goals
        first
        | exact hBC.trans (Nat.mul_le_mul_right M (by omega))
        | exact Nat.mul_le_mul_right M (by omega)
        | omega
  obtain ⟨Lc1, hgc1, hCnu_in⟩ := hRedU (pfx0 := pfx0) (φ₀ := φ₀) hLφv huU2 hM1
    hnu_to_Cnu (fun h => hC_no_neg ((hfNu_mem_u C (!u.2)).1 h)) (hfNu_all C hCV)
    (hno_dep_nu C hCV hCE) (by simp [hC_len])
  -- Next derive `C ∨ oVar D` for every `D ∈ Ds`.
  have hCv2 : propVars (clauseToProp C) ⊆ pfx2.allVars := fun w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
    exact hall12 (hCV r hr)
  obtain ⟨Lo, hgo, ho_mem⟩ := hODall (pfx0 := pfx0) (pfx1 := pfx1) (pfx2 := pfx2) (φ₀ := φ₀)
    (L₁ := Lc1) (φ := φ) (C := C) (u := u) Eact Ubound oVar ((hgφ.trans hgc1).varsInPrefix hL₂)
    hext12 (fun D hD => hgc1.subset (hgφ.subset (hφL D hD))) hCV
    (fun D hD => ⟨(hDs_all D hD).1, hgc1.subset (hgφ.subset (hDs_all D hD).2)⟩) hUP
  -- Derive `C ∨ propConj (noOY.map litToProp)` via `hOCI`.
  let Γo := noOY.map (fun r => Proposition.or (clauseToProp C) (litToProp r))
  have hC_conj := hOCI Γo (clauseToProp C) (noOY.map litToProp) 1 (5 * M + 6) fun A hA => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hA
    have := propSize_litToProp_le r
    exact (FregeBounded.hyp (List.mem_map.2 ⟨r, hr, rfl⟩)).mono (fun _ h => h) le_rfl
      (by simp only [propSize_or]; omega)
  have hnoOY_vars : propVars (propConj (noOY.map litToProp)) ⊆ pfx2.allVars := by
    refine (propVars_propConj_litToProp noOY).trans ?_
    intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hr
    exact Finset.mem_union_right _ (hDs_all D hD).1
  have hΓo_in : ∀ δ ∈ Γo, δ ∈ Lo := fun δ hδ => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hδ
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hr
    simpa only [litToProp_true] using ho_mem D hD
  have hΓo_vars : ∀ δ ∈ Γo, propVars δ ⊆ pfx2.allVars := fun δ hδ w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hδ
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hr
    simp only [propVars_or, litToProp_true, propVars_atom, Finset.mem_union,
      Finset.mem_singleton] at hw
    exact hw.elim (hCv2 ·) (fun h => h ▸ Finset.mem_union_right _ (hDs_all D hD).1)
  obtain ⟨Lc2, hgc2, hC_conj_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfx2) (L₁ := Lo) hΓo_in hΓo_vars
    (by intro w hw; simp only [propVars_or, Finset.mem_union] at hw
        exact hw.elim (hCv2 ·) (hnoOY_vars ·))
    hC_conj
  have hLc2v : VarsInPrefix pfx2 Lc2 :=
    ((hgφ.trans hgc1).trans (hgo.trans hgc2)).varsInPrefix hL₂
  have hsubC2 : ∀ δ ∈ L₂, δ ∈ Lc2 := fun δ hδ =>
    hgc2.subset (hgo.subset (hgc1.subset (hgφ.subset hδ)))
  -- Combine `C ∨ propConj`, `hnoO_def`, `hcond_u`, `hcond_nO`, `hCnu_in` to derive `C^*`.
  have hconj_to_noO : FregeBounded Lc2 (.imp (propConj (noOY.map litToProp)) (.atom noO))
      (nVR + 2) ((7 * BVR + 32) * M) := by
    have hv := hVR Lc2 (.atom noO) (propConj (noOY.map litToProp))
    change FregeBounded Lc2 (.imp (.imp Proposition.verum
      (propIff (.atom noO) (propConj (noOY.map litToProp))))
      (.imp (propConj (noOY.map litToProp)) (.atom noO))) _ _ at hv
    have hdef_eq : indExtAndFormula [] noO noOY =
        .imp Proposition.verum (propIff (.atom noO) (propConj (noOY.map litToProp))) := by
      simp [indExtAndFormula_eq_imp, propConj_nil]
    rw [← hdef_eq] at hv
    have hszD := (propSize_indExtAndFormula_le [] noO noOY).trans
      (by simp only [List.length_nil]; omega : _ ≤ 10 * (M + 2))
    refine (hv.mp (FregeBounded.hyp (hsubC2 _ hnoO_def))).mono (fun _ h => h) (by omega) ?_
    have hBV : max 1 (propSize (propConj (noOY.map litToProp))) * BVR ≤ (7 * BVR) * M := by
      calc _ ≤ (7 * M) * BVR := Nat.mul_le_mul_right BVR (by omega)
        _ = (7 * BVR) * M := by ring
    have h32 : 32 * M ≤ (7 * BVR + 32) * M := Nat.mul_le_mul_right M (by omega)
    simp only [propSize_atom, propSize_imp]
    exact max_le (max_le (hBV.trans (Nat.mul_le_mul_right M (by omega))) (by omega)) (by omega)
  have hC_or_noO : FregeBounded Lc2 (.or (clauseToProp C) (.atom noO))
      (nOR + nVR + 5) ((7 * BVR + 7 * BOR + 32) * M) := by
    have hor := hOR Lc2 (propConj (noOY.map litToProp)) (.atom noO) (clauseToProp C)
    change FregeBounded Lc2 (.imp (.imp (propConj (noOY.map litToProp)) (.atom noO))
      (.imp (.or (clauseToProp C) (propConj (noOY.map litToProp)))
        (.or (clauseToProp C) (.atom noO)))) _ _ at hor
    refine ((hor.mp hconj_to_noO).mp (FregeBounded.hyp hC_conj_in)).mono (fun _ h => h)
      (by omega) ?_
    have hBO : max (propSize (propConj (noOY.map litToProp))) (max 1 (propSize (clauseToProp C))) *
        BOR ≤ (7 * BOR) * M := by
      calc _ ≤ (7 * M) * BOR := Nat.mul_le_mul_right BOR (by omega)
        _ = (7 * BOR) * M := by ring
    have h32 : 32 * M ≤ (7 * BVR + 7 * BOR + 32) * M := Nat.mul_le_mul_right M (by omega)
    simp only [propSize_atom, propSize_or, propSize_imp]
    repeat' apply max_le
    all_goals
      first
      | exact hBO.trans (Nat.mul_le_mul_right M (by omega))
      | exact Nat.mul_le_mul_right M (by omega)
      | omega
  have hcond_Cu : FregeBounded Lc2 (.imp (.atom cond) (clauseToProp (substClauseVars fU C)))
      ((2 * kCS + nCO + nOR + nVR + 12) * M)
      ((5 * BCS + 5 * BCO + 7 * BVR + 7 * BOR + 48) * M) := by
    have hco := hCO Lc2 (.atom cond) (litToProp u) (.atom noO) (clauseToProp C)
      (clauseToProp (substClauseVars fU C)) (5 * M)
      (by simp; omega) hszu (by simp; omega) hszC_cl hszCu (by omega)
    change FregeBounded Lc2 (.imp (.imp (.atom cond) (litToProp u))
      (.imp (.imp (.atom cond) (Proposition.neg (.atom noO)))
        (.imp (.or (clauseToProp C) (.atom noO))
          (.imp (.imp (litToProp u) (.imp (clauseToProp C) (clauseToProp (substClauseVars fU C))))
            (.imp (.atom cond) (clauseToProp (substClauseVars fU C))))))) _ _ at hco
    refine ((((hco.mp (FregeBounded.hyp (hsubC2 _ hcond_u))).mp
      (FregeBounded.hyp (hsubC2 _ hcond_nO))).mp hC_or_noO).mp
      (hsub_u Lc2 hsubC2 C hC_len)).mono (fun _ h => h) ?_ ?_
    · have := Nat.le_mul_of_pos_right (nCO + nOR + nVR + 12) hM1
      simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
    · have hBC : 5 * M * BCO ≤ (5 * BCO) * M := by ring_nf; exact le_rfl
      have h48 : 48 * M ≤ (5 * BCS + 5 * BCO + 7 * BVR + 7 * BOR + 48) * M :=
        Nat.mul_le_mul_right M (by omega)
      simp only [propSize_atom, propSize_imp, propSize_or, propSize_bot]
      repeat' apply max_le
      all_goals
        first
        | exact hBC.trans (Nat.mul_le_mul_right M (by omega))
        | exact Nat.mul_le_mul_right M (by omega)
        | omega
  have hcond_Cs : FregeBounded Lc2 (.imp (.atom cond) (clauseToProp (substClauseVars fStar C)))
      ((4 * kCS + nCO + nOR + nVR + nCh + 16) * M)
      ((5 * BCS + 5 * BCO + 7 * BVR + 7 * BOR + 5 * BCh + 48) * M) := by
    have hch := hCh Lc2 (.atom cond) (clauseToProp (substClauseVars fU C))
      (clauseToProp (substClauseVars fStar C))
    change FregeBounded Lc2 (.imp (.imp (.atom cond) (clauseToProp (substClauseVars fU C)))
      (.imp (.imp (.atom cond)
          (.imp (clauseToProp (substClauseVars fU C)) (clauseToProp (substClauseVars fStar C))))
        (.imp (.atom cond) (clauseToProp (substClauseVars fStar C))))) _ _ at hch
    refine ((hch.mp hcond_Cu).mp (hsub_u_star Lc2 hsubC2 C hC_len)).mono (fun _ h => h) ?_ ?_
    · have := Nat.le_mul_of_pos_right (nCh + 4) hM1
      simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
    · have hBC : max 1 (max (propSize (clauseToProp (substClauseVars fU C)))
          (propSize (clauseToProp (substClauseVars fStar C)))) * BCh ≤ (5 * BCh) * M := by
        calc _ ≤ (5 * M) * BCh := Nat.mul_le_mul_right BCh (by omega)
          _ = (5 * BCh) * M := by ring
      have h48 : 48 * M ≤ (5 * BCS + 5 * BCO + 7 * BVR + 7 * BOR + 5 * BCh + 48) * M :=
        Nat.mul_le_mul_right M (by omega)
      simp only [propSize_atom, propSize_imp]
      repeat' apply max_le
      all_goals
        first
        | exact hBC.trans (Nat.mul_le_mul_right M (by omega))
        | exact Nat.mul_le_mul_right M (by omega)
        | omega
  have hncond_Cs := happly_2nd Lc2 (clauseToProp (substClauseVars fNu C))
    (Proposition.neg (.atom cond)) (clauseToProp (substClauseVars fStar C)) _ _
    (hgc2.subset (hgo.subset hCnu_in)) (hsub_nu_star Lc2 hsubC2 C hC_len) hszCnu
    (by simp only [propSize_imp, propSize_atom, propSize_bot]; omega) hszCs
  have hspC := hSp2 Lc2 (.atom cond) (clauseToProp (substClauseVars fStar C))
  change FregeBounded Lc2 (.imp (.imp (.atom cond) (clauseToProp (substClauseVars fStar C)))
    (.imp (.imp (Proposition.neg (.atom cond)) (clauseToProp (substClauseVars fStar C)))
      (clauseToProp (substClauseVars fStar C)))) _ _ at hspC
  obtain ⟨L₃, hgc3, hCs_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfx2) (L₁ := Lc2) (fun _ h => h) hLc2v (hfStar_vars C hCV)
    ((hspC.mp hcond_Cs).mp hncond_Cs)
  have hg_tot := ((hgφ.trans hgc1).trans (hgo.trans hgc2)).trans hgc3
  refine ⟨L₃, hg_tot.mono ?_ ?_, hCs_in, fun K hK hKχ =>
    hgc3.subset (hgc2.subset (hgo.subset (hgc1.subset (hφ_star K hK hKχ))))⟩
  · have h1 : kPhi * M ^ 3 ≤ Kstep * M ^ 4 := by
      calc _ ≤ Kstep * M ^ 3 := Nat.mul_le_mul_right _ (by dsimp only [Kstep]; omega)
        _ ≤ Kstep * M ^ 4 := Nat.mul_le_mul_left _ hM4
    have h2 : kOD * M ^ 4 ≤ Kstep * M ^ 4 :=
      Nat.mul_le_mul_right _ (by dsimp only [Kstep]; omega)
    have h3 : (2 * kCS + nOP + nON + nCh + 6) * M +
        kRU * M ^ 2 ≤ Kstep * M ^ 4 := by
      have ha : (2 * kCS + nOP + nON + nCh + 6) * M ≤ (2 * kCS + nOP + nON + nCh + 6) * M ^ 4 :=
        Nat.mul_le_mul_left _ (hM2.trans (hM3.trans hM4))
      have hb : kRU * M ^ 2 ≤
          kRU * M ^ 4 :=
        Nat.mul_le_mul_left _ (hM3.trans hM4)
      have hsum : (2 * kCS + nOP + nON + nCh + 6) +
          kRU ≤ Kstep := by dsimp only [Kstep]; omega
      calc _ ≤ (2 * kCS + nOP + nON + nCh + 6) * M ^ 4 + kRU * M ^ 4 := Nat.add_le_add ha hb
        _ = ((2 * kCS + nOP + nON + nCh + 6) + kRU) * M ^ 4 := (Nat.add_mul _ _ _).symm
        _ ≤ Kstep * M ^ 4 := Nat.mul_le_mul_right _ hsum
    have h4 : (kOCI + 1) * ((noOY.map litToProp).length + 1) ≤ Kstep * M ^ 4 := by
      rw [List.length_map]
      calc _ ≤ (kOCI + 1) * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * (kOCI + 1)) * M := by ring
        _ ≤ Kstep * M := Nat.mul_le_mul_right M (by dsimp only [Kstep]; omega)
        _ ≤ Kstep * M ^ 4 := Nat.mul_le_mul_left _ (hM2.trans (hM3.trans hM4))
    have h5 : (4 * kCS + nCO + nOR + nVR + nCh + 16) * M +
        (2 * kCS * M + nA2 + 3) + nSp + 2 ≤ Kstep * M ^ 4 := by
      have hpos : nA2 + nSp + 5 ≤ (nA2 + nSp + 5) * M := Nat.le_mul_of_pos_right _ hM1
      have hsum : (4 * kCS + nCO + nOR + nVR + nCh + 16) + 2 * kCS + (nA2 + nSp + 5) ≤ Kstep := by
        dsimp only [Kstep]; omega
      calc _ ≤ ((4 * kCS + nCO + nOR + nVR + nCh + 16) + 2 * kCS + (nA2 + nSp + 5)) * M := by
            linarith
        _ ≤ Kstep * M := Nat.mul_le_mul_right M hsum
        _ ≤ Kstep * M ^ 4 := Nat.mul_le_mul_left _ (hM2.trans (hM3.trans hM4))
    have h16 : 16 * Kstep * M ^ 4 = 16 * (Kstep * M ^ 4) := by ring
    dsimp only [M] at h1 h2 h3 h4 h5 h16 ⊢
    omega
  · have hBM : ∀ c : ℕ, c ≤ 16 * Bstep → c * M ≤ 16 * Bstep * M ^ 2 := fun c hc =>
      (Nat.mul_le_mul_right M hc).trans (Nat.mul_le_mul_left _ hM2)
    have hBM2 : BOD * M ^ 2 ≤ 16 * Bstep * M ^ 2 :=
      Nat.mul_le_mul_right _ (by dsimp only [Bstep]; omega)
    have hBOCI_le : BOCI * (propSize (clauseToProp C) + propSize (propConj (noOY.map litToProp))) ≤
        16 * Bstep * M ^ 2 := by
      calc _ ≤ BOCI * (12 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (12 * BOCI) * M := by ring
        _ ≤ 16 * Bstep * M ^ 2 := hBM _ (by dsimp only [Bstep]; omega)
    have hBsp : max 1 (propSize (clauseToProp (substClauseVars fStar C))) * BSp2 ≤
        16 * Bstep * M ^ 2 := by
      calc _ ≤ (5 * M) * BSp2 := Nat.mul_le_mul_right BSp2 (by omega)
        _ = (5 * BSp2) * M := by ring
        _ ≤ 16 * Bstep * M ^ 2 := hBM _ (by dsimp only [Bstep]; omega)
    have h64 := hBM 64 (by dsimp only [Bstep]; omega)
    simp only [propSize_atom, propSize_imp, propSize_bot]
    repeat' apply max_le
    all_goals
      first
      | exact hBM2
      | exact hBOCI_le
      | exact hBsp
      | exact hBM _ (by dsimp only [Bstep]; omega)
      | omega


end Papers.arxiv_2505_20069
