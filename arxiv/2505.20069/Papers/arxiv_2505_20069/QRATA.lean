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

public import Papers.arxiv_2505_20069.QRATASetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 5 (`lem:QRATA`, `mainlncs.tex:1190–1229`): DQBF `QRATA` P-Simulation

This module proves **Lemma 5** (`lem_QRATA`, `mainlncs.tex:1190`): `IndExtFrege + ∀red`
p-simulates DQBF `QRATA` in polynomial steps, preserving the exact dependency set
`D_{l'} = D_{var(l)}` via `IndExtGrows.addPadDepSet`.

## Main results

- `Papers.arxiv_2505_20069.lem_QRATA`: **Lemma 5 (`mainlncs.tex:1190`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

private theorem sch_combine_neg_clause :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 4)) (.atom 3))
      (.imp (.imp (.atom 1) (.atom 3))
        (.imp (.imp (.atom 0) (.imp (Proposition.neg (.atom 1)) (.atom 2)))
          (.or (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_combine_new_clause :
    IsTautology (Proposition.imp (.or (.or (.atom (0 : Fin 4)) (.atom 3)) (.atom 1))
      (.imp (.imp (.atom 0) (.atom 2))
        (.imp (.imp (.atom 1) (.atom 2))
          (.or (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_verum_iff_mp :
    IsTautology (Proposition.imp (.imp Proposition.verum (propIff (.atom (0 : Fin 2)) (.atom 1)))
      (.imp (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_verum_iff_mpr :
    IsTautology (Proposition.imp (.imp Proposition.verum (propIff (.atom (0 : Fin 2)) (.atom 1)))
      (.imp (.atom 1) (.atom 0))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_or_of_imp_right :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.or (.atom 2) (.atom 0)) (.or (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_imp_trans_qrat :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.atom 0) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_intro_swap :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

/-- Step 5 of Lemma 5: derive `clauseToProp (renameVarClause l.1 x' K)` for a single clause `K ∈ φ`
using the four cases (neither, `l` only, `¬l` only, both). -/
private theorem qrata_derive_K :
    ∃ kK BK : ℕ, ∀ {pfx0 pfx1 pfxD : DQBFPrefix ℕ} {φ₀ LD' Lcur : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {l : Literal ℕ} {oVar : Clause ℕ → ℕ} {m x' : ℕ}
      {K : Clause ℕ},
      VarsInPrefix pfxD LD' →
      pfx1.allVars ⊆ pfxD.allVars →
      x' ∈ pfxD.allVars →
      LD' ⊆ Lcur →
      (∀ D ∈ φ, clauseToProp D ∈ LD') →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      let Ds : List (Clause ℕ) := φ.filter (fun D => decide (l.negate ∈ D))
      let mY : List (Literal ℕ) := Ds.map (fun D => (oVar D, true))
      (∀ D ∈ Ds, oVar D ∈ pfxD.existVars ∧
        indExtOrFormula [] (oVar D) (outerClauseDQBFExist pfx1 l D) ∈ LD') →
      indExtAndFormula [] m mY ∈ LD' →
      Proposition.imp (litToProp l) (litToProp (x', l.2)) ∈ LD' →
      Proposition.imp (litToProp l.negate)
        (.imp (Proposition.neg (.atom m)) (litToProp (x', !l.2))) ∈ LD' →
      K ∈ φ →
      let S := cnfSize φ + C.length + (pfx1.deps l.1).card + 1
      ∃ LK, IndExtGrows pfx0 φ₀ pfxD Lcur pfxD LK (kK * S ^ 2) (BK * S ^ 2) ∧
        clauseToProp (renameVarClause l.1 x' K) ∈ LK := by
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨kCT, BCT, hCT⟩ := frege_clause_taut
  obtain ⟨kCP, BCP, hCP⟩ := frege_conj_proj
  obtain ⟨nCN, BCN, hCN⟩ := frege_taut4 _ sch_combine_neg_clause
  obtain ⟨nVM, BVM, hVM⟩ := frege_taut2 _ sch_verum_iff_mp
  obtain ⟨nT, BT, hT⟩ := frege_taut3 _ sch_imp_trans_qrat
  obtain ⟨nOS, BOS, hOS⟩ := frege_taut3 _ sch_or_intro_swap
  let kK := 16 * (kCW + kCT + kCP + nCN + nVM + nT + nOS + 10)
  let BK := 160 * (BCW + BCT + BCP + BCN + BVM + BT + BOS + 10)
  refine ⟨kK, BK, fun {pfx0 pfx1 pfxD φ₀ LD' Lcur φ C l oVar m x' K}
    hLD'v hall1D hx'All hLsub hφ_sub hφV hoVarD hmDef_in hx'_l hx'_neg hK => ?_⟩
  set x := l.1
  set S := cnfSize φ + C.length + (pfx1.deps x).card + 1
  have hS1 : 1 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right S hS1
  have hS2pos : 1 ≤ S ^ 2 := hS1.trans hS_sq
  have hφ_len : φ.length ≤ cnfSize φ := length_le_cnfSize φ
  have hK_len : K.length ≤ cnfSize φ := clause_length_le_cnfSize hK
  let Ds : List (Clause ℕ) := φ.filter (fun D => decide (l.negate ∈ D))
  have hDs_len : Ds.length ≤ φ.length := List.length_filter_le _ _
  let mY : List (Literal ℕ) := Ds.map (fun D => (oVar D, true))
  set T := 10 * S + 20
  have hT_le : T ≤ 30 * S ^ 2 := by
    calc T = 10 * S + 20 := rfl
      _ ≤ 10 * S ^ 2 + 20 * S ^ 2 := by omega
      _ = 30 * S ^ 2 := by ring
  have hszM : propSize (propConj (mY.map litToProp)) ≤ T := by
    have := propSize_propConj_litToProp_le mY
    have hml : mY.length = Ds.length := List.length_map _
    omega
  have hK_ren_v : propVars (clauseToProp (renameVarClause x x' K)) ⊆ pfxD.allVars := fun v hv => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hv))
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    rw [renameVarLit_eq_ite]
    split_ifs
    · exact hx'All
    · exact hall1D (hφV K hK r₀ hr₀)
  by_cases hln : l.negate ∈ K
  · by_cases hlK : l ∈ K
    · -- Case 4: both `l` and `l.negate` in `K`.
      have hm1 : (x', true) ∈ renameVarClause x x' K := by
        rcases l with ⟨xv, pol⟩; cases pol
        · exact List.mem_map.2 ⟨(xv, true), by simpa [Std.Sat.Literal.negate] using hln,
            by simp [renameVarLit_eq_ite, x]⟩
        · exact List.mem_map.2 ⟨(xv, true), hlK, by simp [renameVarLit_eq_ite, x]⟩
      have hm2 : (x', false) ∈ renameVarClause x x' K := by
        rcases l with ⟨xv, pol⟩; cases pol
        · exact List.mem_map.2 ⟨(xv, false), hlK, by simp [renameVarLit_eq_ite, x]⟩
        · exact List.mem_map.2 ⟨(xv, false), by simpa [Std.Sat.Literal.negate] using hln,
            by simp [renameVarLit_eq_ite, x]⟩
      have hFB := hCT [] (renameVarClause x x' K) x' hm1 hm2
      obtain ⟨LK, hgK, hKin⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := Lcur)
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        hK_ren_v hFB
      have hlen_ren : (renameVarClause x x' K).length = K.length := List.length_map _
      refine ⟨LK, hgK.mono ?_ ?_, hKin⟩
      · rw [hlen_ren]
        exact Nat.mul_le_mul (by dsimp only [kK]; omega) ((by omega : K.length + 1 ≤ S).trans hS_sq)
      · rw [hlen_ren]
        exact Nat.mul_le_mul (by dsimp only [BK]; omega) ((by omega : K.length + 1 ≤ S).trans hS_sq)
    · -- Case 3: `l.negate ∈ K`, `l ∉ K`.
      let Krest : Clause ℕ := K.filter (· ≠ l.negate)
      have hKrlen : Krest.length ≤ K.length := List.length_filter_le _ _
      have hKrest_ren : ∀ r ∈ Krest, renameVarLit x x' r = r := fun r hr => by
        obtain ⟨hrK, hne⟩ := List.mem_filter.1 hr
        simp only [ne_eq, decide_eq_true_eq] at hne
        have hrx : r.1 ≠ x := by
          intro hrx
          rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
          dsimp only [x] at hrx; subst hrx
          cases lb <;> cases rb
          · exact hlK hrK
          · exact hne rfl
          · exact hne rfl
          · exact hlK hrK
        simp [renameVarLit_eq_ite, hrx]
      have hK_inDs : K ∈ Ds := List.mem_filter.2 ⟨hK, decide_eq_true hln⟩
      have hOK_sub : outerClauseDQBFExist pfx1 l K ⊆ Krest := fun r hr => by
        have hrK := outerClauseDQBFExist_subset pfx1 l K hr
        have hne := (outerClauseDQBFExist_dep_subset pfx1 l K hr).2.2
        exact List.mem_filter.2 ⟨hrK, decide_eq_true fun h =>
          hne (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)⟩
      let OK := outerClauseDQBFExist pfx1 l K
      have hOKlen : OK.length ≤ K.length := List.length_filter_le _ _
      have hK_to_pair : FregeBounded [clauseToProp K]
          (.or (litToProp l.negate) (clauseToProp Krest))
          (kCW * (K.length + 1) * (K.length + 2) + 2)
          ((BCW + 8) * (2 * S + 2)) := by
        have h1 := hCW [clauseToProp K] K (l.negate :: Krest) fun r hr => by
          by_cases hrl : r = l.negate
          · subst hrl; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hr, decide_eq_true hrl⟩)
        have hmp := h1.mp ((FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
          (propSize_clauseToProp_le K))
        have := propSize_clauseToProp_le K
        have hszLK := propSize_clauseToProp_le (l.negate :: Krest)
        simp only [List.length_cons] at hszLK
        simpa only [clauseToProp_cons] using hmp.mono (fun _ h => h)
          (by simp only [List.length_cons]
              have := Nat.mul_le_mul_left (kCW * (K.length + 1))
                (by omega : Krest.length + 1 + 1 ≤ K.length + 2)
              omega)
          (by simp only [List.length_cons]
              have hB1 : BCW * (K.length + (Krest.length + 1) + 1) ≤ (BCW + 8) * (2 * S + 2) :=
                Nat.mul_le_mul (by omega) (by omega)
              have h8 : 8 * (2 * S + 2) ≤ (BCW + 8) * (2 * S + 2) :=
                Nat.mul_le_mul_right _ (by omega)
              omega)
      let oK := oVar K
      have hoK_in : indExtOrFormula [] oK OK ∈ LD' := (hoVarD K hK_inDs).2
      have h_m_to_oK : FregeBounded [indExtAndFormula [] m mY]
          (.imp (.atom m) (.atom oK))
          ((kCP + nVM + nT + 4) * (Ds.length + 1)) ((BCP + BVM + BT + 16) * T) := by
        have h1 := hVM [indExtAndFormula [] m mY] (.atom m) (propConj (mY.map litToProp))
        change FregeBounded _ (.imp
          (.imp Proposition.verum (propIff (.atom m) (propConj (mY.map litToProp))))
          (.imp (.atom m) (propConj (mY.map litToProp)))) _ _ at h1
        have hdefM : indExtAndFormula [] m mY =
            .imp Proposition.verum (propIff (.atom m) (propConj (mY.map litToProp))) := by
          simp [indExtAndFormula_eq_imp, propConj_nil]
        rw [← hdefM] at h1
        have hhyp := (FregeBounded.hyp (Γ := [indExtAndFormula [] m mY]) List.mem_cons_self).mono
          (m₂ := T) (fun _ h => h) le_rfl ((propSize_indExtAndFormula_le [] m mY).trans
            (by simp [mY]; omega))
        have hm1 := h1.mp hhyp
        have hproj := hCP [indExtAndFormula [] m mY] (mY.map litToProp) (.atom oK)
          (List.mem_map.2 ⟨(oK, true), List.mem_map.2 ⟨K, hK_inDs, rfl⟩, litToProp_true oK⟩)
        have htr := hT [indExtAndFormula [] m mY] (.atom m) (propConj (mY.map litToProp))
          (.atom oK)
        change FregeBounded _ (.imp (.imp (.atom m) (propConj (mY.map litToProp)))
          (.imp (.imp (propConj (mY.map litToProp)) (.atom oK))
            (.imp (.atom m) (.atom oK)))) _ _ at htr
        have hmlen : (mY.map litToProp).length = Ds.length := by simp [mY]
        refine ((htr.mp hm1).mp hproj).mono (fun _ h => h) ?_ ?_
        · rw [hmlen]
          have hle : nVM + nT + 4 ≤ (nVM + nT + 4) * (Ds.length + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          calc nT + (nVM + 1 + 1) + 1 + kCP * (Ds.length + 1) + 1
              ≤ kCP * (Ds.length + 1) + (nVM + nT + 4) * (Ds.length + 1) := by omega
            _ = (kCP + nVM + nT + 4) * (Ds.length + 1) := by ring
        · have h16T : 16 * T ≤ (BCP + BVM + BT + 16) * T := Nat.mul_le_mul_right T (by omega)
          have hBT : max 1 (max (propSize (propConj (mY.map litToProp))) 1) * BT ≤
              (BCP + BVM + BT + 16) * T := by
            calc _ ≤ T * BT := Nat.mul_le_mul_right BT (by omega)
              _ = BT * T := Nat.mul_comm _ _
              _ ≤ (BCP + BVM + BT + 16) * T := Nat.mul_le_mul_right T (by omega)
          have hBVM : max 1 (propSize (propConj (mY.map litToProp))) * BVM ≤
              (BCP + BVM + BT + 16) * T := by
            calc _ ≤ T * BVM := Nat.mul_le_mul_right BVM (by omega)
              _ = BVM * T := Nat.mul_comm _ _
              _ ≤ (BCP + BVM + BT + 16) * T := Nat.mul_le_mul_right T (by omega)
          have hBCP : BCP * propSize (propConj (mY.map litToProp)) ≤
              (BCP + BVM + BT + 16) * T := Nat.mul_le_mul (by omega) hszM
          simp only [propSize_imp, propSize_atom]
          repeat' apply max_le
          all_goals
            first
            | exact hBT
            | exact hBVM
            | exact hBCP
            | omega
      have h_oK_to_OK : FregeBounded [indExtOrFormula [] oK OK]
          (.imp (.atom oK) (clauseToProp OK)) (nVM + 2) ((BVM + 16) * T) := by
        have h1 := hVM [indExtOrFormula [] oK OK] (.atom oK) (clauseToProp OK)
        change FregeBounded _ (.imp
          (.imp Proposition.verum (propIff (.atom oK) (clauseToProp OK)))
          (.imp (.atom oK) (clauseToProp OK))) _ _ at h1
        have hdefO : indExtOrFormula [] oK OK =
            .imp Proposition.verum (propIff (.atom oK) (clauseToProp OK)) := by
          simp only [indExtOrFormula_eq_imp, List.map_nil, propConj_nil, propDisj_map_litToProp]
        rw [← hdefO] at h1
        have hhyp := (FregeBounded.hyp (Γ := [indExtOrFormula [] oK OK]) List.mem_cons_self).mono
          (m₂ := T) (fun _ h => h) le_rfl ((propSize_indExtOrFormula_le [] oK OK).trans
            (by simp; omega))
        have hszOK : propSize (clauseToProp OK) ≤ T :=
          (propSize_clauseToProp_le OK).trans (by omega)
        refine (h1.mp hhyp).mono (fun _ h => h) (by omega) ?_
        have h16T : 16 * T ≤ (BVM + 16) * T := Nat.mul_le_mul_right T (by omega)
        have hBVM : max 1 (propSize (clauseToProp OK)) * BVM ≤ (BVM + 16) * T := by
          calc _ ≤ T * BVM := Nat.mul_le_mul_right BVM (by omega)
            _ = BVM * T := Nat.mul_comm _ _
            _ ≤ (BVM + 16) * T := Nat.mul_le_mul_right T (by omega)
        simp only [propSize_imp, propSize_atom]
        exact max_le (max_le hBVM (by omega)) (by omega)
      have h_OK_to_Kr : FregeBounded [] (.imp (clauseToProp OK) (clauseToProp Krest))
          (kCW * (K.length + 1) * (K.length + 1)) (BCW * (2 * S + 2)) :=
        (hCW [] OK Krest hOK_sub).mono (fun _ h => h)
          (Nat.mul_le_mul (Nat.mul_le_mul_left kCW (by omega)) (by omega))
          (Nat.mul_le_mul_left BCW (by omega))
      let Γ3 : List (Proposition ℕ) :=
        [clauseToProp K, indExtAndFormula [] m mY, indExtOrFormula [] oK OK,
         .imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (x', !l.2)))]
      have hsub1 : [clauseToProp K] ⊆ Γ3 := fun _ h => by
        rw [List.mem_singleton.1 h]; exact List.mem_cons_self
      have hsub2 : [indExtAndFormula [] m mY] ⊆ Γ3 := fun _ h => by
        rw [List.mem_singleton.1 h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hsub3 : [indExtOrFormula [] oK OK] ⊆ Γ3 := fun _ h => by
        rw [List.mem_singleton.1 h]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hszOK : propSize (clauseToProp OK) ≤ T :=
        (propSize_clauseToProp_le OK).trans (by omega)
      have hszKr : propSize (clauseToProp Krest) ≤ T :=
        (propSize_clauseToProp_le Krest).trans (by omega)
      have h_m_to_OK : FregeBounded Γ3 (.imp (.atom m) (clauseToProp OK))
          ((kCP + 2 * nVM + 2 * nT + 10) * (Ds.length + 1))
          ((BCP + BVM + BT + 24) * T) := by
        have htr := hT Γ3 (.atom m) (.atom oK) (clauseToProp OK)
        change FregeBounded Γ3 (.imp (.imp (.atom m) (.atom oK))
          (.imp (.imp (.atom oK) (clauseToProp OK))
            (.imp (.atom m) (clauseToProp OK)))) _ _ at htr
        refine ((htr.mp (h_m_to_oK.mono hsub2 le_rfl le_rfl)).mp
          (h_oK_to_OK.mono hsub3 le_rfl le_rfl)).mono (fun _ h => h) ?_ ?_
        · have hle : nVM + nT + 6 ≤ (nVM + nT + 6) * (Ds.length + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          calc nT + (kCP + nVM + nT + 4) * (Ds.length + 1) + 1 + (nVM + 2) + 1
              ≤ (kCP + nVM + nT + 4) * (Ds.length + 1) + (nVM + nT + 6) * (Ds.length + 1) := by
                omega
            _ = (kCP + 2 * nVM + 2 * nT + 10) * (Ds.length + 1) := by ring
        · have h24T : 24 * T ≤ (BCP + BVM + BT + 24) * T := Nat.mul_le_mul_right T (by omega)
          have hBT : max 1 (max 1 (propSize (clauseToProp OK))) * BT ≤
              (BCP + BVM + BT + 24) * T := by
            calc _ ≤ T * BT := Nat.mul_le_mul_right BT (by omega)
              _ = BT * T := Nat.mul_comm _ _
              _ ≤ (BCP + BVM + BT + 24) * T := Nat.mul_le_mul_right T (by omega)
          simp only [propSize_imp, propSize_atom]
          repeat' apply max_le
          all_goals
            first
            | exact hBT
            | exact Nat.mul_le_mul_right T (by omega)
            | omega
      have h_m_to_Kr : FregeBounded Γ3 (.imp (.atom m) (clauseToProp Krest))
          ((kCP + 2 * nVM + 3 * nT + kCW + 14) * S ^ 2)
          ((BCP + BVM + BT + BCW + 32) * T) := by
        have htr := hT Γ3 (.atom m) (clauseToProp OK) (clauseToProp Krest)
        change FregeBounded Γ3 (.imp (.imp (.atom m) (clauseToProp OK))
          (.imp (.imp (clauseToProp OK) (clauseToProp Krest))
            (.imp (.atom m) (clauseToProp Krest)))) _ _ at htr
        refine ((htr.mp h_m_to_OK).mp (h_OK_to_Kr.mono (List.nil_subset _) le_rfl le_rfl)).mono
          (fun _ h => h) ?_ ?_
        · have hDs2 : Ds.length + 1 ≤ S ^ 2 := (by omega : Ds.length + 1 ≤ S).trans hS_sq
          have hK2 : (K.length + 1) * (K.length + 1) ≤ S ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have h1 : (kCP + 2 * nVM + 2 * nT + 10) * (Ds.length + 1) ≤
              (kCP + 2 * nVM + 2 * nT + 10) * S ^ 2 := Nat.mul_le_mul_left _ hDs2
          have h2 : kCW * (K.length + 1) * (K.length + 1) ≤ kCW * S ^ 2 := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hK2
          have h3 : nT + 4 ≤ (nT + 4) * S ^ 2 := Nat.le_mul_of_pos_right _ hS2pos
          calc nT + (kCP + 2 * nVM + 2 * nT + 10) * (Ds.length + 1) + 1 +
                kCW * (K.length + 1) * (K.length + 1) + 1
              ≤ (kCP + 2 * nVM + 2 * nT + 10) * S ^ 2 + kCW * S ^ 2 + (nT + 4) * S ^ 2 := by omega
            _ = (kCP + 2 * nVM + 3 * nT + kCW + 14) * S ^ 2 := by ring
        · have h32T : 32 * T ≤ (BCP + BVM + BT + BCW + 32) * T :=
            Nat.mul_le_mul_right T (by omega)
          have hBT : max 1 (max (propSize (clauseToProp OK)) (propSize (clauseToProp Krest))) *
              BT ≤ (BCP + BVM + BT + BCW + 32) * T := by
            calc _ ≤ T * BT := Nat.mul_le_mul_right BT (by omega)
              _ = BT * T := Nat.mul_comm _ _
              _ ≤ (BCP + BVM + BT + BCW + 32) * T := Nat.mul_le_mul_right T (by omega)
          have hBCW : BCW * (2 * S + 2) ≤ (BCP + BVM + BT + BCW + 32) * T :=
            Nat.mul_le_mul (by omega) (by omega)
          simp only [propSize_imp, propSize_atom]
          repeat' apply max_le
          all_goals
            first
            | exact hBT
            | exact hBCW
            | exact Nat.mul_le_mul_right T (by omega)
            | omega
      have hpair : FregeBounded Γ3 (.or (litToProp (x', !l.2)) (clauseToProp Krest))
          ((kCP + 2 * nVM + 3 * nT + 3 * kCW + nCN + 24) * S ^ 2)
          ((BCP + BVM + BT + BCW + BCN + 48) * T) := by
        have hc := hCN Γ3 (litToProp l.negate) (.atom m) (litToProp (x', !l.2))
          (clauseToProp Krest)
        change FregeBounded Γ3 (.imp (.or (litToProp l.negate) (clauseToProp Krest))
          (.imp (.imp (.atom m) (clauseToProp Krest))
            (.imp (.imp (litToProp l.negate)
                (.imp (Proposition.neg (.atom m)) (litToProp (x', !l.2))))
              (.or (litToProp (x', !l.2)) (clauseToProp Krest))))) _ _ at hc
        have hhyp3 : FregeBounded Γ3
            (.imp (litToProp l.negate) (.imp (Proposition.neg (.atom m)) (litToProp (x', !l.2))))
            1 20 := (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))).mono (fun _ h => h) le_rfl
              (by have := propSize_litToProp_le l.negate; have := propSize_litToProp_le (x', !l.2)
                  simp only [propSize_imp, propSize_bot, propSize_atom]; omega)
        have hres := ((hc.mp (hK_to_pair.mono hsub1 le_rfl le_rfl)).mp h_m_to_Kr).mp hhyp3
        refine hres.mono (fun _ h => h) ?_ ?_
        · have hK2 : (K.length + 1) * (K.length + 2) ≤ 2 * S ^ 2 := by
            have h1 : (K.length + 1) * (K.length + 2) ≤ S * (2 * S) :=
              Nat.mul_le_mul (by omega) (by omega)
            calc _ ≤ S * (2 * S) := h1
              _ = 2 * S ^ 2 := by rw [sq, Nat.mul_left_comm]
          have h1 : kCW * (K.length + 1) * (K.length + 2) ≤ 2 * kCW * S ^ 2 := by
            rw [Nat.mul_assoc]; calc _ ≤ kCW * (2 * S ^ 2) := Nat.mul_le_mul_left _ hK2
              _ = 2 * kCW * S ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          have h2 : nCN + 10 ≤ (nCN + 10) * S ^ 2 := Nat.le_mul_of_pos_right _ hS2pos
          calc nCN + (kCW * (K.length + 1) * (K.length + 2) + 2) + 1 +
                (kCP + 2 * nVM + 3 * nT + kCW + 14) * S ^ 2 + 1 + 1 + 1
              ≤ (kCP + 2 * nVM + 3 * nT + kCW + 14) * S ^ 2 + 2 * kCW * S ^ 2 +
                (nCN + 10) * S ^ 2 := by omega
            _ = (kCP + 2 * nVM + 3 * nT + 3 * kCW + nCN + 24) * S ^ 2 := by ring
        · have h48T : 48 * T ≤ (BCP + BVM + BT + BCW + BCN + 48) * T :=
            Nat.mul_le_mul_right T (by omega)
          have := propSize_litToProp_le l.negate; have := propSize_litToProp_le (x', !l.2)
          have hBCN : max (max (propSize (litToProp l.negate)) 1)
              (max (propSize (litToProp (x', !l.2))) (propSize (clauseToProp Krest))) * BCN ≤
              (BCP + BVM + BT + BCW + BCN + 48) * T := by
            calc _ ≤ T * BCN := Nat.mul_le_mul_right BCN (by omega)
              _ = BCN * T := Nat.mul_comm _ _
              _ ≤ (BCP + BVM + BT + BCW + BCN + 48) * T := Nat.mul_le_mul_right T (by omega)
          have hBCW : (BCW + 8) * (2 * S + 2) ≤ (BCP + BVM + BT + BCW + BCN + 48) * T :=
            Nat.mul_le_mul (by omega) (by omega)
          simp only [propSize_atom]
          refine max_le (max_le (max_le (max_le (max_le (max_le hBCN hBCW) ?_)
            (Nat.mul_le_mul_right T (by omega))) ?_) (by omega)) ?_
          · simp only [propSize_imp, propSize_or, propSize_bot, propSize_atom]; omega
          · simp only [propSize_imp, propSize_or, propSize_bot, propSize_atom]; omega
          · simp only [propSize_or]; omega
      have hW := hCW Γ3 ((x', !l.2) :: Krest) (renameVarClause x x' K) fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact List.mem_map.2 ⟨l.negate, hln, by simp [renameVarLit_eq_ite,
          Std.Sat.Literal.negate, x]⟩
        · exact List.mem_map.2 ⟨r, (List.mem_filter.1 hr).1, hKrest_ren r hr⟩
      have hpair' : FregeBounded Γ3 (clauseToProp ((x', !l.2) :: Krest))
          ((kCP + 2 * nVM + 3 * nT + 3 * kCW + nCN + 24) * S ^ 2)
          ((BCP + BVM + BT + BCW + BCN + 48) * T) := by
        simpa only [clauseToProp_cons] using hpair
      have hFB : FregeBounded Γ3 (clauseToProp (renameVarClause x x' K))
          (kK * S ^ 2) (BK * S ^ 2) := by
        have hren_len : (renameVarClause x x' K).length = K.length := List.length_map _
        have hszR : propSize (clauseToProp (renameVarClause x x' K)) ≤ T := by
          have := propSize_clauseToProp_le (renameVarClause x x' K); rw [hren_len] at this; omega
        refine (hW.mp hpair').mono (fun _ h => h) ?_ ?_
        · simp only [List.length_cons, hren_len]
          have hK2 : (Krest.length + 1 + 1) * (K.length + 1) ≤ 2 * S ^ 2 := by
            have h1 : (Krest.length + 2) * (K.length + 1) ≤ (2 * S) * S :=
              Nat.mul_le_mul (by omega) (by omega)
            calc _ ≤ (2 * S) * S := h1
              _ = 2 * S ^ 2 := by rw [sq, Nat.mul_assoc]
          have h1 : kCW * (Krest.length + 1 + 1) * (K.length + 1) ≤ 2 * kCW * S ^ 2 := by
            rw [Nat.mul_assoc]; calc _ ≤ kCW * (2 * S ^ 2) := Nat.mul_le_mul_left _ hK2
              _ = 2 * kCW * S ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          calc kCW * (Krest.length + 1 + 1) * (K.length + 1) +
                (kCP + 2 * nVM + 3 * nT + 3 * kCW + nCN + 24) * S ^ 2 + 1
              ≤ 2 * kCW * S ^ 2 + (kCP + 2 * nVM + 3 * nT + 3 * kCW + nCN + 24) * S ^ 2 +
                1 * S ^ 2 := by omega
            _ = (kCP + 2 * nVM + 3 * nT + 5 * kCW + nCN + 25) * S ^ 2 := by ring
            _ ≤ kK * S ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [kK]; omega)
        · simp only [List.length_cons, hren_len]
          have h1 : BCW * (Krest.length + 1 + K.length + 1) ≤ BK * S ^ 2 := by
            calc _ ≤ BCW * (2 * S ^ 2) := Nat.mul_le_mul_left BCW (by omega)
              _ = (2 * BCW) * S ^ 2 := by ring
              _ ≤ BK * S ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BK]; omega)
          have h2 : (BCP + BVM + BT + BCW + BCN + 48) * T ≤ BK * S ^ 2 := by
            calc _ ≤ (BCP + BVM + BT + BCW + BCN + 48) * (30 * S ^ 2) :=
                  Nat.mul_le_mul_left _ hT_le
              _ = (30 * (BCP + BVM + BT + BCW + BCN + 48)) * S ^ 2 := by
                  rw [Nat.mul_left_comm, Nat.mul_assoc]
              _ ≤ BK * S ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BK]; omega)
          have h3 : propSize (clauseToProp (renameVarClause x x' K)) ≤ BK * S ^ 2 :=
            hszR.trans (hT_le.trans (Nat.mul_le_mul_right (S ^ 2) (by dsimp only [BK]; omega)))
          exact max_le (max_le h1 h2) h3
      exact IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := Lcur)
        (fun δ hδ => hLsub (by
          simp only [Γ3, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hφ_sub K hK
          · exact hmDef_in
          · exact hoK_in
          · exact hx'_neg))
        (fun δ hδ => hLD'v δ (by
          simp only [Γ3, List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl | rfl | rfl
          · exact hφ_sub K hK
          · exact hmDef_in
          · exact hoK_in
          · exact hx'_neg))
        hK_ren_v hFB
  · -- Case 2: `l ∈ K`, `l.negate ∉ K`.
    by_cases hlK : l ∈ K
    · let Krest : Clause ℕ := K.filter (· ≠ l)
      have hKrlen : Krest.length ≤ K.length := List.length_filter_le _ _
      have hKrest_ren : ∀ r ∈ Krest, renameVarLit x x' r = r := fun r hr => by
        obtain ⟨hrK, hne⟩ := List.mem_filter.1 hr
        simp only [ne_eq, decide_eq_true_eq] at hne
        have hrx : r.1 ≠ x := by
          intro hrx
          rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
          dsimp only [x] at hrx; subst hrx
          cases lb <;> cases rb
          · exact hne rfl
          · exact hln hrK
          · exact hln hrK
          · exact hne rfl
        simp [renameVarLit_eq_ite, hrx]
      let Γ2 : List (Proposition ℕ) :=
        [clauseToProp K, .imp (litToProp l) (litToProp (x', l.2))]
      have h1 := hCW Γ2 K (l :: Krest) fun r hr => by
        by_cases hrl : r = l
        · subst hrl; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hr, decide_eq_true hrl⟩)
      have hK_pair := h1.mp ((FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
        (propSize_clauseToProp_le K))
      have hK_pair' : FregeBounded Γ2 (.or (litToProp l) (clauseToProp Krest))
          (kCW * (K.length + 1) * (K.length + 2) + 2) ((BCW + 8) * T) := by
        have := propSize_clauseToProp_le K
        have hszLK := propSize_clauseToProp_le (l :: Krest)
        simp only [List.length_cons] at hszLK
        simpa only [clauseToProp_cons] using hK_pair.mono (fun _ h => h)
          (by simp only [List.length_cons]
              have := Nat.mul_le_mul_left (kCW * (K.length + 1))
                (by omega : Krest.length + 1 + 1 ≤ K.length + 2)
              omega)
          (by simp only [List.length_cons]
              have hBCW : BCW * (K.length + (Krest.length + 1) + 1) ≤ (BCW + 8) * T :=
                Nat.mul_le_mul (by omega) (by omega)
              have h8T : 8 * T ≤ (BCW + 8) * T := Nat.mul_le_mul_right T (by omega)
              omega)
      have hOS' := hOS Γ2 (litToProp l) (litToProp (x', l.2)) (clauseToProp Krest)
      change FregeBounded Γ2 (.imp (.imp (litToProp l) (litToProp (x', l.2)))
        (.imp (.or (litToProp l) (clauseToProp Krest))
          (.or (litToProp (x', l.2)) (clauseToProp Krest)))) _ _ at hOS'
      have hsw := hOS'.mp ((FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self)).mono
        (m₂ := 20) (fun _ h => h) le_rfl (by have := propSize_litToProp_le l
                                             have := propSize_litToProp_le (x', l.2)
                                             simp only [propSize_imp]; omega))
      have hpair2 := hsw.mp hK_pair'
      have hW := hCW Γ2 ((x', l.2) :: Krest) (renameVarClause x x' K) fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact List.mem_map.2 ⟨l, hlK, by simp [renameVarLit_eq_ite, x]⟩
        · exact List.mem_map.2 ⟨r, (List.mem_filter.1 hr).1, hKrest_ren r hr⟩
      have hpair2' : FregeBounded Γ2 (clauseToProp ((x', l.2) :: Krest))
          (nOS + kCW * (K.length + 1) * (K.length + 2) + 8) ((BOS + BCW + 16) * T) := by
        have := propSize_litToProp_le l; have := propSize_litToProp_le (x', l.2)
        have := propSize_clauseToProp_le Krest
        simpa only [clauseToProp_cons] using hpair2.mono (fun _ h => h) (by omega) (by
          have h16T : 16 * T ≤ (BOS + BCW + 16) * T := Nat.mul_le_mul_right T (by omega)
          have hBOS : max (propSize (litToProp l))
              (max (propSize (litToProp (x', l.2))) (propSize (clauseToProp Krest))) * BOS ≤
              (BOS + BCW + 16) * T := by
            calc _ ≤ T * BOS := Nat.mul_le_mul_right BOS (by omega)
              _ = BOS * T := Nat.mul_comm _ _
              _ ≤ (BOS + BCW + 16) * T := Nat.mul_le_mul_right T (by omega)
          simp only [propSize_imp, propSize_or]
          repeat' apply max_le
          all_goals
            first
            | exact hBOS
            | exact Nat.mul_le_mul_right T (by omega)
            | omega)
      have hFB : FregeBounded Γ2 (clauseToProp (renameVarClause x x' K))
          (kK * S ^ 2) (BK * S ^ 2) := by
        have hren_len : (renameVarClause x x' K).length = K.length := List.length_map _
        have hszR : propSize (clauseToProp (renameVarClause x x' K)) ≤ T := by
          have := propSize_clauseToProp_le (renameVarClause x x' K); rw [hren_len] at this; omega
        refine (hW.mp hpair2').mono (fun _ h => h) ?_ ?_
        · simp only [List.length_cons, hren_len]
          have hK2a : (K.length + 1) * (K.length + 2) ≤ 2 * S ^ 2 := by
            have h1' : (K.length + 1) * (K.length + 2) ≤ S * (2 * S) :=
              Nat.mul_le_mul (by omega) (by omega)
            calc _ ≤ S * (2 * S) := h1'
              _ = 2 * S ^ 2 := by rw [sq, Nat.mul_left_comm]
          have hK2b : (Krest.length + 1 + 1) * (K.length + 1) ≤ 2 * S ^ 2 := by
            have h1' : (Krest.length + 2) * (K.length + 1) ≤ (2 * S) * S :=
              Nat.mul_le_mul (by omega) (by omega)
            calc _ ≤ (2 * S) * S := h1'
              _ = 2 * S ^ 2 := by rw [sq, Nat.mul_assoc]
          have h1a : kCW * (K.length + 1) * (K.length + 2) ≤ 2 * kCW * S ^ 2 := by
            rw [Nat.mul_assoc]; calc _ ≤ kCW * (2 * S ^ 2) := Nat.mul_le_mul_left _ hK2a
              _ = 2 * kCW * S ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          have h1b : kCW * (Krest.length + 1 + 1) * (K.length + 1) ≤ 2 * kCW * S ^ 2 := by
            rw [Nat.mul_assoc]; calc _ ≤ kCW * (2 * S ^ 2) := Nat.mul_le_mul_left _ hK2b
              _ = 2 * kCW * S ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          have hnOS : nOS + 9 ≤ (nOS + 9) * S ^ 2 := Nat.le_mul_of_pos_right _ hS2pos
          calc kCW * (Krest.length + 1 + 1) * (K.length + 1) +
                (nOS + kCW * (K.length + 1) * (K.length + 2) + 8) + 1
              ≤ 2 * kCW * S ^ 2 + 2 * kCW * S ^ 2 + (nOS + 9) * S ^ 2 := by omega
            _ = (4 * kCW + nOS + 9) * S ^ 2 := by ring
            _ ≤ kK * S ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [kK]; omega)
        · simp only [List.length_cons, hren_len]
          have h1' : BCW * (Krest.length + 1 + K.length + 1) ≤ BK * S ^ 2 := by
            calc _ ≤ BCW * (2 * S ^ 2) := Nat.mul_le_mul_left BCW (by omega)
              _ = (2 * BCW) * S ^ 2 := by ring
              _ ≤ BK * S ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BK]; omega)
          have h2' : (BOS + BCW + 16) * T ≤ BK * S ^ 2 := by
            calc _ ≤ (BOS + BCW + 16) * (30 * S ^ 2) := Nat.mul_le_mul_left _ hT_le
              _ = (30 * (BOS + BCW + 16)) * S ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
              _ ≤ BK * S ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BK]; omega)
          have h3' : propSize (clauseToProp (renameVarClause x x' K)) ≤ BK * S ^ 2 :=
            hszR.trans (hT_le.trans (Nat.mul_le_mul_right (S ^ 2) (by dsimp only [BK]; omega)))
          exact max_le (max_le h1' h2') h3'
      exact IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := Lcur)
        (fun δ hδ => hLsub (by
          rcases List.mem_cons.1 hδ with rfl | hδ
          · exact hφ_sub K hK
          · rw [List.mem_singleton.1 hδ]; exact hx'_l))
        (fun δ hδ => hLD'v δ (by
          rcases List.mem_cons.1 hδ with rfl | hδ
          · exact hφ_sub K hK
          · rw [List.mem_singleton.1 hδ]; exact hx'_l))
        hK_ren_v hFB
    · -- Case 1: neither `l` nor `l.negate` in `K`.
      have heq : renameVarClause x x' K = K := by
        have haux : ∀ D : Clause ℕ, l.negate ∉ D → l ∉ D → renameVarClause x x' D = D := fun D => by
          induction D with
          | nil => intro _ _; rfl
          | cons r rest ihr =>
            intro hln' hl'
            have hne : r.1 ≠ x := by
              intro hrx
              rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
              dsimp only [x] at hrx; subst hrx
              cases lb <;> cases rb
              · exact hl' List.mem_cons_self
              · exact hln' List.mem_cons_self
              · exact hln' List.mem_cons_self
              · exact hl' List.mem_cons_self
            simp only [renameVarClause_eq_map, List.map_cons, renameVarLit_eq_ite, hne, ↓reduceIte]
            congr 1
            exact ihr (fun h => hln' (List.mem_cons_of_mem _ h))
              (fun h => hl' (List.mem_cons_of_mem _ h))
        exact haux K hln hlK
      rw [heq]
      exact ⟨Lcur, IndExtGrows.refl.mono (Nat.zero_le _) (Nat.zero_le _), hLsub (hφ_sub K hK)⟩

/-- Step 6 of Lemma 5: derive `clauseToProp (renameVarClause l.1 x' C)` from the `QRATA` UP
refutations, the `o_D` and `m` extension definitions, and the `x'` implications. -/
private theorem qrata_derive_C :
    ∃ kC BC : ℕ, ∀ {pfx0 pfx1 pfxD : DQBFPrefix ℕ} {φ₀ LD' Lφ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {l : Literal ℕ} {oVar : Clause ℕ → ℕ} {m x' : ℕ},
      VarsInPrefix pfxD LD' →
      pfx1.allVars ⊆ pfxD.allVars →
      x' ∈ pfxD.allVars →
      LD' ⊆ Lφ →
      (∀ D ∈ φ, clauseToProp D ∈ LD') →
      (∀ r ∈ C, r.1 ∈ pfx1.allVars) →
      l ∈ C →
      (∀ D ∈ φ, l.negate ∈ D →
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFExist pfx1 l D).map (fun r => [r.negate]) ++ φ)) →
      let Ds : List (Clause ℕ) := φ.filter (fun D => decide (l.negate ∈ D))
      let mY : List (Literal ℕ) := Ds.map (fun D => (oVar D, true))
      (∀ D ∈ Ds, oVar D ∈ pfxD.existVars ∧
        indExtOrFormula [] (oVar D) (outerClauseDQBFExist pfx1 l D) ∈ LD') →
      indExtAndFormula [] m mY ∈ LD' →
      Proposition.imp (litToProp l) (litToProp (x', l.2)) ∈ LD' →
      Proposition.imp (.atom m) (litToProp (x', l.2)) ∈ LD' →
      let S := cnfSize φ + C.length + (pfx1.deps l.1).card + 1
      ∃ L₂, IndExtGrows pfx0 φ₀ pfxD Lφ pfxD L₂ (kC * S ^ 4) (BC * S ^ 2) ∧
        clauseToProp (renameVarClause l.1 x' C) ∈ L₂ := by
  obtain ⟨kATA, BATA, hATA⟩ := frege_of_ata (V := ℕ)
  obtain ⟨kSp, BSp, hSp⟩ := frege_clause_split_qrat
  obtain ⟨kOCI, BOCI, hOCI⟩ := frege_or_conj_intro
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨kCT, BCT, hCT⟩ := frege_clause_taut
  obtain ⟨nVR, BVR, hVR⟩ := frege_taut2 _ sch_verum_iff_mpr
  obtain ⟨nOR, BOR, hOR⟩ := frege_taut3 _ sch_or_of_imp_right
  obtain ⟨nOS, BOS, hOS⟩ := frege_taut3 _ sch_or_intro_swap
  obtain ⟨nCC, BCC, hCC⟩ := frege_taut4 _ sch_combine_new_clause
  let kC := 32 * (kATA + kSp + kOCI + kCW + kCT + nVR + nOR + nOS + nCC + 10)
  let BC := 256 * (BATA + BSp + BOCI + BCW + BCT + BVR + BOR + BOS + BCC + 10)
  refine ⟨kC, BC, fun {pfx0 pfx1 pfxD φ₀ LD' Lφ φ C l oVar m x'}
    hLD'v hall1D hx'All hLsub hφ_sub hCV hlC hup hoVarD hmDef_in hx'_l hx'_m => ?_⟩
  set x := l.1
  set S := cnfSize φ + C.length + (pfx1.deps x).card + 1
  have hS1 : 1 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right S hS1
  have hS_cu : S ^ 2 ≤ S ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (S ^ 2) hS1
  have hS_qu : S ^ 3 ≤ S ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (S ^ 3) hS1
  have hS2pos : 1 ≤ S ^ 2 := hS1.trans hS_sq
  have hS3pos : 1 ≤ S ^ 3 := hS2pos.trans hS_cu
  have hφ_len : φ.length ≤ cnfSize φ := length_le_cnfSize φ
  have hD_len : ∀ D ∈ φ, D.length ≤ cnfSize φ := fun D hD => clause_length_le_cnfSize hD
  let Ds : List (Clause ℕ) := φ.filter (fun D => decide (l.negate ∈ D))
  have hDs_sub : ∀ D ∈ Ds, D ∈ φ ∧ l.negate ∈ D := fun D hD => by
    have := List.mem_filter.1 hD; exact ⟨this.1, of_decide_eq_true this.2⟩
  have hDs_len : Ds.length ≤ φ.length := List.length_filter_le _ _
  let mY : List (Literal ℕ) := Ds.map (fun D => (oVar D, true))
  set T := 10 * S + 20
  have hT_le : T ≤ 30 * S ^ 2 := by
    calc T = 10 * S + 20 := rfl
      _ ≤ 10 * S ^ 2 + 20 * S ^ 2 := by omega
      _ = 30 * S ^ 2 := by ring
  have hszM : propSize (propConj (mY.map litToProp)) ≤ T := by
    have := propSize_propConj_litToProp_le mY
    have hml : mY.length = Ds.length := List.length_map _
    omega
  have hC_ren_v : propVars (clauseToProp (renameVarClause x x' C)) ⊆ pfxD.allVars := fun v hv => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hv))
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    rw [renameVarLit_eq_ite]
    split_ifs
    · exact hx'All
    · exact hall1D (hCV r₀ hr₀)
  by_cases hlnC : l.negate ∈ C
  · have hm1 : (x', true) ∈ renameVarClause x x' C := by
      rcases l with ⟨xv, pol⟩; cases pol
      · exact List.mem_map.2 ⟨(xv, true), by simpa [Std.Sat.Literal.negate] using hlnC,
          by simp [renameVarLit_eq_ite, x]⟩
      · exact List.mem_map.2 ⟨(xv, true), hlC, by simp [renameVarLit_eq_ite, x]⟩
    have hm2 : (x', false) ∈ renameVarClause x x' C := by
      rcases l with ⟨xv, pol⟩; cases pol
      · exact List.mem_map.2 ⟨(xv, false), hlC, by simp [renameVarLit_eq_ite, x]⟩
      · exact List.mem_map.2 ⟨(xv, false), by simpa [Std.Sat.Literal.negate] using hlnC,
          by simp [renameVarLit_eq_ite, x]⟩
    have hFB := hCT [] (renameVarClause x x' C) x' hm1 hm2
    obtain ⟨L₂, hgC', hCin⟩ := IndExtGrows.of_fregeBounded
      (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := Lφ)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
      hC_ren_v hFB
    have hren_len : (renameVarClause x x' C).length = C.length := List.length_map _
    refine ⟨L₂, hgC'.mono ?_ ?_, hCin⟩
    · rw [hren_len]
      exact Nat.mul_le_mul (by dsimp only [kC]; omega)
        (((by omega : C.length + 1 ≤ S).trans hS_sq).trans (hS_cu.trans hS_qu))
    · rw [hren_len]
      exact Nat.mul_le_mul (by dsimp only [BC]; omega) ((by omega : C.length + 1 ≤ S).trans hS_sq)
  · have hCv : propVars (clauseToProp C) ⊆ pfxD.allVars := fun v hv => by
      obtain ⟨r, hr, rfl⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
      exact hall1D (hCV r hr)
    have hderive_oD : ∀ (xs : List (Clause ℕ)), (∀ D ∈ xs, D ∈ Ds) →
        ∃ Lx, IndExtGrows pfx0 φ₀ pfxD Lφ pfxD Lx
            (xs.length * (16 * (kATA + kSp + nVR + nOR + 10) * S ^ 3))
            (64 * (BATA + BSp + BVR + BOR + 16) * S ^ 2) ∧
          ∀ D ∈ xs, Proposition.or (clauseToProp C) (.atom (oVar D)) ∈ Lx := by
      intro xs
      induction xs with
      | nil =>
        intro _
        exact ⟨Lφ, IndExtGrows.refl.mono (by simp) (by omega),
          fun _ h => absurd h List.not_mem_nil⟩
      | cons D rest ih =>
        intro hxs
        obtain ⟨Lr, hgr, hmemr⟩ := ih fun E hE => hxs E (List.mem_cons_of_mem _ hE)
        have hD_inDs : D ∈ Ds := hxs D List.mem_cons_self
        obtain ⟨hDφ, hDln⟩ := hDs_sub D hD_inDs
        let OD := outerClauseDQBFExist pfx1 l D
        have hOD_len : OD.length ≤ cnfSize φ := (List.length_filter_le _ _).trans (hD_len D hDφ)
        have hupD : UPRefutes (φ ++ clauseNegUnits (C ++ OD)) :=
          (hup D hDφ hDln).mono fun E hE => by
            simp only [clauseNegUnits_eq_map, List.map_append, List.mem_append] at hE ⊢
            rcases hE with (h1 | h2) | h3
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
            · exact Or.inl h3
        have hATA_FB := hATA φ (C ++ OD) hupD
        have hoD_v : oVar D ∈ pfxD.allVars := Finset.mem_union_right _ (hoVarD D hD_inDs).1
        have hoD_def_in : indExtOrFormula [] (oVar D) OD ∈ LD' := (hoVarD D hD_inDs).2
        have hC_OD_to_or : FregeBounded (φ.map clauseToProp)
            (.or (clauseToProp C) (clauseToProp OD))
            ((8 * kATA + kSp + 4) * S ^ 3) ((2 * BATA + 2 * BSp + 12) * T) := by
          have hmp := (hSp (φ.map clauseToProp) C OD).mp hATA_FB
          have hsum_le : cnfSize φ + (C ++ OD).length + 1 ≤ 2 * S := by
            rw [List.length_append]; omega
          have hpow3 : (cnfSize φ + (C ++ OD).length + 1) ^ 3 ≤ 8 * S ^ 3 := by
            calc _ ≤ (2 * S) ^ 3 := Nat.pow_le_pow_left hsum_le 3
              _ = 8 * S ^ 3 := by ring
          have hC1_le : C.length + 1 ≤ S ^ 3 :=
            ((by omega : C.length + 1 ≤ S).trans hS_sq).trans hS_cu
          have h1_step : kSp * (C.length + 1) ≤ kSp * S ^ 3 := Nat.mul_le_mul_left _ hC1_le
          have h2_step : kATA * (cnfSize φ + (C ++ OD).length + 1) ^ 3 ≤ 8 * kATA * S ^ 3 := by
            calc _ ≤ kATA * (8 * S ^ 3) := Nat.mul_le_mul_left _ hpow3
              _ = 8 * kATA * S ^ 3 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          have hBSp_le : BSp * (C.length + OD.length + 1) ≤ (2 * BSp) * T :=
            Nat.mul_le_mul (by omega) (by omega)
          have hBATA_le : BATA * (cnfSize φ + (C ++ OD).length + 1) ≤ (2 * BATA) * T :=
            Nat.mul_le_mul (by omega) (by omega)
          have hsz_or : propSize (.or (clauseToProp C) (clauseToProp OD)) ≤ 12 * T := by
            have := propSize_clauseToProp_le C; have := propSize_clauseToProp_le OD
            simp only [propSize_or]; omega
          refine hmp.mono (fun _ h => h) ?_ ?_
          · calc kSp * (C.length + 1) + kATA * (cnfSize φ + (C ++ OD).length + 1) ^ 3 + 1
                ≤ kSp * S ^ 3 + 8 * kATA * S ^ 3 + 4 * S ^ 3 := by omega
              _ = (8 * kATA + kSp + 4) * S ^ 3 := by ring
          · refine max_le (max_le (hBSp_le.trans (Nat.mul_le_mul_right T (by omega)))
              (hBATA_le.trans (Nat.mul_le_mul_right T (by omega))))
              (hsz_or.trans (Nat.mul_le_mul_right T (by omega)))
        let ΓD := indExtOrFormula [] (oVar D) OD :: φ.map clauseToProp
        have hsubφ : φ.map clauseToProp ⊆ ΓD := List.subset_cons_of_subset _ (fun _ h => h)
        have hOD_to_oD : FregeBounded ΓD (.imp (clauseToProp OD) (.atom (oVar D)))
            (nVR + 2) ((BVR + 16) * T) := by
          have hv := hVR ΓD (.atom (oVar D)) (clauseToProp OD)
          change FregeBounded ΓD (.imp (.imp Proposition.verum
            (propIff (.atom (oVar D)) (clauseToProp OD)))
            (.imp (clauseToProp OD) (.atom (oVar D)))) _ _ at hv
          have hdef_eq : indExtOrFormula [] (oVar D) OD =
              .imp Proposition.verum (propIff (.atom (oVar D)) (clauseToProp OD)) := by
            simp only [indExtOrFormula_eq_imp, List.map_nil, propConj_nil, propDisj_map_litToProp]
          rw [← hdef_eq] at hv
          have hhyp := (FregeBounded.hyp (Γ := ΓD) List.mem_cons_self).mono (m₂ := T)
            (fun _ h => h) le_rfl ((propSize_indExtOrFormula_le [] (oVar D) OD).trans
              (by simp; omega))
          have hszOD : propSize (clauseToProp OD) ≤ T :=
            (propSize_clauseToProp_le OD).trans (by omega)
          refine (hv.mp hhyp).mono (fun _ h => h) (by omega) ?_
          have h16T : 16 * T ≤ (BVR + 16) * T := Nat.mul_le_mul_right T (by omega)
          have hBVR : max 1 (propSize (clauseToProp OD)) * BVR ≤ (BVR + 16) * T := by
            calc _ ≤ T * BVR := Nat.mul_le_mul_right BVR (by omega)
              _ = BVR * T := Nat.mul_comm _ _
              _ ≤ (BVR + 16) * T := Nat.mul_le_mul_right T (by omega)
          simp only [propSize_atom, propSize_imp]
          exact max_le (max_le hBVR (by omega)) (by omega)
        have hOR' := hOR ΓD (clauseToProp OD) (.atom (oVar D)) (clauseToProp C)
        change FregeBounded ΓD (.imp (.imp (clauseToProp OD) (.atom (oVar D)))
          (.imp (.or (clauseToProp C) (clauseToProp OD))
            (.or (clauseToProp C) (.atom (oVar D))))) _ _ at hOR'
        have hor_step := (hOR'.mp hOD_to_oD).mp (hC_OD_to_or.mono hsubφ le_rfl le_rfl)
        have hFB_D : FregeBounded ΓD (.or (clauseToProp C) (.atom (oVar D)))
            (16 * (kATA + kSp + nVR + nOR + 10) * S ^ 3)
            (64 * (BATA + BSp + BVR + BOR + 16) * S ^ 2) := by
          have := propSize_clauseToProp_le C; have := propSize_clauseToProp_le OD
          refine hor_step.mono (fun _ h => h) ?_ ?_
          · have hn : nOR + nVR + 4 ≤ (nOR + nVR + 4) * S ^ 3 :=
              Nat.le_mul_of_pos_right _ hS3pos
            calc nOR + (nVR + 2) + 1 + (8 * kATA + kSp + 4) * S ^ 3 + 1
                ≤ (nOR + nVR + 4) * S ^ 3 + (8 * kATA + kSp + 4) * S ^ 3 := by omega
              _ = (8 * kATA + kSp + nVR + nOR + 8) * S ^ 3 := by ring
              _ ≤ 16 * (kATA + kSp + nVR + nOR + 10) * S ^ 3 :=
                  Nat.mul_le_mul_right _ (by omega)
          · have hBOR : max (propSize (clauseToProp OD)) (max 1 (propSize (clauseToProp C))) *
                BOR ≤ (2 * BATA + 2 * BSp + BVR + BOR + 16) * T := by
              calc _ ≤ T * BOR := Nat.mul_le_mul_right BOR (by omega)
                _ = BOR * T := Nat.mul_comm _ _
                _ ≤ _ := Nat.mul_le_mul_right T (by omega)
            have hMT : (2 * BATA + 2 * BSp + BVR + BOR + 16) * T ≤
                64 * (BATA + BSp + BVR + BOR + 16) * S ^ 2 := by
              calc _ ≤ (2 * BATA + 2 * BSp + BVR + BOR + 16) * (30 * S ^ 2) :=
                    Nat.mul_le_mul_left _ hT_le
                _ = (30 * (2 * BATA + 2 * BSp + BVR + BOR + 16)) * S ^ 2 := by
                    rw [Nat.mul_left_comm, Nat.mul_assoc]
                _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
            have h16T : 16 * T ≤ (2 * BATA + 2 * BSp + BVR + BOR + 16) * T :=
              Nat.mul_le_mul_right T (by omega)
            simp only [propSize_atom, propSize_or, propSize_imp]
            refine le_trans ?_ hMT
            repeat' apply max_le
            all_goals
              first
              | exact hBOR
              | exact Nat.mul_le_mul_right T (by omega)
              | omega
        obtain ⟨Lx, hgx, hxin⟩ := IndExtGrows.of_fregeBounded
          (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := Lr)
          (fun δ hδ => by
            rcases List.mem_cons.1 hδ with rfl | hδ
            · exact hgr.subset (hLsub hoD_def_in)
            · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hδ
              exact hgr.subset (hLsub (hφ_sub E hE)))
          (fun δ hδ => by
            rcases List.mem_cons.1 hδ with rfl | hδ
            · exact hLD'v _ hoD_def_in
            · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hδ
              exact hLD'v _ (hφ_sub E hE))
          (by intro v hv; simp only [propVars_or, propVars_atom, Finset.mem_union,
                Finset.mem_singleton] at hv
              rcases hv with hvC | rfl
              · exact hCv hvC
              · exact hoD_v) hFB_D
        refine ⟨Lx, (hgr.trans hgx).mono
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
          (max_le le_rfl le_rfl), fun E hE => ?_⟩
        rcases List.mem_cons.1 hE with rfl | hE
        · exact hxin
        · exact hgx.subset (hmemr E hE)
    obtain ⟨L_o, hg_o, h_o_mem⟩ := hderive_oD Ds (fun _ h => h)
    let Γo := mY.map (fun r => Proposition.or (clauseToProp C) (litToProp r))
    have hC_conj := hOCI Γo (clauseToProp C) (mY.map litToProp) 1 (T + 4) fun A hA => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hA
      have := propSize_clauseToProp_le C; have := propSize_litToProp_le r
      exact (FregeBounded.hyp (List.mem_map.2 ⟨r, hr, rfl⟩)).mono (fun _ h => h) le_rfl
        (by simp only [propSize_or]; omega)
    have hmY_vars_D : propVars (propConj (mY.map litToProp)) ⊆ pfxD.allVars := by
      refine (propVars_propConj_litToProp mY).trans ?_
      intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hr
      exact Finset.mem_union_right _ (hoVarD D hD).1
    have h_or_mem : ∀ δ ∈ Γo, δ ∈ L_o := fun δ hδ => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hδ
      obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hr
      simpa only [litToProp_true] using h_o_mem D hD
    have h_or_vars : ∀ δ ∈ Γo, propVars δ ⊆ pfxD.allVars := fun δ hδ v hv => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hδ
      obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hr
      simp only [propVars_or, litToProp_true, propVars_atom, Finset.mem_union,
        Finset.mem_singleton] at hv
      rcases hv with hvC | rfl
      · exact hCv hvC
      · exact Finset.mem_union_right _ (hoVarD D hD).1
    obtain ⟨L_c, hg_c, hC_conj_in⟩ := IndExtGrows.of_fregeBounded
      (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := L_o) h_or_mem h_or_vars
      (by intro v hv; simp only [propVars_or, Finset.mem_union] at hv
          rcases hv with hvC | hvM
          · exact hCv hvC
          · exact hmY_vars_D hvM) hC_conj
    let Crest : Clause ℕ := C.filter (· ≠ l)
    have hCrlen : Crest.length ≤ C.length := List.length_filter_le _ _
    have hCrest_ren : ∀ r ∈ Crest, renameVarLit x x' r = r := fun r hr => by
      obtain ⟨hrC, hne⟩ := List.mem_filter.1 hr
      simp only [ne_eq, decide_eq_true_eq] at hne
      have hrx : r.1 ≠ x := by
        intro hrx
        rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
        dsimp only [x] at hrx; subst hrx
        cases lb <;> cases rb
        · exact hne rfl
        · exact hlnC hrC
        · exact hlnC hrC
        · exact hne rfl
      simp [renameVarLit_eq_ite, hrx]
    let ΓC : List (Proposition ℕ) :=
      [.or (clauseToProp C) (propConj (mY.map litToProp)),
       indExtAndFormula [] m mY,
       .imp (litToProp l) (litToProp (x', l.2)),
       .imp (.atom m) (litToProp (x', l.2))]
    have h_conj_to_m : FregeBounded ΓC (.imp (propConj (mY.map litToProp)) (.atom m))
        (nVR + 2) ((BVR + 16) * T) := by
      have hv := hVR ΓC (.atom m) (propConj (mY.map litToProp))
      change FregeBounded ΓC (.imp (.imp Proposition.verum
        (propIff (.atom m) (propConj (mY.map litToProp))))
        (.imp (propConj (mY.map litToProp)) (.atom m))) _ _ at hv
      have hdef_eq : indExtAndFormula [] m mY =
          .imp Proposition.verum (propIff (.atom m) (propConj (mY.map litToProp))) := by
        simp [indExtAndFormula_eq_imp, propConj_nil]
      rw [← hdef_eq] at hv
      have hhyp := (FregeBounded.hyp (Γ := ΓC) (List.mem_cons_of_mem _ List.mem_cons_self)).mono
        (m₂ := T) (fun _ h => h) le_rfl ((propSize_indExtAndFormula_le [] m mY).trans
          (by simp [mY]; omega))
      refine (hv.mp hhyp).mono (fun _ h => h) (by omega) ?_
      have h16T : 16 * T ≤ (BVR + 16) * T := Nat.mul_le_mul_right T (by omega)
      have hBVR : max 1 (propSize (propConj (mY.map litToProp))) * BVR ≤ (BVR + 16) * T := by
        calc _ ≤ T * BVR := Nat.mul_le_mul_right BVR (by omega)
          _ = BVR * T := Nat.mul_comm _ _
          _ ≤ (BVR + 16) * T := Nat.mul_le_mul_right T (by omega)
      simp only [propSize_atom, propSize_imp]
      exact max_le (max_le hBVR (by omega)) (by omega)
    have hOR' := hOR ΓC (propConj (mY.map litToProp)) (.atom m) (clauseToProp C)
    change FregeBounded ΓC (.imp (.imp (propConj (mY.map litToProp)) (.atom m))
      (.imp (.or (clauseToProp C) (propConj (mY.map litToProp)))
        (.or (clauseToProp C) (.atom m)))) _ _ at hOR'
    have hC_or_m : FregeBounded ΓC (.or (clauseToProp C) (.atom m))
        (nOR + nVR + 6) ((BVR + BOR + 16) * (2 * T)) := by
      have h0 := (hOR'.mp h_conj_to_m).mp
        ((FregeBounded.hyp (Γ := ΓC) List.mem_cons_self).mono (m₂ := 2 * T) (fun _ h => h) le_rfl
          (by have := propSize_clauseToProp_le C; simp only [propSize_or]; omega))
      refine h0.mono (fun _ h => h) (by omega) ?_
      set T2 := 2 * T
      have := propSize_clauseToProp_le C
      have h16T2 : 16 * T2 ≤ (BVR + BOR + 16) * T2 := Nat.mul_le_mul_right T2 (by omega)
      have hBOR : max (propSize (propConj (mY.map litToProp)))
          (max 1 (propSize (clauseToProp C))) * BOR ≤ (BVR + BOR + 16) * T2 := by
        calc _ ≤ T2 * BOR := Nat.mul_le_mul_right BOR (by omega)
          _ = BOR * T2 := Nat.mul_comm _ _
          _ ≤ _ := Nat.mul_le_mul_right T2 (by omega)
      have hBVR : (BVR + 16) * T ≤ (BVR + BOR + 16) * T2 :=
        Nat.mul_le_mul (by omega) (by omega)
      have hT2_le : T2 ≤ (BVR + BOR + 16) * T2 := Nat.le_mul_of_pos_left T2 (by omega)
      simp only [propSize_atom]
      refine max_le (max_le (max_le (max_le hBOR hBVR) ?_) hT2_le) ?_
      · simp only [propSize_imp, propSize_or, propSize_atom]; omega
      · simp only [propSize_or, propSize_atom]; omega
    have hC_to_l :
        FregeBounded ΓC (.imp (clauseToProp C) (.or (litToProp l) (clauseToProp Crest)))
        (kCW * (C.length + 1) * (C.length + 2)) (BCW * T) := by
      have h1 := hCW ΓC C (l :: Crest) fun r hr => by
        by_cases hrl : r = l
        · subst hrl; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hr, decide_eq_true hrl⟩)
      simpa only [clauseToProp_cons] using h1.mono (fun _ h => h)
        (by simp only [List.length_cons]
            exact Nat.mul_le_mul_left _ (by omega : Crest.length + 1 + 1 ≤ C.length + 2))
        (by simp only [List.length_cons]; exact Nat.mul_le_mul_left BCW (by omega))
    have hOS' := hOS ΓC (clauseToProp C) (.or (litToProp l) (clauseToProp Crest)) (.atom m)
    change FregeBounded ΓC
      (.imp (.imp (clauseToProp C) (.or (litToProp l) (clauseToProp Crest)))
        (.imp (.or (clauseToProp C) (.atom m))
          (.or (.or (litToProp l) (clauseToProp Crest)) (.atom m)))) _ _ at hOS'
    have hswap : FregeBounded ΓC (.or (.or (litToProp l) (clauseToProp Crest)) (.atom m))
        (nOS + kCW * (C.length + 1) * (C.length + 2) + nOR + nVR + 10)
        ((BCW + BVR + BOR + BOS + 24) * (2 * T)) := by
      refine ((hOS'.mp hC_to_l).mp hC_or_m).mono (fun _ h => h) (by omega) ?_
      set T2 := 2 * T
      have := propSize_clauseToProp_le C; have := propSize_clauseToProp_le Crest
      have := propSize_litToProp_le l
      have h24T2 : 24 * T2 ≤ (BCW + BVR + BOR + BOS + 24) * T2 :=
        Nat.mul_le_mul_right T2 (by omega)
      have hBOS : max (propSize (clauseToProp C))
          (max (propSize (litToProp l) + propSize (clauseToProp Crest) + 1) 1) * BOS ≤
          (BCW + BVR + BOR + BOS + 24) * T2 := by
        calc _ ≤ T2 * BOS := Nat.mul_le_mul_right BOS (by omega)
          _ = BOS * T2 := Nat.mul_comm _ _
          _ ≤ _ := Nat.mul_le_mul_right T2 (by omega)
      have hBCW : BCW * T ≤ (BCW + BVR + BOR + BOS + 24) * T2 :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [propSize_or, propSize_atom]
      refine max_le (max_le (max_le (max_le hBOS hBCW) ?_)
        (Nat.mul_le_mul_right T2 (by omega))) ?_
      · simp only [propSize_imp, propSize_or, propSize_atom]; omega
      · omega
    have hCC' := hCC ΓC (litToProp l) (.atom m) (litToProp (x', l.2)) (clauseToProp Crest)
    change FregeBounded ΓC
      (.imp (.or (.or (litToProp l) (clauseToProp Crest)) (.atom m))
        (.imp (.imp (litToProp l) (litToProp (x', l.2)))
          (.imp (.imp (.atom m) (litToProp (x', l.2)))
            (.or (litToProp (x', l.2)) (clauseToProp Crest))))) _ _ at hCC'
    have hcomb := ((hCC'.mp hswap).mp
      ((FregeBounded.hyp
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).mono
        (m₂ := 20) (fun _ h => h) le_rfl (by have := propSize_litToProp_le l
                                             have := propSize_litToProp_le (x', l.2)
                                             simp only [propSize_imp]; omega))).mp
      ((FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))).mono
        (m₂ := 20) (fun _ h => h) le_rfl (by have := propSize_litToProp_le (x', l.2)
                                             simp only [propSize_imp, propSize_atom]; omega))
    have hWC := hCW ΓC ((x', l.2) :: Crest) (renameVarClause x x' C) fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact List.mem_map.2 ⟨l, hlC, by simp [renameVarLit_eq_ite, x]⟩
      · exact List.mem_map.2 ⟨r, (List.mem_filter.1 hr).1, hCrest_ren r hr⟩
    have hcomb' : FregeBounded ΓC (clauseToProp ((x', l.2) :: Crest))
        ((2 * kCW + nVR + nOR + nOS + nCC + 20) * S ^ 2)
        ((BCW + BVR + BOR + BOS + BCC + 32) * (2 * T)) := by
      have := propSize_clauseToProp_le C; have := propSize_clauseToProp_le Crest
      have := propSize_litToProp_le l; have := propSize_litToProp_le (x', l.2)
      simpa only [clauseToProp_cons] using hcomb.mono (fun _ h => h) (by
        have hC2 : (C.length + 1) * (C.length + 2) ≤ 2 * S ^ 2 := by
          have h1' : (C.length + 1) * (C.length + 2) ≤ S * (2 * S) :=
            Nat.mul_le_mul (by omega) (by omega)
          calc _ ≤ S * (2 * S) := h1'
            _ = 2 * S ^ 2 := by rw [sq, Nat.mul_left_comm]
        have h1' : kCW * (C.length + 1) * (C.length + 2) ≤ 2 * kCW * S ^ 2 := by
          rw [Nat.mul_assoc]; calc _ ≤ kCW * (2 * S ^ 2) := Nat.mul_le_mul_left _ hC2
            _ = 2 * kCW * S ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
        have hn : nVR + nOR + nOS + nCC + 20 ≤ (nVR + nOR + nOS + nCC + 20) * S ^ 2 :=
          Nat.le_mul_of_pos_right _ hS2pos
        calc nCC + (nOS + kCW * (C.length + 1) * (C.length + 2) + nOR + nVR + 10) + 1 + 1 + 1 + 1 +
              1
            ≤ 2 * kCW * S ^ 2 + (nVR + nOR + nOS + nCC + 20) * S ^ 2 := by omega
          _ = (2 * kCW + nVR + nOR + nOS + nCC + 20) * S ^ 2 := by ring) (by
        set T2 := 2 * T
        have h32T2 : 32 * T2 ≤ (BCW + BVR + BOR + BOS + BCC + 32) * T2 :=
          Nat.mul_le_mul_right T2 (by omega)
        have hBCC : max (max (propSize (litToProp l)) 1)
            (max (propSize (litToProp (x', l.2))) (propSize (clauseToProp Crest))) * BCC ≤
            (BCW + BVR + BOR + BOS + BCC + 32) * T2 := by
          calc _ ≤ T2 * BCC := Nat.mul_le_mul_right BCC (by omega)
            _ = BCC * T2 := Nat.mul_comm _ _
            _ ≤ _ := Nat.mul_le_mul_right T2 (by omega)
        have h20_le : 20 ≤ (BCW + BVR + BOR + BOS + BCC + 32) * T2 := by omega
        simp only [propSize_atom]
        refine max_le (max_le (max_le (max_le (max_le (max_le hBCC
          (Nat.mul_le_mul_right T2 (by omega))) ?_) h20_le) ?_) h20_le) ?_
        · simp only [propSize_imp, propSize_or, propSize_atom]; omega
        · simp only [propSize_imp, propSize_or, propSize_atom]; omega
        · simp only [propSize_or]; omega)
    have hFB_C : FregeBounded ΓC (clauseToProp (renameVarClause x x' C))
        (4 * (kCW + nVR + nOR + nOS + nCC + 20) * S ^ 2)
        (64 * (BCW + BVR + BOR + BOS + BCC + 32) * S ^ 2) := by
      have hren_len : (renameVarClause x x' C).length = C.length := List.length_map _
      have hszR : propSize (clauseToProp (renameVarClause x x' C)) ≤ T := by
        have := propSize_clauseToProp_le (renameVarClause x x' C); rw [hren_len] at this; omega
      refine (hWC.mp hcomb').mono (fun _ h => h) ?_ ?_
      · simp only [List.length_cons, hren_len]
        have hC2 : (Crest.length + 1 + 1) * (C.length + 1) ≤ 2 * S ^ 2 := by
          have h1' : (Crest.length + 2) * (C.length + 1) ≤ (2 * S) * S :=
            Nat.mul_le_mul (by omega) (by omega)
          calc _ ≤ (2 * S) * S := h1'
            _ = 2 * S ^ 2 := by rw [sq, Nat.mul_assoc]
        have h1' : kCW * (Crest.length + 1 + 1) * (C.length + 1) ≤ 2 * kCW * S ^ 2 := by
          rw [Nat.mul_assoc]; calc _ ≤ kCW * (2 * S ^ 2) := Nat.mul_le_mul_left _ hC2
            _ = 2 * kCW * S ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
        calc kCW * (Crest.length + 1 + 1) * (C.length + 1) +
              (2 * kCW + nVR + nOR + nOS + nCC + 20) * S ^ 2 + 1
            ≤ 2 * kCW * S ^ 2 + (2 * kCW + nVR + nOR + nOS + nCC + 20) * S ^ 2 + 1 * S ^ 2 := by
              omega
          _ = (4 * kCW + nVR + nOR + nOS + nCC + 21) * S ^ 2 := by ring
          _ ≤ 4 * (kCW + nVR + nOR + nOS + nCC + 20) * S ^ 2 :=
              Nat.mul_le_mul_right _ (by omega)
      · simp only [List.length_cons, hren_len]
        have h1' : BCW * (Crest.length + 1 + C.length + 1) ≤
            64 * (BCW + BVR + BOR + BOS + BCC + 32) * S ^ 2 := by
          calc _ ≤ BCW * (2 * S ^ 2) := Nat.mul_le_mul_left BCW (by omega)
            _ = (2 * BCW) * S ^ 2 := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        have h2' : (BCW + BVR + BOR + BOS + BCC + 32) * (2 * T) ≤
            64 * (BCW + BVR + BOR + BOS + BCC + 32) * S ^ 2 := by
          calc _ ≤ (BCW + BVR + BOR + BOS + BCC + 32) * (60 * S ^ 2) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = (60 * (BCW + BVR + BOR + BOS + BCC + 32)) * S ^ 2 := by
                rw [Nat.mul_left_comm, Nat.mul_assoc]
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        have h3' : propSize (clauseToProp (renameVarClause x x' C)) ≤
            64 * (BCW + BVR + BOR + BOS + BCC + 32) * S ^ 2 :=
          hszR.trans (hT_le.trans (Nat.mul_le_mul_right (S ^ 2) (by omega)))
        exact max_le (max_le h1' h2') h3'
    obtain ⟨L₂, hg_fin, hCin⟩ := IndExtGrows.of_fregeBounded
      (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxD) (L₁ := L_c)
      (fun δ hδ => by
        simp only [ΓC, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl | rfl
        · exact hC_conj_in
        · exact hg_c.subset (hg_o.subset (hLsub hmDef_in))
        · exact hg_c.subset (hg_o.subset (hLsub hx'_l))
        · exact hg_c.subset (hg_o.subset (hLsub hx'_m)))
      (fun δ hδ => by
        simp only [ΓC, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl | rfl
        · intro v hv; simp only [propVars_or, Finset.mem_union] at hv
          exact hv.elim (hCv ·) (hmY_vars_D ·)
        · exact hLD'v _ hmDef_in
        · exact hLD'v _ hx'_l
        · exact hLD'v _ hx'_m)
      hC_ren_v hFB_C
    refine ⟨L₂, ((hg_o.trans hg_c).trans hg_fin).mono ?_ ?_, hCin⟩
    · have hmlen : (mY.map litToProp).length = Ds.length := by simp [mY]
      rw [hmlen]
      have h1' : Ds.length * (16 * (kATA + kSp + nVR + nOR + 10) * S ^ 3) ≤
          16 * (kATA + kSp + nVR + nOR + 10) * S ^ 4 := by
        have hDsS : Ds.length ≤ S := by omega
        calc _ ≤ S * (16 * (kATA + kSp + nVR + nOR + 10) * S ^ 3) :=
              Nat.mul_le_mul_right _ hDsS
          _ = 16 * (kATA + kSp + nVR + nOR + 10) * (S * S ^ 3) := by ring
          _ = 16 * (kATA + kSp + nVR + nOR + 10) * S ^ 4 := by ring
      have h2' : (kOCI + 1) * (Ds.length + 1) ≤ (kOCI + 1) * S ^ 4 :=
        Nat.mul_le_mul_left _
          (((by omega : Ds.length + 1 ≤ S).trans hS_sq).trans (hS_cu.trans hS_qu))
      have h3' : 4 * (kCW + nVR + nOR + nOS + nCC + 20) * S ^ 2 ≤
          4 * (kCW + nVR + nOR + nOS + nCC + 20) * S ^ 4 :=
        Nat.mul_le_mul_left _ (hS_cu.trans hS_qu)
      calc Ds.length * (16 * (kATA + kSp + nVR + nOR + 10) * S ^ 3) +
            (kOCI + 1) * (Ds.length + 1) +
            4 * (kCW + nVR + nOR + nOS + nCC + 20) * S ^ 2
          ≤ 16 * (kATA + kSp + nVR + nOR + 10) * S ^ 4 + (kOCI + 1) * S ^ 4 +
            4 * (kCW + nVR + nOR + nOS + nCC + 20) * S ^ 4 := by omega
        _ = (16 * kATA + 16 * kSp + kOCI + 4 * kCW + 20 * nVR + 20 * nOR +
              4 * nOS + 4 * nCC + 241) * S ^ 4 := by ring
        _ ≤ kC * S ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [kC]; omega)
    · have hBOCI_le :
          BOCI * (propSize (clauseToProp C) + propSize (propConj (mY.map litToProp))) ≤
          BC * S ^ 2 := by
        have := propSize_clauseToProp_le C
        calc _ ≤ BOCI * (2 * T) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ BOCI * (60 * S ^ 2) := Nat.mul_le_mul_left _ (by omega)
          _ = (60 * BOCI) * S ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ ≤ BC * S ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BC]; omega)
      have hT4_le : T + 4 ≤ BC * S ^ 2 := by
        have h1' : T + 4 ≤ 34 * S ^ 2 := by omega
        exact h1'.trans (Nat.mul_le_mul_right (S ^ 2) (by dsimp only [BC]; omega))
      refine max_le (max_le (Nat.mul_le_mul_right (S ^ 2) (by dsimp only [BC]; omega))
        (max_le hT4_le hBOCI_le)) (Nat.mul_le_mul_right (S ^ 2) (by dsimp only [BC]; omega))

/-- **Lemma 5 (`lem:QRATA`, `mainlncs.tex:1190`)**: given a DQBF `(pfx1, φ)` whose clauses are
already derived in `L₁`, an existential literal `l = (x, pol)` (`x ∈ pfx1.existVars`), and a clause
`C` containing `l` such that `φ ∧ ¬C ∧ ¬O_D ⊢₁ ⊥` for every `D ∈ φ` with `¬l ∈ D`, we can extend
`pfx1` to `pfx2` with a fresh variable `x' ∉ pfx1.allVars` having **exact** dependency set
`pfx2.deps x' = pfx1.deps x`, and derive `clauseToProp (renameVarClause x x' K)` for every
`K ∈ C :: φ` in polynomial `IndExtFrege + ∀red` steps. -/
theorem lem_QRATA :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {l : Literal ℕ},
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ r ∈ C, r.1 ∈ pfx1.allVars) →
      l ∈ C → l.1 ∈ pfx1.existVars →
      (∀ D ∈ φ, l.negate ∈ D →
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFExist pfx1 l D).map (fun r => [r.negate]) ++ φ)) →
      let S := cnfSize φ + C.length + (pfx1.deps l.1).card + 1
      ∃ pfx2 L₂ x',
        x' ∉ pfx1.allVars ∧ x' ∈ pfx2.existVars ∧ pfx2.deps x' = pfx1.deps l.1 ∧
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂ (k * S ^ 4) (B * S ^ 2) ∧
        (∀ K ∈ C :: φ, clauseToProp (renameVarClause l.1 x' K) ∈ L₂) := by
  obtain ⟨kSet, BSet, hSet⟩ := qrata_setup
  obtain ⟨kK, BK, hKstep⟩ := qrata_derive_K
  obtain ⟨kC, BC, hCstep⟩ := qrata_derive_C
  refine ⟨kSet + kK + kC + 1, BSet + BK + BC + 1,
    fun {pfx0 pfx1 φ₀ L₁ φ C l} hφ₀ hL₁ hext0 hφL hφV hCV hlC hlE hup => ?_⟩
  set x := l.1
  set S := cnfSize φ + C.length + (pfx1.deps x).card + 1
  have hS1 : 1 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right S hS1
  have hS_cu : S ^ 2 ≤ S ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (S ^ 2) hS1
  have hS_qu : S ^ 3 ≤ S ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (S ^ 3) hS1
  have hφ_len : φ.length ≤ cnfSize φ := length_le_cnfSize φ
  -- Steps 1–4: allocate `oVar`, `m`, and padded `x'` via `qrata_setup`.
  obtain ⟨pfxD, LD', oVar, m, x', hx'_not1, hx'E, hx'D, _hmE, hgAL, hoVarD, hmDef_in,
    hx'_l, hx'_m, hx'_neg⟩ := hSet hφ₀ hL₁ hext0 hlE
  have hLD'v : VarsInPrefix pfxD LD' := hgAL.varsInPrefix hL₁
  have hall1D : pfx1.allVars ⊆ pfxD.allVars := Finset.union_subset_union hgAL.1.1 hgAL.1.2.1
  have hx'All : x' ∈ pfxD.allVars := Finset.mem_union_right _ hx'E
  have hφ_sub : ∀ K ∈ φ, clauseToProp K ∈ LD' := fun K hK => hgAL.subset (hφL K hK)
  -- Step 5: fold `qrata_derive_K` over all `K ∈ φ`.
  have hfold_φ : ∀ (xs : List (Clause ℕ)), (∀ K ∈ xs, K ∈ φ) →
      ∃ Lφ, IndExtGrows pfx0 φ₀ pfxD LD' pfxD Lφ (xs.length * (kK * S ^ 2)) (BK * S ^ 2) ∧
        ∀ K ∈ xs, clauseToProp (renameVarClause x x' K) ∈ Lφ := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨LD', IndExtGrows.refl.mono (by simp) (by omega),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons K rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmemr⟩ := ih fun E hE => hxs E (List.mem_cons_of_mem _ hE)
      obtain ⟨LK, hgK, hKin⟩ := hKstep hLD'v hall1D hx'All hgr.subset hφ_sub hφV hoVarD
        hmDef_in hx'_l hx'_neg (hxs K List.mem_cons_self)
      change IndExtGrows pfx0 φ₀ pfxD Lr pfxD LK (kK * S ^ 2) (BK * S ^ 2) at hgK
      refine ⟨LK, (hgr.trans hgK).mono
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
        (max_le le_rfl le_rfl), fun E hE => ?_⟩
      rcases List.mem_cons.1 hE with rfl | hE
      · exact hKin
      · exact hgK.subset (hmemr E hE)
  obtain ⟨Lφ, hgφ, hφ_ren⟩ := hfold_φ φ (fun _ h => h)
  -- Step 6: derive `clauseToProp (renameVarClause x x' C)`.
  obtain ⟨L₂, hgC', hC'_in⟩ := hCstep hLD'v hall1D hx'All hgφ.subset hφ_sub hCV hlC hup
    hoVarD hmDef_in hx'_l hx'_m
  have hg_tot := (hgAL.trans hgφ).trans hgC'
  refine ⟨pfxD, L₂, x', hx'_not1, hx'E, hx'D, hg_tot.mono ?_ ?_, fun K hK => ?_⟩
  · have hSet_le : kSet * (cnfSize φ + (pfx1.deps x).card + 1) ≤ kSet * S ^ 4 :=
      Nat.mul_le_mul_left _
        (((by omega : cnfSize φ + (pfx1.deps x).card + 1 ≤ S).trans hS_sq).trans
          (hS_cu.trans hS_qu))
    have hφ_le : φ.length * (kK * S ^ 2) ≤ kK * S ^ 4 := by
      have hφS : φ.length ≤ S := by omega
      calc _ ≤ S * (kK * S ^ 2) := Nat.mul_le_mul_right _ hφS
        _ = kK * S ^ 3 := by ring
        _ ≤ kK * S ^ 4 := Nat.mul_le_mul_left _ hS_qu
    calc kSet * (cnfSize φ + (pfx1.deps x).card + 1) + φ.length * (kK * S ^ 2) + kC * S ^ 4
        ≤ kSet * S ^ 4 + kK * S ^ 4 + kC * S ^ 4 := by omega
      _ = (kSet + kK + kC) * S ^ 4 := by ring
      _ ≤ (kSet + kK + kC + 1) * S ^ 4 := Nat.mul_le_mul_right _ (by omega)
  · have hBSet_le : BSet * (cnfSize φ + (pfx1.deps x).card + 1) ≤ (BSet + BK + BC + 1) * S ^ 2 :=
      Nat.mul_le_mul (by omega)
        ((by omega : cnfSize φ + (pfx1.deps x).card + 1 ≤ S).trans hS_sq)
    refine max_le (max_le hBSet_le (Nat.mul_le_mul_right (S ^ 2) (by omega)))
      (Nat.mul_le_mul_right (S ^ 2) (by omega))
  · rcases List.mem_cons.1 hK with rfl | hK
    · exact hC'_in
    · exact hgC'.subset (hφ_ren K hK)

end Papers.arxiv_2505_20069
