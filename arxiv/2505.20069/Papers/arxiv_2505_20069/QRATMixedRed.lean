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

public import Papers.arxiv_2505_20069.QRATMixedRedC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lemma 6 (`lem:mixedred`, `mainlncs.tex:1234`): DQBF Mixed Universal Reduction

This module completes the proof of **Lemma 6** (both its active-set form `lem_mixedred_active`
and its full-prefix form `lem_mixedred`):
- `mixedred_finalize_prime`: Step 3 of Lemma 6 (`mainlncs.tex:1344–1375`), constructing the final
  `x'` replacements (padded via `addPadDepSet` to exact `D_{x'} = D_x`) in the four membership
  cases of `L = rpathL ((u :: C) :: φ) [u :: C] S` and deriving `(φ ∧ C)'`.
- **Lemma 6 (`lem_mixedred`, `mainlncs.tex:1234`)**: `IndExtFrege + ∀red` p-simulates the DQBF
  mixed universal-reduction rule combining `QRATU` and `EUR`.
## Main results

- `Papers.arxiv_2505_20069.mixedred_finalize_prime`: Step 3 of **Lemma 6 (`mainlncs.tex:1344`)**.
- `Papers.arxiv_2505_20069.lem_mixedred`: **Lemma 6 (`mainlncs.tex:1234`)**.
- `Papers.arxiv_2505_20069.lem_mixedred_active`: active-set form of **Lemma 6**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-! ### 1. Propositional schemas for Step 3 (`x'` finalization) -/

private theorem sch_iff_mpr_mr :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 2)) (.atom 1))
      (.imp (.atom 1) (.atom 0))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_iff_mpr_neg_mr :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 2)) (.atom 1))
      (.imp (Proposition.neg (.atom 1)) (Proposition.neg (.atom 0)))) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_or2_l_mr :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 4)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (propIff (.atom 3) (.atom 0)) (.imp (.atom 1) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_or2_r_mr :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 4)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (propIff (.atom 3) (.atom 0)) (.imp (.atom 2) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_or2_neg_pair_mr :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 4)) (.or (.atom 1) (.or (.atom 2) .falsum))))
      (.imp (propIff (.atom 3) (.atom 0))
        (.imp (Proposition.neg (.atom 1))
          (.imp (Proposition.neg (.atom 2)) (Proposition.neg (.atom 3)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_and2_neg_l_mr :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 4)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.imp (propIff (.atom 3) (.atom 0))
        (.imp (Proposition.neg (.atom 1)) (Proposition.neg (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_and2_neg_r_mr :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 4)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.imp (propIff (.atom 3) (.atom 0))
        (.imp (Proposition.neg (.atom 2)) (Proposition.neg (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_and2_pos_pair_mr :
    IsTautology (Proposition.imp
      (.imp Proposition.verum
        (propIff (.atom (0 : Fin 4)) (.and (.atom 1) (.and (.atom 2) Proposition.verum))))
      (.imp (propIff (.atom 3) (.atom 0)) (.imp (.atom 1) (.imp (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_or_right_mr :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.or (.atom 2) (.atom 0)) (.or (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_pair_and_clause_mr :
    IsTautology (Proposition.imp (.or (.atom (0 : Fin 4)) (.atom 3))
      (.imp (.or (.atom 1) (.atom 3))
        (.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
          (.or (.atom 2) (.atom 3))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

/-! ### 2. Step 3 of Lemma 6 (`mixedred_finalize_prime`, `mainlncs.tex:1344–1375`) -/

/-- Postcondition for Step 3 of Lemma 6 (`mixedred_finalize_prime`): fresh pairwise-distinct
`primeVar` replacements with exact dependency sets and derived `(φ ∧ C)'`. -/
@[expose] def MixedRedPrimePost (pfx1 pfx3 : DQBFPrefix ℕ) (S : Finset ℕ) (φ : CNF ℕ)
    (C : Clause ℕ) (L₄ : List (Proposition ℕ)) (primeVar : ℕ → ℕ) : Prop :=
  pfx3.univVars = pfx1.univVars ∧
  (∀ x ∈ S, primeVar x ∉ pfx1.allVars ∧ primeVar x ∈ pfx3.existVars ∧
    pfx3.deps (primeVar x) = pfx1.deps x) ∧
  (∀ x ∈ S, ∀ y ∈ S, primeVar x = primeVar y → x = y) ∧
  let fPrime := fun v => if v ∈ S then primeVar v else v
  clauseToProp (substClauseVars fPrime C) ∈ L₄ ∧
  ∀ K ∈ φ, clauseToProp (substClauseVars fPrime K) ∈ L₄

/-- Step 3 of Lemma 6 (`mainlncs.tex:1344–1375`): allocate fresh pairwise-distinct replacements
`primeVar x` (`primeVar x ∉ pfx1.allVars`, exact `pfx3.deps (primeVar x) = pfx1.deps x`) for every
`x ∈ S = depExistVars pfx1 u.1` in the four cases of `(x, true) ∈ L` vs `(x, false) ∈ L`, and
derive `(φ ∧ C)'`. -/
theorem mixedred_finalize_prime :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 pfx2 : DQBFPrefix ℕ} {φ₀ L₃ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {u : Literal ℕ} (Eact : Finset ℕ) (Ubound : ℕ)
      (starVar : ℕ → ℕ),
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx2 L₃ →
      pfx0.Extends pfx2 →
      pfx1.Extends pfx2 →
      pfx2.univVars = pfx1.univVars →
      Eact ⊆ pfx1.existVars →
      (∀ x ∈ Eact, (pfx1.deps x).card ≤ Ubound) →
      (∀ D ∈ φ, clauseToProp D ∈ L₃) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ r ∈ C, r.1 ∈ pfx1.allVars) →
      let S := depExistVarsIn pfx1 Eact u.1
      let ψ := (u :: C) :: φ
      let χ₀ := rpathC ψ [u :: C] S
      let M := cnfSize φ + C.length + Eact.card + Ubound + 1
      let fStar := fun v => if v ∈ S then starVar v else v
      (∀ x ∈ S, starVar x ∈ pfx2.existVars ∧ pfx2.deps (starVar x) ⊆ pfx1.deps x) →
      clauseToProp (substClauseVars fStar C) ∈ L₃ →
      (∀ K ∈ φ, K ∈ χ₀ → clauseToProp (substClauseVars fStar K) ∈ L₃) →
      ∃ (pfx3 : DQBFPrefix ℕ) (L₄ : List (Proposition ℕ)) (primeVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx2 L₃ pfx3 L₄ (k * M ^ 3) (B * M) ∧
        MixedRedPrimePost pfx1 pfx3 S φ C L₄ primeVar := by
  obtain ⟨kPad, BPad, hPad⟩ := IndExtGrows.addPadDepSet
  obtain ⟨kCS, BCS, hCS⟩ := frege_clause_subst
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨nMP, BMP, hMP⟩ := frege_taut2 _ sch_iff_mpr_mr
  obtain ⟨nMN, BMN, hMN⟩ := frege_taut2 _ sch_iff_mpr_neg_mr
  obtain ⟨nOL, BOL, hOL⟩ := frege_taut4 _ sch_or2_l_mr
  obtain ⟨nOR2, BOR2, hOR2⟩ := frege_taut4 _ sch_or2_r_mr
  obtain ⟨nON, BON, hON⟩ := frege_taut4 _ sch_or2_neg_pair_mr
  obtain ⟨nAL, BAL, hAL⟩ := frege_taut4 _ sch_and2_neg_l_mr
  obtain ⟨nAR, BAR, hAR⟩ := frege_taut4 _ sch_and2_neg_r_mr
  obtain ⟨nAP, BAP, hAP⟩ := frege_taut4 _ sch_and2_pos_pair_mr
  obtain ⟨nRS, BRS, hRS⟩ := frege_taut3 _ sch_or_right_mr
  obtain ⟨nPA, BPA, hPA⟩ := frege_taut4 _ sch_pair_and_clause_mr
  let k0 := 32 * (kPad + kCS + kCW + nMP + nMN + nOL + nOR2 + nON + nAL + nAR + nAP +
    nRS + nPA + 32)
  let B0 := 64 * (BPad + BCS + BCW + BMP + BMN + BOL + BOR2 + BON + BAL + BAR + BAP +
    BRS + BPA + 32)
  refine ⟨k0, B0, fun {pfx0 pfx1 pfx2 φ₀ L₃ φ C u} Eact Ubound starVar hφ₀ hL₃ hext02 hext12 hU2
    hEact hUbound hφL hφV hCV => ?_⟩
  intro S ψ χ₀ M fStar hS_star hCs_in hφs_in
  let L := rpathL ψ [u :: C] S
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hS_len : S.toList.length ≤ M := by
    rw [Finset.length_toList]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
  have hφ_len : φ.length ≤ M := (length_le_cnfSize φ).trans (by omega)
  have hD_len : ∀ D ∈ φ, D.length ≤ M := fun D hD => (clause_length_le_cnfSize hD).trans (by omega)
  have hC_len : C.length ≤ M := by omega
  have hD_card : ∀ x ∈ S, (pfx1.deps x).card ≤ M := fun x hx =>
    (hUbound x (Finset.mem_filter.1 hx).1).trans (by omega)
  -- Part A: allocate fresh pairwise-distinct `primeVar x` for `x ∈ S.toList`.
  have halloc_prime : ∀ (xs : List ℕ), xs.Nodup → (∀ x ∈ xs, x ∈ S) →
      ∃ (pfx3 : DQBFPrefix ℕ) (Lp : List (Proposition ℕ)) (primeVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx2 L₃ pfx3 Lp
            (xs.length * ((kPad + nMP + nMN + nOL + nOR2 + nON + nAL + nAR + nAP + 16) * (M + 1)))
            (64 * (BPad + BMP + BMN + BOL + BOR2 + BON + BAL + BAR + BAP + 16)) ∧
        pfx3.univVars = pfx1.univVars ∧
        (∀ x ∈ xs, primeVar x ∉ pfx1.allVars ∧ primeVar x ∈ pfx3.existVars ∧
          pfx3.deps (primeVar x) = pfx1.deps x) ∧
        (∀ x ∈ xs, ∀ y ∈ xs, primeVar x = primeVar y → x = y) ∧
        (∀ x ∈ xs, ∀ b : Bool,
          ((x, b) ∈ L → Proposition.imp (litToProp (starVar x, b))
            (litToProp (primeVar x, b)) ∈ Lp) ∧
          ((x, !b) ∉ L → Proposition.imp (litToProp (x, b))
            (litToProp (primeVar x, b)) ∈ Lp) ∧
          ((x, b) ∉ L → (x, !b) ∈ L →
            Proposition.imp (litToProp (starVar x, b))
              (.imp (litToProp (x, b)) (litToProp (primeVar x, b))) ∈ Lp)) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _
      exact ⟨pfx2, L₃, fun _ => 0, IndExtGrows.refl.mono (by simp) (by omega), hU2,
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons x rest ih =>
      intro hnd hxs
      obtain ⟨hx_not_rest, hnd_rest⟩ := List.nodup_cons.1 hnd
      obtain ⟨pfxR, LR, primeVar, hgR, hUR, hrec_var, hrec_inj, hrec_imp⟩ :=
        ih hnd_rest fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hxS : x ∈ S := hxs x List.mem_cons_self
      have hxE1 : x ∈ pfx1.existVars := hEact (Finset.mem_filter.1 hxS).1
      have hext1R : pfx1.Extends pfxR := hext12.trans hgR.1
      have hext0R : pfx0.Extends pfxR := hext02.trans hgR.1
      have hLRv : VarsInPrefix pfxR LR := hgR.varsInPrefix hL₃
      have hxER : x ∈ pfxR.existVars := hext1R.2.1 hxE1
      have hxsER : starVar x ∈ pfxR.existVars := hgR.1.2.1 (hS_star x hxS).1
      have hDxR : pfxR.deps x = pfx1.deps x := hext1R.2.2 x hxE1
      have hDxsR : pfxR.deps (starVar x) ⊆ pfx1.deps x := by
        rw [hgR.1.2.2 _ (hS_star x hxS).1]; exact (hS_star x hxS).2
      have hDx_subU : pfx1.deps x ⊆ pfxR.univVars := hUR.symm ▸ pfx1.deps_subset x
      have hDx_card := hD_card x hxS
      -- Build `(pfxN, LN, x')` in the 4 cases of `(x, true) ∈ L, (x, false) ∈ L`.
      have hone : ∃ (pfxN : DQBFPrefix ℕ) (LN : List (Proposition ℕ)) (x' : ℕ),
          IndExtGrows pfx0 φ₀ pfxR LR pfxN LN
              ((kPad + nMP + nMN + nOL + nOR2 + nON + nAL + nAR + nAP + 16) * (M + 1))
              (64 * (BPad + BMP + BMN + BOL + BOR2 + BON + BAL + BAR + BAP + 16)) ∧
          pfxN.univVars = pfx1.univVars ∧
          x' ∉ pfxR.allVars ∧ x' ∈ pfxN.existVars ∧ pfxN.deps x' = pfx1.deps x ∧
          (∀ b : Bool,
            ((x, b) ∈ L → Proposition.imp (litToProp (starVar x, b)) (litToProp (x', b)) ∈ LN) ∧
            ((x, !b) ∉ L → Proposition.imp (litToProp (x, b)) (litToProp (x', b)) ∈ LN) ∧
            ((x, b) ∉ L → (x, !b) ∈ L →
              Proposition.imp (litToProp (starVar x, b))
                (.imp (litToProp (x, b)) (litToProp (x', b))) ∈ LN)) := by
        have hstep_pad_direct : ∀ (src : ℕ), src ∈ pfxR.existVars → pfxR.deps src ⊆ pfx1.deps x →
            ∃ (pfxN : DQBFPrefix ℕ) (LN : List (Proposition ℕ)) (x' : ℕ),
              IndExtGrows pfx0 φ₀ pfxR LR pfxN LN
                  ((kPad + nMP + nMN + 8) * (M + 1)) (64 * (BPad + BMP + BMN + 8)) ∧
              pfxN.univVars = pfx1.univVars ∧ x' ∉ pfxR.allVars ∧ x' ∈ pfxN.existVars ∧
              pfxN.deps x' = pfx1.deps x ∧
              ∀ b : Bool, Proposition.imp (litToProp (src, b)) (litToProp (x', b)) ∈ LN := by
          intro src hsrcE hsrcD
          obtain ⟨pfxN, LN0, x', hgP, hx'F, hx'E, hUN, hx'D, hiff⟩ := hPad (pfx0 := pfx0)
            (φ := φ₀) (pfx1 := pfxR) (L₁ := LR) src (pfx1.deps x) hφ₀ hLRv hext0R hsrcE hsrcD
            hDx_subU
          have hLN0v := hgP.varsInPrefix hLRv
          have hsrcAll : src ∈ pfxN.allVars := Finset.mem_union_right _ (hgP.1.2.1 hsrcE)
          have hx'All : x' ∈ pfxN.allVars := Finset.mem_union_right _ hx'E
          have hFpos : FregeBounded [propIff (.atom x') (.atom src)]
              (.imp (.atom src) (.atom x')) (nMP + 2) (16 * (BMP + 4)) := by
            have h := hMP [propIff (.atom x') (.atom src)] (.atom x') (.atom src)
            change FregeBounded _ (.imp (propIff (.atom x') (.atom src))
              (.imp (.atom src) (.atom x'))) _ _ at h
            refine (h.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h => h) (by omega) ?_
            simp only [propSize_imp, propSize_propIff, propSize_atom, max_self, one_mul]; omega
          have hFneg : FregeBounded [propIff (.atom x') (.atom src)]
              (.imp (Proposition.neg (.atom src)) (Proposition.neg (.atom x')))
              (nMN + 2) (16 * (BMN + 4)) := by
            have h := hMN [propIff (.atom x') (.atom src)] (.atom x') (.atom src)
            change FregeBounded _ (.imp (propIff (.atom x') (.atom src))
              (.imp (Proposition.neg (.atom src)) (Proposition.neg (.atom x')))) _ _ at h
            refine (h.mp (FregeBounded.hyp List.mem_cons_self)).mono (fun _ h => h) (by omega) ?_
            simp only [propSize_imp, propSize_propIff, propSize_atom, propSize_bot, max_self,
              one_mul]; omega
          obtain ⟨LN1, hg1, hpos⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
            (pfx1 := pfxN) (L₁ := LN0)
            (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hiff)
            (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLN0v _ hiff)
            (fun w hw => by
              simp only [propVars_imp, propVars_atom, Finset.mem_union, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption) hFpos
          obtain ⟨LN2, hg2, hneg⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
            (pfx1 := pfxN) (L₁ := LN1)
            (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hg1.subset hiff)
            (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLN0v _ hiff)
            (fun w hw => by
              simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
              rcases hw with rfl | rfl <;> assumption) hFneg
          refine ⟨pfxN, LN2, x', ((hgP.trans hg1).trans hg2).mono ?_ ?_, hUN.trans hUR, hx'F, hx'E,
            hx'D, fun b => ?_⟩
          · have h1 : kPad * ((pfx1.deps x).card + 1) ≤ kPad * (M + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2 : nMP + nMN + 4 ≤ (nMP + nMN + 8) * (M + 1) :=
              (by omega : nMP + nMN + 4 ≤ nMP + nMN + 8).trans
                (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
            simp only [Nat.add_mul] at *; omega
          · omega
          · cases b
            · simpa only [litToProp_false] using hneg
            · simpa only [litToProp_true] using hg2.subset hpos
        by_cases ht : (x, true) ∈ L
        · by_cases hf : (x, false) ∈ L
          · -- Case 1: both `(x, true), (x, false) ∈ L` → pad `starVar x`.
            obtain ⟨pfxN, LN, x', hg, hUN, hx'F, hx'E, hx'D, himp⟩ :=
              hstep_pad_direct (starVar x) hxsER hDxsR
            refine ⟨pfxN, LN, x', hg.mono (Nat.mul_le_mul_right _ (by omega)) (by omega), hUN,
              hx'F, hx'E, hx'D, fun b => ⟨fun _ => himp b, fun hn => ?_, fun hnb _ => ?_⟩⟩
            · cases b
              · exact absurd ht (by simpa [Std.Sat.Literal.negate] using hn)
              · exact absurd hf (by simpa [Std.Sat.Literal.negate] using hn)
            · cases b
              · exact absurd hf hnb
              · exact absurd ht hnb
          · -- Case 2: `(x, true) ∈ L ∧ (x, false) ∉ L` → `x_raw ↔ starVar x ∨ x`, then pad.
            obtain ⟨pfxA, xr, hgA, hxrF, hxrE, hUA, hxrD⟩ := IndExtGrows.addIndExtOrFresh
              (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxR) (L₁ := LR) [] [(starVar x, true), (x, true)]
              hφ₀ hLRv hext0R (by simp) (fun y hy => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · exact Finset.mem_union_right _ hxsER
                · exact Finset.mem_union_right _ hxER)
            have hxrD_sub : pfxA.deps xr ⊆ pfx1.deps x := by
              rw [hxrD]; intro w hw
              simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
                DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false] at hw
              obtain ⟨r, rfl | rfl, hwr⟩ := hw
              · rw [pfxR.depSet_exist hxsER] at hwr; exact hDxsR hwr
              · rw [pfxR.depSet_exist hxER, hDxR] at hwr; exact hwr
            set defO := indExtOrFormula [] xr [(starVar x, true), (x, true)]
            have hLAv := hgA.varsInPrefix hLRv
            obtain ⟨pfxN, LN0, x', hgP, hx'FA, hx'E, hUN, hx'D, hiff⟩ := hPad (pfx0 := pfx0)
              (φ := φ₀) (pfx1 := pfxA) (L₁ := defO :: LR) xr (pfx1.deps x) hφ₀ hLAv
              (hext0R.trans hgA.1) hxrE hxrD_sub (hUA.symm ▸ hDx_subU)
            have hx'F : x' ∉ pfxR.allVars := fun h =>
              hx'FA ((Finset.union_subset_union hgA.1.1 hgA.1.2.1) h)
            have hLN0v := (hgA.trans hgP).varsInPrefix hLRv
            have hdef_eq : defO = Proposition.imp Proposition.verum
                (propIff (.atom xr) (.or (.atom (starVar x)) (.or (.atom x) .falsum))) := by
              simp [defO, indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil,
                litToProp_true]
            let Γ := [defO, propIff (.atom x') (.atom xr)]
            have hdef_h : FregeBounded Γ defO 1 40 :=
              (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
                ((propSize_indExtOrFormula_le [] xr _).trans (by simp))
            have hiff_h : FregeBounded Γ (propIff (.atom x') (.atom xr)) 1 40 :=
              (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self)).mono (fun _ h => h)
                le_rfl (by simp [propSize_propIff])
            have hFL : FregeBounded Γ (.imp (.atom (starVar x)) (.atom x'))
                (nOL + 4) (40 * (BOL + 4)) := by
              have h := hOL Γ (.atom xr) (.atom (starVar x)) (.atom x) (.atom x')
              change FregeBounded Γ (.imp (.imp Proposition.verum
                (propIff (.atom xr) (.or (.atom (starVar x)) (.or (.atom x) .falsum))))
                (.imp (propIff (.atom x') (.atom xr))
                  (.imp (.atom (starVar x)) (.atom x')))) _ _ at h
              rw [← hdef_eq] at h
              refine ((h.mp hdef_h).mp hiff_h).mono (fun _ h => h) (by omega) ?_
              simp only [propSize_imp, propSize_propIff, propSize_atom, max_self, one_mul]; omega
            have hFR : FregeBounded Γ (.imp (.atom x) (.atom x'))
                (nOR2 + 4) (40 * (BOR2 + 4)) := by
              have h := hOR2 Γ (.atom xr) (.atom (starVar x)) (.atom x) (.atom x')
              change FregeBounded Γ (.imp (.imp Proposition.verum
                (propIff (.atom xr) (.or (.atom (starVar x)) (.or (.atom x) .falsum))))
                (.imp (propIff (.atom x') (.atom xr)) (.imp (.atom x) (.atom x')))) _ _ at h
              rw [← hdef_eq] at h
              refine ((h.mp hdef_h).mp hiff_h).mono (fun _ h => h) (by omega) ?_
              simp only [propSize_imp, propSize_propIff, propSize_atom, max_self, one_mul]; omega
            have hFN : FregeBounded Γ (.imp (Proposition.neg (.atom (starVar x)))
                (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom x'))))
                (nON + 4) (40 * (BON + 4)) := by
              have h := hON Γ (.atom xr) (.atom (starVar x)) (.atom x) (.atom x')
              change FregeBounded Γ (.imp (.imp Proposition.verum
                (propIff (.atom xr) (.or (.atom (starVar x)) (.or (.atom x) .falsum))))
                (.imp (propIff (.atom x') (.atom xr))
                  (.imp (Proposition.neg (.atom (starVar x)))
                    (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom x')))))) _ _ at h
              rw [← hdef_eq] at h
              refine ((h.mp hdef_h).mp hiff_h).mono (fun _ h => h) (by omega) ?_
              simp only [propSize_imp, propSize_propIff, propSize_atom, propSize_bot, max_self,
                one_mul]; omega
            have hΓ_in : ∀ δ ∈ Γ, δ ∈ LN0 := fun δ hδ => by
              simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
              rcases hδ with rfl | rfl
              · exact hgP.subset List.mem_cons_self
              · exact hiff
            have hΓ_v : ∀ δ ∈ Γ, propVars δ ⊆ pfxN.allVars := fun δ hδ => hLN0v δ (hΓ_in δ hδ)
            have hxsAll : starVar x ∈ pfxN.allVars :=
              Finset.mem_union_right _ ((hgA.1.trans hgP.1).2.1 hxsER)
            have hxAll : x ∈ pfxN.allVars :=
              Finset.mem_union_right _ ((hgA.1.trans hgP.1).2.1 hxER)
            have hx'All : x' ∈ pfxN.allVars := Finset.mem_union_right _ hx'E
            obtain ⟨LN1, hg1, hmL⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
              (pfx1 := pfxN) (L₁ := LN0) hΓ_in hΓ_v
              (fun w hw => by
                simp only [propVars_imp, propVars_atom, Finset.mem_union,
                  Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption) hFL
            obtain ⟨LN2, hg2, hmR⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
              (pfx1 := pfxN) (L₁ := LN1) (fun δ hδ => hg1.subset (hΓ_in δ hδ)) hΓ_v
              (fun w hw => by
                simp only [propVars_imp, propVars_atom, Finset.mem_union,
                  Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption) hFR
            obtain ⟨LN3, hg3, hmN⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
              (pfx1 := pfxN) (L₁ := LN2) (fun δ hδ => hg2.subset (hg1.subset (hΓ_in δ hδ))) hΓ_v
              (fun w hw => by
                simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                  Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
                rcases hw with rfl | rfl | rfl <;> assumption) hFN
            refine ⟨pfxN, LN3, x', ((hgA.trans hgP).trans ((hg1.trans hg2).trans hg3)).mono ?_ ?_,
              hUN.trans (hUA.trans hUR), hx'F, hx'E, hx'D, fun b => ?_⟩
            · have h1 : kPad * ((pfx1.deps x).card + 1) ≤ kPad * (M + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have h2 : 1 + (nOL + 4) + (nOR2 + 4) + (nON + 4) ≤
                  (nOL + nOR2 + nON + 16) * (M + 1) :=
                (by omega : 1 + (nOL + 4) + (nOR2 + 4) + (nON + 4) ≤ nOL + nOR2 + nON + 16).trans
                  (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
              simp only [Nat.add_mul] at *; omega
            · simp only [List.length_nil, List.length_cons]; omega
            · cases b
              · refine ⟨fun h => absurd h hf, fun hnt => absurd ht (by simpa using hnt),
                  fun _ _ => by simpa only [litToProp_false] using hmN⟩
              · refine ⟨fun _ => by simpa only [litToProp_true] using hg3.subset (hg2.subset hmL),
                  fun _ => by simpa only [litToProp_true] using hg3.subset hmR,
                  fun h _ => absurd ht h⟩
        · by_cases hf : (x, false) ∈ L
          · -- Case 3: `(x, true) ∉ L ∧ (x, false) ∈ L` → `x_raw ↔ starVar x ∧ x`, then pad.
            obtain ⟨pfxA, xr, hgA, hxrF, hxrE, hUA, hxrD⟩ := IndExtGrows.addIndExtAndFresh
              (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfxR) (L₁ := LR) [] [(starVar x, true), (x, true)]
              hφ₀ hLRv hext0R (by simp) (fun y hy => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · exact Finset.mem_union_right _ hxsER
                · exact Finset.mem_union_right _ hxER)
            have hxrD_sub : pfxA.deps xr ⊆ pfx1.deps x := by
              rw [hxrD]; intro w hw
              simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
                DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false] at hw
              obtain ⟨r, rfl | rfl, hwr⟩ := hw
              · rw [pfxR.depSet_exist hxsER] at hwr; exact hDxsR hwr
              · rw [pfxR.depSet_exist hxER, hDxR] at hwr; exact hwr
            set defA := indExtAndFormula [] xr [(starVar x, true), (x, true)]
            have hLAv := hgA.varsInPrefix hLRv
            obtain ⟨pfxN, LN0, x', hgP, hx'FA, hx'E, hUN, hx'D, hiff⟩ := hPad (pfx0 := pfx0)
              (φ := φ₀) (pfx1 := pfxA) (L₁ := defA :: LR) xr (pfx1.deps x) hφ₀ hLAv
              (hext0R.trans hgA.1) hxrE hxrD_sub (hUA.symm ▸ hDx_subU)
            have hx'F : x' ∉ pfxR.allVars := fun h =>
              hx'FA ((Finset.union_subset_union hgA.1.1 hgA.1.2.1) h)
            have hLN0v := (hgA.trans hgP).varsInPrefix hLRv
            have hdef_eq : defA = Proposition.imp Proposition.verum
                (propIff (.atom xr) (.and (.atom (starVar x)) (.and (.atom x) Proposition.verum)))
                := by
              simp [defA, indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]
            let Γ := [defA, propIff (.atom x') (.atom xr)]
            have hdef_h : FregeBounded Γ defA 1 40 :=
              (FregeBounded.hyp List.mem_cons_self).mono (fun _ h => h) le_rfl
                ((propSize_indExtAndFormula_le [] xr _).trans (by simp))
            have hiff_h : FregeBounded Γ (propIff (.atom x') (.atom xr)) 1 40 :=
              (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self)).mono (fun _ h => h)
                le_rfl (by simp [propSize_propIff])
            have hFL : FregeBounded Γ
                (.imp (Proposition.neg (.atom (starVar x))) (Proposition.neg (.atom x')))
                (nAL + 4) (40 * (BAL + 4)) := by
              have h := hAL Γ (.atom xr) (.atom (starVar x)) (.atom x) (.atom x')
              change FregeBounded Γ (.imp (.imp Proposition.verum
                (propIff (.atom xr) (.and (.atom (starVar x)) (.and (.atom x) Proposition.verum))))
                (.imp (propIff (.atom x') (.atom xr))
                  (.imp (Proposition.neg (.atom (starVar x))) (Proposition.neg (.atom x')))))
                _ _ at h
              rw [← hdef_eq] at h
              refine ((h.mp hdef_h).mp hiff_h).mono (fun _ h => h) (by omega) ?_
              simp only [propSize_imp, propSize_propIff, propSize_atom, propSize_bot, max_self,
                one_mul]; omega
            have hFR :
                FregeBounded Γ (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom x')))
                (nAR + 4) (40 * (BAR + 4)) := by
              have h := hAR Γ (.atom xr) (.atom (starVar x)) (.atom x) (.atom x')
              change FregeBounded Γ (.imp (.imp Proposition.verum
                (propIff (.atom xr) (.and (.atom (starVar x)) (.and (.atom x) Proposition.verum))))
                (.imp (propIff (.atom x') (.atom xr))
                  (.imp (Proposition.neg (.atom x)) (Proposition.neg (.atom x'))))) _ _ at h
              rw [← hdef_eq] at h
              refine ((h.mp hdef_h).mp hiff_h).mono (fun _ h => h) (by omega) ?_
              simp only [propSize_imp, propSize_propIff, propSize_atom, propSize_bot, max_self,
                one_mul]; omega
            have hFP : FregeBounded Γ (.imp (.atom (starVar x)) (.imp (.atom x) (.atom x')))
                (nAP + 4) (40 * (BAP + 4)) := by
              have h := hAP Γ (.atom xr) (.atom (starVar x)) (.atom x) (.atom x')
              change FregeBounded Γ (.imp (.imp Proposition.verum
                (propIff (.atom xr) (.and (.atom (starVar x)) (.and (.atom x) Proposition.verum))))
                (.imp (propIff (.atom x') (.atom xr))
                  (.imp (.atom (starVar x)) (.imp (.atom x) (.atom x'))))) _ _ at h
              rw [← hdef_eq] at h
              refine ((h.mp hdef_h).mp hiff_h).mono (fun _ h => h) (by omega) ?_
              simp only [propSize_imp, propSize_propIff, propSize_atom, max_self, one_mul]; omega
            have hΓ_in : ∀ δ ∈ Γ, δ ∈ LN0 := fun δ hδ => by
              simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
              rcases hδ with rfl | rfl
              · exact hgP.subset List.mem_cons_self
              · exact hiff
            have hΓ_v : ∀ δ ∈ Γ, propVars δ ⊆ pfxN.allVars := fun δ hδ => hLN0v δ (hΓ_in δ hδ)
            have hxsAll : starVar x ∈ pfxN.allVars :=
              Finset.mem_union_right _ ((hgA.1.trans hgP.1).2.1 hxsER)
            have hxAll : x ∈ pfxN.allVars :=
              Finset.mem_union_right _ ((hgA.1.trans hgP.1).2.1 hxER)
            have hx'All : x' ∈ pfxN.allVars := Finset.mem_union_right _ hx'E
            obtain ⟨LN1, hg1, hmL⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
              (pfx1 := pfxN) (L₁ := LN0) hΓ_in hΓ_v
              (fun w hw => by
                simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                  Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
                rcases hw with rfl | rfl <;> assumption) hFL
            obtain ⟨LN2, hg2, hmR⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
              (pfx1 := pfxN) (L₁ := LN1) (fun δ hδ => hg1.subset (hΓ_in δ hδ)) hΓ_v
              (fun w hw => by
                simp only [propVars_imp, propVars_atom, propVars_bot, Finset.mem_union,
                  Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
                rcases hw with rfl | rfl <;> assumption) hFR
            obtain ⟨LN3, hg3, hmP⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
              (pfx1 := pfxN) (L₁ := LN2) (fun δ hδ => hg2.subset (hg1.subset (hΓ_in δ hδ))) hΓ_v
              (fun w hw => by
                simp only [propVars_imp, propVars_atom, Finset.mem_union,
                  Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> assumption) hFP
            refine ⟨pfxN, LN3, x', ((hgA.trans hgP).trans ((hg1.trans hg2).trans hg3)).mono ?_ ?_,
              hUN.trans (hUA.trans hUR), hx'F, hx'E, hx'D, fun b => ?_⟩
            · have h1 : kPad * ((pfx1.deps x).card + 1) ≤ kPad * (M + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have h2 : 1 + (nAL + 4) + (nAR + 4) + (nAP + 4) ≤
                  (nAL + nAR + nAP + 16) * (M + 1) :=
                (by omega : 1 + (nAL + 4) + (nAR + 4) + (nAP + 4) ≤ nAL + nAR + nAP + 16).trans
                  (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
              simp only [Nat.add_mul] at *; omega
            · simp only [List.length_nil, List.length_cons]; omega
            · cases b
              · refine ⟨fun _ => by simpa only [litToProp_false] using hg3.subset (hg2.subset hmL),
                  fun _ => by simpa only [litToProp_false] using hg3.subset hmR,
                  fun h _ => absurd hf h⟩
              · refine ⟨fun h => absurd h ht, fun hn => ?_, fun _ _ => by
                  simpa only [litToProp_true] using hmP⟩
                exact absurd hf (by simpa [Std.Sat.Literal.negate] using hn)
          · -- Case 0: neither `(x, true)` nor `(x, false)` in `L` → pad `x`.
            obtain ⟨pfxN, LN, x', hg, hUN, hx'F, hx'E, hx'D, himp⟩ :=
              hstep_pad_direct x hxER (hDxR ▸ Finset.Subset.refl _)
            refine ⟨pfxN, LN, x', hg.mono (Nat.mul_le_mul_right _ (by omega)) (by omega), hUN,
              hx'F, hx'E, hx'D, fun b => ⟨fun hb => ?_, fun _ => himp b, fun _ hnb => ?_⟩⟩
            · cases b
              · exact absurd hb hf
              · exact absurd hb ht
            · cases b
              · exact absurd (by simpa [Std.Sat.Literal.negate] using hnb) ht
              · exact absurd (by simpa [Std.Sat.Literal.negate] using hnb) hf
      obtain ⟨pfxN, LN, x', hgN, hUN, hx'FR, hx'E, hx'D, hx'imp⟩ := hone
      have hx'F1 : x' ∉ pfx1.allVars := fun h =>
        hx'FR ((Finset.union_subset_union hext1R.1 hext1R.2.1) h)
      refine ⟨pfxN, LN, Function.update primeVar x x', (hgR.trans hgN).mono
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
          (max_le le_rfl le_rfl), hUN, ?_, ?_, ?_⟩
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp only [Function.update_self]; exact ⟨hx'F1, hx'E, hx'D⟩
        · have hyr : y ∈ rest := (List.mem_cons.1 hy).resolve_left hyx
          obtain ⟨h1, h2, h3⟩ := hrec_var y hyr
          simp only [Function.update_of_ne hyx]
          exact ⟨h1, hgN.1.2.1 h2, (hgN.1.2.2 _ h2).trans h3⟩
      · intro y hy z hz hEq
        by_cases hyx : y = x <;> by_cases hzx : z = x
        · exact hyx.trans hzx.symm
        · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at hEq
          have hzr : z ∈ rest := (List.mem_cons.1 hz).resolve_left hzx
          exact absurd (hEq ▸ Finset.mem_union_right _ (hrec_var z hzr).2.1) hx'FR
        · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at hEq
          have hyr : y ∈ rest := (List.mem_cons.1 hy).resolve_left hyx
          exact absurd (hEq.symm ▸ Finset.mem_union_right _ (hrec_var y hyr).2.1) hx'FR
        · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hEq
          exact hrec_inj y ((List.mem_cons.1 hy).resolve_left hyx) z
            ((List.mem_cons.1 hz).resolve_left hzx) hEq
      · intro y hy b
        by_cases hyx : y = x
        · subst hyx; simp only [Function.update_self]; exact hx'imp b
        · have hyr : y ∈ rest := (List.mem_cons.1 hy).resolve_left hyx
          obtain ⟨h1, h2, h3⟩ := hrec_imp y hyr b
          simp only [Function.update_of_ne hyx]
          exact ⟨fun h => hgN.subset (h1 h), fun h => hgN.subset (h2 h),
            fun h h' => hgN.subset (h3 h h')⟩
  obtain ⟨pfx3, Lp, primeVar, hgP, hU3, hprime_var, hprime_inj, hprime_imp⟩ :=
    halloc_prime S.toList (Finset.nodup_toList S) fun x hx => Finset.mem_toList.1 hx
  have hLpv : VarsInPrefix pfx3 Lp := hgP.varsInPrefix hL₃
  have hall13 : pfx1.allVars ⊆ pfx3.allVars :=
    Finset.union_subset_union (hext12.trans hgP.1).1 (hext12.trans hgP.1).2.1
  let fPrime : ℕ → ℕ := fun v => if v ∈ S then primeVar v else v
  have hfPrime_vars : ∀ (K : Clause ℕ), (∀ r ∈ K, r.1 ∈ pfx1.allVars) →
      propVars (clauseToProp (substClauseVars fPrime K)) ⊆ pfx3.allVars := fun K hKV w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    by_cases hlS : l.1 ∈ S
    · simp only [fPrime, hlS, ↓reduceIte]
      exact Finset.mem_union_right _ (hprime_var l.1 (Finset.mem_toList.2 hlS)).2.1
    · simp only [fPrime, hlS, ↓reduceIte]
      exact hall13 (hKV l hl)
  have hsubst_id : ∀ K : Clause ℕ, substClauseVars id K = K := fun K => by
    simp [substClauseVars_eq_map]
  have hfp := rpath_fixpoint ψ [u :: C] S
  have hneg_neg : ∀ l : Literal ℕ, l.negate.negate = l := fun ⟨v, b⟩ => by cases b <;> rfl
  -- Part B: derive `K'` for every `K ∈ φ`.
  have hderive_K : ∀ (Lcur : List (Proposition ℕ)),
      VarsInPrefix pfx3 Lcur → (∀ δ ∈ Lp, δ ∈ Lcur) →
      ∀ K ∈ φ, ∃ L', IndExtGrows pfx0 φ₀ pfx3 Lcur pfx3 L'
          ((16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 2)
          ((8 * BCW + 8 * BCS + 10 * BRS + 10 * BPA + 64) * M) ∧
        clauseToProp (substClauseVars fPrime K) ∈ L' := by
    intro Lcur hLv hsub K hKφ
    have hKlen : K.length ≤ M := hD_len K hKφ
    have hKV := hφV K hKφ
    have hK_in : clauseToProp K ∈ Lcur := hsub _ (hgP.subset (hφL K hKφ))
    have hK_in_ψ : K ∈ ψ := List.mem_cons_of_mem _ hKφ
    by_cases hbad : ∃ b ∈ K, b.1 ∈ S ∧ b ∉ L ∧ b.negate ∈ L
    · -- Subcase (b): there exists a bad literal `b ∈ K`.
      obtain ⟨b, hbK, hbS, hbnotL, hbnL⟩ := hbad
      have hKχ : K ∈ χ₀ :=
        (hfp.2.2.1 b.negate hbnL K hK_in_ψ (by rw [hneg_neg]; exact hbK)).1
      have hKs_in : clauseToProp (substClauseVars fStar K) ∈ Lcur :=
        hsub _ (hgP.subset (hφs_in K hKφ hKχ))
      let Krest : Clause ℕ := K.filter (· ≠ b)
      have hKrest_len : Krest.length ≤ M := (List.length_filter_le _ _).trans hKlen
      have hKrest_lt : Krest.length + 1 ≤ K.length := by
        have haux : ∀ (xs : Clause ℕ), b ∈ xs → (xs.filter (· ≠ b)).length + 1 ≤ xs.length := by
          intro xs; induction xs with
          | nil => intro h; simp at h
          | cons a rs ih =>
            intro h; simp only [List.filter_cons, List.length_cons]
            rcases List.mem_cons.1 h with rfl | hrs
            · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                decide_not, add_le_add_iff_right]
              exact List.length_filter_le _ _
            · split_ifs
              · simp only [List.length_cons]; have := ih hrs; omega
              · have := List.length_filter_le (· ≠ b) rs; omega
        exact haux K hbK
      have hKrest_good : ∀ q ∈ Krest, q.1 ∈ S → q ∈ L ∧ q.negate ∉ L := by
        intro q hq hqS
        obtain ⟨hqK, hqne⟩ := List.mem_filter.1 hq
        simp only [decide_eq_true_eq] at hqne
        have hqL : q ∈ L :=
          (hfp.2.2.1 b.negate hbnL K hK_in_ψ (by rw [hneg_neg]; exact hbK)).2 q hqK
            (by rw [hneg_neg]; exact hqne) hqS
        have hqnnotL : q.negate ∉ L := fun hqnL =>
          hbnotL ((hfp.2.2.1 q.negate hqnL K hK_in_ψ (by rw [hneg_neg]; exact hqK)).2 b hbK
            (by rw [hneg_neg]; exact hqne.symm) hbS)
        exact ⟨hqL, hqnnotL⟩
      -- 1) From `K ∈ Lcur`: `litToProp b ∨ clauseToProp (substClauseVars fPrime Krest)`.
      have hK_split : FregeBounded Lcur (.or (litToProp b) (clauseToProp Krest))
          (4 * kCW * M ^ 2 + 2) ((4 * BCW + 12) * M) := by
        have hW := hCW Lcur K (b :: Krest) fun r hr => by
          by_cases hrb : r = b
          · subst hrb; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hr, decide_eq_true hrb⟩)
        rw [clauseToProp_cons] at hW
        have hszK : propSize (clauseToProp K) ≤ 4 * M + 1 :=
          (propSize_clauseToProp_le K).trans (by omega)
        have hszKr : propSize (clauseToProp Krest) ≤ 4 * M + 1 :=
          (propSize_clauseToProp_le Krest).trans (by omega)
        have hszb := propSize_litToProp_le b
        refine (hW.mp (FregeBounded.hyp hK_in)).mono (fun _ h => h) ?_ ?_
        · simp only [List.length_cons]
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left kCW (by omega : K.length + 1 ≤ 2 * M))
            (by omega : Krest.length + 1 + 1 ≤ 2 * M)
          have hsq : kCW * (2 * M) * (2 * M) = 4 * kCW * M ^ 2 := by ring
          omega
        · simp only [List.length_cons, propSize_or]
          have h1 : BCW * (K.length + (Krest.length + 1) + 1) ≤ (4 * BCW + 12) * M := by
            calc _ ≤ BCW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = (4 * BCW) * M := by ring
              _ ≤ (4 * BCW + 12) * M := Nat.mul_le_mul_right M (by omega)
          have h12 : 12 * M ≤ (4 * BCW + 12) * M := Nat.mul_le_mul_right M (by omega)
          exact max_le (max_le h1 (by omega)) (by omega)
      have hKrest_id_p : FregeBounded Lcur
          (.imp (clauseToProp Krest) (clauseToProp (substClauseVars fPrime Krest)))
          (2 * kCS * M) (2 * BCS * M) := by
        have h := hCS Lcur Krest id fPrime fun q hq => by
          by_cases hqS : q.1 ∈ S
          · right; simp only [id_eq, fPrime, hqS, ↓reduceIte]
            exact hsub _ ((hprime_imp q.1 (Finset.mem_toList.2 hqS) q.2).2.1
              (hKrest_good q hq hqS).2)
          · left; simp [fPrime, hqS]
        rw [hsubst_id] at h
        refine h.mono (fun _ h => h) ?_ ?_
        · calc kCS * (Krest.length + 1) ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * kCS * M := by ring
        · calc BCS * (Krest.length + 1) ≤ BCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * BCS * M := by ring
      have hb_or_Krest' : FregeBounded Lcur
          (.or (litToProp b) (clauseToProp (substClauseVars fPrime Krest)))
          (4 * kCW * M ^ 2 + 2 * kCS * M + nRS + 5)
          ((4 * BCW + 2 * BCS + 5 * BRS + 24) * M) := by
        have hrs := hRS Lcur (clauseToProp Krest) (clauseToProp (substClauseVars fPrime Krest))
          (litToProp b)
        change FregeBounded Lcur (.imp (.imp (clauseToProp Krest)
            (clauseToProp (substClauseVars fPrime Krest)))
          (.imp (.or (litToProp b) (clauseToProp Krest))
            (.or (litToProp b) (clauseToProp (substClauseVars fPrime Krest))))) _ _ at hrs
        have hszKr : propSize (clauseToProp Krest) ≤ 5 * M :=
          (propSize_clauseToProp_le Krest).trans (by omega)
        have hszKrp : propSize (clauseToProp (substClauseVars fPrime Krest)) ≤ 5 * M := by
          have := propSize_clauseToProp_le (substClauseVars fPrime Krest)
          rw [substClauseVars_length] at this; omega
        have hszb : propSize (litToProp b) ≤ 5 * M := (propSize_litToProp_le b).trans (by omega)
        refine ((hrs.mp hKrest_id_p).mp hK_split).mono (fun _ h => h) (by omega) ?_
        have hB1 : max (propSize (clauseToProp Krest))
            (max (propSize (clauseToProp (substClauseVars fPrime Krest)))
              (propSize (litToProp b))) * BRS ≤ (5 * BRS) * M := by
          calc _ ≤ (5 * M) * BRS := Nat.mul_le_mul_right BRS (by omega)
            _ = (5 * BRS) * M := by ring
        have h24 : 24 * M ≤ (4 * BCW + 2 * BCS + 5 * BRS + 24) * M :=
          Nat.mul_le_mul_right M (by omega)
        simp only [propSize_imp, propSize_or]
        repeat' apply max_le
        all_goals
          first
          | exact hB1.trans (Nat.mul_le_mul_right M (by omega))
          | exact Nat.mul_le_mul_right M (by omega)
          | omega
      -- 2) From `K^* ∈ Lcur`: derive `(fStar b.1, b.2) ∨ substClauseVars fPrime Krest`.
      have hKs_split : FregeBounded Lcur
          (.or (litToProp (fStar b.1, b.2)) (clauseToProp (substClauseVars fStar Krest)))
          (4 * kCW * M ^ 2 + 2) ((4 * BCW + 12) * M) := by
        have hW := hCW Lcur (substClauseVars fStar K)
            ((fStar b.1, b.2) :: substClauseVars fStar Krest) fun r hr => by
          obtain ⟨l, hlK, rfl⟩ := List.mem_map.1 hr
          by_cases hlb : l = b
          · subst hlb; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hlK, decide_eq_true hlb⟩, rfl⟩)
        rw [clauseToProp_cons] at hW
        have hszKs : propSize (clauseToProp (substClauseVars fStar K)) ≤ 4 * M + 1 := by
          have := propSize_clauseToProp_le (substClauseVars fStar K)
          rw [substClauseVars_length] at this; omega
        have hszKrs : propSize (clauseToProp (substClauseVars fStar Krest)) ≤ 4 * M + 1 := by
          have := propSize_clauseToProp_le (substClauseVars fStar Krest)
          rw [substClauseVars_length] at this; omega
        have hszbs := propSize_litToProp_le (fStar b.1, b.2)
        refine (hW.mp (FregeBounded.hyp hKs_in)).mono (fun _ h => h) ?_ ?_
        · simp only [List.length_cons, substClauseVars_length]
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left kCW (by omega : K.length + 1 ≤ 2 * M))
            (by omega : Krest.length + 1 + 1 ≤ 2 * M)
          have hsq : kCW * (2 * M) * (2 * M) = 4 * kCW * M ^ 2 := by ring
          omega
        · simp only [List.length_cons, substClauseVars_length, propSize_or]
          have h1 : BCW * (K.length + (Krest.length + 1) + 1) ≤ (4 * BCW + 12) * M := by
            calc _ ≤ BCW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = (4 * BCW) * M := by ring
              _ ≤ (4 * BCW + 12) * M := Nat.mul_le_mul_right M (by omega)
          have h12 : 12 * M ≤ (4 * BCW + 12) * M := Nat.mul_le_mul_right M (by omega)
          exact max_le (max_le h1 (by omega)) (by omega)
      have hKrest_s_p : FregeBounded Lcur
          (.imp (clauseToProp (substClauseVars fStar Krest))
            (clauseToProp (substClauseVars fPrime Krest)))
          (2 * kCS * M) (2 * BCS * M) := by
        have h := hCS Lcur Krest fStar fPrime fun q hq => by
          by_cases hqS : q.1 ∈ S
          · right; simp only [fStar, fPrime, hqS, ↓reduceIte]
            exact hsub _ ((hprime_imp q.1 (Finset.mem_toList.2 hqS) q.2).1 (hKrest_good q hq hqS).1)
          · left; simp [fStar, fPrime, hqS]
        refine h.mono (fun _ h => h) ?_ ?_
        · calc kCS * (Krest.length + 1) ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * kCS * M := by ring
        · calc BCS * (Krest.length + 1) ≤ BCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * BCS * M := by ring
      have hbs_or_Krest' : FregeBounded Lcur
          (.or (litToProp (fStar b.1, b.2)) (clauseToProp (substClauseVars fPrime Krest)))
          (4 * kCW * M ^ 2 + 2 * kCS * M + nRS + 5)
          ((4 * BCW + 2 * BCS + 5 * BRS + 24) * M) := by
        have hrs := hRS Lcur (clauseToProp (substClauseVars fStar Krest))
          (clauseToProp (substClauseVars fPrime Krest)) (litToProp (fStar b.1, b.2))
        change FregeBounded Lcur (.imp (.imp (clauseToProp (substClauseVars fStar Krest))
            (clauseToProp (substClauseVars fPrime Krest)))
          (.imp (.or (litToProp (fStar b.1, b.2)) (clauseToProp (substClauseVars fStar Krest)))
            (.or (litToProp (fStar b.1, b.2)) (clauseToProp (substClauseVars fPrime Krest)))))
          _ _ at hrs
        have hszKrs : propSize (clauseToProp (substClauseVars fStar Krest)) ≤ 5 * M := by
          have := propSize_clauseToProp_le (substClauseVars fStar Krest)
          rw [substClauseVars_length] at this; omega
        have hszKrp : propSize (clauseToProp (substClauseVars fPrime Krest)) ≤ 5 * M := by
          have := propSize_clauseToProp_le (substClauseVars fPrime Krest)
          rw [substClauseVars_length] at this; omega
        have hszbs : propSize (litToProp (fStar b.1, b.2)) ≤ 5 * M :=
          (propSize_litToProp_le _).trans (by omega)
        refine ((hrs.mp hKrest_s_p).mp hKs_split).mono (fun _ h => h) (by omega) ?_
        have hB1 : max (propSize (clauseToProp (substClauseVars fStar Krest)))
            (max (propSize (clauseToProp (substClauseVars fPrime Krest)))
              (propSize (litToProp (fStar b.1, b.2)))) * BRS ≤ (5 * BRS) * M := by
          calc _ ≤ (5 * M) * BRS := Nat.mul_le_mul_right BRS (by omega)
            _ = (5 * BRS) * M := by ring
        have h24 : 24 * M ≤ (4 * BCW + 2 * BCS + 5 * BRS + 24) * M :=
          Nat.mul_le_mul_right M (by omega)
        simp only [propSize_imp, propSize_or]
        repeat' apply max_le
        all_goals
          first
          | exact hB1.trans (Nat.mul_le_mul_right M (by omega))
          | exact Nat.mul_le_mul_right M (by omega)
          | omega
      -- 3) Combine via `hPA` and weaken back to `substClauseVars fPrime K`.
      have hpair_in : Proposition.imp (litToProp (fStar b.1, b.2))
          (.imp (litToProp b) (litToProp (fPrime b.1, b.2))) ∈ Lcur := by
        simp only [fStar, fPrime, hbS, ↓reduceIte]
        exact hsub _ ((hprime_imp b.1 (Finset.mem_toList.2 hbS) b.2).2.2 hbnotL hbnL)
      have hpa := hPA Lcur (litToProp (fStar b.1, b.2)) (litToProp b)
        (litToProp (fPrime b.1, b.2)) (clauseToProp (substClauseVars fPrime Krest))
      change FregeBounded Lcur
        (.imp (.or (litToProp (fStar b.1, b.2)) (clauseToProp (substClauseVars fPrime Krest)))
          (.imp (.or (litToProp b) (clauseToProp (substClauseVars fPrime Krest)))
            (.imp (.imp (litToProp (fStar b.1, b.2))
                (.imp (litToProp b) (litToProp (fPrime b.1, b.2))))
              (.or (litToProp (fPrime b.1, b.2))
                (clauseToProp (substClauseVars fPrime Krest)))))) _ _ at hpa
      have hcomb := ((hpa.mp hbs_or_Krest').mp hb_or_Krest').mp (FregeBounded.hyp hpair_in)
      have hWfin := hCW Lcur ((fPrime b.1, b.2) :: substClauseVars fPrime Krest)
          (substClauseVars fPrime K) fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact List.mem_map.2 ⟨b, hbK, rfl⟩
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr'
          exact List.mem_map.2 ⟨l, (List.mem_filter.1 hl).1, rfl⟩
      rw [clauseToProp_cons] at hWfin
      have hFB_fin := hWfin.mp hcomb
      obtain ⟨L', hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx3)
        (L₁ := Lcur) (fun _ h => h) hLv (hfPrime_vars K hKV) hFB_fin
      refine ⟨L', hg.mono ?_ ?_, hmem⟩
      · simp only [List.length_cons, substClauseVars_length]
        have h1 : kCW * (Krest.length + 1 + 1) * (K.length + 1) ≤ 4 * kCW * M ^ 2 := by
          calc _ ≤ kCW * (2 * M) * (2 * M) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left kCW (by omega)) (by omega)
            _ = 4 * kCW * M ^ 2 := by ring
        have h2 : 2 * kCS * M ≤ 2 * kCS * M ^ 2 := Nat.mul_le_mul_left _ hM2
        have h3 : 2 * nRS + nPA + 16 ≤ (2 * nRS + nPA + 16) * M ^ 2 :=
          Nat.le_mul_of_pos_right _ (hM1.trans hM2)
        have htot : 4 * kCW * M ^ 2 + 4 * kCW * M ^ 2 + 4 * kCW * M ^ 2 +
            2 * kCS * M ^ 2 + 2 * kCS * M ^ 2 + (2 * nRS + nPA + 16) * M ^ 2 ≤
            (16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 2 := by
          have : 12 * kCW + 4 * kCS + (2 * nRS + nPA + 16) ≤
              16 * kCW + 8 * kCS + 2 * nRS + nPA + 16 := by omega
          calc _ = (12 * kCW + 4 * kCS + (2 * nRS + nPA + 16)) * M ^ 2 := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ this
        omega
      · simp only [List.length_cons, substClauseVars_length, propSize_imp, propSize_or]
        have hszKrp : propSize (clauseToProp (substClauseVars fPrime Krest)) ≤ 5 * M := by
          have := propSize_clauseToProp_le (substClauseVars fPrime Krest)
          rw [substClauseVars_length] at this; omega
        have hszKp : propSize (clauseToProp (substClauseVars fPrime K)) ≤ 5 * M := by
          have := propSize_clauseToProp_le (substClauseVars fPrime K)
          rw [substClauseVars_length] at this; omega
        have hszb := propSize_litToProp_le b
        have hszbs := propSize_litToProp_le (fStar b.1, b.2)
        have hszbp := propSize_litToProp_le (fPrime b.1, b.2)
        have hB1 : BCW * (Krest.length + 1 + K.length + 1) ≤ 8 * BCW * M := by
          calc _ ≤ BCW * (4 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = 4 * BCW * M := by ring
            _ ≤ 8 * BCW * M := Nat.mul_le_mul_right M (by omega)
        have hB2 : max (max (propSize (litToProp (fStar b.1, b.2))) (propSize (litToProp b)))
            (max (propSize (litToProp (fPrime b.1, b.2)))
              (propSize (clauseToProp (substClauseVars fPrime Krest)))) * BPA ≤ (10 * BPA) * M := by
          calc _ ≤ (5 * M) * BPA := Nat.mul_le_mul_right BPA (by omega)
            _ = (5 * BPA) * M := by ring
            _ ≤ (10 * BPA) * M := Nat.mul_le_mul_right M (by omega)
        have h64 : 64 * M ≤ (8 * BCW + 8 * BCS + 10 * BRS + 10 * BPA + 64) * M :=
          Nat.mul_le_mul_right M (by omega)
        repeat' apply max_le
        all_goals
          first
          | exact hB1.trans (Nat.mul_le_mul_right M (by omega))
          | exact hB2.trans (Nat.mul_le_mul_right M (by omega))
          | exact Nat.mul_le_mul_right M (by omega)
          | omega
    · -- Subcase (a): no bad literal in `K`.
      by_cases hhit : ∃ l ∈ K, l.1 ∈ S ∧ l.negate ∈ L
      · -- Subcase (a1): some `l ∈ K` has `l.1 ∈ S ∧ l.negate ∈ L` → `K ∈ χ₀`.
        obtain ⟨l, hlK, hlS, hlnL⟩ := hhit
        have hKχ : K ∈ χ₀ :=
          (hfp.2.2.1 l.negate hlnL K hK_in_ψ (by rw [hneg_neg]; exact hlK)).1
        have hKs_in : clauseToProp (substClauseVars fStar K) ∈ Lcur :=
          hsub _ (hgP.subset (hφs_in K hKφ hKχ))
        have hsub_s_p := hCS Lcur K fStar fPrime fun q hq => by
          by_cases hqS : q.1 ∈ S
          · right; simp only [fStar, fPrime, hqS, ↓reduceIte]
            have hqL : q ∈ L := by
              by_cases hql : q = l
              · subst hql; by_contra hqnot; exact hbad ⟨q, hlK, hlS, hqnot, hlnL⟩
              · exact (hfp.2.2.1 l.negate hlnL K hK_in_ψ (by rw [hneg_neg]; exact hlK)).2 q hq
                  (by rw [hneg_neg]; exact hql) hqS
            exact hsub _ ((hprime_imp q.1 (Finset.mem_toList.2 hqS) q.2).1 hqL)
          · left; simp [fStar, fPrime, hqS]
        have hFB := hsub_s_p.mp (FregeBounded.hyp hKs_in)
        obtain ⟨L', hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx3)
          (L₁ := Lcur) (fun _ h => h) hLv (hfPrime_vars K hKV) hFB
        refine ⟨L', hg.mono ?_ ?_, hmem⟩
        · have h1 : kCS * (K.length + 1) + 1 + 1 ≤ (8 * kCS + 16) * M ^ 2 := by
            have ha : kCS * (K.length + 1) ≤ 8 * kCS * M ^ 2 := by
              calc _ ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 * kCS * M := by ring
                _ ≤ 8 * kCS * M ^ 2 := Nat.mul_le_mul (by omega) hM2
            have hb : 2 ≤ 16 * M ^ 2 := by have := hM1.trans hM2; omega
            rw [Nat.add_mul]; omega
          have h2 : (8 * kCS + 16) * M ^ 2 ≤ (16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
          exact h1.trans h2
        · have hszKs : propSize (clauseToProp (substClauseVars fStar K)) ≤ 5 * M := by
            have := propSize_clauseToProp_le (substClauseVars fStar K)
            rw [substClauseVars_length] at this; omega
          have hszKp : propSize (clauseToProp (substClauseVars fPrime K)) ≤ 5 * M := by
            have := propSize_clauseToProp_le (substClauseVars fPrime K)
            rw [substClauseVars_length] at this; omega
          have hB1 : BCS * (K.length + 1) ≤ (8 * BCS) * M := by
            calc _ ≤ BCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * BCS * M := by ring
              _ ≤ 8 * BCS * M := Nat.mul_le_mul_right M (by omega)
          have h64 : 64 * M ≤ (8 * BCW + 8 * BCS + 10 * BRS + 10 * BPA + 64) * M :=
            Nat.mul_le_mul_right M (by omega)
          exact max_le (max_le (hB1.trans (Nat.mul_le_mul_right M (by omega))) (by omega))
            (by omega)
      · -- Subcase (a2): no `l ∈ K` has `l.1 ∈ S ∧ l.negate ∈ L` → substitute directly from `K`.
        have hsub_id_p := hCS Lcur K id fPrime fun q hq => by
          by_cases hqS : q.1 ∈ S
          · right; simp only [id_eq, fPrime, hqS, ↓reduceIte]
            exact hsub _ ((hprime_imp q.1 (Finset.mem_toList.2 hqS) q.2).2.1
              fun hqn => hhit ⟨q, hq, hqS, hqn⟩)
          · left; simp [fPrime, hqS]
        rw [hsubst_id] at hsub_id_p
        have hFB := hsub_id_p.mp (FregeBounded.hyp hK_in)
        obtain ⟨L', hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx3)
          (L₁ := Lcur) (fun _ h => h) hLv (hfPrime_vars K hKV) hFB
        refine ⟨L', hg.mono ?_ ?_, hmem⟩
        · have h1 : kCS * (K.length + 1) + 1 + 1 ≤ (8 * kCS + 16) * M ^ 2 := by
            have ha : kCS * (K.length + 1) ≤ 8 * kCS * M ^ 2 := by
              calc _ ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 * kCS * M := by ring
                _ ≤ 8 * kCS * M ^ 2 := Nat.mul_le_mul (by omega) hM2
            have hb : 2 ≤ 16 * M ^ 2 := by have := hM1.trans hM2; omega
            rw [Nat.add_mul]; omega
          have h2 : (8 * kCS + 16) * M ^ 2 ≤ (16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
          exact h1.trans h2
        · have hszK : propSize (clauseToProp K) ≤ 5 * M :=
            (propSize_clauseToProp_le K).trans (by omega)
          have hszKp : propSize (clauseToProp (substClauseVars fPrime K)) ≤ 5 * M := by
            have := propSize_clauseToProp_le (substClauseVars fPrime K)
            rw [substClauseVars_length] at this; omega
          have hB1 : BCS * (K.length + 1) ≤ (8 * BCS) * M := by
            calc _ ≤ BCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * BCS * M := by ring
              _ ≤ 8 * BCS * M := Nat.mul_le_mul_right M (by omega)
          have h64 : 64 * M ≤ (8 * BCW + 8 * BCS + 10 * BRS + 10 * BPA + 64) * M :=
            Nat.mul_le_mul_right M (by omega)
          exact max_le (max_le (hB1.trans (Nat.mul_le_mul_right M (by omega))) (by omega))
            (by omega)
  -- Fold `hderive_K` over `φ`.
  have hfold_K : ∀ (xs : List (Clause ℕ)), (∀ K ∈ xs, K ∈ φ) →
      ∃ Lφ, IndExtGrows pfx0 φ₀ pfx3 Lp pfx3 Lφ
          (xs.length * ((16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 2))
          ((8 * BCW + 8 * BCS + 10 * BRS + 10 * BPA + 64) * M) ∧
        ∀ K ∈ xs, clauseToProp (substClauseVars fPrime K) ∈ Lφ := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨Lp, IndExtGrows.refl.mono (by simp) (by omega), fun _ h => absurd h List.not_mem_nil⟩
    | cons K rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmemr⟩ := ih fun E hE => hxs E (List.mem_cons_of_mem _ hE)
      obtain ⟨LK, hgK, hKin⟩ := hderive_K Lr (hgr.varsInPrefix hLpv) hgr.subset K
        (hxs K List.mem_cons_self)
      refine ⟨LK, (hgr.trans hgK).mono
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
        (max_le le_rfl le_rfl), fun E hE => ?_⟩
      rcases List.mem_cons.1 hE with rfl | hE'
      · exact hKin
      · exact hgK.subset (hmemr E hE')
  obtain ⟨Lφ, hgφ, hφ_prime⟩ := hfold_K φ (fun _ h => h)
  -- Part C: derive `C'` from `C^*`.
  have hC_s_p := hCS Lφ C fStar fPrime fun q hq => by
    by_cases hqS : q.1 ∈ S
    · right; simp only [fStar, fPrime, hqS, ↓reduceIte]
      have hqL : q ∈ L := hfp.2.1 (u :: C) List.mem_cons_self q (List.mem_cons_of_mem _ hq) hqS
      exact hgφ.subset ((hprime_imp q.1 (Finset.mem_toList.2 hqS) q.2).1 hqL)
    · left; simp [fStar, fPrime, hqS]
  have hFB_C := hC_s_p.mp (FregeBounded.hyp (hgφ.subset (hgP.subset hCs_in)))
  obtain ⟨L₄, hgC, hC_prime⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx3)
    (L₁ := Lφ) (fun _ h => h) (hgφ.varsInPrefix hLpv) (hfPrime_vars C hCV) hFB_C
  refine ⟨pfx3, L₄, primeVar, ((hgP.trans hgφ).trans hgC).mono ?_ ?_, hU3,
    fun x hx => hprime_var x (Finset.mem_toList.2 hx),
    fun x hx y hy => hprime_inj x (Finset.mem_toList.2 hx) y (Finset.mem_toList.2 hy),
    hC_prime, fun K hK => hgC.subset (hφ_prime K hK)⟩
  · have h1 : S.toList.length *
        ((kPad + nMP + nMN + nOL + nOR2 + nON + nAL + nAR + nAP + 16) * (M + 1)) ≤
        (2 * (kPad + nMP + nMN + nOL + nOR2 + nON + nAL + nAR + nAP + 16)) * M ^ 3 := by
      calc _ ≤ M * ((kPad + nMP + nMN + nOL + nOR2 + nON + nAL + nAR + nAP + 16) * (2 * M)) :=
            Nat.mul_le_mul hS_len (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * (kPad + nMP + nMN + nOL + nOR2 + nON + nAL + nAR + nAP + 16)) * M ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hM3
    have h2 : φ.length * ((16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 2) ≤
        (16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 3 := by
      calc _ ≤ M * ((16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 2) :=
            Nat.mul_le_mul_right _ hφ_len
        _ = (16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) * M ^ 3 := by ring
    have h3 : kCS * (C.length + 1) + 1 + 1 ≤ (2 * kCS + 4) * M ^ 3 := by
      have ha : kCS * (C.length + 1) ≤ 2 * kCS * M ^ 3 := by
        calc _ ≤ kCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * kCS * M := by ring
          _ ≤ 2 * kCS * M ^ 3 := Nat.mul_le_mul_left _ (hM2.trans hM3)
      have hb : 2 ≤ 4 * M ^ 3 := by have := hM1.trans (hM2.trans hM3); omega
      simp only [Nat.add_mul]; omega
    have hsum : 2 * (kPad + nMP + nMN + nOL + nOR2 + nON + nAL + nAR + nAP + 16) +
        (16 * kCW + 8 * kCS + 2 * nRS + nPA + 16) + (2 * kCS + 4) ≤ k0 := by dsimp only [k0]; omega
    have htot := Nat.mul_le_mul_right (M ^ 3) hsum
    rw [Nat.add_mul, Nat.add_mul] at htot
    omega
  · have hszCs : propSize (clauseToProp (substClauseVars fStar C)) ≤ 5 * M := by
      have := propSize_clauseToProp_le (substClauseVars fStar C)
      rw [substClauseVars_length] at this; omega
    have hszCp : propSize (clauseToProp (substClauseVars fPrime C)) ≤ 5 * M := by
      have := propSize_clauseToProp_le (substClauseVars fPrime C)
      rw [substClauseVars_length] at this; omega
    have hB1 : 64 * (BPad + BMP + BMN + BOL + BOR2 + BON + BAL + BAR + BAP + 16) ≤ B0 * M :=
      (by dsimp only [B0]; omega : _ ≤ B0).trans (Nat.le_mul_of_pos_right _ hM1)
    have hB2 : BCS * (C.length + 1) ≤ B0 * M := by
      calc _ ≤ BCS * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * BCS) * M := by ring
        _ ≤ B0 * M := Nat.mul_le_mul_right M (by dsimp only [B0]; omega)
    have h64 : 64 * M ≤ B0 * M := Nat.mul_le_mul_right M (by dsimp only [B0]; omega)
    repeat' apply max_le
    all_goals
      first
      | exact hB1
      | exact hB2
      | exact Nat.mul_le_mul_right M (by dsimp only [B0]; omega)
      | omega

/-! ### 3. Lemma 6 (`lem:mixedred`, `mainlncs.tex:1234`) -/

/-- **Lemma 6 (active-set form, `mainlncs.tex:1234`)**: for any DQBF prefix `pfx1`, active
existential subset `Eact ⊆ pfx1.existVars` containing all existential variables of `φ` and `C` with
`(pfx1.deps x).card ≤ Ubound`, clause `u :: C` (`u` universal, `u.negate ∉ C`), and matrix `φ`
satisfying `φ ∧ ¬C ∧ ¬O_D ⊢₁ ⊥` for every `D ∈ φ ∩ rpathC ((u :: C) :: φ) [u :: C] S` with
`u.negate ∈ D`, `IndExtFrege + ∀red` extends `pfx1` with fresh pairwise-distinct variables
`primeVar x` (`primeVar x ∉ pfx1.allVars`, exact `pfx3.deps (primeVar x) = pfx1.deps x`) for all
`x ∈ S = depExistVarsIn pfx1 Eact u.1` and derives `(φ ∧ C)'` in `O(M^4)` steps and `O(M^2)` max
formula size, where `M = cnfSize φ + C.length + Eact.card + Ubound + 1`. -/
theorem lem_mixedred_active :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {u : Literal ℕ} (Eact : Finset ℕ) (Ubound : ℕ),
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      Eact ⊆ pfx1.existVars →
      (∀ x ∈ Eact, (pfx1.deps x).card ≤ Ubound) →
      u.1 ∈ pfx1.univVars →
      u.negate ∉ C →
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      clauseToProp (u :: C) ∈ L₁ →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ r ∈ C, r.1 ∈ pfx1.allVars) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      (∀ r ∈ C, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      let S := depExistVarsIn pfx1 Eact u.1
      let ψ := (u :: C) :: φ
      let χ₀ := rpathC ψ [u :: C] S
      let M := cnfSize φ + C.length + Eact.card + Ubound + 1
      (∀ D ∈ χ₀, D ∈ φ → u.negate ∈ D →
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFUnivIn pfx1 Eact u D).map (fun r => [r.negate]) ++ φ)) →
      ∃ (pfx3 : DQBFPrefix ℕ) (L₄ : List (Proposition ℕ)) (primeVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx3 L₄ (k * M ^ 4) (B * M ^ 2) ∧
        pfx3.univVars = pfx1.univVars ∧
        (∀ x ∈ S, primeVar x ∉ pfx1.allVars ∧ primeVar x ∈ pfx3.existVars ∧
          pfx3.deps (primeVar x) = pfx1.deps x) ∧
        (∀ x ∈ S, ∀ y ∈ S, primeVar x = primeVar y → x = y) ∧
        let fPrime := fun v => if v ∈ S then primeVar v else v
        clauseToProp (substClauseVars fPrime C) ∈ L₄ ∧
        ∀ K ∈ φ, clauseToProp (substClauseVars fPrime K) ∈ L₄ := by
  obtain ⟨kA, BA, hA⟩ := mixedred_alloc_star
  obtain ⟨kD, BD, hD⟩ := mixedred_derive_star
  obtain ⟨kF, BF, hF⟩ := mixedred_finalize_prime
  refine ⟨kA + kD + kF + 4, BA + BD + BF + 4,
    fun {pfx0 pfx1 φ₀ L₁ φ C u} Eact Ubound hφ₀ hL₁ hext0 hEact hUbound huU hC_no_neg hφL hCuL
      hφV hCV hφE hCE => ?_⟩
  intro S ψ χ₀ M hUP
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hM4 : M ^ 3 ≤ M ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 3) hM1
  obtain ⟨pfx2, L₂, nuVar, uVar, starVar, oVar, noO, cond, hgA, hU2, _, _,
    hS_all, hDs_all, hnoO_def, hcond_u, hcond_nO, hu_nO_cond⟩ :=
    hA (φ := φ) (C := C) (u := u) Eact Ubound hφ₀ hL₁ hext0 hEact huU
  obtain ⟨L₃, hgD, hCs_in, hφs_in⟩ :=
    hD Eact Ubound nuVar uVar starVar oVar noO cond (hgA.varsInPrefix hL₁) hgA.1 hEact
      huU hC_no_neg (fun D hD => hgA.subset (hφL D hD)) (hgA.subset hCuL) hφV hCV hφE hCE
      hS_all hDs_all hnoO_def hcond_u hcond_nO hu_nO_cond
      (fun D hD => by
        obtain ⟨hDφ, hcond⟩ := List.mem_filter.1 hD
        simp only [decide_eq_true_eq] at hcond
        exact hUP D hcond.1 hDφ hcond.2)
  obtain ⟨pfx3, L₄, primeVar, hgF, hU3, hprime_var, hprime_inj, hC_prime, hφ_prime⟩ :=
    hF Eact Ubound starVar hφ₀ ((hgA.trans hgD).varsInPrefix hL₁) (hext0.trans hgA.1) hgA.1 hU2
      hEact hUbound (fun D hD => hgD.subset (hgA.subset (hφL D hD))) hφV hCV
      (fun x hx => ⟨(hS_all x hx).2.2.1, (hS_all x hx).2.2.2.2.2.1⟩) hCs_in hφs_in
  refine ⟨pfx3, L₄, primeVar, ((hgA.trans hgD).trans hgF).mono ?_ ?_, hU3, hprime_var, hprime_inj,
    hC_prime, hφ_prime⟩
  · have h1 : kA * M ≤ kA * M ^ 4 :=
      Nat.mul_le_mul_left _ (hM2.trans (hM3.trans hM4))
    have h2 : kF * M ^ 3 ≤ kF * M ^ 4 := Nat.mul_le_mul_left _ hM4
    dsimp only [M] at h1 h2 ⊢
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  · have h1 : BA * M ≤ BA * M ^ 2 := Nat.mul_le_mul_left _ hM2
    have h2 : BF * M ≤ BF * M ^ 2 := Nat.mul_le_mul_left _ hM2
    refine max_le (max_le (h1.trans (Nat.mul_le_mul_right _ (by omega)))
      (Nat.mul_le_mul_right _ (by omega))) (h2.trans (Nat.mul_le_mul_right _ (by omega)))

/-- **Lemma 6 (`lem:mixedred`, `mainlncs.tex:1234`)**: full-prefix form of the DQBF mixed
universal-reduction rule combining `QRATU` and `EUR` (`Eact := pfx1.existVars`,
`Ubound := pfx1.univVars.card`). -/
theorem lem_mixedred :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ L₁ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {u : Literal ℕ},
      VarsInPrefix pfx0 φ₀ →
      VarsInPrefix pfx1 L₁ →
      pfx0.Extends pfx1 →
      u.1 ∈ pfx1.univVars →
      u.negate ∉ C →
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      clauseToProp (u :: C) ∈ L₁ →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ r ∈ C, r.1 ∈ pfx1.allVars) →
      let S := depExistVars pfx1 u.1
      let ψ := (u :: C) :: φ
      let χ₀ := rpathC ψ [u :: C] S
      let M := cnfSize φ + C.length + pfx1.existVars.card + pfx1.univVars.card + 1
      (∀ D ∈ χ₀, D ∈ φ → u.negate ∈ D →
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFUniv pfx1 u D).map (fun r => [r.negate]) ++ φ)) →
      ∃ (pfx3 : DQBFPrefix ℕ) (L₄ : List (Proposition ℕ)) (primeVar : ℕ → ℕ),
        IndExtGrows pfx0 φ₀ pfx1 L₁ pfx3 L₄ (k * M ^ 4) (B * M ^ 2) ∧
        pfx3.univVars = pfx1.univVars ∧
        (∀ x ∈ S, primeVar x ∉ pfx1.allVars ∧ primeVar x ∈ pfx3.existVars ∧
          pfx3.deps (primeVar x) = pfx1.deps x) ∧
        (∀ x ∈ S, ∀ y ∈ S, primeVar x = primeVar y → x = y) ∧
        let fPrime := fun v => if v ∈ S then primeVar v else v
        clauseToProp (substClauseVars fPrime C) ∈ L₄ ∧
        ∀ K ∈ φ, clauseToProp (substClauseVars fPrime K) ∈ L₄ := by
  obtain ⟨k, B, h⟩ := lem_mixedred_active
  refine ⟨k, B, fun {pfx0 pfx1 φ₀ L₁ φ C u} hφ₀ hL₁ hext0 huU hC_no_neg hφL hCuL hφV hCV => ?_⟩
  exact h pfx1.existVars pfx1.univVars.card hφ₀ hL₁ hext0 (Finset.Subset.refl _)
    (fun x _ => Finset.card_le_card (pfx1.deps_subset x)) huU hC_no_neg hφL hCuL hφV hCV
    (fun _ _ _ _ hE => hE) (fun _ _ hE => hE)

end Papers.arxiv_2505_20069
