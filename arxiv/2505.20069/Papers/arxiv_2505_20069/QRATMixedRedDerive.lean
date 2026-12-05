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

public import Papers.arxiv_2505_20069.QRATMixedRedSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Deriving `K^*` and `C^*` for Lemma 6 (`lem:mixedred`, `mainlncs.tex:1268–1375`)

This module proves Step 2 of **Lemma 6** (`mixedred_derive_star`): given the extension-variable
allocations `x^{¬u}`, `x^u`, `o_D`, `noO`, `cond`, and `x^*` from `mixedred_alloc_star`,
`IndExtFrege + ∀red` derives `clauseToProp (substClauseVars fStar K)` for every `K ∈ φ ∩ χ₀`
(splitting into the four clause types) and `clauseToProp (substClauseVars fStar C)`.

## Main results

- `Papers.arxiv_2505_20069.mixedred_derive_star`: Step 2 of **Lemma 6 (`mainlncs.tex:1268`)**.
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

/-- From `litToProp (u, !b) → clauseToProp D` (where `(u, !b) ∉ D` and no existential variable in
`D` depends on `u`), derive `clauseToProp D` via `∀red` in `O(M^2)` steps and `O(M)` size. -/
theorem mixedred_reduce_u_from_imp :
    ∃ k B : ℕ, ∀ {pfx0 pfx2 : DQBFPrefix ℕ} {φ₀ L : List (Proposition ℕ)}
      {u : ℕ} {b : Bool} {D : Clause ℕ} {nF BF M : ℕ},
      VarsInPrefix pfx2 L →
      u ∈ pfx2.univVars →
      1 ≤ M →
      FregeBounded L (.imp (litToProp (u, !b)) (clauseToProp D)) nF BF →
      (u, !b) ∉ D →
      (∀ r ∈ D, r.1 ∈ pfx2.allVars) →
      (∀ r ∈ D, r.1 ∈ pfx2.existVars → u ∉ pfx2.deps r.1) →
      D.length ≤ M →
      ∃ L', IndExtGrows pfx0 φ₀ pfx2 L pfx2 L' (nF + k * M ^ 2) (max BF (B * M)) ∧
        clauseToProp D ∈ L' := by
  obtain ⟨kRed, BRed, hRed⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨nNO, BNO, hNO⟩ := frege_taut2 _ sch_neg_imp_to_or
  obtain ⟨nPO, BPO, hPO⟩ := frege_taut2 _ sch_pos_imp_to_or
  refine ⟨nNO + nPO + 3 * kRed + 4 * kCW + 12, 5 * BNO + 5 * BPO + 3 * BRed + 3 * BCW + 24,
    fun {pfx0 pfx2 φ₀ L u b D nF BF M} hLv huU2 hM1 hFB hno hDall hDnd hDlen => ?_⟩
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hszD : propSize (clauseToProp D) ≤ 4 * M + 1 :=
    (propSize_clauseToProp_le D).trans (by omega)
  have hDvars : propVars (clauseToProp D) ⊆ pfx2.allVars := fun w hw => by
    obtain ⟨r, hr, rfl⟩ :=
      List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset D hw))
    exact hDall r hr
  have huAll2 : u ∈ pfx2.allVars := Finset.mem_union_left _ huU2
  have hCuD_FB : FregeBounded L (clauseToProp ((u, b) :: D))
      (nF + nNO + nPO + 2) (max BF ((5 * BNO + 5 * BPO + 16) * M)) := by
    rw [clauseToProp_cons]
    cases b with
    | false =>
      simp only [Bool.not_false, litToProp_true] at hFB
      rw [litToProp_false]
      have hs := hPO L (.atom u) (clauseToProp D)
      change FregeBounded L (.imp (.imp (.atom u) (clauseToProp D))
        (.or (Proposition.neg (.atom u)) (clauseToProp D))) _ _ at hs
      refine (hs.mp hFB).mono (fun _ h => h) (by omega) ?_
      have h1 : max (propSize (.atom u)) (propSize (clauseToProp D)) * BPO ≤
          (5 * BNO + 5 * BPO + 16) * M := by
        calc _ ≤ (5 * M) * BPO := Nat.mul_le_mul_right BPO (by simp only [propSize_atom]; omega)
          _ = (5 * BPO) * M := by ring
          _ ≤ _ := Nat.mul_le_mul_right M (by omega)
      have h2 : propSize (.or (Proposition.neg (.atom u)) (clauseToProp D)) ≤
          (5 * BNO + 5 * BPO + 16) * M := by
        simp only [propSize_or, propSize_imp, propSize_atom, propSize_bot]
        exact (by omega : 1 + 1 + 1 + propSize (clauseToProp D) + 1 ≤ 16 * M).trans
          (Nat.mul_le_mul_right M (by omega))
      exact max_le (max_le (le_trans h1 (le_max_right _ _)) (le_max_left _ _))
        (le_trans h2 (le_max_right _ _))
    | true =>
      simp only [Bool.not_true, litToProp_false] at hFB
      rw [litToProp_true]
      have hs := hNO L (.atom u) (clauseToProp D)
      change FregeBounded L (.imp (.imp (Proposition.neg (.atom u)) (clauseToProp D))
        (.or (.atom u) (clauseToProp D))) _ _ at hs
      refine (hs.mp hFB).mono (fun _ h => h) (by omega) ?_
      have h1 : max (propSize (.atom u)) (propSize (clauseToProp D)) * BNO ≤
          (5 * BNO + 5 * BPO + 16) * M := by
        calc _ ≤ (5 * M) * BNO := Nat.mul_le_mul_right BNO (by simp only [propSize_atom]; omega)
          _ = (5 * BNO) * M := by ring
          _ ≤ _ := Nat.mul_le_mul_right M (by omega)
      have h2 : propSize (.or (.atom u) (clauseToProp D)) ≤
          (5 * BNO + 5 * BPO + 16) * M := by
        simp only [propSize_or, propSize_atom]
        exact (by omega : 1 + propSize (clauseToProp D) + 1 ≤ 16 * M).trans
          (Nat.mul_le_mul_right M (by omega))
      exact max_le (max_le (le_trans h1 (le_max_right _ _)) (le_max_left _ _))
        (le_trans h2 (le_max_right _ _))
  have hCuD_vars : propVars (clauseToProp ((u, b) :: D)) ⊆ pfx2.allVars := fun w hw => by
    obtain ⟨r, hr, rfl⟩ :=
      List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
    rcases List.mem_cons.1 hr with rfl | hrD
    · exact huAll2
    · exact hDall r hrD
  obtain ⟨La, hga, hCuD_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfx2) (L₁ := L) (fun _ h => h) hLv hCuD_vars hCuD_FB
  have hno_cons : (u, !b) ∉ (u, b) :: D := fun h => by
    rcases List.mem_cons.1 h with heq | hD
    · cases b <;> simp at heq
    · exact hno hD
  obtain ⟨Lb, hgb, hfilt_in⟩ := hRed (pfx0 := pfx0) (φ := φ₀) (pfx1 := pfx2) (L₁ := La)
    ((u, b) :: D) u b hCuD_in huU2 hno_cons
    (fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hrD
      · exact huAll2
      · exact hDall r hrD)
    (fun r hr hrE => by
      rcases List.mem_cons.1 hr with rfl | hrD
      · exact absurd hrE (Finset.disjoint_left.1 pfx2.disjoint huU2)
      · exact hDnd r hrD hrE)
  set Df := ((u, b) :: D).filter (· ≠ (u, b))
  have hDf_eq : Df = D.filter (· ≠ (u, b)) := by simp [Df]
  have hDf_len : Df.length ≤ M := by rw [hDf_eq]; exact (List.length_filter_le _ _).trans hDlen
  have hDf_sub : Df ⊆ D := fun r hr => by rw [hDf_eq] at hr; exact (List.mem_filter.1 hr).1
  have hW := (hCW [clauseToProp Df] Df D hDf_sub).mp (FregeBounded.hyp List.mem_cons_self)
  have hDf_vars : propVars (clauseToProp Df) ⊆ pfx2.allVars := fun w hw => by
    obtain ⟨r, hr, rfl⟩ :=
      List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
    exact hDall r (hDf_sub hr)
  obtain ⟨Lc, hgc, hD_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
    (pfx1 := pfx2) (L₁ := Lb)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hfilt_in)
    (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hDf_vars)
    hDvars hW
  refine ⟨Lc, ((hga.trans hgb).trans hgc).mono ?_ ?_, hD_in⟩
  · simp only [List.length_cons]
    have h1 : kRed * (D.length + 1 + 1) ≤ 3 * kRed * M ^ 2 := by
      calc _ ≤ kRed * (3 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * kRed * M := by ring
        _ ≤ 3 * kRed * M ^ 2 := Nat.mul_le_mul_left _ hM2
    have h2 : kCW * (Df.length + 1) * (D.length + 1) ≤ 4 * kCW * M ^ 2 := by
      calc _ ≤ kCW * (2 * M) * (2 * M) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        _ = 4 * kCW * M ^ 2 := by ring
    have h3 : nNO + nPO + 12 ≤ (nNO + nPO + 12) * M ^ 2 :=
      Nat.le_mul_of_pos_right _ (hM1.trans hM2)
    simp only [Nat.add_mul] at *; omega
  · simp only [List.length_cons]
    have hszDf : propSize (clauseToProp Df) ≤ 4 * M + 1 :=
      (propSize_clauseToProp_le Df).trans (by omega)
    have hR1 : BRed * (D.length + 1 + 1) ≤
        (5 * BNO + 5 * BPO + 3 * BRed + 3 * BCW + 24) * M := by
      calc _ ≤ BRed * (3 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (3 * BRed) * M := by ring
        _ ≤ _ := Nat.mul_le_mul_right M (by omega)
    have hR2 : BCW * (Df.length + D.length + 1) ≤
        (5 * BNO + 5 * BPO + 3 * BRed + 3 * BCW + 24) * M := by
      calc _ ≤ BCW * (3 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (3 * BCW) * M := by ring
        _ ≤ _ := Nat.mul_le_mul_right M (by omega)
    have h24 : 24 * M ≤ (5 * BNO + 5 * BPO + 3 * BRed + 3 * BCW + 24) * M :=
      Nat.mul_le_mul_right M (by omega)
    refine max_le (max_le (max_le (le_max_left _ _)
      ((Nat.mul_le_mul_right M (by omega)).trans (le_max_right _ _)))
      (hR1.trans (le_max_right _ _))) ?_
    refine max_le (max_le (hR2.trans (le_max_right _ _)) ?_) ?_
    · exact (by omega : propSize (clauseToProp Df) ≤ 24 * M).trans (h24.trans (le_max_right _ _))
    · exact (by omega : propSize (clauseToProp D) ≤ 24 * M).trans (h24.trans (le_max_right _ _))

/-- Helper: derive `litToProp l → clauseToProp D` in `O(M)` steps when `l ∈ D`, `D.length ≤ M`. -/
private theorem mixedred_lit_imp_cl :
    ∃ k B : ℕ, ∀ (Γ : List (Proposition ℕ)) (l : Literal ℕ) (D : Clause ℕ) (M : ℕ),
      1 ≤ M → l ∈ D → D.length ≤ M →
      FregeBounded Γ (.imp (litToProp l) (clauseToProp D)) (k * M) (B * M) := by
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨nLS, BLS, hLS⟩ := frege_taut1 _ sch_lit_to_single_cl
  obtain ⟨nTr, BTr, hTr⟩ := frege_taut3 _ sch_imp_trans_d
  refine ⟨4 * kCW + nLS + nTr + 4, 4 * BCW + 3 * BLS + 6 * BTr + 24,
    fun Γ l D M hM1 hlD hDlen => ?_⟩
  have h1 := hLS Γ (litToProp l)
  change FregeBounded Γ (.imp (litToProp l) (.or (litToProp l) .falsum)) _ _ at h1
  rw [← clauseToProp_nil, ← clauseToProp_cons] at h1
  have h2 := hCW Γ [l] D (fun r hr => by rw [List.mem_singleton.1 hr]; exact hlD)
  have htr := hTr Γ (litToProp l) (clauseToProp [l]) (clauseToProp D)
  change FregeBounded Γ (.imp (.imp (litToProp l) (clauseToProp [l]))
    (.imp (.imp (clauseToProp [l]) (clauseToProp D)) (.imp (litToProp l) (clauseToProp D))))
    _ _ at htr
  have hszl := propSize_litToProp_le l
  have hsz1 : propSize (clauseToProp [l]) ≤ 5 := (propSize_clauseToProp_le [l]).trans (by simp)
  have hszD : propSize (clauseToProp D) ≤ 4 * M + 1 :=
    (propSize_clauseToProp_le D).trans (by omega)
  refine ((htr.mp h1).mp h2).mono (fun _ h => h) ?_ ?_
  · simp only [List.length_singleton, Nat.reduceAdd]
    have h1a : kCW * 2 * (D.length + 1) ≤ 4 * kCW * M := by
      calc _ ≤ kCW * 2 * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * kCW * M := by ring
    have h1b : nLS + nTr + 4 ≤ (nLS + nTr + 4) * M := Nat.le_mul_of_pos_right _ hM1
    simp only [Nat.add_mul] at *; omega
  · simp only [List.length_singleton, propSize_imp]
    have hB1 : max (propSize (litToProp l))
        (max (propSize (clauseToProp [l])) (propSize (clauseToProp D))) * BTr ≤
        6 * BTr * M := by
      calc _ ≤ (6 * M) * BTr := Nat.mul_le_mul_right BTr (by omega)
        _ = 6 * BTr * M := by ring
    have hB2 : propSize (litToProp l) * BLS ≤ 3 * BLS * M := by
      calc _ ≤ (3 * M) * BLS := Nat.mul_le_mul_right BLS (by omega)
        _ = 3 * BLS * M := by ring
    have hB3 : BCW * (1 + D.length + 1) ≤ 4 * BCW * M := by
      calc _ ≤ BCW * (4 * M) := Nat.mul_le_mul_left BCW (by omega)
        _ = 4 * BCW * M := by ring
    have hB4 : 24 * M ≤ (4 * BCW + 3 * BLS + 6 * BTr + 24) * M :=
      Nat.mul_le_mul_right M (by omega)
    repeat' apply max_le
    all_goals
      first
      | exact hB1.trans (Nat.mul_le_mul_right M (by omega))
      | exact hB2.trans (Nat.mul_le_mul_right M (by omega))
      | exact hB3.trans (Nat.mul_le_mul_right M (by omega))
      | omega

/-- Helper: apply `A ∈ L` to `P → (A → B)` to derive `P → B`. -/
private theorem mixedred_apply_2nd :
    ∃ n B : ℕ, ∀ (L : List (Proposition ℕ)) (A P B' : Proposition ℕ) (nF BF M : ℕ),
      1 ≤ M → A ∈ L → FregeBounded L (.imp P (.imp A B')) nF BF →
      propSize A ≤ 5 * M → propSize P ≤ 5 * M → propSize B' ≤ 5 * M →
      FregeBounded L (.imp P B') (nF + n) (max BF (B * M)) := by
  obtain ⟨nA2, BA2, hA2⟩ := frege_taut3 _ sch_apply_2nd
  refine ⟨nA2 + 3, 5 * BA2 + 32, fun L A P B' nF BF M hM1 hA hPAB hszA hszP hszB => ?_⟩
  have hs := hA2 L A P B'
  change FregeBounded L (.imp A (.imp (.imp P (.imp A B')) (.imp P B'))) _ _ at hs
  refine ((hs.mp (FregeBounded.hyp hA)).mp hPAB).mono (fun _ h => h) (by omega) ?_
  have hB1 : max (propSize A) (max (propSize P) (propSize B')) * BA2 ≤ (5 * BA2 + 32) * M := by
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

/-- Helper: transitivity of implication for bounded Frege derivations. -/
private theorem mixedred_imp_trans :
    ∃ n B : ℕ, ∀ (L : List (Proposition ℕ)) (A B' C' : Proposition ℕ) (n1 B1 n2 B2 M : ℕ),
      1 ≤ M → FregeBounded L (.imp A B') n1 B1 → FregeBounded L (.imp B' C') n2 B2 →
      propSize A ≤ 7 * M → propSize B' ≤ 7 * M → propSize C' ≤ 7 * M →
      FregeBounded L (.imp A C') (n1 + n2 + n) (max (max B1 B2) (B * M)) := by
  obtain ⟨nTr, BTr, hTr⟩ := frege_taut3 _ sch_imp_trans_d
  refine ⟨nTr + 3, 7 * BTr + 36, fun L A B' C' n1 B1 n2 B2 M hM1 h1 h2 hA hB hC' => ?_⟩
  have ht := hTr L A B' C'
  change FregeBounded L (.imp (.imp A B') (.imp (.imp B' C') (.imp A C'))) _ _ at ht
  refine ((ht.mp h1).mp h2).mono (fun _ h => h) (by omega) ?_
  have hBT : max (propSize A) (max (propSize B') (propSize C')) * BTr ≤ (7 * BTr) * M := by
    calc _ ≤ (7 * M) * BTr := Nat.mul_le_mul_right BTr (by omega)
      _ = (7 * BTr) * M := by ring
  have h36 : 36 * M ≤ (7 * BTr + 36) * M := Nat.mul_le_mul_right M (by omega)
  simp only [propSize_imp]
  repeat' apply max_le
  all_goals
    first
    | exact (hBT.trans (Nat.mul_le_mul_right M (by omega))).trans (le_max_right _ _)
    | exact (le_max_left _ _).trans (le_max_left _ _)
    | exact (le_max_right _ _).trans (le_max_left _ _)
    | exact (by omega : _ ≤ 36 * M).trans (h36.trans (le_max_right _ _))

/-- Step 2a of Lemma 6: derive `clauseToProp (substClauseVars fStar K)` for every `K ∈ φ ∩ χ₀`
(splitting into the four clause types) in `O(M^3)` steps and `O(M)` formula size. -/
theorem mixedred_derive_phi_star :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 pfx2 : DQBFPrefix ℕ} {φ₀ L₂ : List (Proposition ℕ)}
      {φ : CNF ℕ} {C : Clause ℕ} {u : Literal ℕ} (Eact : Finset ℕ) (Ubound : ℕ)
      (nuVar uVar starVar : ℕ → ℕ) (oVar : Clause ℕ → ℕ) (noO cond : ℕ),
      VarsInPrefix pfx2 L₂ →
      pfx1.Extends pfx2 →
      Eact ⊆ pfx1.existVars →
      u.1 ∈ pfx1.univVars →
      (∀ D ∈ φ, clauseToProp D ∈ L₂) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.allVars) →
      (∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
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
      Proposition.imp (litToProp u)
        (.imp (Proposition.neg (.atom noO)) (.atom cond)) ∈ L₂ →
      ∃ Lφ, IndExtGrows pfx0 φ₀ pfx2 L₂ pfx2 Lφ (k * M ^ 3) (B * M) ∧
        ∀ K ∈ φ, K ∈ χ₀ → clauseToProp (substClauseVars fStar K) ∈ Lφ := by
  obtain ⟨kRU, BRU, hRedU⟩ := mixedred_reduce_u_from_imp
  obtain ⟨kLC, BLC, hLC⟩ := mixedred_lit_imp_cl
  obtain ⟨nA2', BA2', hA2'⟩ := mixedred_apply_2nd
  obtain ⟨nTr', BTr', hTr'⟩ := mixedred_imp_trans
  obtain ⟨kCS, BCS, hCS⟩ := frege_cond_clause_subst
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨kCT, BCT, hCT⟩ := frege_clause_taut
  obtain ⟨kCP, BCP, hCP⟩ := frege_conj_proj
  obtain ⟨nSp, BSp2, hSp2⟩ := frege_taut2 _ sch_case_split_imp_mr
  obtain ⟨nA2, BA2, hA2⟩ := frege_taut3 _ sch_apply_2nd
  obtain ⟨nTr, BTr, hTr⟩ := frege_taut3 _ sch_imp_trans_d
  obtain ⟨nCh, BCh, hCh⟩ := frege_taut3 _ sch_imp_chain2_d
  obtain ⟨nVM, BVM, hVM⟩ := frege_taut2 _ sch_verum_iff_mp_d
  obtain ⟨nDN, BDN, hDN⟩ := frege_taut1 _ sch_dne_d
  obtain ⟨nT3, BT3, hT3⟩ := frege_taut4 _ sch_type3_combine_d
  let Kstep := 32 * (kRU + kLC + nA2' + nTr' + kCS + kCW + kCT + kCP + nSp + nA2 + nTr + nCh +
    nVM + nDN + nT3 + 24)
  let Bstep := 64 * (BRU + BLC + BA2' + BTr' + BCS + BCW + BCT + BCP + BSp2 + BA2 + BTr + BCh +
    BVM + BDN + BT3 + 24)
  refine ⟨Kstep, Bstep, fun {pfx0 pfx1 pfx2 φ₀ L₂ φ C u} Eact Ubound nuVar uVar starVar oVar
    noO cond hL₂ hext12 hEact huU hφL hφV hφE => ?_⟩
  intro S ψ χ₀ Ds M fStar hS_all hDs_all hnoO_def hcond_u hu_nO_cond
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hφ_len : φ.length ≤ M := (length_le_cnfSize φ).trans (by omega)
  have hDs_len : Ds.length ≤ M := (List.length_filter_le _ _).trans hφ_len
  have hD_len : ∀ D ∈ φ, D.length ≤ M := fun D hD => (clause_length_le_cnfSize hD).trans (by omega)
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
  have hfU_all := hf_all uVar (fun x hx => (hS_all x hx).2.1)
  have hfStar_vars := hf_vars starVar (fun x hx => (hS_all x hx).2.2.1)
  have hfNu_mem_u := hf_mem_u nuVar (fun x hx => (hS_all x hx).1)
  have hfU_mem_u := hf_mem_u uVar (fun x hx => (hS_all x hx).2.1)
  have hfStar_mem_u := hf_mem_u starVar (fun x hx => (hS_all x hx).2.2.1)
  have hno_dep : ∀ (h : ℕ → ℕ),
      (∀ x ∈ S, h x ∈ pfx2.existVars ∧ pfx2.deps (h x) = pfx1.deps x \ {u.1}) →
      ∀ (K : Clause ℕ), (∀ r ∈ K, r.1 ∈ pfx1.allVars) →
      (∀ r ∈ K, r.1 ∈ pfx1.existVars → r.1 ∈ Eact) →
      ∀ r ∈ substClauseVars (fun v => if v ∈ S then h v else v) K,
        r.1 ∈ pfx2.existVars → u.1 ∉ pfx2.deps r.1 := by
    intro h hh K hKV hKE r hr hrE
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    by_cases hlS : l.1 ∈ S
    · simp only [hlS, ↓reduceIte] at hrE ⊢; rw [(hh l.1 hlS).2]; simp
    · simp only [hlS, ↓reduceIte] at hrE ⊢
      have hlE1 : l.1 ∈ pfx1.existVars := by
        rcases Finset.mem_union.1 (hKV l hl) with hU | hE
        · exact absurd (hext12.1 hU) (Finset.disjoint_right.1 pfx2.disjoint hrE)
        · exact hE
      rw [hext12.2.2 l.1 hlE1]
      exact fun huD => hlS (Finset.mem_filter.2 ⟨hKE l hl hlE1, huD⟩)
  have hno_dep_nu := hno_dep nuVar (fun x hx => ⟨(hS_all x hx).1, (hS_all x hx).2.2.2.1⟩)
  have hno_dep_u := hno_dep uVar (fun x hx => ⟨(hS_all x hx).2.1, (hS_all x hx).2.2.2.2.1⟩)
  -- Helper 1: `litToProp l → clauseToProp D` when `l ∈ D`.
  have hlit_imp_cl : ∀ (Γ : List (Proposition ℕ)) (l : Literal ℕ) (D : Clause ℕ),
      l ∈ D → D.length ≤ M →
      FregeBounded Γ (.imp (litToProp l) (clauseToProp D)) (kLC * M) (BLC * M) :=
    fun Γ l D hlD hDlen => hLC Γ l D M hM1 hlD hDlen
  -- Helper 3: conditional clause substitution wrappers for any `L` extending `L₂`.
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
  -- Helper 4: apply `hA2` to `A ∈ L` and `P → (A → B)` to get `P → B`.
  have happly_2nd : ∀ (L : List (Proposition ℕ)) (A P B : Proposition ℕ) (nF BF : ℕ),
      A ∈ L → FregeBounded L (.imp P (.imp A B)) nF BF →
      propSize A ≤ 5 * M → propSize P ≤ 5 * M → propSize B ≤ 5 * M →
      FregeBounded L (.imp P B) (nF + nA2') (max BF (BA2' * M)) :=
    fun L A P B nF BF hA hPAB hszA hszP hszB =>
      hA2' L A P B nF BF M hM1 hA hPAB hszA hszP hszB
  -- Helper 5: derive `K^*` for any `K ∈ φ` with `K ∈ χ₀` (by the 4 clause types).
  let noOY : List (Literal ℕ) := Ds.map (fun D => (oVar D, true))
  have hnoOY_len : noOY.length ≤ M := by simp only [noOY, List.length_map]; exact hDs_len
  have hsz_noO_conj : propSize (propConj (noOY.map litToProp)) ≤ 4 * M + 3 := by
    have h := propSize_propConj_litToProp_le noOY
    omega
  have hderive_K : ∀ (L : List (Proposition ℕ)),
      VarsInPrefix pfx2 L → (∀ δ ∈ L₂, δ ∈ L) →
      ∀ K ∈ φ, K ∈ χ₀ →
      ∃ L', IndExtGrows pfx0 φ₀ pfx2 L pfx2 L' (Kstep * M ^ 2) (Bstep * M) ∧
        clauseToProp (substClauseVars fStar K) ∈ L' := by
    intro L hLv hsub K hKφ hKχ
    have hKlen : K.length ≤ M := hD_len K hKφ
    have hKV : ∀ r ∈ K, r.1 ∈ pfx1.allVars := hφV K hKφ
    have hszK : propSize (clauseToProp K) ≤ 5 * M :=
      (propSize_clauseToProp_le K).trans (by omega)
    have hszKnu : propSize (clauseToProp (substClauseVars fNu K)) ≤ 5 * M := by
      have := propSize_clauseToProp_le (substClauseVars fNu K); rw [substClauseVars_length] at this
      omega
    have hszKu : propSize (clauseToProp (substClauseVars fU K)) ≤ 5 * M := by
      have := propSize_clauseToProp_le (substClauseVars fU K); rw [substClauseVars_length] at this
      omega
    have hszKs : propSize (clauseToProp (substClauseVars fStar K)) ≤ 5 * M := by
      have := propSize_clauseToProp_le (substClauseVars fStar K);
        rw [substClauseVars_length] at this
      omega
    have hszu : propSize (litToProp u) ≤ 5 * M := (propSize_litToProp_le u).trans (by omega)
    have hszun : propSize (litToProp u.negate) ≤ 5 * M :=
      (propSize_litToProp_le u.negate).trans (by omega)
    have hszC : propSize (.atom cond) ≤ 5 * M := by simp only [propSize_atom]; omega
    have hszCn : propSize (Proposition.neg (.atom cond)) ≤ 5 * M := by
      simp only [propSize_imp, propSize_atom, propSize_bot]; omega
    by_cases huK : u ∈ K
    · by_cases hnuK : u.negate ∈ K
      · -- Type 4: `u ∈ K ∧ u.negate ∈ K` → tautological clause `K^*`.
        have hm1 : (u.1, true) ∈ substClauseVars fStar K := by
          rcases u with ⟨uv, ub⟩; cases ub
          · exact (hfStar_mem_u K true).2 (by simpa [Std.Sat.Literal.negate] using hnuK)
          · exact (hfStar_mem_u K true).2 huK
        have hm2 : (u.1, false) ∈ substClauseVars fStar K := by
          rcases u with ⟨uv, ub⟩; cases ub
          · exact (hfStar_mem_u K false).2 huK
          · exact (hfStar_mem_u K false).2 (by simpa [Std.Sat.Literal.negate] using hnuK)
        have hFB := hCT [] (substClauseVars fStar K) u.1 hm1 hm2
        obtain ⟨L', hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
          (pfx1 := pfx2) (L₁ := L) (fun _ h => absurd h List.not_mem_nil)
          (fun _ h => absurd h List.not_mem_nil) (hfStar_vars K hKV) hFB
        refine ⟨L', hg.mono ?_ ?_, hmem⟩
        · rw [substClauseVars_length]
          calc kCT * (K.length + 1) ≤ kCT * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * kCT) * M := by ring
            _ ≤ Kstep * M := Nat.mul_le_mul_right M (by dsimp only [Kstep]; omega)
            _ ≤ Kstep * M ^ 2 := Nat.mul_le_mul_left _ hM2
        · rw [substClauseVars_length]
          calc BCT * (K.length + 1) ≤ BCT * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * BCT) * M := by ring
            _ ≤ Bstep * M := Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
      · -- Type 2: `u ∈ K ∧ u.negate ∉ K`.
        have h1_u : FregeBounded L (.imp (litToProp u) (clauseToProp (substClauseVars fNu K)))
            (kLC * M) (BLC * M) :=
          hlit_imp_cl L u (substClauseVars fNu K) ((hfNu_mem_u K u.2).2 huK) (by simp [hKlen])
        have h1_nu : FregeBounded L (.imp (litToProp u.negate)
            (clauseToProp (substClauseVars fNu K)))
            (2 * kCS * M + nA2') (max (5 * BCS * M) (BA2' * M)) :=
          happly_2nd L (clauseToProp K) (litToProp u.negate) (clauseToProp (substClauseVars fNu K))
            _ _ (hsub _ (hφL K hKφ)) (hsub_nu L hsub K hKlen) hszK hszun hszKnu
        have hKnu_FB : FregeBounded L (clauseToProp (substClauseVars fNu K))
            ((2 * kLC + 4 * kCS + 2 * nA2' + nSp + 12) * M)
            ((BLC + 5 * BCS + BA2' + 5 * BSp2 + 48) * M) := by
          have hs := hSp2 L (.atom u.1) (clauseToProp (substClauseVars fNu K))
          change FregeBounded L (.imp (.imp (.atom u.1) (clauseToProp (substClauseVars fNu K)))
            (.imp (.imp (Proposition.neg (.atom u.1)) (clauseToProp (substClauseVars fNu K)))
              (clauseToProp (substClauseVars fNu K)))) _ _ at hs
          have hpos : FregeBounded L (.imp (.atom u.1) (clauseToProp (substClauseVars fNu K)))
              ((kLC + 2 * kCS + nA2' + 4) * M) ((BLC + 5 * BCS + BA2' + 32) * M) := by
            rcases u with ⟨uv, ub⟩; cases ub
            · simp only [Std.Sat.Literal.negate, Bool.not_false, litToProp_true] at h1_nu
              refine h1_nu.mono (fun _ h => h) ?_ ?_
              · have := Nat.le_mul_of_pos_right nA2' hM1
                simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
              · exact max_le (Nat.mul_le_mul_right M (by omega))
                  (Nat.mul_le_mul_right M (by omega))
            · simp only [litToProp_true] at h1_u
              exact h1_u.mono (fun _ h => h) (Nat.mul_le_mul_right M (by omega))
                (Nat.mul_le_mul_right M (by omega))
          have hneg : FregeBounded L
              (.imp (Proposition.neg (.atom u.1)) (clauseToProp (substClauseVars fNu K)))
              ((kLC + 2 * kCS + nA2' + 4) * M) ((BLC + 5 * BCS + BA2' + 32) * M) := by
            rcases u with ⟨uv, ub⟩; cases ub
            · simp only [litToProp_false] at h1_u
              exact h1_u.mono (fun _ h => h) (Nat.mul_le_mul_right M (by omega))
                (Nat.mul_le_mul_right M (by omega))
            · simp only [Std.Sat.Literal.negate, Bool.not_true, litToProp_false] at h1_nu
              refine h1_nu.mono (fun _ h => h) ?_ ?_
              · have := Nat.le_mul_of_pos_right nA2' hM1
                simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
              · exact max_le (Nat.mul_le_mul_right M (by omega))
                  (Nat.mul_le_mul_right M (by omega))
          refine ((hs.mp hpos).mp hneg).mono (fun _ h => h) ?_ ?_
          · have := Nat.le_mul_of_pos_right (nSp + 2) hM1
            simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
          · have hBsp : max 1 (propSize (clauseToProp (substClauseVars fNu K))) * BSp2 ≤
                (5 * BSp2) * M := by
              calc _ ≤ (5 * M) * BSp2 := Nat.mul_le_mul_right BSp2 (by omega)
                _ = (5 * BSp2) * M := by ring
            have h48 : 48 * M ≤ (BLC + 5 * BCS + BA2' + 5 * BSp2 + 48) * M :=
              Nat.mul_le_mul_right M (by omega)
            simp only [propSize_atom, propSize_imp, propSize_bot]
            repeat' apply max_le
            all_goals
              first
              | exact hBsp.trans (Nat.mul_le_mul_right M (by omega))
              | exact Nat.mul_le_mul_right M (by omega)
              | omega
        have hnc_Ks : FregeBounded L (.imp (Proposition.neg (.atom cond))
            (clauseToProp (substClauseVars fStar K)))
            ((2 * kLC + 6 * kCS + 2 * nA2' + nA2 + nSp + 16) * M)
            ((BLC + 5 * BCS + BA2' + 5 * BA2 + 5 * BSp2 + 48) * M) := by
          have hs := hA2 L (clauseToProp (substClauseVars fNu K))
            (Proposition.neg (.atom cond)) (clauseToProp (substClauseVars fStar K))
          change FregeBounded L (.imp (clauseToProp (substClauseVars fNu K))
            (.imp (.imp (Proposition.neg (.atom cond))
                (.imp (clauseToProp (substClauseVars fNu K))
                  (clauseToProp (substClauseVars fStar K))))
              (.imp (Proposition.neg (.atom cond))
                (clauseToProp (substClauseVars fStar K))))) _ _ at hs
          refine ((hs.mp hKnu_FB).mp (hsub_nu_star L hsub K hKlen)).mono (fun _ h => h) ?_ ?_
          · have := Nat.le_mul_of_pos_right (nA2 + 4) hM1
            simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
          · have hBA : max (propSize (clauseToProp (substClauseVars fNu K)))
                (max (propSize (Proposition.neg (.atom cond)))
                  (propSize (clauseToProp (substClauseVars fStar K)))) * BA2 ≤ (5 * BA2) * M := by
              calc _ ≤ (5 * M) * BA2 := Nat.mul_le_mul_right BA2 (by omega)
                _ = (5 * BA2) * M := by ring
            have h48 : 48 * M ≤
                (BLC + 5 * BCS + BA2' + 5 * BA2 + 5 * BSp2 + 48) * M :=
              Nat.mul_le_mul_right M (by omega)
            simp only [propSize_imp, propSize_atom, propSize_bot] at hBA ⊢
            repeat' apply max_le
            all_goals
              first
              | exact hBA.trans (Nat.mul_le_mul_right M (by omega))
              | exact Nat.mul_le_mul_right M (by omega)
              | omega
        have hc_Ks : FregeBounded L (.imp (.atom cond) (clauseToProp (substClauseVars fStar K)))
            ((kLC + nTr + 4) * M) ((BLC + 6 * BTr + 32) * M) := by
          have hu_Ks := hlit_imp_cl L u (substClauseVars fStar K)
            ((hfStar_mem_u K u.2).2 huK) (by simp [hKlen])
          have htr := hTr L (.atom cond) (litToProp u) (clauseToProp (substClauseVars fStar K))
          change FregeBounded L (.imp (.imp (.atom cond) (litToProp u))
            (.imp (.imp (litToProp u) (clauseToProp (substClauseVars fStar K)))
              (.imp (.atom cond) (clauseToProp (substClauseVars fStar K))))) _ _ at htr
          refine ((htr.mp (FregeBounded.hyp (hsub _ hcond_u))).mp hu_Ks).mono (fun _ h => h) ?_ ?_
          · have := Nat.le_mul_of_pos_right (nTr + 4) hM1
            simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
          · have hBT : max 1 (max (propSize (litToProp u))
                (propSize (clauseToProp (substClauseVars fStar K)))) * BTr ≤ (6 * BTr) * M := by
              calc _ ≤ (6 * M) * BTr := Nat.mul_le_mul_right BTr (by omega)
                _ = (6 * BTr) * M := by ring
            have h32 : 32 * M ≤ (BLC + 6 * BTr + 32) * M :=
              Nat.mul_le_mul_right M (by omega)
            simp only [propSize_atom, propSize_imp]
            repeat' apply max_le
            all_goals
              first
              | exact hBT.trans (Nat.mul_le_mul_right M (by omega))
              | exact Nat.mul_le_mul_right M (by omega)
              | omega
        have hsp := hSp2 L (.atom cond) (clauseToProp (substClauseVars fStar K))
        change FregeBounded L (.imp (.imp (.atom cond) (clauseToProp (substClauseVars fStar K)))
          (.imp (.imp (Proposition.neg (.atom cond)) (clauseToProp (substClauseVars fStar K)))
            (clauseToProp (substClauseVars fStar K)))) _ _ at hsp
        have hKs_FB := (hsp.mp hc_Ks).mp hnc_Ks
        obtain ⟨L', hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
          (pfx1 := pfx2) (L₁ := L) (fun _ h => h) hLv (hfStar_vars K hKV) hKs_FB
        refine ⟨L', hg.mono ?_ ?_, hmem⟩
        · have := Nat.le_mul_of_pos_right (nSp + 2) hM1
          have h1 : (kLC + nTr + 4) * M +
              (2 * kLC + 6 * kCS + 2 * nA2' + nA2 + nSp + 16) * M + (nSp + 2) * M ≤
              Kstep * M := by
            rw [← Nat.add_mul, ← Nat.add_mul]
            exact Nat.mul_le_mul_right M (by dsimp only [Kstep]; omega)
          exact (by omega : _ ≤ _).trans (h1.trans (Nat.mul_le_mul_left _ hM2))
        · have hBsp : max 1 (propSize (clauseToProp (substClauseVars fStar K))) * BSp2 ≤
              Bstep * M := by
            calc _ ≤ (5 * M) * BSp2 := Nat.mul_le_mul_right BSp2 (by omega)
              _ = (5 * BSp2) * M := by ring
              _ ≤ Bstep * M := Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          have h64 : 64 * M ≤ Bstep * M := Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          simp only [propSize_atom, propSize_imp, propSize_bot]
          repeat' apply max_le
          all_goals
            first
            | exact hBsp
            | exact Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
            | omega
    · by_cases hnuK : u.negate ∈ K
      · -- Type 3: `u ∉ K ∧ u.negate ∈ K` → `K ∈ Ds`.
        have hKDs : K ∈ Ds := List.mem_filter.2 ⟨hKφ, decide_eq_true ⟨hKχ, hnuK⟩⟩
        let OK := outerClauseDQBFUnivIn pfx1 Eact u K
        have hOK_len : OK.length ≤ M := (List.length_filter_le _ _).trans hKlen
        have hszOK : propSize (clauseToProp OK) ≤ 5 * M :=
          (propSize_clauseToProp_le OK).trans (by omega)
        have hOK_sub_star : OK ⊆ substClauseVars fStar K := fun r hr => by
          have hrK : r ∈ K := outerClauseDQBFUnivIn_subset pfx1 Eact u K hr
          have hrnotS : r.1 ∉ S := fun hrS => by
            have hdep := (outerClauseDQBFUnivIn_dep_subset hEact u K hr).1
            have hE : r.1 ∈ pfx1.existVars := hEact (Finset.mem_filter.1 hrS).1
            have huD : u.1 ∈ pfx1.deps r.1 := (Finset.mem_filter.1 hrS).2
            rw [← pfx1.depSet_exist hE] at huD
            exact (Finset.mem_filter.1 (hdep huD)).2.1 rfl
          exact List.mem_map.2 ⟨r, hrK, by simp [fStar, hrnotS]⟩
        -- Step 3a: `noO → K^*`.
        have hnoO_conj : FregeBounded L (.imp (.atom noO) (propConj (noOY.map litToProp)))
            (nVM + 2) ((7 * BVM + 32) * M) := by
          have hv := hVM L (.atom noO) (propConj (noOY.map litToProp))
          change FregeBounded L (.imp (.imp Proposition.verum
            (propIff (.atom noO) (propConj (noOY.map litToProp))))
            (.imp (.atom noO) (propConj (noOY.map litToProp)))) _ _ at hv
          have hdef_eq : indExtAndFormula [] noO noOY =
              .imp Proposition.verum (propIff (.atom noO) (propConj (noOY.map litToProp))) := by
            simp [indExtAndFormula_eq_imp, propConj_nil]
          rw [← hdef_eq] at hv
          have hszD := (propSize_indExtAndFormula_le [] noO noOY).trans
            (by simp only [List.length_nil]; omega : _ ≤ 10 * (M + 2))
          refine (hv.mp (FregeBounded.hyp (hsub _ hnoO_def))).mono (fun _ h => h) (by omega) ?_
          have hBV : max 1 (propSize (propConj (noOY.map litToProp))) * BVM ≤ (7 * BVM) * M := by
            calc _ ≤ (7 * M) * BVM := Nat.mul_le_mul_right BVM (by omega)
              _ = (7 * BVM) * M := by ring
          have h32 : 32 * M ≤ (7 * BVM + 32) * M := Nat.mul_le_mul_right M (by omega)
          simp only [propSize_atom, propSize_imp]
          exact max_le (max_le (hBV.trans (Nat.mul_le_mul_right M (by omega))) (by omega))
            (by omega)
        have hconj_oK : FregeBounded L (.imp (propConj (noOY.map litToProp)) (.atom (oVar K)))
            (2 * kCP * M) (7 * BCP * M) := by
          have hmem_oK : (.atom (oVar K) : Proposition ℕ) ∈ noOY.map litToProp :=
            List.mem_map.2 ⟨(oVar K, true), List.mem_map.2 ⟨K, hKDs, rfl⟩, litToProp_true _⟩
          refine (hCP L (noOY.map litToProp) (.atom (oVar K)) hmem_oK).mono (fun _ h => h) ?_ ?_
          · rw [List.length_map]
            calc kCP * (noOY.length + 1) ≤ kCP * (2 * M) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * kCP * M := by ring
          · calc BCP * propSize (propConj (noOY.map litToProp)) ≤ BCP * (7 * M) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = 7 * BCP * M := by ring
        have hoK_OK : FregeBounded L (.imp (.atom (oVar K)) (clauseToProp OK))
            (nVM + 2) ((5 * BVM + 32) * M) := by
          have hv := hVM L (.atom (oVar K)) (clauseToProp OK)
          change FregeBounded L (.imp (.imp Proposition.verum
            (propIff (.atom (oVar K)) (clauseToProp OK)))
            (.imp (.atom (oVar K)) (clauseToProp OK))) _ _ at hv
          have hdef_eq : indExtOrFormula [] (oVar K) OK =
              .imp Proposition.verum (propIff (.atom (oVar K)) (clauseToProp OK)) := by
            simp only [indExtOrFormula_eq_imp, List.map_nil, propConj_nil, propDisj_map_litToProp]
          rw [← hdef_eq] at hv
          have hszD := (propSize_indExtOrFormula_le [] (oVar K) OK).trans
            (by simp only [List.length_nil]; omega : _ ≤ 10 * (M + 2))
          refine (hv.mp (FregeBounded.hyp (hsub _ (hDs_all K hKDs).2))).mono (fun _ h => h)
            (by omega) ?_
          have hBV : max 1 (propSize (clauseToProp OK)) * BVM ≤ (5 * BVM) * M := by
            calc _ ≤ (5 * M) * BVM := Nat.mul_le_mul_right BVM (by omega)
              _ = (5 * BVM) * M := by ring
          have h32 : 32 * M ≤ (5 * BVM + 32) * M := Nat.mul_le_mul_right M (by omega)
          simp only [propSize_atom, propSize_imp]
          exact max_le (max_le (hBV.trans (Nat.mul_le_mul_right M (by omega))) (by omega))
            (by omega)
        have hOK_Ks : FregeBounded L (.imp (clauseToProp OK)
          (clauseToProp (substClauseVars fStar K)))
            (4 * kCW * M ^ 2) (3 * BCW * M) := by
          refine (hCW L OK (substClauseVars fStar K) hOK_sub_star).mono (fun _ h => h) ?_ ?_
          · rw [substClauseVars_length]
            calc kCW * (OK.length + 1) * (K.length + 1) ≤ kCW * (2 * M) * (2 * M) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
              _ = 4 * kCW * M ^ 2 := by ring
          · rw [substClauseVars_length]
            calc BCW * (OK.length + K.length + 1) ≤ BCW * (3 * M) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = 3 * BCW * M := by ring
        have htr_help : ∀ (A B C' : Proposition ℕ) (n1 B1 n2 B2 : ℕ),
            FregeBounded L (.imp A B) n1 B1 → FregeBounded L (.imp B C') n2 B2 →
            propSize A ≤ 7 * M → propSize B ≤ 7 * M → propSize C' ≤ 7 * M →
            FregeBounded L (.imp A C') (n1 + n2 + nTr') (max (max B1 B2) (BTr' * M)) :=
          fun A B C' n1 B1 n2 B2 h1 h2 hA hB hC' =>
            hTr' L A B C' n1 B1 n2 B2 M hM1 h1 h2 hA hB hC'
        have hnoO_oK := htr_help (.atom noO) (propConj (noOY.map litToProp)) (.atom (oVar K)) _ _
          _ _ hnoO_conj hconj_oK (by simp; omega) (by omega) (by simp; omega)
        have hnoO_OK := htr_help (.atom noO) (.atom (oVar K)) (clauseToProp OK) _ _ _ _
          hnoO_oK hoK_OK (by simp; omega) (by simp; omega) (by omega)
        have hnoO_Ks := htr_help (.atom noO) (clauseToProp OK)
          (clauseToProp (substClauseVars fStar K)) _ _ _ _
          hnoO_OK hOK_Ks (by simp; omega) (by omega) (by omega)
        -- Step 3b: `¬(litToProp u) → K^*`.
        have hnu_Ks : FregeBounded L
            (.imp (Proposition.neg (litToProp u)) (clauseToProp (substClauseVars fStar K)))
            ((kLC + nTr' + nDN + 4) * M)
            ((BLC + BTr' + 3 * BDN + 36) * M) := by
          have hl := hlit_imp_cl L u.negate (substClauseVars fStar K)
            ((hfStar_mem_u K (!u.2)).2 hnuK) (by simp [hKlen])
          rcases u with ⟨uv, ub⟩; cases ub
          · simp only [Std.Sat.Literal.negate, Bool.not_false, litToProp_true] at hl
            rw [litToProp_false]
            have hdn := hDN L (.atom uv)
            change FregeBounded L (.imp (Proposition.neg (Proposition.neg (.atom uv)))
              (.atom uv)) _ _ at hdn
            have hc := htr_help (Proposition.neg (Proposition.neg (.atom uv))) (.atom uv)
              (clauseToProp (substClauseVars fStar K)) _ _ _ _ hdn hl
              (by simp only [propSize_imp, propSize_atom, propSize_bot]; omega)
              (by simp only [propSize_atom]; omega) (by omega)
            refine hc.mono (fun _ h => h) ?_ ?_
            · have := Nat.le_mul_of_pos_right (nDN + nTr' + 4) hM1
              simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
            · simp only [propSize_atom, one_mul]
              have hBD : BDN ≤ 3 * BDN * M := by
                calc BDN ≤ 3 * BDN := by omega
                  _ ≤ (3 * BDN) * M := Nat.le_mul_of_pos_right _ hM1
              exact max_le (max_le (hBD.trans (Nat.mul_le_mul_right M (by omega)))
                (Nat.mul_le_mul_right M (by omega))) (Nat.mul_le_mul_right M (by omega))
          · simp only [Std.Sat.Literal.negate, Bool.not_true, litToProp_false] at hl
            rw [litToProp_true]
            exact hl.mono (fun _ h => h) (Nat.mul_le_mul_right M (by omega))
              (Nat.mul_le_mul_right M (by omega))
        -- Step 3c: `cond → K^*`.
        have hu_Ku := happly_2nd L (clauseToProp K) (litToProp u)
          (clauseToProp (substClauseVars fU K)) _ _ (hsub _ (hφL K hKφ))
          (hsub_u L hsub K hKlen) hszK hszu hszKu
        have hc_Ku := htr_help (.atom cond) (litToProp u) (clauseToProp (substClauseVars fU K))
          _ _ _ _ (FregeBounded.hyp (hsub _ hcond_u)) hu_Ku (by omega) (by omega) (by omega)
        have hc_Ks : FregeBounded L (.imp (.atom cond) (clauseToProp (substClauseVars fStar K)))
            ((4 * kCS + nA2' + nTr' + nCh + 12) * M)
            ((5 * BCS + BA2' + BTr' + 5 * BCh + 48) * M) := by
          have hch := hCh L (.atom cond) (clauseToProp (substClauseVars fU K))
            (clauseToProp (substClauseVars fStar K))
          change FregeBounded L (.imp (.imp (.atom cond) (clauseToProp (substClauseVars fU K)))
            (.imp (.imp (.atom cond)
                (.imp (clauseToProp (substClauseVars fU K))
                  (clauseToProp (substClauseVars fStar K))))
              (.imp (.atom cond) (clauseToProp (substClauseVars fStar K))))) _ _ at hch
          refine ((hch.mp hc_Ku).mp (hsub_u_star L hsub K hKlen)).mono (fun _ h => h) ?_ ?_
          · have := Nat.le_mul_of_pos_right (nA2' + nTr' + nCh + 12) hM1
            simp only [Nat.add_mul, Nat.mul_assoc] at *; omega
          · have hBC : max 1 (max (propSize (clauseToProp (substClauseVars fU K)))
                (propSize (clauseToProp (substClauseVars fStar K)))) * BCh ≤ (5 * BCh) * M := by
              calc _ ≤ (5 * M) * BCh := Nat.mul_le_mul_right BCh (by omega)
                _ = (5 * BCh) * M := by ring
            have h48 : 48 * M ≤ (5 * BCS + BA2' + BTr' + 5 * BCh + 48) * M :=
              Nat.mul_le_mul_right M (by omega)
            simp only [propSize_atom, propSize_imp]
            repeat' apply max_le
            all_goals
              first
              | exact hBC.trans (Nat.mul_le_mul_right M (by omega))
              | exact Nat.mul_le_mul_right M (by omega)
              | omega
        -- Step 3d: combine via `hT3`.
        have ht3 := hT3 L (litToProp u) (.atom noO) (.atom cond)
          (clauseToProp (substClauseVars fStar K))
        change FregeBounded L (.imp (.imp (litToProp u)
            (.imp (Proposition.neg (.atom noO)) (.atom cond)))
          (.imp (.imp (Proposition.neg (litToProp u)) (clauseToProp (substClauseVars fStar K)))
            (.imp (.imp (.atom noO) (clauseToProp (substClauseVars fStar K)))
              (.imp (.imp (.atom cond) (clauseToProp (substClauseVars fStar K)))
                (clauseToProp (substClauseVars fStar K)))))) _ _ at ht3
        have hKs_FB := (((ht3.mp (FregeBounded.hyp (hsub _ hu_nO_cond))).mp hnu_Ks).mp hnoO_Ks).mp
          hc_Ks
        obtain ⟨L', hg, hmem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
          (pfx1 := pfx2) (L₁ := L) (fun _ h => h) hLv (hfStar_vars K hKV) hKs_FB
        refine ⟨L', hg.mono ?_ ?_, hmem⟩
        · have h1M : (nT3 + 2 * nVM + 3 * nTr' + 20) ≤ (nT3 + 2 * nVM + 3 * nTr' + 20) * M :=
            Nat.le_mul_of_pos_right _ hM1
          have hlin : (nT3 + 2 * nVM + 3 * nTr' + 20) * M + 2 * kCP * M +
              (kLC + nTr' + nDN + 4) * M + (4 * kCS + nA2' + nTr' + nCh + 12) * M ≤
              (Kstep - 4 * kCW) * M := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
            exact Nat.mul_le_mul_right M (by dsimp only [Kstep]; omega)
          have hsq : (Kstep - 4 * kCW) * M + 4 * kCW * M ^ 2 ≤ Kstep * M ^ 2 := by
            have h' := Nat.mul_le_mul_left (Kstep - 4 * kCW) hM2
            have hsum : (Kstep - 4 * kCW) + 4 * kCW = Kstep := by dsimp only [Kstep]; omega
            calc _ ≤ (Kstep - 4 * kCW) * M ^ 2 + 4 * kCW * M ^ 2 := Nat.add_le_add_right h' _
              _ = ((Kstep - 4 * kCW) + 4 * kCW) * M ^ 2 := (Nat.add_mul _ _ _).symm
              _ = Kstep * M ^ 2 := by rw [hsum]
          omega
        · have hBT3 : max (max (propSize (litToProp u)) 1)
              (max 1 (propSize (clauseToProp (substClauseVars fStar K)))) * BT3 ≤ Bstep * M := by
            calc _ ≤ (5 * M) * BT3 := Nat.mul_le_mul_right BT3 (by omega)
              _ = (5 * BT3) * M := by ring
              _ ≤ Bstep * M := Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          have h64 : 64 * M ≤ Bstep * M := Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          simp only [propSize_atom, propSize_imp, propSize_bot]
          repeat' apply max_le
          all_goals
            first
            | exact hBT3
            | exact Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
            | omega
      · -- Type 1: `u ∉ K ∧ u.negate ∉ K`.
        have h1_nu := happly_2nd L (clauseToProp K) (litToProp u.negate)
          (clauseToProp (substClauseVars fNu K)) _ _ (hsub _ (hφL K hKφ))
          (hsub_nu L hsub K hKlen) hszK hszun hszKnu
        obtain ⟨La, hga, hKnu_in⟩ := hRedU (pfx0 := pfx0) (φ₀ := φ₀) (b := u.2) hLv huU2 hM1
          h1_nu (fun h => hnuK ((hfNu_mem_u K (!u.2)).1 h)) (hfNu_all K hKV)
          (hno_dep_nu K hKV (hφE K hKφ)) (by simp [hKlen])
        have hLav : VarsInPrefix pfx2 La := hga.varsInPrefix hLv
        have hsubA : ∀ δ ∈ L₂, δ ∈ La := fun δ hδ => hga.subset (hsub δ hδ)
        have h1_u := happly_2nd La (clauseToProp K) (litToProp u)
          (clauseToProp (substClauseVars fU K)) _ _ (hsubA _ (hφL K hKφ))
          (hsub_u La hsubA K hKlen) hszK hszu hszKu
        have hu_eq : (u.1, !(!u.2)) = u := by rcases u with ⟨uv, ub⟩; simp
        obtain ⟨Lb, hgb, hKu_in⟩ := hRedU (pfx0 := pfx0) (φ₀ := φ₀) (b := !u.2) hLav huU2 hM1
          (by simpa only [hu_eq] using h1_u)
          (by rw [hu_eq]; exact fun h => huK ((hfU_mem_u K u.2).1 h)) (hfU_all K hKV)
          (hno_dep_u K hKV (hφE K hKφ)) (by simp [hKlen])
        have hLbv : VarsInPrefix pfx2 Lb := hgb.varsInPrefix hLav
        have hsubB : ∀ δ ∈ L₂, δ ∈ Lb := fun δ hδ => hgb.subset (hsubA δ hδ)
        have hnc_Ks := happly_2nd Lb (clauseToProp (substClauseVars fNu K))
          (Proposition.neg (.atom cond)) (clauseToProp (substClauseVars fStar K)) _ _
          (hgb.subset hKnu_in) (hsub_nu_star Lb hsubB K hKlen) hszKnu hszCn hszKs
        have hc_Ks := happly_2nd Lb (clauseToProp (substClauseVars fU K)) (.atom cond)
          (clauseToProp (substClauseVars fStar K)) _ _ hKu_in
          (hsub_u_star Lb hsubB K hKlen) hszKu hszC hszKs
        have hsp := hSp2 Lb (.atom cond) (clauseToProp (substClauseVars fStar K))
        change FregeBounded Lb (.imp (.imp (.atom cond) (clauseToProp (substClauseVars fStar K)))
          (.imp (.imp (Proposition.neg (.atom cond)) (clauseToProp (substClauseVars fStar K)))
            (clauseToProp (substClauseVars fStar K)))) _ _ at hsp
        obtain ⟨Lc, hgc, hKs_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ₀)
          (pfx1 := pfx2) (L₁ := Lb) (fun _ h => h) hLbv (hfStar_vars K hKV)
          ((hsp.mp hc_Ks).mp hnc_Ks)
        refine ⟨Lc, ((hga.trans hgb).trans hgc).mono ?_ ?_, hKs_in⟩
        · have hlin : (8 * kCS + 4 * nA2' + nSp + 20) ≤ (8 * kCS + 4 * nA2' + nSp + 20) * M ^ 2 :=
            Nat.le_mul_of_pos_right _ (hM1.trans hM2)
          have hmul : 2 * kCS * M ≤ 2 * kCS * M ^ 2 := Nat.mul_le_mul_left _ hM2
          have htot : (8 * kCS + 4 * nA2' + nSp + 20) * M ^ 2 +
              2 * (kRU * M ^ 2) +
              4 * (2 * kCS * M ^ 2) ≤ Kstep * M ^ 2 := by
            have hsum : (8 * kCS + 4 * nA2' + nSp + 20) +
                2 * kRU + 8 * kCS ≤ Kstep := by
              dsimp only [Kstep]; omega
            calc _ = ((8 * kCS + 4 * nA2' + nSp + 20) +
                  2 * kRU + 8 * kCS) * M ^ 2 := by ring
              _ ≤ Kstep * M ^ 2 := Nat.mul_le_mul_right _ hsum
          omega
        · have hBsp : max 1 (propSize (clauseToProp (substClauseVars fStar K))) * BSp2 ≤
              Bstep * M := by
            calc _ ≤ (5 * M) * BSp2 := Nat.mul_le_mul_right BSp2 (by omega)
              _ = (5 * BSp2) * M := by ring
              _ ≤ Bstep * M := Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          have h64 : 64 * M ≤ Bstep * M := Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          have hBRU_M : BRU * M ≤ Bstep * M :=
            Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          have hBCS_M : 5 * BCS * M ≤ Bstep * M :=
            Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          have hBA2_M : BA2' * M ≤ Bstep * M :=
            Nat.mul_le_mul_right M (by dsimp only [Bstep]; omega)
          have hsz1 : propSize (clauseToProp (substClauseVars fStar K)) ≤ Bstep * M := by omega
          have hsz2 : 1 + 1 + 1 + propSize (clauseToProp (substClauseVars fStar K)) + 1 +
              propSize (clauseToProp (substClauseVars fStar K)) + 1 ≤ Bstep * M := by omega
          simp only [propSize_atom, propSize_imp, propSize_bot]
          exact max_le (max_le (max_le (max_le hBCS_M hBA2_M) hBRU_M)
            (max_le (max_le hBCS_M hBA2_M) hBRU_M))
            (max_le (max_le (max_le (max_le hBsp (max_le hBCS_M hBA2_M)) hsz2)
              (max_le hBCS_M hBA2_M)) hsz1)
  -- Fold `hderive_K` over all `K ∈ φ` with `K ∈ χ₀`.
  have hfold_K : ∀ (xs : List (Clause ℕ)), (∀ K ∈ xs, K ∈ φ) →
      ∃ Lφ, IndExtGrows pfx0 φ₀ pfx2 L₂ pfx2 Lφ (xs.length * (Kstep * M ^ 2)) (Bstep * M) ∧
        ∀ K ∈ xs, K ∈ χ₀ → clauseToProp (substClauseVars fStar K) ∈ Lφ := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨L₂, IndExtGrows.refl.mono (by simp) (Nat.zero_le _),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons K rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmemr⟩ := ih fun E hE => hxs E (List.mem_cons_of_mem _ hE)
      by_cases hKχ : K ∈ χ₀
      · obtain ⟨LK, hgK, hKin⟩ := hderive_K Lr (hgr.varsInPrefix hL₂) hgr.subset K
          (hxs K List.mem_cons_self) hKχ
        refine ⟨LK, (hgr.trans hgK).mono
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
          (max_le le_rfl le_rfl), fun E hE hEχ => ?_⟩
        rcases List.mem_cons.1 hE with rfl | hE'
        · exact hKin
        · exact hgK.subset (hmemr E hE' hEχ)
      · refine ⟨Lr, hgr.mono
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega) le_rfl,
          fun E hE hEχ => ?_⟩
        rcases List.mem_cons.1 hE with rfl | hE'
        · exact absurd hEχ hKχ
        · exact hmemr E hE' hEχ
  obtain ⟨Lφ, hgφ, hφ_star⟩ := hfold_K φ (fun _ h => h)
  refine ⟨Lφ, hgφ.mono ?_ le_rfl, hφ_star⟩
  calc φ.length * (Kstep * M ^ 2)
      ≤ M * (Kstep * M ^ 2) := Nat.mul_le_mul_right _ hφ_len
    _ = Kstep * M ^ 3 := by ring

end Papers.arxiv_2505_20069
