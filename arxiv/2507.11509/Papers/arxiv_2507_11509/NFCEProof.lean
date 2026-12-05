module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.NFCEGood
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NFCE Equivalence for the PSPACE-Hardness Game `G_Φ`

Formalization of `lem:trueimplieseq1`, `lem:eq1impliestrue`, and the combined equivalence
`nfceHardInstance_mem_NFCEThreshold_iff` from `sec_lower_bound_PSPACE.tex`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.GameTheory Finset

/-! ### Exact Player Payoffs Under Pure Profiles in `G_Φ` -/

private theorem nfce_purePayoff_player0 {Φ : PrenexDNF} (s : (nfceHardGame Φ).PureProfile) :
    nfcePurePayoff (nfceHardGame Φ) 0 s = 0 := by
  simp only [nfcePurePayoff_eq]
  apply Finset.sum_eq_zero
  intro v _
  split_ifs with hc
  · suffices h0 : (nfceHardGame Φ).payoff v.1 0 = 0 by simp [h0]
    simp only [EFG.payoff_eq]
    rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
        ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
        ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, c, hc', hv_eq⟩ |
        ⟨j, hj, b, c, hc', hv_eq⟩
    · simp [h0, nfceHardGame_getElem?_zero, nfceRootNode_eq]
    · simp [hv_eq, nfceHardGame_getElem?_A Φ hz]
    · simp [hv_eq, nfceHardGame_getElem?_C Φ hz b]
    · simp [hv_eq, nfceHardGame_getElem?_F Φ hz b]
    · simp [hv_eq, nfceHardGame_getElem?_U Φ hj hz b]; split_ifs <;> rfl
    · rw [hv_eq, nfceHardGame_getElem?_FLeaf Φ hz b hk]
      split_ifs
      · exact nfcePayZero_getD _ 0
      · dsimp only; rw [nfcePaySingle_getD _ 1 0 3 (by omega)]; simp
    · rw [hv_eq, nfceHardGame_getElem?_KLeaf Φ hj hz b hc']
      split_ifs
      · dsimp only; rw [nfcePaySingle_getD _ 1 0 3 (by omega)]; simp
      · exact nfcePayZero_getD _ 0
    · rw [hv_eq, nfceHardGame_getElem?_UncLeaf Φ hj b hc']
      interval_cases c
      · simp only; split_ifs
        · rw [nfcePaySingle_getD _ (j + 2) 0 2 (by omega)]; simp
        · exact nfcePayZero_getD _ 0
      · simp only; split_ifs
        · rw [nfcePaySingle_getD _ (j + 2) 0 2 (by omega)]; simp
        · exact nfcePayZero_getD _ 0
      · simp only; rw [nfcePayCheck_getD _ j 0 (by omega)]; simp
  · rfl

/-- Player `1` receives maximal possible payoff on every branch when `s` is a good profile:
no pure deviation `s₁'` for player `1` can increase player `1`'s payoff over `s`. -/
private theorem nfce_purePayoff_player1_le_good {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    {s : (nfceHardGame Φ).PureProfile} (hgood : GoodProfile hwf s)
    (s₁' : (nfceHardGame Φ).PureStrategy ⟨1, by simp [nfceHardGame_numPlayers]⟩) :
    nfcePurePayoff (nfceHardGame Φ) 1
      (Function.update s ⟨1, by simp [nfceHardGame_numPlayers]⟩ s₁') ≤
      nfcePurePayoff (nfceHardGame Φ) 1 s := by
  let s' := Function.update s ⟨1, by simp [nfceHardGame_numPlayers]⟩ s₁'
  obtain ⟨k, hk, hF, hsat, hUunc, hUknow⟩ := hgood
  have hassign_eq : profileAssign Φ s' = profileAssign Φ s := by
    have h01 : (⟨0, by simp [nfceHardGame_numPlayers]⟩ : Fin (nfceHardGame Φ).numPlayers) ≠
        ⟨1, by simp [nfceHardGame_numPlayers]⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    funext z; simp only [profileAssign_apply, s', Function.update_of_ne h01]
  have hU_eq : ∀ j (hj : j < Φ.numRounds)
      (I : (nfceHardGame Φ).InfoSet ⟨j + 2, by simp only [nfceHardGame_numPlayers]; omega⟩),
      s' ⟨j + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ I =
      s ⟨j + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ I := by
    intro j hj I
    have hne : (⟨j + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ :
        Fin (nfceHardGame Φ).numPlayers) ≠
        ⟨1, by simp [nfceHardGame_numPlayers]⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [s', Function.update_of_ne hne]
  have hpay_F : ∀ (s₀ : (nfceHardGame Φ).PureProfile),
      (∑ v : Fin (nfceHardGame Φ).nodes.length,
        if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s₀ v.1 &&
            decide (nfceFLeafBase Φ.numRounds ≤ v.1 ∧
              v.1 < nfceULeafBase Φ.numRounds Φ.terms.length) then
          ((nfceHardGame Φ).chanceReach v.1 : ℝ) * ((nfceHardGame Φ).payoff v.1 1 : ℝ) else 0) =
      ∑ z : Fin (2 * Φ.numRounds),
        let b := profileAssign Φ s₀ z
        let k₀ := (s₀ ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).1
        ((nfceHardGame Φ).chanceReach (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k₀) : ℝ) *
          ((nfceHardGame Φ).payoff (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k₀) 1 : ℝ) := by
    intro s₀
    let k₀ := (s₀ ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).1
    have hk₀ : k₀ < Φ.terms.length :=
      lt_of_lt_of_eq (s₀ ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).2
        (nfce_arity_F hwf)
    let emb : Fin (2 * Φ.numRounds) ↪ Fin (nfceHardGame Φ).nodes.length :=
      ⟨fun z => ⟨nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀,
        nfceHardGame_nodes_length Φ ▸
          (nfceNode_bounds Φ).2.2.2.2.1 z.1 z.2 (profileAssign Φ s₀ z) k₀ hk₀⟩, by
        intro z₁ z₂ heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        simp only [nfceFLeaf_eq] at hval
        have hmul : (2 * z₁.1 + (profileAssign Φ s₀ z₁).toNat) * Φ.terms.length =
            (2 * z₂.1 + (profileAssign Φ s₀ z₂).toNat) * Φ.terms.length := by omega
        have hmpos : 0 < Φ.terms.length := List.length_pos_of_ne_nil hwf.2.1
        have hidx := Nat.eq_of_mul_eq_mul_right hmpos hmul
        apply Fin.ext
        cases h1 : profileAssign Φ s₀ z₁ <;> cases h2 : profileAssign Φ s₀ z₂ <;>
          rw [h1, h2] at hidx <;> dsimp [Bool.toNat] at hidx <;> omega⟩
    let f : Fin (nfceHardGame Φ).nodes.length → ℝ := fun v =>
      if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s₀ v.1 &&
          decide (nfceFLeafBase Φ.numRounds ≤ v.1 ∧
            v.1 < nfceULeafBase Φ.numRounds Φ.terms.length) then
        ((nfceHardGame Φ).chanceReach v.1 : ℝ) * ((nfceHardGame Φ).payoff v.1 1 : ℝ) else 0
    have hsub : (∑ v : Fin (nfceHardGame Φ).nodes.length, f v) =
        ∑ v ∈ Finset.univ.map emb, f v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv_not
      have hfalse : ((nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s₀ v.1 &&
          decide (nfceFLeafBase Φ.numRounds ≤ v.1 ∧
            v.1 < nfceULeafBase Φ.numRounds Φ.terms.length)) = false := by
        by_contra htrue
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at htrue
        rcases htrue with ⟨⟨hleaf, hmatch⟩, hlo, hhi⟩
        rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
            ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
            ⟨z, hz, b, k', hk', hv_eq⟩ | ⟨j, hj, z, hz, b, c, hc', hv_eq⟩ |
            ⟨j, hj, b, c, hc', hv_eq⟩
        · simp only [nfceFLeafBase_eq] at hlo; omega
        · simp only [nfceANode_eq, nfceFLeafBase_eq] at *; omega
        · rw [hv_eq] at hlo; simp only [nfceCNode_eq, nfceFLeafBase_eq] at hlo
          cases b <;> dsimp [Bool.toNat] at hlo <;> omega
        · rw [hv_eq] at hlo; simp only [nfceFNode_eq, nfceFLeafBase_eq] at hlo
          cases b <;> dsimp [Bool.toNat] at hlo <;> omega
        · rw [hv_eq] at hlo; simp only [nfceUNode_eq, nfceUBase_eq, nfceFLeafBase_eq] at hlo
          have h1 : 2 * j * (j + 1) + (4 * j + 4) = 2 * (j + 1) * (j + 2) := by ring
          have h2 : 2 * (j + 1) * (j + 2) ≤ 2 * Φ.numRounds * (Φ.numRounds + 1) := by nlinarith
          cases b <;> dsimp [Bool.toNat] at hlo <;> omega
        · rw [hv_eq, nfce_matches_FLeaf hwf s₀ hz b hk'] at hmatch
          apply hv_not
          rw [Finset.mem_map]
          refine ⟨⟨z, hz⟩, Finset.mem_univ _, Fin.ext ?_⟩
          change nfceFLeaf Φ.numRounds Φ.terms.length z (profileAssign Φ s₀ ⟨z, hz⟩) k₀ = v.1
          simp [hv_eq, hmatch.1, hmatch.2, k₀]
        · rw [hv_eq] at hhi; simp only [nfceKLeaf_eq] at hhi; omega
        · rw [hv_eq] at hhi; simp only [nfceUncLeaf_eq] at hhi; omega
      dsimp only [f]
      rw [hfalse]; rfl
    change (∑ v : Fin (nfceHardGame Φ).nodes.length, f v) = _
    rw [hsub, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro z _
    have hleaf : (nfceHardGame Φ).isLeaf
        (nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀) = true := by
      simp only [EFG.isLeaf_eq]
      rw [nfceHardGame_getElem?_FLeaf Φ z.2 (profileAssign Φ s₀ z) hk₀]
    have hmatch : nfceMatchesProfile (nfceHardGame Φ) s₀
        (nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀) = true := by
      rw [nfce_matches_FLeaf hwf s₀ z.2 (profileAssign Φ s₀ z) hk₀]
      exact ⟨rfl, rfl⟩
    have hlo : nfceFLeafBase Φ.numRounds ≤
        nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀ := by
      simp only [nfceFLeaf_eq]; omega
    have hhi : nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀ <
        nfceULeafBase Φ.numRounds Φ.terms.length := by
      simp only [nfceFLeaf_eq, nfceULeafBase_eq]
      have h1 : (2 * z.1 + (profileAssign Φ s₀ z).toNat) + 1 ≤ 4 * Φ.numRounds := by
        cases profileAssign Φ s₀ z <;> dsimp [Bool.toNat] <;> omega
      have h2 : (2 * z.1 + (profileAssign Φ s₀ z).toNat) * Φ.terms.length + Φ.terms.length ≤
          4 * Φ.numRounds * Φ.terms.length := by nlinarith
      omega
    have hcond : ((nfceHardGame Φ).isLeaf
          (nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀) &&
        nfceMatchesProfile (nfceHardGame Φ) s₀
          (nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀) &&
        decide (nfceFLeafBase Φ.numRounds ≤
          nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀ ∧
          nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀ <
            nfceULeafBase Φ.numRounds Φ.terms.length)) = true := by
      simp [hleaf, hmatch, hlo, hhi]
    have hemb : (emb z).1 =
        nfceFLeaf Φ.numRounds Φ.terms.length z.1 (profileAssign Φ s₀ z) k₀ := rfl
    dsimp only [f]
    rw [hemb, hcond]
    rfl
  have hsplit : ∀ (s₀ : (nfceHardGame Φ).PureProfile),
      nfcePurePayoff (nfceHardGame Φ) 1 s₀ =
        (∑ v : Fin (nfceHardGame Φ).nodes.length,
          if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s₀ v.1 &&
              decide (nfceFLeafBase Φ.numRounds ≤ v.1 ∧
                v.1 < nfceULeafBase Φ.numRounds Φ.terms.length) then
            ((nfceHardGame Φ).chanceReach v.1 : ℝ) * ((nfceHardGame Φ).payoff v.1 1 : ℝ) else 0) +
        (∑ v : Fin (nfceHardGame Φ).nodes.length,
          if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s₀ v.1 &&
              !decide (nfceFLeafBase Φ.numRounds ≤ v.1 ∧
                v.1 < nfceULeafBase Φ.numRounds Φ.terms.length) then
            ((nfceHardGame Φ).chanceReach v.1 : ℝ) *
              ((nfceHardGame Φ).payoff v.1 1 : ℝ) else 0) := by
    intro s₀
    simp only [nfcePurePayoff_eq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hF' : nfceFLeafBase Φ.numRounds ≤ v.1 ∧
        v.1 < nfceULeafBase Φ.numRounds Φ.terms.length <;>
      cases (nfceHardGame Φ).isLeaf v.1 <;> cases nfceMatchesProfile (nfceHardGame Φ) s₀ v.1 <;>
        simp [hF']
  have hnonF_eq :
      (∑ v : Fin (nfceHardGame Φ).nodes.length,
        if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s' v.1 &&
            !decide (nfceFLeafBase Φ.numRounds ≤ v.1 ∧
              v.1 < nfceULeafBase Φ.numRounds Φ.terms.length) then
          ((nfceHardGame Φ).chanceReach v.1 : ℝ) * ((nfceHardGame Φ).payoff v.1 1 : ℝ) else 0) =
      (∑ v : Fin (nfceHardGame Φ).nodes.length,
        if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 &&
            !decide (nfceFLeafBase Φ.numRounds ≤ v.1 ∧
              v.1 < nfceULeafBase Φ.numRounds Φ.terms.length) then
          ((nfceHardGame Φ).chanceReach v.1 : ℝ) * ((nfceHardGame Φ).payoff v.1 1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases hF' : nfceFLeafBase Φ.numRounds ≤ v.1 ∧
        v.1 < nfceULeafBase Φ.numRounds Φ.terms.length
    · simp [hF']
    · rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
          ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
          ⟨z, hz, b, k', hk', hv_eq⟩ | ⟨j, hj, z, hz, b, c, hc', hv_eq⟩ |
          ⟨j, hj, b, c, hc', hv_eq⟩
      · have hnl : (nfceHardGame Φ).isLeaf v.1 = false := by
          simp only [EFG.isLeaf_eq]; rw [h0, nfceHardGame_getElem?_zero]; rfl
        simp [hnl]
      · have hnl : (nfceHardGame Φ).isLeaf v.1 = false := by
          simp only [EFG.isLeaf_eq]; rw [hv_eq, nfceHardGame_getElem?_A Φ hz]
        simp [hnl]
      · have hnl : (nfceHardGame Φ).isLeaf v.1 = false := by
          simp only [EFG.isLeaf_eq]; rw [hv_eq, nfceHardGame_getElem?_C Φ hz b]
        simp [hnl]
      · have hnl : (nfceHardGame Φ).isLeaf v.1 = false := by
          simp only [EFG.isLeaf_eq]; rw [hv_eq, nfceHardGame_getElem?_F Φ hz b]
        simp [hnl]
      · have hnl : (nfceHardGame Φ).isLeaf v.1 = false := by
          simp only [EFG.isLeaf_eq]; rw [hv_eq,
            nfceHardGame_getElem?_U Φ hj hz b]; split_ifs <;> rfl
        simp [hnl]
      · exfalso; apply hF'
        refine ⟨by rw [hv_eq]; simp only [nfceFLeaf_eq]; omega, ?_⟩
        rw [hv_eq]; simp only [nfceFLeaf_eq, nfceULeafBase_eq]
        have h1 : (2 * z + b.toNat) + 1 ≤ 4 * Φ.numRounds := by
          cases b <;> dsimp [Bool.toNat] <;> omega
        have h2 : (2 * z + b.toNat) * Φ.terms.length + Φ.terms.length ≤
            4 * Φ.numRounds * Φ.terms.length := by nlinarith
        omega
      · have hm : nfceMatchesProfile (nfceHardGame Φ) s' v.1 =
            nfceMatchesProfile (nfceHardGame Φ) s v.1 := by
          apply Bool.eq_iff_iff.mpr
          rw [hv_eq, nfce_matches_KLeaf hwf s' hj hz b hc', nfce_matches_KLeaf hwf s hj hz b hc',
            hassign_eq, hU_eq j hj]
        rw [hm]
      · have hm : nfceMatchesProfile (nfceHardGame Φ) s' v.1 =
            nfceMatchesProfile (nfceHardGame Φ) s v.1 := by
          apply Bool.eq_iff_iff.mpr
          rw [hv_eq, nfce_matches_UncLeaf hwf s' hj b hc', nfce_matches_UncLeaf hwf s hj b hc',
            hassign_eq, hU_eq j hj]
        rw [hm]
  rw [hsplit s', hsplit s, hnonF_eq, hpay_F s', hpay_F s]
  refine add_le_add (Finset.sum_le_sum fun z _ => ?_) le_rfl
  rw [hassign_eq, hF]
  let b := profileAssign Φ s z
  let k' := (s' ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).1
  have hk' : k' < Φ.terms.length :=
    lt_of_lt_of_eq (s' ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).2
      (nfce_arity_F hwf)
  have hcr_eq : (nfceHardGame Φ).chanceReach (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k') =
      (nfceHardGame Φ).chanceReach (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k) := by
    rw [nfce_chanceReach_FLeaf hwf z.2 b hk', nfce_chanceReach_FLeaf hwf z.2 b hk]
  have hcr_nn : (0 : ℝ) ≤
      ((nfceHardGame Φ).chanceReach (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k) : ℝ) := by
    rw [nfce_chanceReach_FLeaf hwf z.2 b hk]
    positivity
  have hpay_s : ((nfceHardGame Φ).payoff (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k) 1 : ℝ) =
      3 := by
    simp only [EFG.payoff_eq]
    rw [nfceHardGame_getElem?_FLeaf Φ z.2 b hk]
    have hnotfal : litFalsifiesTerm z.1 b Φ.terms[k] = false := by
      simp only [litFalsifiesTerm_eq]
      rw [List.any_eq_false]
      intro l hl
      have hl' := hsat l hl
      simp only [decide_eq_true_eq, Bool.and_eq_true, not_and]
      rintro hl_eq hne
      rw [hl_eq] at hl'
      simp only [extendAssign_apply, z.2, ↓reduceDIte] at hl'
      change b = l.2 at hl'
      rw [hl'] at hne
      cases l.2 <;> simp at hne
    rw [hnotfal]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nfcePaySingle_getD _ 1 1 3 (by omega)]
    simp
  have hpay_s' : ((nfceHardGame Φ).payoff (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k') 1 : ℝ) ≤
      3 := by
    simp only [EFG.payoff_eq]
    rw [nfceHardGame_getElem?_FLeaf Φ z.2 b hk']
    cases litFalsifiesTerm z.1 b Φ.terms[k'] with
    | true =>
      simp only [↓reduceIte]
      rw [nfcePayZero_getD]
      norm_num
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [nfcePaySingle_getD _ 1 1 3 (by omega)]
      simp
  change ((nfceHardGame Φ).chanceReach (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k') : ℝ) *
      ((nfceHardGame Φ).payoff (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k') 1 : ℝ) ≤
    ((nfceHardGame Φ).chanceReach (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k) : ℝ) *
      ((nfceHardGame Φ).payoff (nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k) 1 : ℝ)
  rw [hcr_eq, hpay_s]
  exact mul_le_mul_of_nonneg_left hpay_s' hcr_nn

/-- Exact payoff of universal player `j + 2` under any pure profile `s` in `G_Φ`: only the
`y_j`-uncertainty gadget (`nfceUncLeaf n m j b c`) contributes. -/
private theorem nfce_purePayoff_univ {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (j : Fin Φ.numRounds) (s : (nfceHardGame Φ).PureProfile) :
    nfcePurePayoff (nfceHardGame Φ) (j.1 + 2) s =
      ((nfceHardGame Φ).chanceReach
        (nfceUncLeaf Φ.numRounds Φ.terms.length j.1
          (profileAssign Φ s ⟨2 * j.1 + 1, by omega⟩) 0) : ℝ) *
      (if (s ⟨j.1 + 2, by simp only [nfceHardGame]; omega⟩
            ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).1 = 0 then
          if profileAssign Φ s ⟨2 * j.1 + 1, by omega⟩ = false then 2 else 0
        else if (s ⟨j.1 + 2, by simp only [nfceHardGame]; omega⟩
            ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).1 = 1 then
          if profileAssign Φ s ⟨2 * j.1 + 1, by omega⟩ = true then 2 else 0
        else 1) := by
  let b := profileAssign Φ s ⟨2 * j.1 + 1, by omega⟩
  let c := (s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩
    ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).1
  have hc : c < 3 :=
    lt_of_lt_of_eq (s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩
      ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).2 (nfce_arity_U_unc hwf j.2)
  let v₀ : Fin (nfceHardGame Φ).nodes.length :=
    ⟨nfceUncLeaf Φ.numRounds Φ.terms.length j.1 b c, nfceHardGame_nodes_length Φ ▸
      (nfceNode_bounds Φ).2.2.2.2.2.2 j.1 j.2 b c hc⟩
  simp only [nfcePurePayoff_eq]
  rw [Finset.sum_eq_single v₀]
  · have hleaf : (nfceHardGame Φ).isLeaf v₀.1 = true := by
      simp [EFG.isLeaf_eq, v₀, nfceHardGame_getElem?_UncLeaf Φ j.2 b hc]
    have hmatch : nfceMatchesProfile (nfceHardGame Φ) s v₀.1 = true :=
      (nfce_matches_UncLeaf hwf s j.2 b hc).mpr ⟨rfl, rfl⟩
    simp only [hleaf, hmatch, Bool.and_self, ↓reduceIte]
    have hcr : (nfceHardGame Φ).chanceReach v₀.1 =
        (nfceHardGame Φ).chanceReach (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 b 0) := by
      rw [nfce_chanceReach_UncLeaf hwf j.2 b hc, nfce_chanceReach_UncLeaf hwf j.2 b (by omega)]
    rw [hcr]
    congr 1
    change ((nfceHardGame Φ).payoff
      (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 b c) (j.1 + 2) : ℝ) =
      (if c = 0 then if b = false then 2 else 0
       else if c = 1 then if b = true then 2 else 0 else 1)
    simp only [EFG.payoff_eq]
    rw [nfceHardGame_getElem?_UncLeaf Φ j.2 b hc]
    interval_cases c
    · simp only [↓reduceIte]; split_ifs
      · rw [nfcePaySingle_getD Φ.numRounds (j.1 + 2) (j.1 + 2) 2 (by omega)]; simp
      · rw [nfcePayZero_getD]; simp
    · simp only [Nat.one_ne_zero, ↓reduceIte]; split_ifs
      · rw [nfcePaySingle_getD Φ.numRounds (j.1 + 2) (j.1 + 2) 2 (by omega)]; simp
      · rw [nfcePayZero_getD]; simp
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
      rw [nfcePayCheck_getD Φ.numRounds j.1 (j.1 + 2) (by omega)]
      simp [show j.1 + 2 ≠ 1 by omega]
  · intro v _ hne
    split_ifs with hcond
    · rw [Bool.and_eq_true] at hcond
      suffices h0 : (nfceHardGame Φ).payoff v.1 (j.1 + 2) = 0 by simp [h0]
      simp only [EFG.payoff_eq]
      rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
          ⟨z, hz, b', hv_eq⟩ | ⟨z, hz, b', hv_eq⟩ | ⟨j', hj', z, hz, b', hv_eq⟩ |
          ⟨z, hz, b', k, hk, hv_eq⟩ | ⟨j', hj', z, hz, b', d, hd, hv_eq⟩ |
          ⟨j', hj', b', d, hd, hv_eq⟩
      · simp [h0, nfceHardGame_getElem?_zero, nfceRootNode_eq]
      · simp [hv_eq, nfceHardGame_getElem?_A Φ hz]
      · simp [hv_eq, nfceHardGame_getElem?_C Φ hz b']
      · simp [hv_eq, nfceHardGame_getElem?_F Φ hz b']
      · simp [hv_eq, nfceHardGame_getElem?_U Φ hj' hz b']; split_ifs <;> rfl
      · rw [hv_eq, nfceHardGame_getElem?_FLeaf Φ hz b' hk]
        split_ifs
        · exact nfcePayZero_getD _ _
        · dsimp only; rw [nfcePaySingle_getD Φ.numRounds 1 (j.1 + 2) 3 (by omega)]
          simp [show j.1 + 2 ≠ 1 by omega]
      · rw [hv_eq, nfceHardGame_getElem?_KLeaf Φ hj' hz b' hd]
        split_ifs
        · dsimp only; rw [nfcePaySingle_getD Φ.numRounds 1 (j.1 + 2) 3 (by omega)]
          simp [show j.1 + 2 ≠ 1 by omega]
        · exact nfcePayZero_getD _ _
      · by_cases hjj : j' = j.1
        · subst hjj
          rw [hv_eq, nfce_matches_UncLeaf hwf s j.2 b' hd] at hcond
          exfalso; apply hne; apply Fin.ext
          change v.1 = nfceUncLeaf Φ.numRounds Φ.terms.length j.1 b c
          simp [hv_eq, hcond.2.1, hcond.2.2, b, c]
        · rw [hv_eq, nfceHardGame_getElem?_UncLeaf Φ hj' b' hd]
          interval_cases d
          · simp only; split_ifs
            · rw [nfcePaySingle_getD Φ.numRounds (j' + 2) (j.1 + 2) 2 (by omega)]
              simp [Ne.symm hjj]
            · exact nfcePayZero_getD _ _
          · simp only; split_ifs
            · rw [nfcePaySingle_getD Φ.numRounds (j' + 2) (j.1 + 2) 2 (by omega)]
              simp [Ne.symm hjj]
            · exact nfcePayZero_getD _ _
          · simp only; rw [nfcePayCheck_getD Φ.numRounds j' (j.1 + 2) (by omega)]
            simp [show j.1 + 2 ≠ 1 by omega, Ne.symm hjj]
    · rfl
  · intro h; exact absurd (Finset.mem_univ v₀) h

/-! ### Main Equivalence (`lem:trueimplieseq1` and `lem:eq1impliestrue`) -/

/-- **Proposition (`lem:trueimplieseq1`)**: If a well-formed prenex DNF formula `Φ` is true, then
`G_Φ` admits an NFCE with social welfare `3`. -/
theorem lem_trueimplieseq1 {Φ : PrenexDNF} (hwf : Φ.WellFormed) (htrue : Φ.IsTrue) :
    ∃ μ : (nfceHardGame Φ).PureProfile → ℝ,
      (nfceHardGame Φ).IsNFCE μ ∧ (nfceHardInstance Φ).objValue μ = 3 := by
  classical
  obtain ⟨P, hP⟩ := (prop_minimalproof hwf).mp htrue
  have hex_good : ∀ θ ∈ P,
      ∃ s : (nfceHardGame Φ).PureProfile, GoodProfile hwf s ∧ profileAssign Φ s = θ := by
    intro θ hθ
    obtain ⟨t, ht_mem, hsat⟩ := hP.1.2.1 θ hθ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht_mem
    obtain ⟨s, ⟨hgs, hass⟩, _⟩ := rem_getGoodProfile hwf θ hk hsat
    exact ⟨s, ⟨k, hgs⟩, hass⟩
  let σ : (Fin (2 * Φ.numRounds) → Bool) → (nfceHardGame Φ).PureProfile := fun θ =>
    if hθ : θ ∈ P then Classical.choose (hex_good θ hθ) else
      let θ₀ := Classical.choose hP.1.1
      Classical.choose (hex_good θ₀ (Classical.choose_spec hP.1.1))
  have hσ_spec : ∀ θ (hθ : θ ∈ P), GoodProfile hwf (σ θ) ∧ profileAssign Φ (σ θ) = θ := by
    intro θ hθ; simp only [σ, hθ, ↓reduceDIte]; exact Classical.choose_spec (hex_good θ hθ)
  have hσ_inj : Set.InjOn σ (P : Set (Fin (2 * Φ.numRounds) → Bool)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have ha1 := (hσ_spec θ₁ h₁).2
    have ha2 := (hσ_spec θ₂ h₂).2
    rw [heq] at ha1
    exact ha1.symm.trans ha2
  let S : Finset (nfceHardGame Φ).PureProfile := P.image σ
  have hS_ne : S.Nonempty := hP.1.1.image σ
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  let pr : ℝ := (S.card : ℝ)⁻¹
  have hpr_pos : 0 < pr := inv_pos.mpr hS_pos
  have hpr_nonneg : 0 ≤ pr := le_of_lt hpr_pos
  let μ : (nfceHardGame Φ).PureProfile → ℝ := fun s => if s ∈ S then pr else 0
  have hμ : IsMixedStrategy μ := by
    refine isMixedStrategy_iff.mpr ⟨fun s => by dsimp only [μ]; split_ifs <;> linarith, ?_⟩
    simp only [μ, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, pr]
    exact mul_inv_cancel₀ hS_pos.ne'
  have hsupp : ∀ s, 0 < μ s ↔ s ∈ S := by
    intro s
    dsimp only [μ]
    split_ifs with hs
    · exact ⟨fun _ => hs, fun _ => hpr_pos⟩
    · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hs⟩
  have hgood_supp : ∀ s, 0 < μ s → GoodProfile hwf s := by
    intro s hs
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp ((hsupp s).mp hs)
    exact (hσ_spec θ hθ).1
  have hsw3 : (nfceHardInstance Φ).objValue μ = 3 :=
    (cor_value1plan hwf hμ).1.mpr hgood_supp
  refine ⟨μ, (nfce_isNFCE_iff_purePayoff (nfceHardGame Φ) μ).mpr ⟨hμ, ?_⟩, hsw3⟩
  intro p s_rec s_dev
  by_cases hp0 : p.1 = 0
  · have hpEq : p = ⟨0, by simp [nfceHardGame_numPlayers]⟩ := Fin.ext hp0
    subst hpEq
    simp [nfce_purePayoff_player0]
  · by_cases hp1 : p.1 = 1
    · have hpEq : p = ⟨1, by simp [nfceHardGame_numPlayers]⟩ := Fin.ext hp1
      subst hpEq
      apply Finset.sum_le_sum
      intro s _
      split_ifs with hmatch
      · rcases eq_or_lt_of_le (hμ.nonneg s) with h0 | hpos
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left
            (nfce_purePayoff_player1_le_good hwf (hgood_supp s hpos) s_dev) (hμ.nonneg s)
      · exact le_rfl
    · obtain ⟨j, rfl⟩ : ∃ j : Fin Φ.numRounds,
          p = ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ := by
        refine ⟨⟨p.1 - 2, ?_⟩, Fin.ext (by dsimp; omega)⟩
        have hp := p.2; simp only [nfceHardGame_numPlayers] at hp; omega
      have hsub := (rem_minExpProofSubtree hP).2
      by_cases hex : ∃ θ₀ ∈ P, σ θ₀ ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec
      · obtain ⟨θ₀, hθ₀, hrec₀⟩ := hex
        have hrec_iff : ∀ θ ∈ P,
            σ θ ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec ↔
              assignAgreeBelow (2 * j.1 + 1) θ θ₀ := by
          intro θ hθ
          obtain ⟨_, _, _, _, hUunc, hUknow⟩ := (hσ_spec θ hθ).1
          obtain ⟨_, _, _, _, hUunc₀, hUknow₀⟩ := (hσ_spec θ₀ hθ₀).1
          have hass := (hσ_spec θ hθ).2
          have hass₀ := (hσ_spec θ₀ hθ₀).2
          constructor
          · intro heq z hz
            have h1 := hUknow j z.1 hz
            have h2 := hUknow₀ j z.1 hz
            rw [hass] at h1; rw [hass₀] at h2
            rw [heq, ← hrec₀] at h1
            have hto : (θ z).toNat = (θ₀ z).toNat := h1.symm.trans h2
            cases hA : θ z <;> cases hB : θ₀ z <;> simp_all
          · intro hag
            rw [← hrec₀]
            funext I
            apply Fin.ext
            have hIle := infoSetsList_U_le j.2 I.2
            by_cases hIeq : I.1 = 2 * j.1 + 1
            · have hIEq : I = ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩ := Subtype.ext hIeq
              rw [hIEq, hUunc j, hUunc₀ j]
            · have hzlt : I.1 < 2 * j.1 + 1 := by omega
              have hIEq : I = ⟨I.1, mem_infoSetsList_U Φ j.2 (by omega)⟩ := Subtype.ext rfl
              rw [hIEq, hUknow j I.1 hzlt, hUknow₀ j I.1 hzlt, hass, hass₀,
                hag ⟨I.1, by omega⟩ hzlt]
        let w : ℝ := ((nfceHardGame Φ).chanceReach
          (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 false 0) : ℝ)
        have hw_eq : ∀ b : Bool,
            ((nfceHardGame Φ).chanceReach
              (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 b 0) : ℝ) = w := by
          intro b; dsimp only [w]
          rw [nfce_chanceReach_UncLeaf hwf j.2 b (by omega),
            nfce_chanceReach_UncLeaf hwf j.2 false (by omega)]
        have hw_nonneg : 0 ≤ w := by
          have := r_allreachable hwf ⟨nfceUncLeaf Φ.numRounds Φ.terms.length j.1 false 0,
            nfceHardGame_nodes_length Φ ▸
              (nfceNode_bounds Φ).2.2.2.2.2.2 j.1 j.2 false 0 (by omega)⟩
          have hpos : (0 : ℚ) ≤ (nfceHardGame Φ).chanceReach
              (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 false 0) :=
            le_trans (by positivity) this
          change (0 : ℝ) ≤ (((nfceHardGame Φ).chanceReach
            (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 false 0) : ℚ) : ℝ)
          exact_mod_cast hpos
        have hsum_P : ∀ f : (nfceHardGame Φ).PureProfile → ℝ,
            (∑ s : (nfceHardGame Φ).PureProfile,
              if s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec then
                μ s * f s else 0) =
            pr * ∑ θ ∈ P.filter (fun θ => assignAgreeBelow (2 * j.1 + 1) θ θ₀), f (σ θ) := by
          intro f
          calc ∑ s : (nfceHardGame Φ).PureProfile,
                (if s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec then
                  μ s * f s else 0)
              = ∑ s ∈ S, if s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec then
                  pr * f s else 0 := by
                rw [← Finset.sum_subset (Finset.subset_univ S)]
                · refine Finset.sum_congr rfl fun s hs => by simp [μ, hs]
                · intro s _ hs; simp [μ, hs]
            _ = ∑ θ ∈ P, if σ θ ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ =
              s_rec then
                  pr * f (σ θ) else 0 := Finset.sum_image fun _ h1 _ h2 => hσ_inj h1 h2
            _ = ∑ θ ∈ P, if assignAgreeBelow (2 * j.1 + 1) θ θ₀ then pr * f (σ θ) else 0 := by
                refine Finset.sum_congr rfl fun θ hθ => by simp [hrec_iff θ hθ]
            _ = ∑ θ ∈ P.filter (fun θ => assignAgreeBelow (2 * j.1 + 1) θ θ₀),
                  pr * f (σ θ) := (Finset.sum_filter ..).symm
            _ = pr * ∑ θ ∈ P.filter (fun θ => assignAgreeBelow (2 * j.1 + 1) θ θ₀),
                  f (σ θ) := (Finset.mul_sum ..).symm
        rw [hsum_P, hsum_P]
        apply mul_le_mul_of_nonneg_left _ hpr_nonneg
        let F := P.filter fun θ => assignAgreeBelow (2 * j.1 + 1) θ θ₀
        let F₀ := P.filter fun θ => assignAgreeBelow (2 * j.1 + 1) θ θ₀ ∧
          θ ⟨2 * j.1 + 1, by omega⟩ = false
        let F₁ := P.filter fun θ => assignAgreeBelow (2 * j.1 + 1) θ θ₀ ∧
          θ ⟨2 * j.1 + 1, by omega⟩ = true
        have hF_card : F.card = 2 * 2 ^ (Φ.numRounds - 1 - j.1) := by
          have hdisj : Disjoint F₀ F₁ := by
            rw [Finset.disjoint_left]; intro θ h0 h1
            have a0 := (Finset.mem_filter.mp h0).2.2
            have a1 := (Finset.mem_filter.mp h1).2.2
            rw [a0] at a1; cases a1
          have hun : F = F₀ ∪ F₁ := by
            ext θ; simp only [F, F₀, F₁, Finset.mem_union, Finset.mem_filter]
            cases θ ⟨2 * j.1 + 1, by omega⟩ <;> simp
          rw [hun, Finset.card_union_of_disjoint hdisj, hsub j θ₀ hθ₀ false, hsub j θ₀ hθ₀ true]
          ring
        have hRHS : (∑ θ ∈ F, nfcePurePayoff (nfceHardGame Φ) (j.1 + 2) (σ θ)) =
            (F.card : ℝ) * w := by
          have heach : ∀ θ ∈ F, nfcePurePayoff (nfceHardGame Φ) (j.1 + 2) (σ θ) = w := by
            intro θ hθ
            have hθP := (Finset.mem_filter.mp hθ).1
            obtain ⟨_, _, _, _, hUunc, _⟩ := (hσ_spec θ hθP).1
            rw [nfce_purePayoff_univ hwf j (σ θ), hw_eq, hUunc j]; simp
          rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
        let c_dev := (s_dev ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).1
        have hc_dev : c_dev < 3 :=
          lt_of_lt_of_eq (s_dev ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).2
            (nfce_arity_U_unc hwf j.2)
        have hLHS_each : ∀ θ ∈ F,
            nfcePurePayoff (nfceHardGame Φ) (j.1 + 2)
              (Function.update (σ θ) ⟨j.1 +
                2, by simp only [nfceHardGame_numPlayers]; omega⟩ s_dev) =
            w * (if c_dev = 0 then
                if θ ⟨2 * j.1 + 1, by omega⟩ = false then 2 else 0
              else if c_dev = 1 then
                if θ ⟨2 * j.1 + 1, by omega⟩ = true then 2 else 0
              else 1) := by
          intro θ hθ
          have hθP := (Finset.mem_filter.mp hθ).1
          rw [nfce_purePayoff_univ hwf j, hw_eq]
          have hass_upd : profileAssign Φ
              (Function.update (σ θ) ⟨j.1 +
                2, by simp only [nfceHardGame_numPlayers]; omega⟩ s_dev) = θ := by
            have h0 : profileAssign Φ
                (Function.update (σ θ) ⟨j.1 +
                  2, by simp only [nfceHardGame_numPlayers]; omega⟩ s_dev) =
                profileAssign Φ (σ θ) := by
              funext z; simp only [profileAssign_apply]
              have hne : (⟨0,
                by simp [nfceHardGame_numPlayers]⟩ : Fin (nfceHardGame Φ).numPlayers) ≠
                  ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              rw [Function.update_of_ne hne]
            exact h0.trans (hσ_spec θ hθP).2
          rw [hass_upd]
          simp [c_dev]
        rw [Finset.sum_congr rfl hLHS_each, hRHS]
        interval_cases c_dev
        · simp only [↓reduceIte]
          have hsum0 : (∑ θ ∈ F, w * (if θ ⟨2 * j.1 + 1, by omega⟩ = false then (2 : ℝ) else 0)) =
              (F₀.card : ℝ) * (w * 2) := by
            have hfilt : F₀ = F.filter (fun θ => θ ⟨2 * j.1 + 1, by omega⟩ = false) := by
              ext θ; simp [F, F₀, and_assoc]
            simp only [mul_ite, mul_zero, ← Finset.sum_filter, ← hfilt,
              Finset.sum_const, nsmul_eq_mul]
          rw [hsum0, hsub j θ₀ hθ₀ false, hF_card]; push_cast; linarith
        · simp only [Nat.one_ne_zero, ↓reduceIte]
          have hsum1 : (∑ θ ∈ F, w * (if θ ⟨2 * j.1 + 1, by omega⟩ = true then (2 : ℝ) else 0)) =
              (F₁.card : ℝ) * (w * 2) := by
            have hfilt : F₁ = F.filter (fun θ => θ ⟨2 * j.1 + 1, by omega⟩ = true) := by
              ext θ; simp [F, F₁, and_assoc]
            simp only [mul_ite, mul_zero, ← Finset.sum_filter, ← hfilt,
              Finset.sum_const, nsmul_eq_mul]
          rw [hsum1, hsub j θ₀ hθ₀ true, hF_card]; push_cast; linarith
        · simp [Finset.sum_const, nsmul_eq_mul]
      · have hzero : ∀ f : (nfceHardGame Φ).PureProfile → ℝ,
            (∑ s : (nfceHardGame Φ).PureProfile,
              if s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec then
                μ s * f s else 0) = 0 := by
          intro f
          apply Finset.sum_eq_zero
          intro s _
          split_ifs with hmatch
          · have hnot : s ∉ S := by
              intro hsS
              obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hsS
              exact hex ⟨θ, hθ, hmatch⟩
            simp [μ, hnot]
          · rfl
        rw [hzero, hzero]

/-- **Proposition (`lem:eq1impliestrue`)**: If `G_Φ` admits an NFCE `μ` with social welfare `≥ 3`,
then `Φ` is true. -/
theorem lem_eq1impliestrue {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    {μ : (nfceHardGame Φ).PureProfile → ℝ} (hnfce : (nfceHardGame Φ).IsNFCE μ)
    (hge : (nfceHardInstance Φ).objValue μ ≥ 3) :
    Φ.IsTrue := by
  classical
  obtain ⟨hμ, hdev_all⟩ := (nfce_isNFCE_iff_purePayoff (nfceHardGame Φ) μ).mp hnfce
  have hgood : ∀ s, 0 < μ s → GoodProfile hwf s := (cor_value1plan hwf hμ).2.mp hge
  let P : Finset (Fin (2 * Φ.numRounds) → Bool) :=
    (Finset.univ.filter fun s : (nfceHardGame Φ).PureProfile => 0 < μ s).image (profileAssign Φ)
  refine Φ.isTrue_of_isExplicitProof hwf (P := P) ⟨?_, ?_, ?_⟩
  · have hex_pos : ∃ s : (nfceHardGame Φ).PureProfile, 0 < μ s := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ s : (nfceHardGame Φ).PureProfile, μ s = 0 :=
        Finset.sum_eq_zero fun s _ => le_antisymm (hnone s) (hμ.nonneg s)
      linarith [hμ.sum_eq_one]
    obtain ⟨s, hs⟩ := hex_pos
    exact ⟨profileAssign Φ s,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩
  · intro θ hθ
    obtain ⟨s, hs_filt, rfl⟩ := Finset.mem_image.mp hθ
    have hs := (Finset.mem_filter.mp hs_filt).2
    obtain ⟨k, hk, _, hsat, _, _⟩ := hgood s hs
    exact ⟨Φ.terms[k], List.getElem_mem hk, hsat⟩
  · intro θ₀ hθ₀ j
    obtain ⟨s₀, hs₀_filt, rfl⟩ := Finset.mem_image.mp hθ₀
    have hs₀ := (Finset.mem_filter.mp hs₀_filt).2
    by_contra hno_flip
    push Not at hno_flip
    let b₀ := profileAssign Φ s₀ ⟨2 * j.1 + 1, by omega⟩
    let s_rec := s₀ ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩
    have hforced : ∀ s, 0 < μ s →
        s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec →
        profileAssign Φ s ⟨2 * j.1 + 1, by omega⟩ = b₀ := by
      intro s hs hrec
      obtain ⟨_, _, _, _, _, hUknow⟩ := hgood s hs
      obtain ⟨_, _, _, _, _, hUknow₀⟩ := hgood s₀ hs₀
      have hag : assignAgreeBelow (2 * j.1 + 1) (profileAssign Φ s) (profileAssign Φ s₀) := by
        intro z hz
        have h1 := hUknow j z.1 hz
        have h2 := hUknow₀ j z.1 hz
        rw [hrec] at h1
        have hto : (profileAssign Φ s z).toNat = (profileAssign Φ s₀ z).toNat := h1.symm.trans h2
        cases hA : profileAssign Φ s z <;> cases hB : profileAssign Φ s₀ z <;> simp_all
      have hmemP : profileAssign Φ s ∈ P :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      have hnotflip := hno_flip (profileAssign Φ s) hmemP hag
      cases hA : profileAssign Φ s ⟨2 * j.1 + 1, by omega⟩ <;>
        cases hB : b₀ <;> simp_all [b₀]
    let s_dev : (nfceHardGame Φ).PureStrategy
      ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ :=
      fun I =>
        if hI : I.1 = 2 * j.1 + 1 then
          ⟨b₀.toNat, by
            have har : (nfceHardGame Φ).arity (j.1 + 2) I.1 = 3 := by
              have h1 : (nfceHardGame Φ).arity (j.1 + 2) I.1 =
                  (nfceHardGame Φ).arity (j.1 + 2) (2 * j.1 + 1) := by rw [hI]
              exact h1.trans (nfce_arity_U_unc hwf j.2)
            rw [har]; cases b₀ <;> simp⟩
        else s_rec I
    have hdev_ineq := hdev_all ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ s_rec s_dev
    let w : ℝ := ((nfceHardGame Φ).chanceReach
      (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 false 0) : ℝ)
    have hw_pos : 0 < w := by
      have hr := r_allreachable hwf ⟨nfceUncLeaf Φ.numRounds Φ.terms.length j.1 false 0,
        nfceHardGame_nodes_length Φ ▸
          (nfceNode_bounds Φ).2.2.2.2.2.2 j.1 j.2 false 0 (by omega)⟩
      have h1 : (0 : ℚ) < 1 / (2 * (Φ.numRounds : ℚ) * ((Φ.numRounds : ℚ) + 1)) := by
        have : (0 : ℚ) < (Φ.numRounds : ℚ) := by exact_mod_cast hwf.1
        positivity
      have hq : (0 : ℚ) < (nfceHardGame Φ).chanceReach
          (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 false 0) := lt_of_lt_of_le h1 hr
      change (0 : ℝ) < (((nfceHardGame Φ).chanceReach
        (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 false 0) : ℚ) : ℝ)
      exact_mod_cast hq
    have hw_eq : ∀ b : Bool,
        ((nfceHardGame Φ).chanceReach
          (nfceUncLeaf Φ.numRounds Φ.terms.length j.1 b 0) : ℝ) = w := by
      intro b; dsimp only [w]
      rw [nfce_chanceReach_UncLeaf hwf j.2 b (by omega),
        nfce_chanceReach_UncLeaf hwf j.2 false (by omega)]
    have hLHS : (∑ s : (nfceHardGame Φ).PureProfile,
        if s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec then
          μ s * nfcePurePayoff (nfceHardGame Φ) (j.1 + 2)
            (Function.update s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ s_dev)
        else 0) =
        2 * (∑ s : (nfceHardGame Φ).PureProfile,
          if s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec then
            μ s * nfcePurePayoff (nfceHardGame Φ) (j.1 + 2) s
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with hrec
      · rcases eq_or_lt_of_le (hμ.nonneg s) with h0 | hs
        · simp [← h0]
        · obtain ⟨_, _, _, _, hUunc, _⟩ := hgood s hs
          have hbf := hforced s hs hrec
          rw [nfce_purePayoff_univ hwf j s, nfce_purePayoff_univ hwf j, hw_eq, hw_eq, hUunc j]
          have hass_upd : profileAssign Φ
              (Function.update s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ s_dev) =
              profileAssign Φ s := by
            funext z; simp only [profileAssign_apply]
            have hne : (⟨0, by simp [nfceHardGame_numPlayers]⟩ : Fin (nfceHardGame Φ).numPlayers) ≠
                ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne]
          rw [hass_upd, hbf]
          simp only [Function.update_self, s_dev, ↓reduceDIte]
          cases b₀ <;> simp <;> ring
      · ring
    have hRHS_pos : 0 < ∑ s : (nfceHardGame Φ).PureProfile,
        if s ⟨j.1 + 2, by simp only [nfceHardGame_numPlayers]; omega⟩ = s_rec then
          μ s * nfcePurePayoff (nfceHardGame Φ) (j.1 + 2) s
        else 0 := by
      apply Finset.sum_pos'
      · intro s _
        split_ifs with hrec
        · rcases eq_or_lt_of_le (hμ.nonneg s) with h0 | hs
          · simp [← h0]
          · obtain ⟨_, _, _, _, hUunc, _⟩ := hgood s hs
            rw [nfce_purePayoff_univ hwf j s, hw_eq, hUunc j]
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, mul_one]
            exact mul_nonneg (hμ.nonneg s) (le_of_lt hw_pos)
        · exact le_rfl
      · refine ⟨s₀, Finset.mem_univ _, ?_⟩
        simp only [s_rec, ↓reduceIte]
        obtain ⟨_, _, _, _, hUunc₀, _⟩ := hgood s₀ hs₀
        rw [nfce_purePayoff_univ hwf j s₀, hw_eq, hUunc₀ j]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, mul_one]
        exact mul_pos hs₀ hw_pos
    linarith

/-- Equivalence summary: a well-formed `PrenexDNF` formula `Φ` is true iff `nfceHardInstance Φ`
belongs to `NFCEThreshold`. -/
theorem nfceHardInstance_mem_NFCEThreshold_iff {Φ : PrenexDNF} (hwf : Φ.WellFormed) :
    nfceHardInstance Φ ∈ NFCEThreshold ↔ Φ.IsTrue := by
  constructor
  · rintro ⟨_, μ, hnfce, hge⟩
    exact lem_eq1impliestrue hwf hnfce (by simpa [nfceHardInstance_eq] using hge)
  · intro htrue
    obtain ⟨μ, hnfce, heq⟩ := lem_trueimplieseq1 hwf htrue
    exact ⟨nfceHardInstance_valid hwf, μ, hnfce, by
      change ((3 : ℚ) : ℝ) ≤ (nfceHardInstance Φ).objValue μ
      rw [heq]; norm_num⟩

end Papers.arxiv_2507_11509
