module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.CliffordNoGo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-Local Clifford Rate Bounds and Higher Clifford Hierarchy No-Go (Sections 4.2–4.3)

Formalizes the sharp repaired rate bound for 1-local Clifford addressable gates in Section 4.2
and the higher Clifford hierarchy impossibility results in Section 4.3 of Guyot–Jaques
(`arXiv:2502.13889`):

* Section 4.2 Corollary (`main.tex:597-604`): if a binary CSS code `Q` admits a 1-local Clifford
  addressable `H`, `PH`, `HP`, or `CNOT` gate on an arbitrary `CSSLogicalBasis B`, then
  `codeRate Q ≤ 1 / (2 * Q.minDistance - 1)`.
* Theorem `thm:no-clifford-hierarchy-stabilizers` (`main.tex:610-638`): inductive non-existence of
  1-local Clifford-hierarchy logical identities and operators on non-splitting CSS codes with
  `d ≥ 2`.
* Corollary `cor:P-or-nothing-Clifford-hierarchy` (`main.tex:641-657`): non-splitting,
  non-self-dual CSS codes with `d ≥ 2` and no non-Pauli `{I, P, PHP}` logical operators admit no
  1-local non-Pauli logical operators at any level of the Clifford hierarchy.

## Main results

* `oneLocalClifford_addressable_rate_le` (Section 4.2 Corollary, sharp repaired rate bound).
* `exists_xStabilizer_and_zStabilizer_support_of_nonSplitting` (`main.tex:623`).
* `no_oneLocal_cliffordHierarchy_logicalIdentity`, `no_oneLocal_cliffordHierarchy_logicalOp`
  (Theorem `thm:no-clifford-hierarchy-stabilizers`).
* `no_higher_cliffordHierarchy_of_nonSplitting_notSelfDual_noP`
  (Corollary `cor:P-or-nothing-Clifford-hierarchy`).
-/

public section

namespace Papers.arxiv_2502_13889

open scoped InnerProductSpace Matrix BigOperators
open InformationTheory Coding TauCeti

/-! ### 1. Section 4.2 Sharp Rate Bound (`main.tex:597-604`) -/

section Section42RateBound

variable {mX mZ ι : Type*} [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

private lemma split_subset_or_disjoint_of_irreducible {Q : CSSCode (ZMod 2) mX mZ ι}
    {T b : Finset ι} (hT : CSSCodeSplitsOn Q T) (hb : CSSCodeSplitsOn Q b)
    (hns : IsNonSplittingCSS (restrictCSSCode Q b hb)) :
    b ⊆ T ∨ Disjoint b T := by
  let h : Finset {i : ι // i ∈ b} := Finset.univ.filter fun x ↦ x.1 ∈ T
  have hsh : CSSCodeSplitsOn (restrictCSSCode Q b hb) h := by
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rw [mem_restrictCSSCode_xStabilizer_iff] at ha ⊢
      have heq : extendByZero b (restrictVec h a) = restrictVec T (extendByZero b a) := by
        ext i; by_cases hib : i ∈ b
        · by_cases hiT : i ∈ T <;> simp [h, hib, hiT]
        · simp [hib]
      rw [heq]; exact hT.1 _ ha
    · rw [mem_restrictCSSCode_zStabilizer_iff] at ha ⊢
      have heq : extendByZero b (restrictVec h a) = restrictVec T (extendByZero b a) := by
        ext i; by_cases hib : i ∈ b
        · by_cases hiT : i ∈ T <;> simp [h, hib, hiT]
        · simp [hib]
      rw [heq]; exact hT.2 _ ha
  rcases (isNonSplittingCSS_iff _).mp hns h hsh with hemp | huniv
  · right; rw [Finset.disjoint_left]; intro i hib hiT
    have : (⟨i, hib⟩ : {i : ι // i ∈ b}) ∈ h := by simp [h, hiT]
    simp [hemp] at this
  · left; intro i hib
    have : (⟨i, hib⟩ : {i : ι // i ∈ b}) ∈ h := by rw [huniv]; exact Finset.mem_univ _
    simpa [h] using this

private lemma rank_submatrix_equiv_cols_zmod2 {m α β : Type*} [Finite m] [Fintype α] [Fintype β]
    (M : Matrix m β (ZMod 2)) (e : α ≃ β) : (M.submatrix id e).rank = M.rank := by
  have := Fintype.ofFinite m
  rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy,
    Matrix.generatedBy_submatrix_equiv]
  exact (Submodule.equivMapOfInjective _
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).injective _).symm.finrank_eq

private lemma logicalDim_biUnion_blocks {Q : CSSCode (ZMod 2) mX mZ ι}
    {blocks : Finset (Finset ι)} (hs : ∀ b ∈ blocks, CSSCodeSplitsOn Q b)
    (hdisj : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint b₁ b₂)
    (T : Finset (Finset ι)) (hTsub : T ⊆ blocks) :
    ∃ hU : CSSCodeSplitsOn Q (T.biUnion id),
      (restrictCSSCode Q (T.biUnion id) hU).logicalDim =
        ∑ b ∈ T, if hb : b ∈ blocks then (restrictCSSCode Q b (hs b hb)).logicalDim else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun a _ ↦ by simp, fun b _ ↦ by simp⟩, ?_⟩
    simp only [Finset.sum_empty]
    have hcard0 : ((∅ : Finset (Finset ι)).biUnion id).card = 0 := by simp
    rw [CSSCode.logicalDim_eq_card_sub_rank, Fintype.card_coe, hcard0]; simp
  | @insert b T hbT ih =>
    have hb_mem : b ∈ blocks := hTsub (Finset.mem_insert_self b T)
    have hT_sub : T ⊆ blocks := fun x hx ↦ hTsub (Finset.mem_insert_of_mem hx)
    obtain ⟨hT_split, hT_dim⟩ := ih hT_sub
    have hU_eq : (insert b T).biUnion id = b ∪ T.biUnion id := by simp
    have hU_split : CSSCodeSplitsOn Q ((insert b T).biUnion id) := by
      rw [hU_eq]; exact cssCodeSplitsOn_union (hs b hb_mem) hT_split
    refine ⟨hU_split, ?_⟩
    have hdisj_bT : Disjoint b (T.biUnion id) := by
      rw [Finset.disjoint_right]; intro x hx hxb
      obtain ⟨b', hb', hxb'⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (hdisj b hb_mem b' (hT_sub hb')
        (fun heq ↦ hbT (heq ▸ hb'))) hxb hxb'
    let U := (insert b T).biUnion id
    have hb_sub_U : b ⊆ U := by
      change b ⊆ (insert b T).biUnion id
      rw [hU_eq]; exact Finset.subset_union_left
    have hT_sub_U : T.biUnion id ⊆ U := by
      change T.biUnion id ⊆ (insert b T).biUnion id
      rw [hU_eq]; exact Finset.subset_union_right
    let h₁ : Finset {i : ι // i ∈ U} := Finset.univ.filter fun x ↦ x.1 ∈ b
    have hs₁ : CSSCodeSplitsOn (restrictCSSCode Q U hU_split) h₁ := by
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · rw [mem_restrictCSSCode_xStabilizer_iff] at ha ⊢
        have heq : extendByZero U (restrictVec h₁ a) = restrictVec b (extendByZero U a) := by
          ext i; by_cases hi : i ∈ U
          · by_cases hib : i ∈ b <;> simp [h₁, hi, hib]
          · have hib : i ∉ b := fun hm ↦ hi (hb_sub_U hm)
            simp [hi, hib]
        rw [heq]; exact (hs b hb_mem).1 _ ha
      · rw [mem_restrictCSSCode_zStabilizer_iff] at ha ⊢
        have heq : extendByZero U (restrictVec h₁ a) = restrictVec b (extendByZero U a) := by
          ext i; by_cases hi : i ∈ U
          · by_cases hib : i ∈ b <;> simp [h₁, hi, hib]
          · have hib : i ∉ b := fun hm ↦ hi (hb_sub_U hm)
            simp [hi, hib]
        rw [heq]; exact (hs b hb_mem).2 _ ha
    have hdim_add := logicalDim_split (restrictCSSCode Q U hU_split) h₁ hs₁
    have hdim_left : (restrictCSSCode (restrictCSSCode Q U hU_split) h₁ hs₁).logicalDim =
        (restrictCSSCode Q b (hs b hb_mem)).logicalDim := by
      let e₁ : {x : {i : ι // i ∈ U} // x ∈ h₁} ≃ {i : ι // i ∈ b} :=
        { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨⟨y.1, hb_sub_U y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [CSSCode.logicalDim_eq_card_sub_rank, CSSCode.logicalDim_eq_card_sub_rank,
        Fintype.card_congr e₁]
      change _ - ((restrictCSSCode Q b (hs b hb_mem)).hX.submatrix id e₁).rank -
          ((restrictCSSCode Q b (hs b hb_mem)).hZ.submatrix id e₁).rank = _
      rw [rank_submatrix_equiv_cols_zmod2 _ e₁, rank_submatrix_equiv_cols_zmod2 _ e₁]
    have hdim_right : (restrictCSSCode (restrictCSSCode Q U hU_split) h₁ᶜ hs₁.compl).logicalDim =
        (restrictCSSCode Q (T.biUnion id) hT_split).logicalDim := by
      let e₂ : {x : {i : ι // i ∈ U} // x ∈ h₁ᶜ} ≃ {i : ι // i ∈ T.biUnion id} :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hmemU : x.1.1 ∈ b ∪ T.biUnion id := hU_eq ▸ x.1.2
            have hnotb : x.1.1 ∉ b := by simpa [h₁] using x.2
            exact (Finset.mem_union.mp hmemU).resolve_left hnotb⟩
          invFun := fun y ↦ ⟨⟨y.1, hT_sub_U y.2⟩, by
            simp only [Finset.mem_compl, h₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Finset.disjoint_right.mp hdisj_bT y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [CSSCode.logicalDim_eq_card_sub_rank, CSSCode.logicalDim_eq_card_sub_rank,
        Fintype.card_congr e₂]
      change _ - ((restrictCSSCode Q (T.biUnion id) hT_split).hX.submatrix id e₂).rank -
          ((restrictCSSCode Q (T.biUnion id) hT_split).hZ.submatrix id e₂).rank = _
      rw [rank_submatrix_equiv_cols_zmod2 _ e₂, rank_submatrix_equiv_cols_zmod2 _ e₂]
    rw [Finset.sum_insert hbT]
    simp only [hb_mem, ↓reduceDIte]
    rw [← hT_dim, ← hdim_left, ← hdim_right]
    exact hdim_add

private lemma restrictCSSCode_logicalDim_congr {Q : CSSCode (ZMod 2) mX mZ ι}
    {S₁ S₂ : Finset ι} (h₁ : CSSCodeSplitsOn Q S₁) (h₂ : CSSCodeSplitsOn Q S₂) (heq : S₁ = S₂) :
    (restrictCSSCode Q S₁ h₁).logicalDim = (restrictCSSCode Q S₂ h₂).logicalDim := by
  subst heq; rfl

private lemma unique_block_of_dim_one_biUnion {Q : CSSCode (ZMod 2) mX mZ ι}
    {blocks : Finset (Finset ι)} (hs : ∀ b ∈ blocks, CSSCodeSplitsOn Q b)
    (hdisj : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint b₁ b₂)
    (hcov : ∀ i : ι, ∃ b ∈ blocks, i ∈ b)
    (hns : ∀ (b : Finset ι) (hb : b ∈ blocks), IsNonSplittingCSS (restrictCSSCode Q b (hs b hb)))
    {T : Finset ι} (hT : CSSCodeSplitsOn Q T)
    (hT_dim1 : (restrictCSSCode Q T hT).logicalDim = 1) :
    ∃ (BT : Finset (Finset ι)) (b₀ : Finset ι) (_ : b₀ ∈ BT) (hb₀ : b₀ ∈ blocks),
      BT ⊆ blocks ∧ BT.biUnion id = T ∧ b₀ ⊆ T ∧
      (restrictCSSCode Q b₀ (hs b₀ hb₀)).logicalDim = 1 ∧
      (∀ b ∈ BT.erase b₀, ∀ hb : b ∈ blocks, (restrictCSSCode Q b (hs b hb)).logicalDim = 0) := by
  let BT : Finset (Finset ι) := blocks.filter (· ⊆ T)
  have hBT_sub : BT ⊆ blocks := Finset.filter_subset _ _
  have hBT_union : BT.biUnion id = T := by
    ext i; simp only [Finset.mem_biUnion, id_eq, BT, Finset.mem_filter]
    constructor
    · rintro ⟨b, ⟨_, hbT⟩, hib⟩; exact hbT hib
    · intro hiT; obtain ⟨b, hb, hib⟩ := hcov i
      rcases split_subset_or_disjoint_of_irreducible hT (hs b hb) (hns b hb) with hsub | hdj
      · exact ⟨b, ⟨hb, hsub⟩, hib⟩
      · exact absurd hiT (Finset.disjoint_left.mp hdj hib)
  obtain ⟨hU_split, hU_dim⟩ := logicalDim_biUnion_blocks hs hdisj BT hBT_sub
  let dimOf : Finset ι → ℕ :=
    fun b' ↦ if hb' : b' ∈ blocks then (restrictCSSCode Q b' (hs b' hb')).logicalDim else 0
  have hsum1 : ∑ b ∈ BT, dimOf b = 1 := by
    change ∑ b ∈ BT, (if hb : b ∈ blocks then
      (restrictCSSCode Q b (hs b hb)).logicalDim else 0) = 1
    rw [← hU_dim, restrictCSSCode_logicalDim_congr hU_split hT hBT_union, hT_dim1]
  have hex_pos : ∃ b ∈ BT, ∃ hb : b ∈ blocks,
      (restrictCSSCode Q b (hs b hb)).logicalDim = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ b ∈ BT, dimOf b = 0 := by
      refine Finset.sum_eq_zero fun b hbBT ↦ ?_
      have hb : b ∈ blocks := hBT_sub hbBT
      have hle_sum : dimOf b ≤ 1 := by
        rw [← hsum1]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hbBT
      simp only [dimOf, hb, ↓reduceDIte] at hle_sum ⊢
      have hne1 := hall b hbBT hb; omega
    omega
  obtain ⟨b₀, hb₀BT, hb₀, hb₀_dim1⟩ := hex_pos
  refine ⟨BT, b₀, hb₀BT, hb₀, hBT_sub, hBT_union, (Finset.mem_filter.mp hb₀BT).2, hb₀_dim1, ?_⟩
  intro b hb_er hb
  have hsum_er : dimOf b + dimOf b₀ ≤ ∑ b' ∈ BT, dimOf b' := by
    rw [← Finset.add_sum_erase _ _ hb₀BT, add_comm]
    exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb_er) _
  rw [hsum1] at hsum_er
  simp only [dimOf, hb, hb₀, ↓reduceDIte, hb₀_dim1] at hsum_er
  omega

private lemma rate_nat_bound_from_xSide_gate {Q : CSSCode (ZMod 2) mX mZ ι}
    (B : CSSLogicalBasis Q) {U : UnitaryOp (ZMod 2) (Fin 1)}
    (hUX : ∃ (μ : ℂ) (hμ : ‖μ‖ = 1), conjUnitary U gateX1 = smulUnitary μ hμ gateZ1)
    (haddr : IsAddressable B (oneLocalCliffordSet ι) U) :
    Q.logicalDim * (2 * Q.minDistance - 1) ≤ Fintype.card ι := by
  obtain ⟨μ, hμ, hUX⟩ := hUX
  obtain ⟨blocks, hs, _, hdisj, hcov, hns, hcard_sum, _⟩ :=
    exists_irreducible_css_decomposition Q
  have hX_step : ∀ j : Fin Q.logicalDim,
      ∃ b ∈ blocks, (∃ hb : b ∈ blocks, (restrictCSSCode Q b (hs b hb)).logicalDim = 1) ∧
        restrictVec b (B.xLog j) ∉ Q.xStabilizer ∧
        ∀ j' : Fin Q.logicalDim, j' ≠ j → restrictVec b (B.xLog j') ∈ Q.xStabilizer := by
    intro j
    let t : Fin 1 ↪ Fin Q.logicalDim := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
    obtain ⟨G, hG_mem, hG_log, hG_exact⟩ := haddr t
    have hG_act : HasLogicalActionUpToPhase B G (placeUnitary t U) :=
      ⟨hG_log, 1, norm_one, fun ψ ↦ by rw [one_smul]; exact hG_exact ψ⟩
    obtain ⟨v, c, hc, a₀, b₀, rfl, hVH, hVPH, _⟩ := clifford_splits_on_H_types Q hG_mem hG_log
    let T : Finset ι := gateSupport v {.PH} ∪ gateSupport v {.H}
    have hT_split : CSSCodeSplitsOn Q T := cssCodeSplitsOn_union hVPH hVH
    have hTc : Tᶜ = gateSupport v {.I, .P, .HP, .PHP} := by
      ext i; cases hvi : v i <;> simp [T, mem_gateSupport_iff, hvi]
    have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
    have hx_j_stab : B.xLog j + restrictVec T (B.xLog j) ∈ Q.xStabilizer := by
      have hlog_j : conjUnitary (placeUnitary t U) (stdQuditPauliUnitary (Pi.single j 1) 0) =
          smulUnitary μ hμ (stdQuditPauliUnitary 0 (Pi.single j 1)) := by
        have ht0 : t 0 = j := rfl
        rw [← ht0, ← liftEmb_fin1_one t, ← liftEmb_zero t, ← placeUnitary_stdQuditPauli,
          placeUnitary_conj, ← h0, ← gateX1_eq, hUX, placeUnitary_smul, gateZ1_eq,
          placeUnitary_stdQuditPauli, h0, liftEmb_fin1_one t, liftEmb_zero t]
      obtain ⟨ν, hν, hphys⟩ := oneLocalClifford_conj_x v c hc a₀ b₀ (B.xComb (Pi.single j 1))
      have hst := (clifford_logicalAction_pauli_equiv B hG_act hlog_j
        (by simpa [B.zComb_zero] using hphys)).1
      rw [B.xComb_zero, add_zero, ← hTc] at hst
      have hxcomb : B.xComb (Pi.single j 1) = B.xLog j := by
        simp [CSSLogicalBasis.xComb_eq_sum, Pi.single_apply]
      rw [hxcomb] at hst
      have hcompl : B.xLog j + restrictVec T (B.xLog j) = restrictVec Tᶜ (B.xLog j) := by
        ext i; by_cases hi : i ∈ T <;> simp [restrictVec_apply, hi, CharTwo.add_self_eq_zero]
      rwa [hcompl]
    have hx_other : ∀ j' : Fin Q.logicalDim, j' ≠ j →
        restrictVec T (B.xLog j') ∈ Q.xStabilizer := by
      intro j' hj'
      have hlog_j' : conjUnitary (placeUnitary t U) (stdQuditPauliUnitary (Pi.single j' 1) 0) =
          smulUnitary 1 norm_one (stdQuditPauliUnitary (Pi.single j' 1) 0) := by
        rw [smulUnitary_one]
        exact placeUnitary_comm_pauli_disjoint t U
          (fun _ ↦ by
            let ej' : Fin Q.logicalDim → ZMod 2 := Pi.single j' 1
            change ej' j = 0; simp [ej', hj'.symm]) (fun _ ↦ rfl)
      obtain ⟨ν, hν, hphys⟩ := oneLocalClifford_conj_x v c hc a₀ b₀ (B.xComb (Pi.single j' 1))
      have hst := (clifford_logicalAction_pauli_equiv B hG_act hlog_j'
        (by simpa [B.zComb_zero] using hphys)).1
      rw [← hTc] at hst
      have hxcomb : B.xComb (Pi.single j' 1) = B.xLog j' := by
        simp [CSSLogicalBasis.xComb_eq_sum, Pi.single_apply]
      rw [hxcomb] at hst
      have hcompl : restrictVec Tᶜ (B.xLog j') + B.xLog j' = restrictVec T (B.xLog j') := by
        ext i; by_cases hi : i ∈ T <;> simp [restrictVec_apply, hi, CharTwo.add_self_eq_zero]
      rwa [hcompl] at hst
    have hT_dim1 : (restrictCSSCode Q T hT_split).logicalDim = 1 := by
      let QT := restrictCSSCode Q T hT_split
      have hle1 : QT.logicalDim ≤ 1 := by
        rw [CSSCode.logicalDim_eq_finrank_quotient]
        let pT := QT.xStabilizer.comap QT.zCode.subtype
        let x₀ : QT.zCode := ⟨fun i ↦ B.xLog j i.1, by
          rw [mem_restrictCSSCode_zCode_iff]
          have : extendByZero T (fun i : {i // i ∈ T} ↦ B.xLog j i.1) =
              restrictVec T (B.xLog j) := by ext i; by_cases hi : i ∈ T <;> simp [hi]
          rw [this, ← Q.euclideanDual_zStabilizer]
          exact (linearCodeSplitsOn_euclideanDual_iff Q.zStabilizer T).mpr hT_split.2
            _ (Q.euclideanDual_zStabilizer.symm ▸ B.xLog_mem j)⟩
        let q₀ : QT.zCode ⧸ pT := pT.mkQ x₀
        have hspan : Submodule.span (ZMod 2) ({q₀} : Set _) = ⊤ := by
          rw [eq_top_iff]; intro q _
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective pT q
          let yext : ι → ZMod 2 := extendByZero T y.1
          have hyext_mem : yext ∈ Q.zCode :=
            (mem_restrictCSSCode_zCode_iff Q T hT_split y.1).mp y.2
          let coeff : Fin Q.logicalDim → ZMod 2 := fun r ↦ yext ⬝ᵥ B.zLog r
          have hdiff_stab : yext + B.xComb coeff ∈ Q.xStabilizer := by
            let pQ := Q.xStabilizer.comap Q.zCode.subtype
            let W := Q.zCode ⧸ pQ
            let basisFun : Fin Q.logicalDim → W := fun r ↦ pQ.mkQ ⟨B.xLog r, B.xLog_mem r⟩
            have hli : LinearIndependent (ZMod 2) basisFun := by
              rw [Fintype.linearIndependent_iff]; intro c hc
              have hmk : pQ.mkQ ⟨B.xComb c, B.xComb_mem c⟩ = 0 := by
                have hsum : (⟨B.xComb c, B.xComb_mem c⟩ : Q.zCode) =
                    ∑ r : Fin Q.logicalDim, c r • ⟨B.xLog r, B.xLog_mem r⟩ := by
                  ext i; simp [CSSLogicalBasis.xComb_eq_sum, Finset.sum_apply]
                rw [hsum, map_sum]; simp only [map_smul]; exact hc
              have hmem : (⟨B.xComb c, B.xComb_mem c⟩ : Q.zCode) ∈ pQ := by
                rw [← Submodule.ker_mkQ pQ, LinearMap.mem_ker]; exact hmk
              have hzero := (B.xComb_mem_xStabilizer_iff c).mp hmem
              intro r; exact congrFun hzero r
            have hsp : Submodule.span (ZMod 2) (Set.range basisFun) = ⊤ :=
              Submodule.eq_top_of_finrank_eq
                (by rw [finrank_span_eq_card hli, Fintype.card_fin,
                  ← CSSCode.logicalDim_eq_finrank_quotient])
            have hmem_sp : pQ.mkQ ⟨yext, hyext_mem⟩ ∈
                Submodule.span (ZMod 2) (Set.range basisFun) := by rw [hsp]; trivial
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem_sp
            obtain ⟨c, hc⟩ := hmem_sp
            have hdiff : yext - B.xComb c ∈ Q.xStabilizer := by
              have hmk : pQ.mkQ ⟨yext - B.xComb c, Q.zCode.sub_mem hyext_mem (B.xComb_mem c)⟩ =
                  0 := by
                have hsum : (⟨B.xComb c, B.xComb_mem c⟩ : Q.zCode) =
                    ∑ r : Fin Q.logicalDim, c r • ⟨B.xLog r, B.xLog_mem r⟩ := by
                  ext i; simp [CSSLogicalBasis.xComb_eq_sum, Finset.sum_apply]
                change pQ.mkQ (⟨yext, hyext_mem⟩ - ⟨B.xComb c, B.xComb_mem c⟩) = 0
                rw [map_sub, hsum, map_sum]; simp only [map_smul]; rw [sub_eq_zero]; exact hc.symm
              have hmem : (⟨yext - B.xComb c, Q.zCode.sub_mem hyext_mem (B.xComb_mem c)⟩ :
                  Q.zCode) ∈ pQ := by
                rw [← Submodule.ker_mkQ pQ, LinearMap.mem_ker]; exact hmk
              exact hmem
            have hce : c = coeff := by
              ext r
              have hzorth : (yext - B.xComb c) ⬝ᵥ B.zLog r = 0 :=
                (Submodule.mem_euclideanDual.mp (Q.euclideanDual_xStabilizer.symm ▸
                  B.zLog_mem r)) _ hdiff
              rw [sub_dotProduct, B.xComb_dot_zLog, sub_eq_zero] at hzorth
              exact hzorth.symm
            rw [← hce]
            have hadd : yext + B.xComb c = yext - B.xComb c := by
              ext i; simp [sub_eq_add_neg, CharTwo.neg_eq]
            rwa [hadd]
          have hres_stab := hT_split.1 _ hdiff_stab
          have hyext_res : restrictVec T yext = yext := by
            ext i; by_cases hi : i ∈ T <;> simp [yext, hi]
          have hcomb_res : restrictVec T (B.xComb coeff) =
              ∑ r : Fin Q.logicalDim, coeff r • restrictVec T (B.xLog r) := by
            ext i; by_cases hi : i ∈ T
            · simp [restrictVec_apply, hi, CSSLogicalBasis.xComb_eq_sum, Finset.sum_apply]
            · simp [restrictVec_apply, hi]
          have hsum_other : (∑ r ∈ Finset.univ.erase j,
              coeff r • restrictVec T (B.xLog r)) ∈ Q.xStabilizer :=
            Submodule.sum_mem _ fun r hr ↦
              Q.xStabilizer.smul_mem _ (hx_other r (Finset.mem_erase.mp hr).1)
          have hsub_T : yext + coeff j • restrictVec T (B.xLog j) ∈ Q.xStabilizer := by
            have h1 : restrictVec T (yext + B.xComb coeff) =
                yext + coeff j • restrictVec T (B.xLog j) +
                  ∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.xLog r) := by
              rw [restrictVec_add, hyext_res, hcomb_res,
                ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_assoc]
            rw [h1] at hres_stab
            have h2 := Q.xStabilizer.add_mem hres_stab hsum_other
            have h3 : yext + coeff j • restrictVec T (B.xLog j) +
                (∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.xLog r)) +
                (∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.xLog r)) =
                yext + coeff j • restrictVec T (B.xLog j) := by
              ext i; simp only [Pi.add_apply]
              have := CharTwo.add_self_eq_zero
                ((∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.xLog r)) i)
              calc _ = (yext i + (coeff j • restrictVec T (B.xLog j)) i) +
                    ((∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.xLog r)) i +
                     (∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.xLog r)) i) := by
                      ring
                _ = yext i + (coeff j • restrictVec T (B.xLog j)) i := by rw [this, add_zero]
            rwa [h3] at h2
          rw [Submodule.mem_span_singleton]
          refine ⟨coeff j, ?_⟩
          change coeff j • pT.mkQ x₀ = pT.mkQ y
          rw [← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
            Submodule.ker_mkQ]
          change y.1 - coeff j • x₀.1 ∈ QT.xStabilizer
          rw [mem_restrictCSSCode_xStabilizer_iff]
          have hext : extendByZero T (y.1 - coeff j • x₀.1) =
              yext + coeff j • restrictVec T (B.xLog j) := by
            ext i; by_cases hi : i ∈ T
            · simp only [extendByZero_apply, hi, ↓reduceDIte, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul, Pi.add_apply, restrictVec_apply, yext, x₀, ↓reduceIte]
              rw [sub_eq_add_neg, CharTwo.neg_eq]
            · simp [hi, yext, restrictVec_apply]
          rwa [hext]
        have hle := finrank_span_le_card (R := ZMod 2) ({q₀} : Set _)
        rw [hspan, finrank_top] at hle; simpa using hle
      have hge1 : 1 ≤ QT.logicalDim := by
        by_contra h0'; have hdim0 : QT.logicalDim = 0 := by omega
        have hleq : QT.xStabilizer = QT.zCode := by
          apply le_antisymm QT.xStabilizer_le_zCode
          by_contra hne
          have hlt := lt_of_le_of_ne QT.xStabilizer_le_zCode (fun h ↦ hne h.symm.le)
          have hpos := QT.logicalDim_pos_iff_xStabilizer_lt_zCode.mpr hlt
          omega
        have hx_in : (fun i : {i // i ∈ T} ↦ B.xLog j i.1) ∈ QT.zCode := by
          rw [mem_restrictCSSCode_zCode_iff]
          have : extendByZero T (fun i : {i // i ∈ T} ↦ B.xLog j i.1) =
              restrictVec T (B.xLog j) := by ext i; by_cases hi : i ∈ T <;> simp [hi]
          rw [this, ← Q.euclideanDual_zStabilizer]
          exact (linearCodeSplitsOn_euclideanDual_iff Q.zStabilizer T).mpr hT_split.2
            _ (Q.euclideanDual_zStabilizer.symm ▸ B.xLog_mem j)
        rw [← hleq, mem_restrictCSSCode_xStabilizer_iff] at hx_in
        have hres_in : restrictVec T (B.xLog j) ∈ Q.xStabilizer := by
          have : extendByZero T (fun i : {i // i ∈ T} ↦ B.xLog j i.1) =
              restrictVec T (B.xLog j) := by ext i; by_cases hi : i ∈ T <;> simp [hi]
          rwa [this] at hx_in
        have hxj_in : B.xLog j ∈ Q.xStabilizer := by
          have hadd := Q.xStabilizer.add_mem hx_j_stab hres_in
          have heq : B.xLog j + restrictVec T (B.xLog j) + restrictVec T (B.xLog j) =
              B.xLog j := by
            ext i; simp only [Pi.add_apply]
            have := CharTwo.add_self_eq_zero (restrictVec T (B.xLog j) i)
            calc _ = B.xLog j i + (restrictVec T (B.xLog j) i +
                  restrictVec T (B.xLog j) i) := by ring
              _ = B.xLog j i := by rw [this, add_zero]
          rwa [heq] at hadd
        have hxcomb : B.xComb (Pi.single j 1) = B.xLog j := by
          simp [CSSLogicalBasis.xComb_eq_sum, Pi.single_apply]
        rw [← hxcomb, B.xComb_mem_xStabilizer_iff] at hxj_in
        exact absurd (congrFun hxj_in j) (by simp)
      exact le_antisymm hle1 hge1
    obtain ⟨BT, b₀, hb₀BT, hb₀, hBT_sub, hBT_union, hb₀_sub, hb₀_dim1, hother_dim0⟩ :=
      unique_block_of_dim_one_biUnion hs hdisj hcov hns hT_split hT_dim1
    have hres_not_stab : restrictVec b₀ (B.xLog j) ∉ Q.xStabilizer := by
      intro hstab_b₀
      have hsum_T : restrictVec T (B.xLog j) = ∑ b ∈ BT, restrictVec b (B.xLog j) := by
        ext i; rw [Finset.sum_apply]
        by_cases hiT : i ∈ T
        · obtain ⟨b, hbBT, hib⟩ := Finset.mem_biUnion.mp (hBT_union.symm ▸ hiT)
          simp only [id_eq] at hib
          rw [Finset.sum_eq_single b]
          · simp [restrictVec_apply, hiT, hib]
          · intro b' hb' hne
            have hnot : i ∉ b' :=
              Finset.disjoint_left.mp (hdisj b (hBT_sub hbBT) b' (hBT_sub hb') hne.symm) hib
            simp [restrictVec_apply, hnot]
          · intro h; exact absurd hbBT h
        · simp only [restrictVec_apply, hiT, ↓reduceIte]; symm
          refine Finset.sum_eq_zero fun b hbBT ↦ ?_
          have hnot : i ∉ b := fun hib ↦ hiT (hBT_union ▸ Finset.mem_biUnion.mpr ⟨b, hbBT, hib⟩)
          simp [hnot]
      have hT_stab : restrictVec T (B.xLog j) ∈ Q.xStabilizer := by
        rw [hsum_T]
        refine Submodule.sum_mem _ fun b hbBT ↦ ?_
        by_cases hbb₀ : b = b₀
        · exact hbb₀ ▸ hstab_b₀
        · have hb : b ∈ blocks := hBT_sub hbBT
          have hdim0 := hother_dim0 b (Finset.mem_erase.mpr ⟨hbb₀, hbBT⟩) hb
          have hleq : (restrictCSSCode Q b (hs b hb)).xStabilizer =
              (restrictCSSCode Q b (hs b hb)).zCode := by
            apply le_antisymm (restrictCSSCode Q b (hs b hb)).xStabilizer_le_zCode
            by_contra hne
            have hlt := lt_of_le_of_ne (restrictCSSCode Q b (hs b hb)).xStabilizer_le_zCode
              (fun h ↦ hne h.symm.le)
            have hpos :=
              (restrictCSSCode Q b (hs b hb)).logicalDim_pos_iff_xStabilizer_lt_zCode.mpr hlt
            omega
          have hmem_z : (fun i : {i // i ∈ b} ↦ B.xLog j i.1) ∈
              (restrictCSSCode Q b (hs b hb)).zCode := by
            rw [mem_restrictCSSCode_zCode_iff]
            have : extendByZero b (fun i : {i // i ∈ b} ↦ B.xLog j i.1) =
                restrictVec b (B.xLog j) := by ext i; by_cases hi : i ∈ b <;> simp [hi]
            rw [this, ← Q.euclideanDual_zStabilizer]
            exact (linearCodeSplitsOn_euclideanDual_iff Q.zStabilizer b).mpr (hs b hb).2
              _ (Q.euclideanDual_zStabilizer.symm ▸ B.xLog_mem j)
          rw [← hleq, mem_restrictCSSCode_xStabilizer_iff] at hmem_z
          have : extendByZero b (fun i : {i // i ∈ b} ↦ B.xLog j i.1) =
              restrictVec b (B.xLog j) := by ext i; by_cases hi : i ∈ b <;> simp [hi]
          rwa [this] at hmem_z
      have hxj_in : B.xLog j ∈ Q.xStabilizer := by
        have hadd := Q.xStabilizer.add_mem hx_j_stab hT_stab
        have heq : B.xLog j + restrictVec T (B.xLog j) + restrictVec T (B.xLog j) = B.xLog j := by
          ext i; simp only [Pi.add_apply]
          have := CharTwo.add_self_eq_zero (restrictVec T (B.xLog j) i)
          calc _ = B.xLog j i + (restrictVec T (B.xLog j) i +
                restrictVec T (B.xLog j) i) := by ring
            _ = B.xLog j i := by rw [this, add_zero]
        rwa [heq] at hadd
      have hxcomb : B.xComb (Pi.single j 1) = B.xLog j := by
        simp [CSSLogicalBasis.xComb_eq_sum, Pi.single_apply]
      rw [← hxcomb, B.xComb_mem_xStabilizer_iff] at hxj_in
      exact absurd (congrFun hxj_in j) (by simp)
    refine ⟨b₀, hb₀, ⟨hb₀, hb₀_dim1⟩, hres_not_stab, fun j' hj' ↦ ?_⟩
    have h1 := (hs b₀ hb₀).1 _ (hx_other j' hj')
    have heq : restrictVec b₀ (restrictVec T (B.xLog j')) = restrictVec b₀ (B.xLog j') := by
      ext i; by_cases hi : i ∈ b₀
      · simp [restrictVec_apply, hi, hb₀_sub hi]
      · simp [restrictVec_apply, hi]
    rwa [heq] at h1
  choose blk hblk_mem hblk_dim hblk_nmem hblk_other using hX_step
  have hblk_inj : Function.Injective blk := by
    intro j₁ j₂ heq; by_contra hne
    have h1 := hblk_other j₁ j₂ (Ne.symm hne); rw [heq] at h1; exact hblk_nmem j₂ h1
  have hcard_ge : ∀ j : Fin Q.logicalDim, 2 * Q.minDistance - 1 ≤ (blk j).card := by
    intro j; obtain ⟨hb, hdim1⟩ := hblk_dim j
    have hsing := (restrictCSSCode Q (blk j) (hs (blk j) hb)).quantumSingletonBound
      (by omega : 0 < (restrictCSSCode Q (blk j) (hs (blk j) hb)).logicalDim)
    have hmd := minDistance_le_restrictCSSCode Q (blk j) (hs (blk j) hb)
      (by omega : 0 < (restrictCSSCode Q (blk j) (hs (blk j) hb)).logicalDim)
    rw [hdim1, Fintype.card_coe] at hsing; omega
  calc Q.logicalDim * (2 * Q.minDistance - 1)
      = ∑ _j : Fin Q.logicalDim, (2 * Q.minDistance - 1) := by simp
    _ ≤ ∑ j : Fin Q.logicalDim, (blk j).card := Finset.sum_le_sum fun j _ ↦ hcard_ge j
    _ = ∑ b ∈ Finset.univ.image blk, b.card :=
        (Finset.sum_image (fun j₁ _ j₂ _ h ↦ hblk_inj h)).symm
    _ ≤ ∑ b ∈ blocks, b.card :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun j _ ↦ hblk_mem j)
    _ = Fintype.card ι := hcard_sum

private lemma rate_nat_bound_from_HP {Q : CSSCode (ZMod 2) mX mZ ι}
    (B : CSSLogicalBasis Q) (hHP : IsAddressable B (oneLocalCliffordSet ι) gateHP1) :
    Q.logicalDim * (2 * Q.minDistance - 1) ≤ Fintype.card ι := by
  obtain ⟨blocks, hs, _, hdisj, hcov, hns, hcard_sum, _⟩ :=
    exists_irreducible_css_decomposition Q
  have hZ_step : ∀ j : Fin Q.logicalDim,
      ∃ b ∈ blocks, (∃ hb : b ∈ blocks, (restrictCSSCode Q b (hs b hb)).logicalDim = 1) ∧
        restrictVec b (B.zLog j) ∉ Q.zStabilizer ∧
        ∀ j' : Fin Q.logicalDim, j' ≠ j → restrictVec b (B.zLog j') ∈ Q.zStabilizer := by
    intro j
    let t : Fin 1 ↪ Fin Q.logicalDim := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
    obtain ⟨G, hG_mem, hG_log, hG_exact⟩ := hHP t
    have hG_act : HasLogicalActionUpToPhase B G (placeUnitary t gateHP1) :=
      ⟨hG_log, 1, norm_one, fun ψ ↦ by rw [one_smul]; exact hG_exact ψ⟩
    obtain ⟨v, c, hc, a₀, b₀, rfl, hVH, _, hVHP⟩ := clifford_splits_on_H_types Q hG_mem hG_log
    let T : Finset ι := gateSupport v {.HP} ∪ gateSupport v {.H}
    have hT_split : CSSCodeSplitsOn Q T := cssCodeSplitsOn_union hVHP hVH
    have hTc : Tᶜ = gateSupport v {.I, .P, .PHP, .PH} := by
      ext i; cases hvi : v i <;> simp [T, mem_gateSupport_iff, hvi]
    have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
    have hz_j_stab : B.zLog j + restrictVec T (B.zLog j) ∈ Q.zStabilizer := by
      obtain ⟨μ, hμ, hHPZ⟩ := SmallClifford.HP.conj_Z
      rw [SmallClifford.toUnitary_HP] at hHPZ
      have hlog_j : conjUnitary (placeUnitary t gateHP1)
          (stdQuditPauliUnitary 0 (Pi.single j 1)) =
          smulUnitary μ hμ (stdQuditPauliUnitary (Pi.single j 1) 0) := by
        have ht0 : t 0 = j := rfl
        rw [← ht0, ← liftEmb_fin1_one t, ← liftEmb_zero t, ← placeUnitary_stdQuditPauli,
          placeUnitary_conj, ← h0, ← gateZ1_eq, hHPZ, placeUnitary_smul,
          placeUnitary_stdQuditPauli]
        simp only [SmallClifford.zAction_HP, h0, liftEmb_fin1_one t, liftEmb_zero t]
      obtain ⟨ν, hν, hphys⟩ := oneLocalClifford_conj_z v c hc a₀ b₀ (B.zComb (Pi.single j 1))
      have hst := (clifford_logicalAction_pauli_equiv B hG_act hlog_j
        (by simpa [B.xComb_zero] using hphys)).2
      rw [B.zComb_zero, add_zero, ← hTc] at hst
      have hzcomb : B.zComb (Pi.single j 1) = B.zLog j := by
        simp [CSSLogicalBasis.zComb_eq_sum, Pi.single_apply]
      rw [hzcomb] at hst
      have hcompl : B.zLog j + restrictVec T (B.zLog j) = restrictVec Tᶜ (B.zLog j) := by
        ext i; by_cases hi : i ∈ T <;> simp [restrictVec_apply, hi, CharTwo.add_self_eq_zero]
      rwa [hcompl]
    have hz_other : ∀ j' : Fin Q.logicalDim, j' ≠ j →
        restrictVec T (B.zLog j') ∈ Q.zStabilizer := by
      intro j' hj'
      have hlog_j' : conjUnitary (placeUnitary t gateHP1)
          (stdQuditPauliUnitary 0 (Pi.single j' 1)) =
          smulUnitary 1 norm_one (stdQuditPauliUnitary 0 (Pi.single j' 1)) := by
        rw [smulUnitary_one]
        exact placeUnitary_comm_pauli_disjoint t gateHP1 (fun _ ↦ rfl)
          (fun _ ↦ by
            let ej' : Fin Q.logicalDim → ZMod 2 := Pi.single j' 1
            change ej' j = 0; simp [ej', hj'.symm])
      obtain ⟨ν, hν, hphys⟩ := oneLocalClifford_conj_z v c hc a₀ b₀ (B.zComb (Pi.single j' 1))
      have hst := (clifford_logicalAction_pauli_equiv B hG_act hlog_j'
        (by simpa [B.xComb_zero] using hphys)).2
      rw [← hTc] at hst
      have hzcomb : B.zComb (Pi.single j' 1) = B.zLog j' := by
        simp [CSSLogicalBasis.zComb_eq_sum, Pi.single_apply]
      rw [hzcomb] at hst
      have hcompl : restrictVec Tᶜ (B.zLog j') + B.zLog j' = restrictVec T (B.zLog j') := by
        ext i; by_cases hi : i ∈ T <;> simp [restrictVec_apply, hi, CharTwo.add_self_eq_zero]
      rwa [hcompl] at hst
    have hT_dim1 : (restrictCSSCode Q T hT_split).logicalDim = 1 := by
      let QT := restrictCSSCode Q T hT_split
      have hfinZ : Module.finrank (ZMod 2) (QT.xCode ⧸ QT.zStabilizer.comap QT.xCode.subtype) =
          QT.logicalDim := by
        have hq := Submodule.finrank_quotient_add_finrank (QT.zStabilizer.comap QT.xCode.subtype)
        have hmap : (QT.zStabilizer.comap QT.xCode.subtype).map QT.xCode.subtype =
            QT.zStabilizer := by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr QT.zStabilizer_le_xCode]
        have heq : Module.finrank (ZMod 2) (QT.zStabilizer.comap QT.xCode.subtype) =
            Module.finrank (ZMod 2) QT.zStabilizer :=
          ((Submodule.equivMapOfInjective QT.xCode.subtype (Submodule.injective_subtype QT.xCode)
            _).trans (LinearEquiv.ofEq _ _ hmap)).finrank_eq
        have hmono : Module.finrank (ZMod 2) QT.zStabilizer ≤ Module.finrank (ZMod 2) QT.xCode :=
          Submodule.finrank_mono QT.zStabilizer_le_xCode
        have hside := QT.logicalDim_eq_zSide; omega
      have hle1 : QT.logicalDim ≤ 1 := by
        rw [← hfinZ]
        let pT := QT.zStabilizer.comap QT.xCode.subtype
        let z₀ : QT.xCode := ⟨fun i ↦ B.zLog j i.1, by
          rw [mem_restrictCSSCode_xCode_iff]
          have : extendByZero T (fun i : {i // i ∈ T} ↦ B.zLog j i.1) =
              restrictVec T (B.zLog j) := by ext i; by_cases hi : i ∈ T <;> simp [hi]
          rw [this, ← Q.euclideanDual_xStabilizer]
          exact (linearCodeSplitsOn_euclideanDual_iff Q.xStabilizer T).mpr hT_split.1
            _ (Q.euclideanDual_xStabilizer.symm ▸ B.zLog_mem j)⟩
        let q₀ : QT.xCode ⧸ pT := pT.mkQ z₀
        have hspan : Submodule.span (ZMod 2) ({q₀} : Set _) = ⊤ := by
          rw [eq_top_iff]; intro q _
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective pT q
          let yext : ι → ZMod 2 := extendByZero T y.1
          have hyext_mem : yext ∈ Q.xCode :=
            (mem_restrictCSSCode_xCode_iff Q T hT_split y.1).mp y.2
          let coeff : Fin Q.logicalDim → ZMod 2 := fun r ↦ B.xLog r ⬝ᵥ yext
          have hdiff_stab : yext + B.zComb coeff ∈ Q.zStabilizer := by
            let pQ := Q.zStabilizer.comap Q.xCode.subtype
            let W := Q.xCode ⧸ pQ
            let basisFun : Fin Q.logicalDim → W := fun r ↦ pQ.mkQ ⟨B.zLog r, B.zLog_mem r⟩
            have hli : LinearIndependent (ZMod 2) basisFun := by
              rw [Fintype.linearIndependent_iff]; intro c hc
              have hmk : pQ.mkQ ⟨B.zComb c, B.zComb_mem c⟩ = 0 := by
                have hsum : (⟨B.zComb c, B.zComb_mem c⟩ : Q.xCode) =
                    ∑ r : Fin Q.logicalDim, c r • ⟨B.zLog r, B.zLog_mem r⟩ := by
                  ext i; simp [CSSLogicalBasis.zComb_eq_sum, Finset.sum_apply]
                rw [hsum, map_sum]; simp only [map_smul]; exact hc
              have hmem : (⟨B.zComb c, B.zComb_mem c⟩ : Q.xCode) ∈ pQ := by
                rw [← Submodule.ker_mkQ pQ, LinearMap.mem_ker]; exact hmk
              have hzero := (B.zComb_mem_zStabilizer_iff c).mp hmem
              intro r; exact congrFun hzero r
            have hdimW : Module.finrank (ZMod 2) W = Q.logicalDim := by
              have hq := Submodule.finrank_quotient_add_finrank pQ
              have hmap : pQ.map Q.xCode.subtype = Q.zStabilizer := by
                rw [Submodule.map_comap_subtype, inf_eq_right.mpr Q.zStabilizer_le_xCode]
              have heq : Module.finrank (ZMod 2) pQ = Module.finrank (ZMod 2) Q.zStabilizer :=
                ((Submodule.equivMapOfInjective Q.xCode.subtype
                  (Submodule.injective_subtype Q.xCode) _).trans
                  (LinearEquiv.ofEq _ _ hmap)).finrank_eq
              have hmono : Module.finrank (ZMod 2) Q.zStabilizer ≤
                  Module.finrank (ZMod 2) Q.xCode := Submodule.finrank_mono Q.zStabilizer_le_xCode
              have hside := Q.logicalDim_eq_zSide
              change Module.finrank (ZMod 2) (Q.xCode ⧸ pQ) = Q.logicalDim
              omega
            have hsp : Submodule.span (ZMod 2) (Set.range basisFun) = ⊤ :=
              Submodule.eq_top_of_finrank_eq
                (by rw [finrank_span_eq_card hli, Fintype.card_fin, hdimW])
            have hmem_sp : pQ.mkQ ⟨yext, hyext_mem⟩ ∈
                Submodule.span (ZMod 2) (Set.range basisFun) := by rw [hsp]; trivial
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem_sp
            obtain ⟨c, hc⟩ := hmem_sp
            have hdiff : yext - B.zComb c ∈ Q.zStabilizer := by
              have hmk : pQ.mkQ ⟨yext - B.zComb c, Q.xCode.sub_mem hyext_mem (B.zComb_mem c)⟩ =
                  0 := by
                have hsum : (⟨B.zComb c, B.zComb_mem c⟩ : Q.xCode) =
                    ∑ r : Fin Q.logicalDim, c r • ⟨B.zLog r, B.zLog_mem r⟩ := by
                  ext i; simp [CSSLogicalBasis.zComb_eq_sum, Finset.sum_apply]
                change pQ.mkQ (⟨yext, hyext_mem⟩ - ⟨B.zComb c, B.zComb_mem c⟩) = 0
                rw [map_sub, hsum, map_sum]; simp only [map_smul]; rw [sub_eq_zero]; exact hc.symm
              have hmem : (⟨yext - B.zComb c, Q.xCode.sub_mem hyext_mem (B.zComb_mem c)⟩ :
                  Q.xCode) ∈ pQ := by
                rw [← Submodule.ker_mkQ pQ, LinearMap.mem_ker]; exact hmk
              exact hmem
            have hce : c = coeff := by
              ext r
              have hxorth : B.xLog r ⬝ᵥ (yext - B.zComb c) = 0 :=
                (Submodule.mem_euclideanDual'.mp (Q.euclideanDual_zStabilizer.symm ▸
                  B.xLog_mem r)) _ hdiff
              rw [dotProduct_sub, B.xLog_dot_zComb, sub_eq_zero] at hxorth
              exact hxorth.symm
            rw [← hce]
            have hadd : yext + B.zComb c = yext - B.zComb c := by
              ext i; simp [sub_eq_add_neg, CharTwo.neg_eq]
            rwa [hadd]
          have hres_stab := hT_split.2 _ hdiff_stab
          have hyext_res : restrictVec T yext = yext := by
            ext i; by_cases hi : i ∈ T <;> simp [yext, hi]
          have hcomb_res : restrictVec T (B.zComb coeff) =
              ∑ r : Fin Q.logicalDim, coeff r • restrictVec T (B.zLog r) := by
            ext i; by_cases hi : i ∈ T
            · simp [restrictVec_apply, hi, CSSLogicalBasis.zComb_eq_sum, Finset.sum_apply]
            · simp [restrictVec_apply, hi]
          have hsum_other : (∑ r ∈ Finset.univ.erase j,
              coeff r • restrictVec T (B.zLog r)) ∈ Q.zStabilizer :=
            Submodule.sum_mem _ fun r hr ↦
              Q.zStabilizer.smul_mem _ (hz_other r (Finset.mem_erase.mp hr).1)
          have hsub_T : yext + coeff j • restrictVec T (B.zLog j) ∈ Q.zStabilizer := by
            have h1 : restrictVec T (yext + B.zComb coeff) =
                yext + coeff j • restrictVec T (B.zLog j) +
                  ∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.zLog r) := by
              rw [restrictVec_add, hyext_res, hcomb_res,
                ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_assoc]
            rw [h1] at hres_stab
            have h2 := Q.zStabilizer.add_mem hres_stab hsum_other
            have h3 : yext + coeff j • restrictVec T (B.zLog j) +
                (∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.zLog r)) +
                (∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.zLog r)) =
                yext + coeff j • restrictVec T (B.zLog j) := by
              ext i; simp only [Pi.add_apply]
              have := CharTwo.add_self_eq_zero
                ((∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.zLog r)) i)
              calc _ = (yext i + (coeff j • restrictVec T (B.zLog j)) i) +
                    ((∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.zLog r)) i +
                     (∑ r ∈ Finset.univ.erase j, coeff r • restrictVec T (B.zLog r)) i) := by
                      ring
                _ = yext i + (coeff j • restrictVec T (B.zLog j)) i := by rw [this, add_zero]
            rwa [h3] at h2
          rw [Submodule.mem_span_singleton]
          refine ⟨coeff j, ?_⟩
          change coeff j • pT.mkQ z₀ = pT.mkQ y
          rw [← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
            Submodule.ker_mkQ]
          change y.1 - coeff j • z₀.1 ∈ QT.zStabilizer
          rw [mem_restrictCSSCode_zStabilizer_iff]
          have hext : extendByZero T (y.1 - coeff j • z₀.1) =
              yext + coeff j • restrictVec T (B.zLog j) := by
            ext i; by_cases hi : i ∈ T
            · simp only [extendByZero_apply, hi, ↓reduceDIte, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul, Pi.add_apply, restrictVec_apply, yext, z₀, ↓reduceIte]
              rw [sub_eq_add_neg, CharTwo.neg_eq]
            · simp [hi, yext, restrictVec_apply]
          rwa [hext]
        have hle := finrank_span_le_card (R := ZMod 2) ({q₀} : Set _)
        rw [hspan, finrank_top] at hle; simpa using hle
      have hge1 : 1 ≤ QT.logicalDim := by
        by_contra h0'; have hdim0 : QT.logicalDim = 0 := by omega
        have hleq : QT.zStabilizer = QT.xCode := by
          apply le_antisymm QT.zStabilizer_le_xCode
          by_contra hne
          have hlt := lt_of_le_of_ne QT.zStabilizer_le_xCode (fun h ↦ hne h.symm.le)
          have hpos := QT.logicalDim_pos_iff_zStabilizer_lt_xCode.mpr hlt
          omega
        have hz_in : (fun i : {i // i ∈ T} ↦ B.zLog j i.1) ∈ QT.xCode := by
          rw [mem_restrictCSSCode_xCode_iff]
          have : extendByZero T (fun i : {i // i ∈ T} ↦ B.zLog j i.1) =
              restrictVec T (B.zLog j) := by ext i; by_cases hi : i ∈ T <;> simp [hi]
          rw [this, ← Q.euclideanDual_xStabilizer]
          exact (linearCodeSplitsOn_euclideanDual_iff Q.xStabilizer T).mpr hT_split.1
            _ (Q.euclideanDual_xStabilizer.symm ▸ B.zLog_mem j)
        rw [← hleq, mem_restrictCSSCode_zStabilizer_iff] at hz_in
        have hres_in : restrictVec T (B.zLog j) ∈ Q.zStabilizer := by
          have : extendByZero T (fun i : {i // i ∈ T} ↦ B.zLog j i.1) =
              restrictVec T (B.zLog j) := by ext i; by_cases hi : i ∈ T <;> simp [hi]
          rwa [this] at hz_in
        have hzj_in : B.zLog j ∈ Q.zStabilizer := by
          have hadd := Q.zStabilizer.add_mem hz_j_stab hres_in
          have heq : B.zLog j + restrictVec T (B.zLog j) + restrictVec T (B.zLog j) = B.zLog j := by
            ext i; simp only [Pi.add_apply]
            have := CharTwo.add_self_eq_zero (restrictVec T (B.zLog j) i)
            calc _ = B.zLog j i + (restrictVec T (B.zLog j) i +
                  restrictVec T (B.zLog j) i) := by ring
              _ = B.zLog j i := by rw [this, add_zero]
          rwa [heq] at hadd
        have hzcomb : B.zComb (Pi.single j 1) = B.zLog j := by
          simp [CSSLogicalBasis.zComb_eq_sum, Pi.single_apply]
        rw [← hzcomb, B.zComb_mem_zStabilizer_iff] at hzj_in
        exact absurd (congrFun hzj_in j) (by simp)
      exact le_antisymm hle1 hge1
    obtain ⟨BT, b₀, hb₀BT, hb₀, hBT_sub, hBT_union, hb₀_sub, hb₀_dim1, hother_dim0⟩ :=
      unique_block_of_dim_one_biUnion hs hdisj hcov hns hT_split hT_dim1
    have hres_not_stab : restrictVec b₀ (B.zLog j) ∉ Q.zStabilizer := by
      intro hstab_b₀
      have hsum_T : restrictVec T (B.zLog j) = ∑ b ∈ BT, restrictVec b (B.zLog j) := by
        ext i; rw [Finset.sum_apply]
        by_cases hiT : i ∈ T
        · obtain ⟨b, hbBT, hib⟩ := Finset.mem_biUnion.mp (hBT_union.symm ▸ hiT)
          simp only [id_eq] at hib
          rw [Finset.sum_eq_single b]
          · simp [restrictVec_apply, hiT, hib]
          · intro b' hb' hne
            have hnot : i ∉ b' :=
              Finset.disjoint_left.mp (hdisj b (hBT_sub hbBT) b' (hBT_sub hb') hne.symm) hib
            simp [restrictVec_apply, hnot]
          · intro h; exact absurd hbBT h
        · simp only [restrictVec_apply, hiT, ↓reduceIte]; symm
          refine Finset.sum_eq_zero fun b hbBT ↦ ?_
          have hnot : i ∉ b := fun hib ↦ hiT (hBT_union ▸ Finset.mem_biUnion.mpr ⟨b, hbBT, hib⟩)
          simp [hnot]
      have hT_stab : restrictVec T (B.zLog j) ∈ Q.zStabilizer := by
        rw [hsum_T]
        refine Submodule.sum_mem _ fun b hbBT ↦ ?_
        by_cases hbb₀ : b = b₀
        · exact hbb₀ ▸ hstab_b₀
        · have hb : b ∈ blocks := hBT_sub hbBT
          have hdim0 := hother_dim0 b (Finset.mem_erase.mpr ⟨hbb₀, hbBT⟩) hb
          have hleq : (restrictCSSCode Q b (hs b hb)).zStabilizer =
              (restrictCSSCode Q b (hs b hb)).xCode := by
            apply le_antisymm (restrictCSSCode Q b (hs b hb)).zStabilizer_le_xCode
            by_contra hne
            have hlt := lt_of_le_of_ne (restrictCSSCode Q b (hs b hb)).zStabilizer_le_xCode
              (fun h ↦ hne h.symm.le)
            have hpos :=
              (restrictCSSCode Q b (hs b hb)).logicalDim_pos_iff_zStabilizer_lt_xCode.mpr hlt
            omega
          have hmem_x : (fun i : {i // i ∈ b} ↦ B.zLog j i.1) ∈
              (restrictCSSCode Q b (hs b hb)).xCode := by
            rw [mem_restrictCSSCode_xCode_iff]
            have : extendByZero b (fun i : {i // i ∈ b} ↦ B.zLog j i.1) =
                restrictVec b (B.zLog j) := by ext i; by_cases hi : i ∈ b <;> simp [hi]
            rw [this, ← Q.euclideanDual_xStabilizer]
            exact (linearCodeSplitsOn_euclideanDual_iff Q.xStabilizer b).mpr (hs b hb).1
              _ (Q.euclideanDual_xStabilizer.symm ▸ B.zLog_mem j)
          rw [← hleq, mem_restrictCSSCode_zStabilizer_iff] at hmem_x
          have : extendByZero b (fun i : {i // i ∈ b} ↦ B.zLog j i.1) =
              restrictVec b (B.zLog j) := by ext i; by_cases hi : i ∈ b <;> simp [hi]
          rwa [this] at hmem_x
      have hzj_in : B.zLog j ∈ Q.zStabilizer := by
        have hadd := Q.zStabilizer.add_mem hz_j_stab hT_stab
        have heq : B.zLog j + restrictVec T (B.zLog j) + restrictVec T (B.zLog j) = B.zLog j := by
          ext i; simp only [Pi.add_apply]
          have := CharTwo.add_self_eq_zero (restrictVec T (B.zLog j) i)
          calc _ = B.zLog j i + (restrictVec T (B.zLog j) i +
                restrictVec T (B.zLog j) i) := by ring
            _ = B.zLog j i := by rw [this, add_zero]
        rwa [heq] at hadd
      have hzcomb : B.zComb (Pi.single j 1) = B.zLog j := by
        simp [CSSLogicalBasis.zComb_eq_sum, Pi.single_apply]
      rw [← hzcomb, B.zComb_mem_zStabilizer_iff] at hzj_in
      exact absurd (congrFun hzj_in j) (by simp)
    refine ⟨b₀, hb₀, ⟨hb₀, hb₀_dim1⟩, hres_not_stab, fun j' hj' ↦ ?_⟩
    have h1 := (hs b₀ hb₀).2 _ (hz_other j' hj')
    have heq : restrictVec b₀ (restrictVec T (B.zLog j')) = restrictVec b₀ (B.zLog j') := by
      ext i; by_cases hi : i ∈ b₀
      · simp [restrictVec_apply, hi, hb₀_sub hi]
      · simp [restrictVec_apply, hi]
    rwa [heq] at h1
  choose blk hblk_mem hblk_dim hblk_nmem hblk_other using hZ_step
  have hblk_inj : Function.Injective blk := by
    intro j₁ j₂ heq; by_contra hne
    have h1 := hblk_other j₁ j₂ (Ne.symm hne); rw [heq] at h1; exact hblk_nmem j₂ h1
  have hcard_ge : ∀ j : Fin Q.logicalDim, 2 * Q.minDistance - 1 ≤ (blk j).card := by
    intro j; obtain ⟨hb, hdim1⟩ := hblk_dim j
    have hsing := (restrictCSSCode Q (blk j) (hs (blk j) hb)).quantumSingletonBound
      (by omega : 0 < (restrictCSSCode Q (blk j) (hs (blk j) hb)).logicalDim)
    have hmd := minDistance_le_restrictCSSCode Q (blk j) (hs (blk j) hb)
      (by omega : 0 < (restrictCSSCode Q (blk j) (hs (blk j) hb)).logicalDim)
    rw [hdim1, Fintype.card_coe] at hsing; omega
  calc Q.logicalDim * (2 * Q.minDistance - 1)
      = ∑ _j : Fin Q.logicalDim, (2 * Q.minDistance - 1) := by simp
    _ ≤ ∑ j : Fin Q.logicalDim, (blk j).card := Finset.sum_le_sum fun j _ ↦ hcard_ge j
    _ = ∑ b ∈ Finset.univ.image blk, b.card :=
        (Finset.sum_image (fun j₁ _ j₂ _ h ↦ hblk_inj h)).symm
    _ ≤ ∑ b ∈ blocks, b.card :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun j _ ↦ hblk_mem j)
    _ = Fintype.card ι := hcard_sum

/-- **Section 4.2 Corollary (sharp repaired rate bound)** (`main.tex:597-604`): if a CSS code `Q`
with `0 < Q.logicalDim` admits a 1-local Clifford addressable `H`, `PH`, `HP`, or `CNOT` gate on
an arbitrary `CSSLogicalBasis B`, then `codeRate Q ≤ 1 / (2 * Q.minDistance - 1)`. -/
theorem oneLocalClifford_addressable_rate_le {Q : CSSCode (ZMod 2) mX mZ ι}
    (hk : 0 < Q.logicalDim) (B : CSSLogicalBasis Q)
    (haddr : IsAddressable B (oneLocalCliffordSet ι) gateH1 ∨
      IsAddressable B (oneLocalCliffordSet ι) gatePH1 ∨
      IsAddressable B (oneLocalCliffordSet ι) gateHP1 ∨
      IsAddressable B (oneLocalCliffordSet ι) gateCNOT) :
    codeRate Q ≤ 1 / (2 * (Q.minDistance : ℝ) - 1) := by
  have hd_pos : 1 ≤ Q.minDistance := Q.minDistance_pos hk
  have hn_pos : 0 < Fintype.card ι := by have := Q.quantumSingletonBound hk; omega
  have hmain_nat : Q.logicalDim * (2 * Q.minDistance - 1) ≤ Fintype.card ι := by
    rcases haddr with hH | hPH | hHP | hCNOT
    · exact rate_nat_bound_from_xSide_gate B ⟨1, norm_one, by simpa using conj_gateH1_X⟩ hH
    · obtain ⟨μ, hμ, hX⟩ := SmallClifford.PH.conj_X
      rw [SmallClifford.toUnitary_PH] at hX
      exact rate_nat_bound_from_xSide_gate B
        ⟨μ, hμ, by simpa [gateZ1_eq] using hX⟩ hPH
    · exact rate_nat_bound_from_HP B hHP
    · have hk1 : Q.logicalDim = 1 := by
        by_contra hne1
        have hk2 : 2 ≤ Q.logicalDim := by omega
        let t : Fin 2 ↪ Fin Q.logicalDim :=
          ⟨fun a ↦ ⟨a.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
        obtain ⟨G, hG_mem, hG_log, hG_exact⟩ := hCNOT t
        have hI_disj : PairwiseDisjointTuples ({t} : Finset (Fin 2 ↪ Fin Q.logicalDim)) := by
          intro s₁ hs₁ s₂ hs₂ hne
          simp only [Finset.mem_singleton] at hs₁ hs₂
          exact absurd (hs₁.trans hs₂.symm) hne
        have hI_eq : placeDisjointTuples ({t} : Finset (Fin 2 ↪ Fin Q.logicalDim)) gateCNOT =
            placeUnitary t gateCNOT := by
          rw [placeDisjointTuples_eq_prodUnitary hI_disj gateCNOT (List.nodup_singleton t)
            (by simp)]
          simp
        exact no_oneLocalClifford_CNOT_on_tuple B hI_disj (Finset.mem_singleton_self t) hG_mem
          ⟨hG_log, 1, norm_one, fun ψ ↦ by rw [one_smul, hI_eq]; exact hG_exact ψ⟩
      have hsing := Q.quantumSingletonBound hk
      rw [hk1] at hsing ⊢; omega
  have hden_pos : (0 : ℝ) < 2 * (Q.minDistance : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Q.minDistance : ℝ) := Nat.one_le_cast.mpr hd_pos
    linarith
  have hn_posR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [codeRate_eq_div, div_le_div_iff₀ hn_posR hden_pos, one_mul]
  have hcast : ((Q.logicalDim * (2 * Q.minDistance - 1) : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) :=
    Nat.cast_le.mpr hmain_nat
  have hsub_cast : ((2 * Q.minDistance - 1 : ℕ) : ℝ) = 2 * (Q.minDistance : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * Q.minDistance), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rwa [Nat.cast_mul, hsub_cast] at hcast

end Section42RateBound

/-! ### 2. Section 4.3: Higher Levels of the Clifford Hierarchy -/

section Section43Hierarchy

variable {mX mZ ι : Type*} [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

/-- In any non-splitting CSS code of distance at least `2`, every physical qubit lies in the
support of at least one `X`-stabilizer and at least one `Z`-stabilizer (`main.tex:623`). -/
theorem exists_xStabilizer_and_zStabilizer_support_of_nonSplitting
    {Q : CSSCode (ZMod 2) mX mZ ι} (hns : IsNonSplittingCSS Q) (hd : 2 ≤ Q.minDistance)
    (i : ι) :
    (∃ a ∈ Q.xStabilizer, a i = 1) ∧ (∃ b ∈ Q.zStabilizer, b i = 1) := by
  have hcard : 2 ≤ Fintype.card ι := le_trans hd Q.minDistance_le_card
  have hnot_univ : ({i} : Finset ι) ≠ Finset.univ := by
    intro h; have hc := congrArg Finset.card h; simp at hc; omega
  let ei : ι → ZMod 2 := Pi.single i 1
  have hwt1 : hammingNorm ei = 1 := by
    unfold hammingNorm
    have hfilt : (Finset.univ.filter fun j : ι ↦ ei j ≠ 0) = {i} := by
      ext j; by_cases hj : j = i
      · subst hj; simp [ei]
      · simp [ei, hj]
    rw [hfilt, Finset.card_singleton]
  constructor
  · by_contra hall; push Not at hall
    have hall0 : ∀ a ∈ Q.xStabilizer, a i = 0 := fun a ha ↦ by
      rcases zmod2_cases (a i) with h | h
      · exact h
      · exact absurd h (hall a ha)
    have hei_xCode : ei ∈ Q.xCode := by
      rw [← Q.euclideanDual_xStabilizer, Submodule.mem_euclideanDual']
      intro a ha; rw [dotProduct_comm, dotProduct_single, mul_one]; exact hall0 a ha
    by_cases hei_z : ei ∈ Q.zStabilizer
    · have hsplit : CSSCodeSplitsOn Q {i} := by
        refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · have : restrictVec {i} a = 0 := by
            ext j; by_cases hj : j = i
            · subst hj; simp [restrictVec_apply, hall0 a ha]
            · simp [restrictVec_apply, hj]
          rw [this]; exact Q.xStabilizer.zero_mem
        · have : restrictVec {i} b = b i • ei := by
            ext j; by_cases hj : j = i
            · subst hj; simp [restrictVec_apply, ei]
            · simp [restrictVec_apply, ei, hj]
          rw [this]; exact Q.zStabilizer.smul_mem _ hei_z
      rcases (isNonSplittingCSS_iff Q).mp hns {i} hsplit with h | h
      · exact Finset.singleton_ne_empty i h
      · exact hnot_univ h
    · have hle := Q.minDistance_le (Or.inr ⟨hei_xCode, hei_z⟩)
      omega
  · by_contra hall; push Not at hall
    have hall0 : ∀ b ∈ Q.zStabilizer, b i = 0 := fun b hb ↦ by
      rcases zmod2_cases (b i) with h | h
      · exact h
      · exact absurd h (hall b hb)
    have hei_zCode : ei ∈ Q.zCode := by
      rw [← Q.euclideanDual_zStabilizer, Submodule.mem_euclideanDual']
      intro b hb; rw [dotProduct_comm, dotProduct_single, mul_one]; exact hall0 b hb
    by_cases hei_x : ei ∈ Q.xStabilizer
    · have hsplit : CSSCodeSplitsOn Q {i} := by
        refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · have : restrictVec {i} a = a i • ei := by
            ext j; by_cases hj : j = i
            · subst hj; simp [restrictVec_apply, ei]
            · simp [restrictVec_apply, ei, hj]
          rw [this]; exact Q.xStabilizer.smul_mem _ hei_x
        · have : restrictVec {i} b = 0 := by
            ext j; by_cases hj : j = i
            · subst hj; simp [restrictVec_apply, hall0 b hb]
            · simp [restrictVec_apply, hj]
          rw [this]; exact Q.zStabilizer.zero_mem
      rcases (isNonSplittingCSS_iff Q).mp hns {i} hsplit with h | h
      · exact Finset.singleton_ne_empty i h
      · exact hnot_univ h
    · have hle := Q.minDistance_le (Or.inl ⟨hei_zCode, hei_x⟩)
      omega

private lemma descend_cliffordHierarchy_step {Q : CSSCode (ZMod 2) mX mZ ι}
    (hns : IsNonSplittingCSS Q) (hd : 2 ≤ Q.minDistance) {r : ℕ} (hr : 3 ≤ r)
    {C : UnitaryOp (ZMod 2) ι} (hC_loc : IsOneLocal C)
    (hC_mem : C ∈ cliffordHierarchy ι r) (hC_nmem : C ∉ cliffordHierarchy ι (r - 1))
    (hC_log : IsLogicalOp (cssCodespace Q) C) :
    ∃ A : UnitaryOp (ZMod 2) ι,
      IsOneLocal A ∧ A ∈ cliffordHierarchy ι (r - 1) ∧ A ∉ cliffordHierarchy ι (r - 2) ∧
      IsUnitaryLogicalIdentity (cssCodespace Q) A := by
  obtain ⟨f, rfl⟩ := hC_loc
  have hall_r := (tensorOneLocal_mem_cliffordHierarchy_iff r (by omega) f).mp hC_mem
  have hex_i : ∃ i : ι, f i ∉ cliffordHierarchy (Fin 1) (r - 1) := by
    by_contra h; push Not at h
    exact hC_nmem ((tensorOneLocal_mem_cliffordHierarchy_iff (r - 1) (by omega) f).mpr h)
  obtain ⟨i, hi_nmem⟩ := hex_i
  obtain ⟨r₂, hr_eq⟩ : ∃ r₂, r = r₂ + 3 := ⟨r - 3, by omega⟩
  subst hr_eq
  simp only [show r₂ + 3 - 1 = r₂ + 2 from by omega,
    show r₂ + 3 - 2 = r₂ + 1 from by omega] at hi_nmem ⊢
  change ¬ ∀ P ∈ pauliGroup (Fin 1), conjUnitary (f i) P ∈ cliffordHierarchy (Fin 1) (r₂ + 1)
    at hi_nmem
  push Not at hi_nmem
  obtain ⟨P₁, ⟨c₁, hc₁, a₁, b₁, rfl⟩, hP₁_nmem⟩ := hi_nmem
  rw [conjUnitary_smulUnitary_right, smulUnitary_mem_cliffordHierarchy_iff] at hP₁_nmem
  obtain ⟨⟨ax, hax, haxi⟩, ⟨bz, hbz, hbzi⟩⟩ :=
    exists_xStabilizer_and_zStabilizer_support_of_nonSplitting hns hd i
  let a : ι → ZMod 2 := if a₁ 0 = 0 then 0 else ax
  let b : ι → ZMod 2 := if b₁ 0 = 0 then 0 else bz
  have ha_mem : a ∈ Q.xStabilizer := by
    dsimp only [a]; split_ifs
    · exact Q.xStabilizer.zero_mem
    · exact hax
  have hb_mem : b ∈ Q.zStabilizer := by
    dsimp only [b]; split_ifs
    · exact Q.zStabilizer.zero_mem
    · exact hbz
  have ha_i : a i = a₁ 0 := by
    dsimp only [a]; rcases zmod2_cases (a₁ 0) with h | h
    · simp [h]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h, h10, haxi]
  have hb_i : b i = b₁ 0 := by
    dsimp only [b]; rcases zmod2_cases (b₁ 0) with h | h
    · simp [h]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h, h10, hbzi]
  let S : UnitaryOp (ZMod 2) ι := stdQuditPauliUnitary a b
  let A : UnitaryOp (ZMod 2) ι := conjUnitary (tensorOneLocal f) S
  have hS_id : IsUnitaryLogicalIdentity (cssCodespace Q) S := by
    intro u hu; rw [stdQuditPauliUnitary_apply]
    exact stdQuditPauli_eq_self_of_mem_stabilizer Q ha_mem hb_mem hu
  have hA_id : IsUnitaryLogicalIdentity (cssCodespace Q) A :=
    (isLogicalOp_iff_conj_unitaryLogicalIdentity (cssCodespace Q) _).mp hC_log S hS_id
  let g : ι → UnitaryOp (ZMod 2) (Fin 1) :=
    fun j ↦ conjUnitary (f j) (stdQuditPauliUnitary (fun _ ↦ a j) (fun _ ↦ b j))
  have hA_eq : A = tensorOneLocal g := by
    dsimp only [A, S]
    rw [stdQuditPauliUnitary_eq_tensorOneLocal a b, tensorOneLocal_conj]
  have hA_mem : A ∈ cliffordHierarchy ι (r₂ + 2) := by
    rw [hA_eq, tensorOneLocal_mem_cliffordHierarchy_iff (r₂ + 2) (by omega)]
    intro j
    exact hall_r j _ (stdQuditPauliUnitary_mem_pauliGroup _ _)
  have hA_nmem : A ∉ cliffordHierarchy ι (r₂ + 1) := by
    rw [hA_eq, tensorOneLocal_mem_cliffordHierarchy_iff (r₂ + 1) (by omega)]
    intro hall_g
    have hgi := hall_g i
    have ha1_eq : (fun _ : Fin 1 ↦ a i) = a₁ := by ext k; fin_cases k; exact ha_i
    have hb1_eq : (fun _ : Fin 1 ↦ b i) = b₁ := by ext k; fin_cases k; exact hb_i
    dsimp only [g] at hgi
    rw [ha1_eq, hb1_eq] at hgi
    exact hP₁_nmem hgi
  exact ⟨A, ⟨g, hA_eq⟩, hA_mem, hA_nmem, hA_id⟩

/-- **Theorem `thm:no-clifford-hierarchy-stabilizers` (logical identities)** (`main.tex:610-638`):
for any non-splitting CSS code `Q` of distance `d ≥ 2` and any `k ≥ 2`, if no 1-local unitary in
`C_n^k \ C_n^{k-1}` is a unitary logical identity, then for all `m ≥ k`, no 1-local unitary in
`C_n^m \ C_n^{k-1}` is a unitary logical identity. -/
theorem no_oneLocal_cliffordHierarchy_logicalIdentity {Q : CSSCode (ZMod 2) mX mZ ι}
    (hns : IsNonSplittingCSS Q) (hd : 2 ≤ Q.minDistance) {k : ℕ} (hk : 2 ≤ k)
    (hbase : ∀ C : UnitaryOp (ZMod 2) ι, IsOneLocal C →
      C ∈ cliffordHierarchy ι k → C ∉ cliffordHierarchy ι (k - 1) →
      ¬ IsUnitaryLogicalIdentity (cssCodespace Q) C) :
    ∀ m ≥ k, ∀ C : UnitaryOp (ZMod 2) ι, IsOneLocal C →
      C ∈ cliffordHierarchy ι m → C ∉ cliffordHierarchy ι (k - 1) →
      ¬ IsUnitaryLogicalIdentity (cssCodespace Q) C := by
  intro m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction t with
  | zero => simpa using hbase
  | succ t ih =>
    intro C hC_loc hC_mem hC_nmem hC_id
    by_cases hprev : C ∈ cliffordHierarchy ι (k + t)
    · exact ih C hC_loc hprev hC_nmem hC_id
    · have hC_log : IsLogicalOp (cssCodespace Q) C := fun ψ hψ ↦ by rw [hC_id ψ hψ]; exact hψ
      obtain ⟨A, hA_loc, hA_mem, hA_nmem, hA_id⟩ :=
        descend_cliffordHierarchy_step hns hd (r := k + t + 1) (by omega) hC_loc hC_mem
          (by simpa using hprev) hC_log
      have hA_mem' : A ∈ cliffordHierarchy ι (k + t) := by simpa using hA_mem
      have hA_nmem' : A ∉ cliffordHierarchy ι (k - 1) := fun hm' ↦
        hA_nmem (cliffordHierarchy_mono (by omega : k - 1 ≤ k + t + 1 - 2) hm')
      exact ih A hA_loc hA_mem' hA_nmem' hA_id

/-- **Theorem `thm:no-clifford-hierarchy-stabilizers` (logical operators extension)**
(`main.tex:610-638, 654`): under the same hypotheses, for all `m ≥ k + 1`, no 1-local unitary in
`C_n^m \ C_n^k` is a logical operator on `Q`. -/
theorem no_oneLocal_cliffordHierarchy_logicalOp {Q : CSSCode (ZMod 2) mX mZ ι}
    (hns : IsNonSplittingCSS Q) (hd : 2 ≤ Q.minDistance) {k : ℕ} (hk : 2 ≤ k)
    (hbase : ∀ C : UnitaryOp (ZMod 2) ι, IsOneLocal C →
      C ∈ cliffordHierarchy ι k → C ∉ cliffordHierarchy ι (k - 1) →
      ¬ IsUnitaryLogicalIdentity (cssCodespace Q) C) :
    ∀ m ≥ k + 1, ∀ C : UnitaryOp (ZMod 2) ι, IsOneLocal C →
      C ∈ cliffordHierarchy ι m → C ∉ cliffordHierarchy ι k →
      ¬ IsLogicalOp (cssCodespace Q) C := by
  have hids := no_oneLocal_cliffordHierarchy_logicalIdentity hns hd hk hbase
  intro m hm C hC_loc hC_mem hC_nmem hC_log
  classical
  have hex : ∃ r, C ∈ cliffordHierarchy ι r := ⟨m, hC_mem⟩
  let r := Nat.find hex
  have hr_mem : C ∈ cliffordHierarchy ι r := Nat.find_spec hex
  have hr_gt : k < r := by
    by_contra hle; push Not at hle
    exact hC_nmem (cliffordHierarchy_mono hle hr_mem)
  have hr_nmem : C ∉ cliffordHierarchy ι (r - 1) :=
    Nat.find_min hex (by omega : r - 1 < r)
  obtain ⟨A, hA_loc, hA_mem, hA_nmem, hA_id⟩ :=
    descend_cliffordHierarchy_step hns hd (r := r) (by omega) hC_loc hr_mem hr_nmem hC_log
  have hA_nmem' : A ∉ cliffordHierarchy ι (k - 1) := fun hm' ↦
    hA_nmem (cliffordHierarchy_mono (by omega : k - 1 ≤ r - 2) hm')
  exact hids (r - 1) (by omega) A hA_loc hA_mem hA_nmem' hA_id

/-- **Corollary `cor:P-or-nothing-Clifford-hierarchy`** (`main.tex:641-657`): if a CSS code `Q`
is non-splitting, has distance at least `2`, is not self-dual (`Q.xStabilizer ≠ Q.zStabilizer`),
and admits no non-Pauli 1-local logical operator from `{I, P, PHP}` gates (followed by Paulis),
then for every level `m ≥ 2` of the Clifford hierarchy, `Q` admits no 1-local logical operator in
`C_n^m \ C_n^1`. -/
theorem no_higher_cliffordHierarchy_of_nonSplitting_notSelfDual_noP
    {Q : CSSCode (ZMod 2) mX mZ ι}
    (hns : IsNonSplittingCSS Q) (hd : 2 ≤ Q.minDistance)
    (hnsd : Q.xStabilizer ≠ Q.zStabilizer)
    (hnoP : ∀ (v : SmallCliffordCircuit ι) (c : ℂ) (hc : ‖c‖ = 1) (a b : ι → ZMod 2),
      (∀ i, v i = .I ∨ v i = .P ∨ v i = .PHP) →
      IsLogicalOp (cssCodespace Q)
        (smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a b))) →
      ∀ i, v i = .I) :
    ∀ m ≥ 2, ∀ C : UnitaryOp (ZMod 2) ι, IsOneLocal C →
      C ∈ cliffordHierarchy ι m → C ∉ cliffordHierarchy ι 1 →
      ¬ IsLogicalOp (cssCodespace Q) C := by
  have hnoC2 : ∀ C : UnitaryOp (ZMod 2) ι, IsOneLocal C →
      C ∈ cliffordHierarchy ι 2 → C ∉ cliffordHierarchy ι 1 →
      ¬ IsLogicalOp (cssCodespace Q) C := by
    intro C hC_loc hC_mem hC_nmem hC_log
    obtain ⟨v, c, hc, a, b, rfl, hH, hPH, hHP⟩ :=
      clifford_splits_on_H_types Q ⟨hC_loc, hC_mem⟩ hC_log
    have hpres := smallClifford_isLogicalOp_imp_preservesUpToPhase Q v c hc a b hC_log
    have hVH : gateSupport v {.H} = ∅ := by
      rcases (isNonSplittingCSS_iff Q).mp hns _ hH with h | h
      · exact h
      · exact absurd (selfDual_of_univ_H_type Q hpres (Or.inl h)) hnsd
    have hVPH : gateSupport v {.PH} = ∅ := by
      rcases (isNonSplittingCSS_iff Q).mp hns _ hPH with h | h
      · exact h
      · exact absurd (selfDual_of_univ_H_type Q hpres (Or.inr (Or.inl h))) hnsd
    have hVHP : gateSupport v {.HP} = ∅ := by
      rcases (isNonSplittingCSS_iff Q).mp hns _ hHP with h | h
      · exact h
      · exact absurd (selfDual_of_univ_H_type Q hpres (Or.inr (Or.inr h))) hnsd
    have honly : ∀ i, v i = .I ∨ v i = .P ∨ v i = .PHP := by
      intro i; cases hvi : v i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; have : i ∈ gateSupport v {.HP} := by simp [mem_gateSupport_iff, hvi]
        simp [hVHP] at this
      · exact Or.inr (Or.inr rfl)
      · exfalso; have : i ∈ gateSupport v {.PH} := by simp [mem_gateSupport_iff, hvi]
        simp [hVPH] at this
      · exfalso; have : i ∈ gateSupport v {.H} := by simp [mem_gateSupport_iff, hvi]
        simp [hVH] at this
    have hallI : ∀ i, v i = .I := hnoP v c hc a b honly hC_log
    have hv_eq : v.toUnitary = LinearIsometryEquiv.refl ℂ _ := by
      have hf : (fun i ↦ (v i).toUnitary) = fun _ ↦ LinearIsometryEquiv.refl ℂ _ := by
        ext i ψ y; rw [hallI i, SmallClifford.toUnitary_I]
      rw [SmallCliffordCircuit.toUnitary_eq, hf, tensorOneLocal_refl]
    rw [hv_eq, compUnitary_refl_left] at hC_nmem
    exact hC_nmem ⟨c, hc, a, b, rfl⟩
  have hnoC2_id : ∀ C : UnitaryOp (ZMod 2) ι, IsOneLocal C →
      C ∈ cliffordHierarchy ι 2 → C ∉ cliffordHierarchy ι 1 →
      ¬ IsUnitaryLogicalIdentity (cssCodespace Q) C :=
    fun C hloc hmem hnmem hid ↦ hnoC2 C hloc hmem hnmem (fun ψ hψ ↦ by rw [hid ψ hψ]; exact hψ)
  intro m hm C hC_loc hC_mem hC_nmem hC_log
  by_cases hC2 : C ∈ cliffordHierarchy ι 2
  · exact hnoC2 C hC_loc hC2 hC_nmem hC_log
  · have hm3 : m ≥ 3 := by
      by_contra hle; push Not at hle
      have : m = 2 := by omega
      subst this; exact hC2 hC_mem
    exact no_oneLocal_cliffordHierarchy_logicalOp hns hd (k := 2) (by omega) hnoC2_id
      m hm3 C hC_loc hC_mem hC2 hC_log

end Section43Hierarchy

end Papers.arxiv_2502_13889
