module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.PostProcessingSystem
public import Papers.arxiv_2506_15636.PauliCSS

/-!
# Post-Processing Decoder, Cycle-Subcode Direct Sum, and Algorithmic Correctness

Formalizes Section VI.G (`main.tex:2234–2290`, Algorithm 5 `\label{003024_3Jun25}`): cycle-subcode
direct sums over check-row-disjoint UTCBC sets, single-side and dual Algorithm 5 soundness and
detectable failure, Hilbert-space CSS state restoration, and Joint BP history integration. Builds on
`PostProcessingSystem`.
-/

public section
namespace Papers.arxiv_2506_15636
open Matrix

private lemma pi_add_eq_sub_symm {ι F : Type*} [Ring F] [CharP F 2] (a b : ι → F) :
    a + b = b - a := by
  ext q; rw [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, CharTwo.neg_eq, add_comm]

/-! ### 2. Cycle-Subcode Direct Sum and Algorithm 5 -/

section CycleSubcodeDisjoint
variable {ι M N F : Type*} [Fintype M] [Fintype N] [DecidableEq N]

/-- When every column in `S i` has nonempty check support, pairwise disjoint active check-row
neighborhoods force pairwise disjoint column sets `S i`. -/
theorem disjoint_of_disjoint_activeCycleRows [Zero F] [DecidableEq F] (H : Matrix M N F)
    {C : Set ι} {S : ι → Finset N} (hrows : C.PairwiseDisjoint fun i ↦ activeCycleRows H (S i))
    (hcol : ∀ i ∈ C, ∀ q ∈ S i, (colSupport H q).Nonempty) : C.PairwiseDisjoint S := by
  intro i hi j hj hij; change Disjoint (S i) (S j); rw [Finset.disjoint_left]; intro q hqi hqj
  obtain ⟨p, hp⟩ := hcol i hi q hqi
  have hq : q ∈ rowSupport H p := mem_rowSupport_iff.mpr (mem_colSupport_iff.mp hp)
  exact Finset.disjoint_left.mp (hrows hi hj hij)
    (mem_activeCycleRows_iff.mpr ⟨q, Finset.mem_inter.mpr ⟨hq, hqi⟩⟩)
    (mem_activeCycleRows_iff.mpr ⟨q, Finset.mem_inter.mpr ⟨hq, hqj⟩⟩)

/-- If the active check neighborhoods of `{S i | i ∈ C}` are pairwise disjoint, the combined cycle
subcode `cycleSubcode (⋃ i ∈ C, S i) H` splits as `⨆ i ∈ C, cycleSubcode (S i) H`. -/
theorem cycleSubcode_biUnion_eq_iSup_of_pairwise_disjoint [Field F] [DecidableEq F]
    (H : Matrix M N F) (C : Finset ι) (S : ι → Finset N)
    (hrows : (C : Set ι).PairwiseDisjoint fun i ↦ activeCycleRows H (S i))
    (hcol : ∀ i ∈ C, ∀ q ∈ S i, (colSupport H q).Nonempty) :
    cycleSubcode (⋃ i ∈ C, (S i : Set N)) H = ⨆ i ∈ C, cycleSubcode (S i : Set N) H := by
  classical
  have hS := disjoint_of_disjoint_activeCycleRows H hrows hcol
  refine le_antisymm ?_ (iSup₂_le fun i hi η hη ↦ ?_)
  · intro η hη; obtain ⟨hsupp, hmul⟩ := mem_cycleSubcode_iff.mp hη
    have hsplit : η = ∑ i ∈ C, colRestrictVec (S i : Set N) η := by
      ext q; rw [Finset.sum_apply]
      by_cases hq : ∃ i ∈ C, q ∈ S i
      · obtain ⟨i₀, hi₀, hqi₀⟩ := hq
        rw [Finset.sum_eq_single i₀ (fun j hj hne ↦ by
            have hnot : q ∉ S j := fun hqj ↦ Finset.disjoint_left.mp (hS hj hi₀ hne) hqj hqi₀
            rw [colRestrictVec_apply, ite_eq_right (by simpa using hnot)])
          (fun h ↦ absurd hi₀ h), colRestrictVec_apply, ite_eq_left (by simpa using hqi₀)]
      · rw [hsupp q (by simpa [Set.mem_iUnion] using hq)]
        exact (Finset.sum_eq_zero fun j hj ↦ by
          rw [colRestrictVec_apply, ite_eq_right (by simpa using fun hqj ↦ hq ⟨j, hj, hqj⟩)]).symm
    rw [hsplit]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem hi (mem_cycleSubcode_iff.mpr ⟨fun q hq ↦ by simp [hq], ?_⟩))
    ext p; rw [Pi.zero_apply]
    by_cases hp : p ∈ activeCycleRows H (S i)
    · have hp_other : ∀ j ∈ C, j ≠ i → (colRestrictMatrix (S j : Set N) H).mulVec
          (colRestrictVec (S j : Set N) η) p = 0 := fun j hj hne ↦
        colRestrictMatrix_mulVec_eq_zero_of_notMem_activeCycleRows H (S j) _
          (fun hpj ↦ Finset.disjoint_left.mp (hrows hj hi hne) hpj hp)
      have hm_p := congrFun hmul p
      rw [hsplit, mulVec_sum, Finset.sum_apply, Finset.sum_eq_single i (fun j hj hne ↦ by
        rw [← mulVec_colRestrictMatrix_colRestrictVec]; exact hp_other j hj hne)
        (fun h ↦ absurd hi h)] at hm_p; exact hm_p
    · rw [← mulVec_colRestrictMatrix_colRestrictVec]
      exact colRestrictMatrix_mulVec_eq_zero_of_notMem_activeCycleRows H (S i) _ hp
  · rw [mem_cycleSubcode_iff] at hη ⊢
    exact ⟨fun q hq ↦ hη.1 q fun hqi ↦ hq (Set.mem_biUnion hi hqi), hη.2⟩

/-- Under Property 3 and pairwise disjoint active check neighborhoods for `C`, every vector in
`cycleSubcode (cycleSetCols f g C) H_Δ` lies in `H_Γ.checkedBy.euclideanDual` (`main.tex:2234–2236`
repaired with the missing row-disjointness condition). -/
theorem cycleSubcode_cycleSetCols_le_dual_of_pairwise_disjoint_rows {P : ℕ} [NeZero P]
    {F : Type*} [Field F] [CharP F 2] (f g : ZMod 3 → Equiv.Perm (ZMod P))
    (γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ) (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) (C : Finset (ZMod 3 × ZMod P))
    (hrows : (C : Set (ZMod 3 × ZMod P)).PairwiseDisjoint fun cr ↦ utcbcCycleRowsZ f g cr.1 cr.2) :
    cycleSubcode (cycleSetCols f g C : Set ((ZMod 3 ⊕ ZMod 3) × ZMod P))
        (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) ≤
      (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).checkedBy.euclideanDual := by
  classical
  let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
  have hsupp : HasBinarySupport (expandPermArray (protographPermArrayZ 2 f g)) H_Δ :=
    hasBinarySupport_matrixOfUnitsEdgeVec _ δ
  have hcol : ∀ cr ∈ C, ∀ q ∈ utcbcCycleCols f g cr.1 cr.2, (colSupport H_Δ q).Nonempty :=
    fun _ _ q _ ↦ Finset.card_pos.mp <| by
      rw [card_colSupport_of_iff_expandPermArray (protographPermArrayZ 2 f g) H_Δ
        ((hasBinarySupport_iff _ _).mp hsupp) q, Fintype.card_fin]; decide
  have hcomm : ∀ cr ∈ C, ∀ (j : Fin 2) (ℓ : ZMod 3),
      Commute (f (ℓ - cr.1)) (g ((j.val : ZMod 3) - ℓ)) :=
    fun _ _ _ _ ↦ (isOrthogonalProtographPair_two_three_iff f g).mp horth _ _
  have hact : ∀ cr ∈ C, activeCycleRows H_Δ (utcbcCycleCols f g cr.1 cr.2) =
      utcbcCycleRowsZ f g cr.1 cr.2 := fun cr hcr ↦ by
    have hs := activeCycleRows_cycleSetCols_eq_cycleSetRowsZ f g hsupp {cr}
      (fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ hcomm cr hcr)
    simpa [cycleSetRowsZ_def] using hs
  have hpair : (C : Set (ZMod 3 × ZMod P)).PairwiseDisjoint fun cr ↦
      activeCycleRows H_Δ (utcbcCycleCols f g cr.1 cr.2) :=
    fun a ha b hb hab ↦ by
      change Disjoint (activeCycleRows H_Δ (utcbcCycleCols f g a.1 a.2))
        (activeCycleRows H_Δ (utcbcCycleCols f g b.1 b.2))
      rw [hact a ha, hact b hb]; exact hrows ha hb hab
  have hcoe : (cycleSetCols f g C : Set ((ZMod 3 ⊕ ZMod 3) × ZMod P)) =
      ⋃ cr ∈ C, (utcbcCycleCols f g cr.1 cr.2 : Set ((ZMod 3 ⊕ ZMod 3) × ZMod P)) := by ext q; simp
  rw [hcoe, cycleSubcode_biUnion_eq_iSup_of_pairwise_disjoint H_Δ C _ hpair hcol]
  refine iSup₂_le fun cr _ ↦ ?_
  rw [coe_utcbcCycleCols]
  exact (utcbc_length_twelve_cycleSubcode_le_dual f g γ δ horth hgirthX hgirthZ hH hfull
    cr.1 cr.2).2

/-- Dual $X$-side cycle-subcode containment under pairwise disjoint active check rows. -/
theorem cycleSubcode_cycleSetColsX_le_dual_of_pairwise_disjoint_rows {P : ℕ} [NeZero P]
    {F : Type*} [Field F] [CharP F 2] (f g : ZMod 3 → Equiv.Perm (ZMod P))
    (γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ) (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) (C : Finset (ZMod 3 × ZMod P))
    (hrows : (C : Set (ZMod 3 × ZMod P)).PairwiseDisjoint fun cr ↦ utcbcCycleRowsX f g cr.1 cr.2) :
    cycleSubcode (cycleSetColsX f g C : Set ((ZMod 3 ⊕ ZMod 3) × ZMod P))
        (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ) ≤
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).checkedBy.euclideanDual := by
  have hdX : protographPermArrayX 2 f g =
      protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) := by
    rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq,
      dualPermSeq_dualPermSeq]
  have hdZ : protographPermArrayZ 2 f g = protographPermArrayX 2 (dualPermSeq g) (dualPermSeq f) :=
    protographPermArrayZ_eq_protographPermArrayX_dualPermSeq 2 f g
  have horth' := (isOrthogonalProtographPair_dualPermSeq_iff 2 f g).mpr horth
  have hH' : matrixOfUnitsEdgeVec (protographPermArrayX 2 (dualPermSeq g) (dualPermSeq f)) δ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f)) γ)ᵀ = 0 := by
    rw [← hdZ, ← hdX, ← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH, Matrix.transpose_zero]
  have hfull' : HasFullRankUTCBCTwo (dualPermSeq g) (dualPermSeq f) δ γ := by
    obtain ⟨hfx, hfz⟩ := (hasFullRankUTCBCTwo_iff f g γ δ).mp hfull
    exact (hasFullRankUTCBCTwo_iff _ _ _ _).mpr
      ⟨(hasFullRankUTCBCTwoX_iff _ _ _).mpr fun r ↦ by
          simpa [hdZ] using (hasFullRankUTCBCTwoZ_iff f g δ).mp hfz r,
       (hasFullRankUTCBCTwoZ_iff _ _ _).mpr fun r ↦ by
          simpa [hdX] using (hasFullRankUTCBCTwoX_iff f g γ).mp hfx r⟩
  rw [cycleSetColsX_def, hdX]
  simpa only [← hdZ] using cycleSubcode_cycleSetCols_le_dual_of_pairwise_disjoint_rows
    (dualPermSeq g) (dualPermSeq f) δ γ horth' (hdZ ▸ hgirthZ) (hdX ▸ hgirthX) hH' hfull' C
    (fun _ ha _ hb hab ↦ by simpa only [utcbcCycleRowsX_def] using hrows ha hb hab)
end CycleSubcodeDisjoint

section Algorithm5
variable {m P : ℕ} [NeZero m] [NeZero P]

/-- Single-side post-processing routine (`main.tex:2229–2232, 2262–2268`): returns `some ξ_hat`
if `H_Δ *ᵥ ξ_hat = σ`, else estimates `C` via Algorithm 4 and solves `\eqref{222023_26May25}`. -/
noncomputable def postProcessSide {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq) (u : ℕ)
    (σ : Fin 2 × ZMod P → Fq) (K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    (ξ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq) : Option ((ZMod m ⊕ ZMod m) × ZMod P → Fq) := by
  classical
  exact if H_Δ.mulVec ξ_hat = σ then some ξ_hat else match estimateCycleSet f g u K_d with
    | none => none
    | some C =>
      let K : Set ((ZMod m ⊕ ZMod m) × ZMod P) := ↑(cycleSetCols f g C)
      if hsol : ∃ ξ_K : (ZMod m ⊕ ZMod m) × ZMod P → Fq,
          σ = (colRestrictMatrix K H_Δ).mulVec (colRestrictVec K ξ_K) +
            (colRestrictMatrix Kᶜ H_Δ).mulVec (colRestrictVec Kᶜ ξ_hat) then
        some (postProcessRecon K hsol.choose ξ_hat) else none

/-- Dual $Z$-noise post-processing routine (`main.tex:2272–2278`) via `(g^*, f^*)`. -/
noncomputable def postProcessSideX {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq) (u : ℕ)
    (τ : Fin 2 × ZMod P → Fq) (K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    (ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq) : Option ((ZMod m ⊕ ZMod m) × ZMod P → Fq) :=
  postProcessSide (dualPermSeq g) (dualPermSeq f) H_Γ u τ K_dZ ζ_hat

/-- Full **Algorithm 5 (`\label{003024_3Jun25}`, `main.tex:2249–2286`)** one-step post-processor
(repairing the swapped lines 9 and 18 guards in `erratum_alg5_swapped_syndrome_check` by checking
$H_\Delta \hat\xi \ne \sigma$ on the $X$-side and $H_\Gamma \hat\zeta \ne \tau$ on the $Z$-side).
Returns `none` on detectable failure. -/
noncomputable def postProcessStep {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq) (u : ℕ)
    (σ τ : Fin 2 × ZMod P → Fq) (K_dX K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    (ξ_hat ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq) :
    Option (((ZMod m ⊕ ZMod m) × ZMod P → Fq) × ((ZMod m ⊕ ZMod m) × ZMod P → Fq)) :=
  match postProcessSide f g H_Δ u σ K_dX ξ_hat, postProcessSideX f g H_Γ u τ K_dZ ζ_hat with
  | some ξ_out, some ζ_out => some (ξ_out, ζ_out) | _, _ => none

/-- History-wired **Algorithm 5 (`postProcessStep`)** on Joint BP round `ℓ` estimates and
window-`d` changed variable sets `K_d^{(ℓ)}`. -/
noncomputable def postProcessStepOfHist {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq)
    (prior : Fq → Fq → ℝ) (σ τ : Fin 2 × ZMod P → Fq) (d ℓ u : ℕ) :
    Option (((ZMod m ⊕ ZMod m) × ZMod P → Fq) × ((ZMod m ⊕ ZMod m) × ZMod P → Fq)) :=
  let ξ_hist := fun r ↦ jointBPXiHat H_Γ H_Δ prior σ τ r
  let ζ_hist := fun r ↦ jointBPZetaHat H_Γ H_Δ prior σ τ r
  postProcessStep f g H_Γ H_Δ u σ τ
    (recentChangedVarSet ξ_hist d ℓ) (recentChangedVarSet ζ_hist d ℓ) (ξ_hist ℓ) (ζ_hist ℓ)

theorem postProcessSideX_def {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq) (u : ℕ)
    (τ : Fin 2 × ZMod P → Fq) (K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    (ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq) : postProcessSideX f g H_Γ u τ K_dZ ζ_hat =
      postProcessSide (dualPermSeq g) (dualPermSeq f) H_Γ u τ K_dZ ζ_hat := by rfl

theorem postProcessStep_def {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq) (u : ℕ)
    (σ τ : Fin 2 × ZMod P → Fq) (K_dX K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    (ξ_hat ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq) :
    postProcessStep f g H_Γ H_Δ u σ τ K_dX K_dZ ξ_hat ζ_hat =
      match postProcessSide f g H_Δ u σ K_dX ξ_hat, postProcessSideX f g H_Γ u τ K_dZ ζ_hat with
      | some ξ_out, some ζ_out => some (ξ_out, ζ_out) | _, _ => none := by rfl

theorem postProcessStepOfHist_def {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq)
    (prior : Fq → Fq → ℝ) (σ τ : Fin 2 × ZMod P → Fq) (d ℓ u : ℕ) :
    postProcessStepOfHist f g H_Γ H_Δ prior σ τ d ℓ u = postProcessStep f g H_Γ H_Δ u σ τ
      (recentChangedVarSet (fun r ↦ jointBPXiHat H_Γ H_Δ prior σ τ r) d ℓ)
      (recentChangedVarSet (fun r ↦ jointBPZetaHat H_Γ H_Δ prior σ τ r) d ℓ)
      (jointBPXiHat H_Γ H_Δ prior σ τ ℓ) (jointBPZetaHat H_Γ H_Δ prior σ τ ℓ) := by rfl

theorem postProcessSide_of_mulVec_eq {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} (u : ℕ)
    {σ : Fin 2 × ZMod P → Fq} (K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    {ξ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq} (h : H_Δ.mulVec ξ_hat = σ) :
    postProcessSide f g H_Δ u σ K_d ξ_hat = some ξ_hat := by
  classical
  dsimp [postProcessSide]; rw [ite_eq_left h]

theorem postProcessSideX_of_mulVec_eq {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    {H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} (u : ℕ)
    {τ : Fin 2 × ZMod P → Fq} (K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    {ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq} (h : H_Γ.mulVec ζ_hat = τ) :
    postProcessSideX f g H_Γ u τ K_dZ ζ_hat = some ζ_hat :=
  postProcessSide_of_mulVec_eq (dualPermSeq g) (dualPermSeq f) u K_dZ h

theorem postProcessSide_of_estimate_none {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq) (u : ℕ)
    (σ : Fin 2 × ZMod P → Fq) (K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    (ξ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq) (hne : H_Δ.mulVec ξ_hat ≠ σ)
    (hest : estimateCycleSet f g u K_d = none) :
    postProcessSide f g H_Δ u σ K_d ξ_hat = none := by
  classical
  dsimp [postProcessSide]; rw [ite_eq_right hne, hest]

/-- Any `some ξ_out` returned by `postProcessSide` satisfies `H_Δ *ᵥ ξ_out = σ`. -/
theorem postProcessSide_eq_some_syndrome {Fq : Type*} [Ring Fq]
    {f g : ZMod m → Equiv.Perm (ZMod P)}
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} {u : ℕ}
    {σ : Fin 2 × ZMod P → Fq} {K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
    {ξ_hat ξ_out : (ZMod m ⊕ ZMod m) × ZMod P → Fq}
    (hsome : postProcessSide f g H_Δ u σ K_d ξ_hat = some ξ_out) : H_Δ.mulVec ξ_out = σ := by
  classical
  dsimp [postProcessSide] at hsome
  by_cases hmul : H_Δ.mulVec ξ_hat = σ
  · rw [ite_eq_left hmul, Option.some.injEq] at hsome; subst hsome; exact hmul
  · rw [ite_eq_right hmul] at hsome
    cases hest : estimateCycleSet f g u K_d with
    | none => rw [hest] at hsome; cases hsome
    | some C =>
      rw [hest] at hsome; dsimp only at hsome; split_ifs at hsome with hsol
      rw [Option.some.injEq] at hsome; subst hsome
      rw [postProcessRecon_eq_colRestrictVec_add, mulVec_add]
      exact (congrArg₂ (· + ·)
        (mulVec_colRestrictMatrix_colRestrictVec (↑(cycleSetCols f g C)) H_Δ hsol.choose).symm
        (mulVec_colRestrictMatrix_colRestrictVec (↑(cycleSetCols f g C))ᶜ H_Δ ξ_hat).symm).trans
        hsol.choose_spec.symm

/-- If `estimateCycleSet` recovers `some C` and `IsTrappedInCycleSet f g C ξ ξ_hat` holds, then
`\eqref{222023_26May25}` is guaranteed solvable and `postProcessSide` succeeds with `some ξ_out`. -/
theorem postProcessSide_eq_some_of_trapped {Fq : Type*} [Ring Fq]
    {f g : ZMod m → Equiv.Perm (ZMod P)}
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} {u : ℕ}
    {σ : Fin 2 × ZMod P → Fq} {K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
    {ξ ξ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq} [DecidableEq Fq]
    (hσ : σ = H_Δ.mulVec ξ) {C : Finset (ZMod m × ZMod P)}
    (hest : estimateCycleSet f g u K_d = some C) (htrap : IsTrappedInCycleSet f g C ξ ξ_hat) :
    ∃ ξ_out, postProcessSide f g H_Δ u σ K_d ξ_hat = some ξ_out := by
  classical
  by_cases hmul : H_Δ.mulVec ξ_hat = σ
  · exact ⟨ξ_hat, postProcessSide_of_mulVec_eq f g u K_d hmul⟩
  · have hout := (isTrappedInCycleSet_iff_eq_outside f g C ξ ξ_hat).mp htrap
    have hsol := exists_trapped_linearSystem_sol (↑(cycleSetCols f g C)) H_Δ hσ hout
    refine ⟨postProcessRecon (↑(cycleSetCols f g C)) hsol.choose ξ_hat, ?_⟩
    dsimp [postProcessSide]; rw [ite_eq_right hmul, hest]; dsimp only; rw [dite_eq_left hsol]

private theorem postProcessSide_sub_mem_cycleSubcode_of_trapped {Fq : Type*} [CommRing Fq]
    {f g : ZMod m → Equiv.Perm (ZMod P)}
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} {u : ℕ}
    {σ : Fin 2 × ZMod P → Fq} {K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
    {ξ ξ_hat ξ_out : (ZMod m ⊕ ZMod m) × ZMod P → Fq} [DecidableEq Fq]
    (hσ : σ = H_Δ.mulVec ξ) (hsome : postProcessSide f g H_Δ u σ K_d ξ_hat = some ξ_out) :
    (H_Δ.mulVec ξ_hat = σ ∧ ξ_out = ξ_hat) ∨ (H_Δ.mulVec ξ_hat ≠ σ ∧
      ∃ C : Finset (ZMod m × ZMod P), estimateCycleSet f g u K_d = some C ∧
        (IsTrappedInCycleSet f g C ξ ξ_hat →
          ξ_out - ξ ∈ cycleSubcode (↑(cycleSetCols f g C)) H_Δ)) := by
  classical
  by_cases hmul : H_Δ.mulVec ξ_hat = σ
  · exact Or.inl ⟨hmul, Option.some.inj ((postProcessSide_of_mulVec_eq f g u K_d hmul).symm.trans
      hsome).symm⟩
  · have hsyn := postProcessSide_eq_some_syndrome hsome
    dsimp [postProcessSide] at hsome; rw [ite_eq_right hmul] at hsome
    cases hest : estimateCycleSet f g u K_d with
    | none => rw [hest] at hsome; cases hsome
    | some C =>
      rw [hest] at hsome; dsimp only at hsome; split_ifs at hsome with hsol
      rw [Option.some.injEq] at hsome; subst hsome
      refine Or.inr ⟨hmul, C, rfl, fun htrap ↦ mem_cycleSubcode_iff.mpr ⟨fun q hq ↦ ?_,
        by rw [Matrix.mulVec_sub, hsyn, ← hσ, sub_self]⟩⟩
      rw [Pi.sub_apply, postProcessRecon_eq_of_notMem _ _ _ hq,
        (isTrappedInCycleSet_iff_eq_outside f g C ξ ξ_hat).mp htrap q (by simpa using hq), sub_self]

/-- Any `some ζ_out` returned by `postProcessSideX` satisfies `H_Γ *ᵥ ζ_out = τ`. -/
theorem postProcessSideX_eq_some_syndrome {Fq : Type*} [Ring Fq]
    {f g : ZMod m → Equiv.Perm (ZMod P)}
    {H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} {u : ℕ}
    {τ : Fin 2 × ZMod P → Fq} {K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
    {ζ_hat ζ_out : (ZMod m ⊕ ZMod m) × ZMod P → Fq}
    (hsome : postProcessSideX f g H_Γ u τ K_dZ ζ_hat = some ζ_out) : H_Γ.mulVec ζ_out = τ :=
  postProcessSide_eq_some_syndrome hsome

theorem postProcessSideX_of_estimate_none {Fq : Type*} [Ring Fq]
    (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq) (u : ℕ)
    (τ : Fin 2 × ZMod P → Fq) (K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    (ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq) (hne : H_Γ.mulVec ζ_hat ≠ τ)
    (hest : estimateCycleSetX f g u K_dZ = none) :
    postProcessSideX f g H_Γ u τ K_dZ ζ_hat = none := by
  rw [postProcessSideX_def]; rw [estimateCycleSetX_def] at hest
  exact postProcessSide_of_estimate_none _ _ H_Γ u τ K_dZ ζ_hat hne hest

/-- Trapping on the dual $Z$-noise side guarantees `postProcessSideX` succeeds (`some ζ_out`). -/
theorem postProcessSideX_eq_some_of_trapped {Fq : Type*} [Ring Fq]
    {f g : ZMod m → Equiv.Perm (ZMod P)}
    {H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} {u : ℕ}
    {τ : Fin 2 × ZMod P → Fq} {K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
    {ζ ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq} [DecidableEq Fq]
    (hτ : τ = H_Γ.mulVec ζ) {C : Finset (ZMod m × ZMod P)}
    (hest : estimateCycleSetX f g u K_dZ = some C)
    (htrap : IsTrappedInCycleSet (dualPermSeq g) (dualPermSeq f) C ζ ζ_hat) :
    ∃ ζ_out, postProcessSideX f g H_Γ u τ K_dZ ζ_hat = some ζ_out := by
  rw [postProcessSideX_def]; rw [estimateCycleSetX_def] at hest
  exact postProcessSide_eq_some_of_trapped hτ hest htrap

/-- If Joint BP already satisfies both syndromes, `postProcessStep` outputs `(ξ_hat, ζ_hat)`. -/
theorem postProcessStep_of_converged {Fq : Type*} [Ring Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    {H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} (u : ℕ)
    {σ τ : Fin 2 × ZMod P → Fq} (K_dX K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    {ξ_hat ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq}
    (hX : H_Δ.mulVec ξ_hat = σ) (hZ : H_Γ.mulVec ζ_hat = τ) :
    postProcessStep f g H_Γ H_Δ u σ τ K_dX K_dZ ξ_hat ζ_hat = some (ξ_hat, ζ_hat) := by
  rw [postProcessStep_def, postProcessSide_of_mulVec_eq f g u K_dX hX,
    postProcessSideX_of_mulVec_eq f g u K_dZ hZ]

/-- Any `some (ξ_out, ζ_out)` returned by `postProcessStep` satisfies both syndromes. -/
theorem postProcessStep_eq_some_syndrome {Fq : Type*} [Ring Fq]
    {f g : ZMod m → Equiv.Perm (ZMod P)}
    {H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} {u : ℕ}
    {σ τ : Fin 2 × ZMod P → Fq} {K_dX K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
    {ξ_hat ζ_hat ξ_out ζ_out : (ZMod m ⊕ ZMod m) × ZMod P → Fq}
    (hsome : postProcessStep f g H_Γ H_Δ u σ τ K_dX K_dZ ξ_hat ζ_hat = some (ξ_out, ζ_out)) :
    H_Δ.mulVec ξ_out = σ ∧ H_Γ.mulVec ζ_out = τ := by
  rw [postProcessStep_def] at hsome
  cases h1 : postProcessSide f g H_Δ u σ K_dX ξ_hat with
  | none => rw [h1] at hsome; cases hsome
  | some a =>
    cases h2 : postProcessSideX f g H_Γ u τ K_dZ ζ_hat with
    | none => rw [h1, h2] at hsome; cases hsome
    | some b =>
      rw [h1, h2, Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl⟩
      exact ⟨postProcessSide_eq_some_syndrome h1, postProcessSideX_eq_some_syndrome h2⟩

/-- Detectable failure behavior of Algorithm 5 (`main.tex:2289`): failure to estimate a bounded
cycle set on an unsatisfied side forces `postProcessStep` to return `none`. -/
theorem postProcessStep_detectable_failure_of_none {Fq : Type*} [Ring Fq]
    (f g : ZMod m → Equiv.Perm (ZMod P))
    (H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq) (u : ℕ)
    (σ τ : Fin 2 × ZMod P → Fq) (K_dX K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
    (ξ_hat ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq) :
    ((H_Δ.mulVec ξ_hat = σ ∧ H_Γ.mulVec ζ_hat = τ) →
      (postProcessStep f g H_Γ H_Δ u σ τ K_dX K_dZ ξ_hat ζ_hat).isSome) ∧
    (estimateCycleSet f g u K_dX = none ∧ H_Δ.mulVec ξ_hat ≠ σ →
      postProcessStep f g H_Γ H_Δ u σ τ K_dX K_dZ ξ_hat ζ_hat = none) ∧
    (estimateCycleSetX f g u K_dZ = none ∧ H_Γ.mulVec ζ_hat ≠ τ →
      postProcessStep f g H_Γ H_Δ u σ τ K_dX K_dZ ξ_hat ζ_hat = none) := by
  refine ⟨fun ⟨hX, hZ⟩ ↦ by rw [postProcessStep_of_converged f g u K_dX K_dZ hX hZ]; rfl,
    fun ⟨he, hne⟩ ↦ by rw [postProcessStep_def, postProcessSide_of_estimate_none _ _ _ _ _ _ _
      hne he],
    fun ⟨he, hne⟩ ↦ ?_⟩
  rw [postProcessStep_def, postProcessSideX_of_estimate_none _ _ _ _ _ _ _ hne he]
  cases postProcessSide f g H_Δ u σ K_dX ξ_hat <;> rfl

/-- Under syndrome match or trapped cycle recovery on each side, `postProcessStep` succeeds. -/
theorem postProcessStep_eq_some_of_trapped {Fq : Type*} [Ring Fq]
    {f g : ZMod m → Equiv.Perm (ZMod P)}
    {H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} {u : ℕ}
    {σ τ : Fin 2 × ZMod P → Fq} {K_dX K_dZ : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
    {ξ ζ ξ_hat ζ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq} [DecidableEq Fq]
    (hσ : σ = H_Δ.mulVec ξ) (hτ : τ = H_Γ.mulVec ζ)
    (hX : H_Δ.mulVec ξ_hat = σ ∨ ∃ C_X, estimateCycleSet f g u K_dX = some C_X ∧
      IsTrappedInCycleSet f g C_X ξ ξ_hat)
    (hZ : H_Γ.mulVec ζ_hat = τ ∨ ∃ C_Z, estimateCycleSetX f g u K_dZ = some C_Z ∧
      IsTrappedInCycleSet (dualPermSeq g) (dualPermSeq f) C_Z ζ ζ_hat) :
    ∃ ξ_out ζ_out, postProcessStep f g H_Γ H_Δ u σ τ K_dX K_dZ ξ_hat ζ_hat =
      some (ξ_out, ζ_out) := by
  obtain ⟨a, ha⟩ := hX.elim (fun h ↦ ⟨ξ_hat, postProcessSide_of_mulVec_eq f g u K_dX h⟩)
    (fun ⟨_, he, ht⟩ ↦ postProcessSide_eq_some_of_trapped hσ he ht)
  obtain ⟨b, hb⟩ := hZ.elim (fun h ↦ ⟨ζ_hat, postProcessSideX_of_mulVec_eq f g u K_dZ h⟩)
    (fun ⟨_, he, ht⟩ ↦ postProcessSideX_eq_some_of_trapped hτ he ht)
  exact ⟨a, b, by rw [postProcessStep_def, ha, hb]⟩

theorem postProcessStepOfHist_eq_some_of_isJointBPConverged {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (f g : ZMod m → Equiv.Perm (ZMod P))
    {H_Γ H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq} (prior : Fq → Fq → ℝ)
    {σ τ : Fin 2 × ZMod P → Fq} (d ℓ u : ℕ) (hconv : IsJointBPConverged H_Γ H_Δ prior σ τ ℓ) :
    postProcessStepOfHist f g H_Γ H_Δ prior σ τ d ℓ u =
      some (jointBPXiHat H_Γ H_Δ prior σ τ ℓ, jointBPZetaHat H_Γ H_Δ prior σ τ ℓ) := by
  rw [postProcessStepOfHist_def]; rw [isJointBPConverged_iff] at hconv
  exact postProcessStep_of_converged f g u _ _ hconv.1 hconv.2
end Algorithm5

section Algorithm5Three
variable {P : ℕ} [NeZero P]

/-- **Side-Level Degeneracy Soundness (`X`-noise)**: if `postProcessSide = some ξ_out` under
trapping in a check-row-disjoint cycle set `C`, then `ξ + ξ_out ∈ C_Γ^\perp`. -/
theorem postProcessSide_sound_of_pairwise_disjoint_rows {F : Type*} [Field F] [CharP F 2]
    [DecidableEq F] {f g : ZMod 3 → Equiv.Perm (ZMod P)}
    {γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ} (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) {u : ℕ}
    {K_d : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)} {ξ ξ_hat ξ_out : (ZMod 3 ⊕ ZMod 3) × ZMod P → F}
    (hsome : postProcessSide f g (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) u
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ) K_d ξ_hat = some ξ_out)
    (htrap : ∃ C : Finset (ZMod 3 × ZMod P), IsTrappedInCycleSet f g C ξ ξ_hat ∧
      (C : Set (ZMod 3 × ZMod P)).PairwiseDisjoint (fun cr ↦ utcbcCycleRowsZ f g cr.1 cr.2) ∧
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ_hat ≠
        (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ →
        estimateCycleSet f g u K_d = some C)) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    H_Δ.mulVec ξ_out = H_Δ.mulVec ξ ∧ ξ + ξ_out ∈ H_Γ.checkedBy.euclideanDual := by
  intro H_Γ H_Δ; refine ⟨postProcessSide_eq_some_syndrome hsome, ?_⟩
  obtain ⟨C, htr, hrows, hmatch⟩ := htrap
  have hle := cycleSubcode_cycleSetCols_le_dual_of_pairwise_disjoint_rows f g γ δ horth hgirthX
    hgirthZ hH hfull C hrows
  rw [pi_add_eq_sub_symm]
  rcases postProcessSide_sub_mem_cycleSubcode_of_trapped rfl hsome with
    ⟨hmul, rfl⟩ | ⟨hmul, C', hC', hsub⟩
  · exact hle (mem_cycleSubcode_iff.mpr ⟨fun q hq ↦ by
      rw [Pi.sub_apply, (isTrappedInCycleSet_iff_eq_outside f g C ξ ξ_out).mp htr q
        (by simpa using hq), sub_self], by rw [Matrix.mulVec_sub, hmul, sub_self]⟩)
  · have heq : C' = C := Option.some.inj (hC'.symm.trans (hmatch hmul))
    subst heq; exact hle (hsub htr)

/-- **Side-Level Degeneracy Soundness (`Z`-noise)** by duality `(g^*, f^*)`. -/
theorem postProcessSideX_sound_of_pairwise_disjoint_rows {F : Type*} [Field F] [CharP F 2]
    [DecidableEq F] {f g : ZMod 3 → Equiv.Perm (ZMod P)}
    {γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ} (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) {u : ℕ}
    {K_dZ : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)} {ζ ζ_hat ζ_out : (ZMod 3 ⊕ ZMod 3) × ZMod P → F}
    (hsome : postProcessSideX f g (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ) u
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ) K_dZ ζ_hat = some ζ_out)
    (htrap : ∃ C : Finset (ZMod 3 × ZMod P),
      IsTrappedInCycleSet (dualPermSeq g) (dualPermSeq f) C ζ ζ_hat ∧
      (C : Set (ZMod 3 × ZMod P)).PairwiseDisjoint (fun cr ↦ utcbcCycleRowsX f g cr.1 cr.2) ∧
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ_hat ≠
        (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ →
        estimateCycleSetX f g u K_dZ = some C)) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    H_Γ.mulVec ζ_out = H_Γ.mulVec ζ ∧ ζ + ζ_out ∈ H_Δ.checkedBy.euclideanDual := by
  have hdX : protographPermArrayX 2 f g =
      protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) := by
    rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq,
      dualPermSeq_dualPermSeq]
  have hdZ : protographPermArrayZ 2 f g = protographPermArrayX 2 (dualPermSeq g) (dualPermSeq f) :=
    protographPermArrayZ_eq_protographPermArrayX_dualPermSeq 2 f g
  have hH' : matrixOfUnitsEdgeVec (protographPermArrayX 2 (dualPermSeq g) (dualPermSeq f)) δ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f)) γ)ᵀ = 0 := by
    rw [← hdZ, ← hdX, ← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH, Matrix.transpose_zero]
  have hfull' : HasFullRankUTCBCTwo (dualPermSeq g) (dualPermSeq f) δ γ := by
    obtain ⟨hfx, hfz⟩ := (hasFullRankUTCBCTwo_iff f g γ δ).mp hfull
    exact (hasFullRankUTCBCTwo_iff _ _ _ _).mpr
      ⟨(hasFullRankUTCBCTwoX_iff _ _ _).mpr fun r ↦ by
          simpa [hdZ] using (hasFullRankUTCBCTwoZ_iff f g δ).mp hfz r,
       (hasFullRankUTCBCTwoZ_iff _ _ _).mpr fun r ↦ by
          simpa [hdX] using (hasFullRankUTCBCTwoX_iff f g γ).mp hfx r⟩
  dsimp only; rw [hdX, hdZ]
  exact postProcessSide_sound_of_pairwise_disjoint_rows
    ((isOrthogonalProtographPair_dualPermSeq_iff 2 f g).mpr horth) (hdZ ▸ hgirthZ) (hdX ▸ hgirthX)
    hH' hfull' (by simpa [postProcessSideX_def, hdX] using hsome) (by
      obtain ⟨C, h1, h2, h3⟩ := htrap
      exact ⟨C, h1, fun _ ha _ hb hab ↦ by simpa only [utcbcCycleRowsX_def] using h2 ha hb hab,
        fun hne ↦ by simpa [estimateCycleSetX_def] using h3 (by simpa [hdX] using hne)⟩)

/-- Single-cycle specialization (`C.card ≤ 1`) of `postProcessSide_sound_of_pairwise_disjoint_rows`.
-/
theorem postProcessSide_single_sound {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {f g : ZMod 3 → Equiv.Perm (ZMod P)} {γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ}
    (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) {u : ℕ} {K_d : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)}
    {ξ ξ_hat ξ_out : (ZMod 3 ⊕ ZMod 3) × ZMod P → F}
    (hsome : postProcessSide f g (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) u
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ) K_d ξ_hat = some ξ_out)
    {C : Finset (ZMod 3 × ZMod P)} (hC : C.card ≤ 1) (htr : IsTrappedInCycleSet f g C ξ ξ_hat)
    (hmatch : (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ_hat ≠
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ →
      estimateCycleSet f g u K_d = some C) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    H_Δ.mulVec ξ_out = H_Δ.mulVec ξ ∧ ξ + ξ_out ∈ H_Γ.checkedBy.euclideanDual :=
  postProcessSide_sound_of_pairwise_disjoint_rows horth hgirthX hgirthZ hH hfull hsome
    ⟨C, htr, fun _ ha _ hb hab ↦ absurd (Finset.card_le_one.mp hC _ ha _ hb) hab, hmatch⟩

/-- **Full Algorithm 5 (`postProcessStep`) Degeneracy Soundness** under check-row-disjoint
cycle sets `C_X, C_Z`. -/
theorem postProcessStep_sound_of_pairwise_disjoint_rows
    {F : Type*} [Field F] [CharP F 2] [DecidableEq F] {f g : ZMod 3 → Equiv.Perm (ZMod P)}
    {γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ} (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) {u : ℕ} {K_dX K_dZ : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)}
    {ξ ζ ξ_hat ζ_hat ξ_out ζ_out : (ZMod 3 ⊕ ZMod 3) × ZMod P → F}
    (hsome : postProcessStep f g (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) u
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ)
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ) K_dX K_dZ ξ_hat ζ_hat =
      some (ξ_out, ζ_out))
    (htrapX : ∃ C_X : Finset (ZMod 3 × ZMod P), IsTrappedInCycleSet f g C_X ξ ξ_hat ∧
      (C_X : Set (ZMod 3 × ZMod P)).PairwiseDisjoint (fun cr ↦ utcbcCycleRowsZ f g cr.1 cr.2) ∧
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ_hat ≠
        (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ →
        estimateCycleSet f g u K_dX = some C_X))
    (htrapZ : ∃ C_Z : Finset (ZMod 3 × ZMod P),
      IsTrappedInCycleSet (dualPermSeq g) (dualPermSeq f) C_Z ζ ζ_hat ∧
      (C_Z : Set (ZMod 3 × ZMod P)).PairwiseDisjoint (fun cr ↦ utcbcCycleRowsX f g cr.1 cr.2) ∧
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ_hat ≠
        (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ →
        estimateCycleSetX f g u K_dZ = some C_Z)) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    H_Δ.mulVec ξ_out = H_Δ.mulVec ξ ∧ H_Γ.mulVec ζ_out = H_Γ.mulVec ζ ∧
      ξ + ξ_out ∈ H_Γ.checkedBy.euclideanDual ∧ ζ + ζ_out ∈ H_Δ.checkedBy.euclideanDual := by
  rw [postProcessStep_def] at hsome
  cases h1 : postProcessSide f g (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) u _ K_dX
      ξ_hat with
  | none => rw [h1] at hsome; cases hsome
  | some a =>
    cases h2 : postProcessSideX f g (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ) u _ K_dZ
        ζ_hat with
    | none => rw [h1, h2] at hsome; cases hsome
    | some b =>
      rw [h1, h2, Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl⟩
      have s1 := postProcessSide_sound_of_pairwise_disjoint_rows horth hgirthX hgirthZ hH hfull h1
        htrapX
      have s2 := postProcessSideX_sound_of_pairwise_disjoint_rows horth hgirthX hgirthZ hH hfull h2
        htrapZ
      exact ⟨s1.1, s2.1, s1.2, s2.2⟩

/-- Single-cycle specialization (`C_X.card ≤ 1 ∧ C_Z.card ≤ 1`) of `postProcessStep` soundness. -/
theorem postProcessStep_single_sound {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {f g : ZMod 3 → Equiv.Perm (ZMod P)} {γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ}
    (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) {u : ℕ} {K_dX K_dZ : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)}
    {ξ ζ ξ_hat ζ_hat ξ_out ζ_out : (ZMod 3 ⊕ ZMod 3) × ZMod P → F}
    (hsome : postProcessStep f g (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) u
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ)
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ) K_dX K_dZ ξ_hat ζ_hat =
      some (ξ_out, ζ_out))
    {C_X C_Z : Finset (ZMod 3 × ZMod P)} (hCX : C_X.card ≤ 1) (hCZ : C_Z.card ≤ 1)
    (htrX : IsTrappedInCycleSet f g C_X ξ ξ_hat)
    (htrZ : IsTrappedInCycleSet (dualPermSeq g) (dualPermSeq f) C_Z ζ ζ_hat)
    (hmX : (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ_hat ≠
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ →
      estimateCycleSet f g u K_dX = some C_X)
    (hmZ : (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ_hat ≠
      (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ →
      estimateCycleSetX f g u K_dZ = some C_Z) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    H_Δ.mulVec ξ_out = H_Δ.mulVec ξ ∧ H_Γ.mulVec ζ_out = H_Γ.mulVec ζ ∧
      ξ + ξ_out ∈ H_Γ.checkedBy.euclideanDual ∧ ζ + ζ_out ∈ H_Δ.checkedBy.euclideanDual :=
  postProcessStep_sound_of_pairwise_disjoint_rows horth hgirthX hgirthZ hH hfull hsome
    ⟨C_X, htrX, fun _ ha _ hb hab ↦ absurd (Finset.card_le_one.mp hCX _ ha _ hb) hab, hmX⟩
    ⟨C_Z, htrZ, fun _ ha _ hb hab ↦ absurd (Finset.card_le_one.mp hCZ _ ha _ hb) hab, hmZ⟩

/-- **Hilbert-Space CSS Quantum State Restoration for Algorithm 5**: recovered `(ξ_out, ζ_out)`
restores any encoded CSS codeword `ψ` under Pauli noise `P(x, z)` up to global phase `i ^ k_res`. -/
theorem postProcessStep_state_restoration {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Algebra (ZMod 2) F] (pb : PowerBasis (ZMod 2) F) {f g : ZMod 3 → Equiv.Perm (ZMod P)}
    {γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ} (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) {u : ℕ} {K_dX K_dZ : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)}
    {ξ ζ ξ_hat ζ_hat ξ_out ζ_out : (ZMod 3 ⊕ ZMod 3) × ZMod P → F}
    (hsome : postProcessStep f g (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) u
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ)
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ) K_dX K_dZ ξ_hat ζ_hat =
      some (ξ_out, ζ_out))
    (htrapX : ∃ C_X : Finset (ZMod 3 × ZMod P), IsTrappedInCycleSet f g C_X ξ ξ_hat ∧
      (C_X : Set (ZMod 3 × ZMod P)).PairwiseDisjoint (fun cr ↦ utcbcCycleRowsZ f g cr.1 cr.2) ∧
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ_hat ≠
        (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ →
        estimateCycleSet f g u K_dX = some C_X))
    (htrapZ : ∃ C_Z : Finset (ZMod 3 × ZMod P),
      IsTrappedInCycleSet (dualPermSeq g) (dualPermSeq f) C_Z ζ ζ_hat ∧
      (C_Z : Set (ZMod 3 × ZMod P)).PairwiseDisjoint (fun cr ↦ utcbcCycleRowsX f g cr.1 cr.2) ∧
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ_hat ≠
        (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ →
        estimateCycleSetX f g u K_dZ = some C_Z))
    {ψ : QuantumInformation.QubitSpace (Fintype.card ((ZMod 3 ⊕ ZMod 3) × ZMod P) * pb.dim)}
    (hψ : ψ ∈ cssCodeSpace
      ((expandCompanionX pb (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)).submatrix id
        (blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod P) pb.dim).symm)
      ((expandCompanionZ pb (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)).submatrix id
        (blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod P) pb.dim).symm))
    (k k_hat : ZMod 4) :
    let e := blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod P) pb.dim
    ∃ k_res : ZMod 4,
      (pauliStringOp k_hat (expandVecW pb _ ξ_out ∘ e.symm)
          (expandVecV pb _ ζ_out ∘ e.symm)).adjoint
          (pauliStringOp k (expandVecW pb _ ξ ∘ e.symm) (expandVecV pb _ ζ ∘ e.symm) ψ) =
        ((Complex.I : ℂ) ^ k_res.val) • ψ ∧ ‖(Complex.I : ℂ) ^ k_res.val‖ = 1 := by
  have hs := postProcessStep_sound_of_pairwise_disjoint_rows horth hgirthX hgirthZ hH hfull hsome
    htrapX htrapZ
  have hdeg := (binary_nonbinary_degenerate_recovery_equiv pb
    (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)
    (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) ξ ζ ξ_out ζ_out).mp ⟨hs.2.2.1, hs.2.2.2⟩
  exact cssCodeSpace_state_restoration_of_equiv
    (blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod P) pb.dim) hdeg hψ k k_hat

/-- Joint BP history-wired **Algorithm 5 Soundness**. -/
theorem postProcessStepOfHist_sound_of_pairwise_disjoint_rows
    {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    {f g : ZMod 3 → Equiv.Perm (ZMod P)} {γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ}
    (horth : IsOrthogonalProtographPair 2 f g)
    (hgirthX : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    (hgirthZ : 12 ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) (prior : F → F → ℝ) (d ℓ u : ℕ)
    {ξ ζ ξ_out ζ_out : (ZMod 3 ⊕ ZMod 3) × ZMod P → F}
    (hsome : postProcessStepOfHist f g (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) prior
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ)
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).mulVec ζ) d ℓ u = some (ξ_out, ζ_out))
    (htrapX : let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
      let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
      ∃ C_X : Finset (ZMod 3 × ZMod P),
        IsTrappedInCycleSet f g C_X ξ (jointBPXiHat H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) ℓ) ∧
        (C_X : Set (ZMod 3 × ZMod P)).PairwiseDisjoint (fun cr ↦ utcbcCycleRowsZ f g cr.1 cr.2) ∧
        (H_Δ.mulVec (jointBPXiHat H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) ℓ) ≠ H_Δ.mulVec ξ →
          estimateCycleSet f g u (recentChangedVarSet
            (fun r ↦ jointBPXiHat H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) r) d ℓ) = some C_X))
    (htrapZ : let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
      let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
      ∃ C_Z : Finset (ZMod 3 × ZMod P),
        IsTrappedInCycleSet (dualPermSeq g) (dualPermSeq f) C_Z ζ
          (jointBPZetaHat H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) ℓ) ∧
        (C_Z : Set (ZMod 3 × ZMod P)).PairwiseDisjoint (fun cr ↦ utcbcCycleRowsX f g cr.1 cr.2) ∧
        (H_Γ.mulVec (jointBPZetaHat H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) ℓ) ≠ H_Γ.mulVec ζ →
          estimateCycleSetX f g u (recentChangedVarSet
            (fun r ↦ jointBPZetaHat H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) r) d ℓ) =
            some C_Z)) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    H_Δ.mulVec ξ_out = H_Δ.mulVec ξ ∧ H_Γ.mulVec ζ_out = H_Γ.mulVec ζ ∧
      ξ + ξ_out ∈ H_Γ.checkedBy.euclideanDual ∧ ζ + ζ_out ∈ H_Δ.checkedBy.euclideanDual := by
  rw [postProcessStepOfHist_def] at hsome
  exact postProcessStep_sound_of_pairwise_disjoint_rows horth hgirthX hgirthZ hH hfull hsome
    htrapX htrapZ
end Algorithm5Three
end Papers.arxiv_2506_15636
