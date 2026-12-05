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

public import Papers.arxiv_2502_13889.Asymptotics
public import Papers.arxiv_2502_13889.GlobalCircuits
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Section 5.3 (Part 2): No-Go Theorems for Global Depth-One `CNOT` and `CZ` Circuits

This module formalizes Propositions `prop:no-global-cnot` (`main.tex:1023-1042`) and
`prop:no-global-CZ` (`main.tex:1046-1059`) of Guyot and Jaques, *On the Addressability Problem
on CSS Codes*, over arbitrary finite fields `F` (covering the qudit Remark `main.tex:1061-1072`)
as well as their `IsParallelAddressable` specializations for binary `gateCNOT` and `gateCZ`.

## Main results

- `reindexLogicalUnitary`, `globalCNOT_nonCollinear`, `globalCZ_nonCollinear`.
- `not_globalCNOT_parallelAddressable_of_rate_gt_one_third`: Proposition `prop:no-global-cnot`
  over arbitrary finite fields `F`, repaired with equal stabilizer dimensions
  `dim (Q₁ n).xStabilizer = dim (Q₂ n).xStabilizer` (automatic when `Q₁ = Q₂`) and uniform rate
  gap `codeRate (Q₁ n) ≥ 1/3 + ε`.
- `not_globalCZ_parallelAddressable_of_rate_gt_one_third`: Proposition `prop:no-global-CZ` over
  arbitrary finite fields `F` (including qudit `CZ_d`), repaired under balanced stabilizer
  dimensions `dim (Q₁ n).xStabilizer = dim (Q₂ n).zStabilizer` and `codeRate (Q₁ n) ≥ 1/3 + ε`.
- `not_isParallelAddressable_globalCNOT_zmod2`, `not_isParallelAddressable_globalCZ_zmod2`:
  direct `IsParallelAddressable` formulations for binary `gateCNOT` and `gateCZ` using
  `Set.range (globalCNOT (ZMod 2))` and `Set.range (globalCZ (ZMod 2))`.
-/

open scoped InnerProductSpace Matrix BigOperators Nat
open InformationTheory Coding TauCeti

namespace Papers.arxiv_2502_13889

public section

section GlobalNoGo

variable {F mX₁ mZ₁ mX₂ mZ₂ ι : Type*}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂]
  [Fintype ι] [DecidableEq ι]

omit [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι] in
private lemma isLinearCodePermIso_of_subset_and_finrank [Finite ι] {S₁ S₂ : LinearCode F ι}
    {π : Equiv.Perm ι} (hdim : Module.finrank F S₁ = Module.finrank F S₂)
    (hsub : ∀ v ∈ S₁, v ∘ π ∈ S₂) :
    IsLinearCodePermIso S₁ S₂ π := by
  let f : S₁ →ₗ[F] S₂ :=
    { toFun := fun v ↦ ⟨v.1 ∘ π, hsub v.1 v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hv
    apply Subtype.ext; ext i
    have h := congrFun (congrArg Subtype.val hv) (π.symm i)
    dsimp [f] at h
    simpa using h
  have hf_surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf_inj
  intro v
  constructor
  · exact hsub v
  · intro hv
    obtain ⟨w, hw⟩ := hf_surj ⟨v ∘ π, hv⟩
    have heq : w.1 = v := by
      ext i
      have h := congrFun (congrArg Subtype.val hw) (π.symm i)
      dsimp [f] at h
      simpa using h
    exact heq ▸ w.2

/-- Master counting lemma for two-block global operators `Φ : Equiv.Perm ι → UnitaryOp F (ι ⊕ ι)`:
if every logical `Φ π` induces permutation isomorphisms `S₂X ≃ Q₁.xStabilizer` and
`S₂Z ≃ Q₁.zStabilizer` and `Φ` obeys the conjugation law under block permutations, then any
pairwise non-collinear finite family `T` of logical unitaries implemented up to phase by
`Set.range Φ` has cardinality at most `n! / max (dim Q₁.xCode) (dim Q₁.zCode)!`. -/
private lemma card_nonCollinear_global_le
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (hd₁ : 3 ≤ Q₁.minDistance)
    (Φ : Equiv.Perm ι → UnitaryOp F (ι ⊕ ι))
    (hconj : ∀ π π₁ π₂ : Equiv.Perm ι,
      conjUnitary (permUnitary F (Equiv.Perm.sumCongr π₁ π₂)) (Φ π) = Φ (π₂ * π * π₁⁻¹))
    (S₂X S₂Z : LinearCode F ι)
    (hdimX : Module.finrank F S₂X = Module.finrank F Q₁.xStabilizer)
    (hdimZ : Module.finrank F S₂Z = Module.finrank F Q₁.zStabilizer)
    (hisoX : ∀ π : Equiv.Perm ι, IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (Φ π) →
      IsLinearCodePermIso S₂X Q₁.xStabilizer π)
    (hisoZ : ∀ π : Equiv.Perm ι, IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (Φ π) →
      IsLinearCodePermIso S₂Z Q₁.zStabilizer π)
    (B : CSSLogicalBasis (twoBlockCSSCode Q₁ Q₂))
    (T : Finset (UnitaryOp F (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim)))
    (hnoncol : ∀ U ∈ T, ∀ V ∈ T, U ≠ V → ∀ (c : ℂ) (hc : ‖c‖ = 1), U ≠ smulUnitary c hc V)
    (himpl : ∀ U ∈ T, ∃ π : Equiv.Perm ι, HasLogicalActionUpToPhase B (Φ π) U) :
    T.card ≤ (Fintype.card ι).factorial /
      (max (Module.finrank F Q₁.xCode) (Module.finrank F Q₁.zCode)).factorial := by
  classical
  have hside : ∀ (S₁ C₁ S₂ : LinearCode F ι),
      S₁.euclideanDual = C₁ →
      Module.finrank F S₂ = Module.finrank F S₁ →
      (∀ π : Equiv.Perm ι, IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (Φ π) →
        IsLinearCodePermIso S₂ S₁ π) →
      (∀ {H : Matrix (Fin (Module.finrank F S₁)) ι F}, C₁.IsParityCheckMatrix H →
        ∀ {σ : Equiv.Perm ι}, σ ∈ colSymGroup H →
          IsUnitaryLogicalIdentity (cssCodespace Q₁) (permUnitary F σ)) →
      T.card ≤ (Fintype.card ι).factorial / (Module.finrank F C₁).factorial := by
    intro S₁ C₁ S₂ hSC hdim hiso hid_col
    obtain ⟨H₁, hH₁_gen, p₁, hp₁⟩ := exists_pivotedRREF_generator S₁
    obtain ⟨H₂', hH₂_gen', p₂, hp₂⟩ := exists_pivotedRREF_generator S₂
    let r := Module.finrank F S₁
    let H₂ : Matrix (Fin r) ι F := Matrix.of fun i j ↦ H₂' (finCongr hdim.symm i) j
    have hH₁_eq : H₁.generatedBy = S₁ := (LinearCode.isGeneratorMatrix_def _ _).mp hH₁_gen
    have hH₂_eq : H₂.generatedBy = S₂ := by
      rw [← (LinearCode.isGeneratorMatrix_def _ _).mp hH₂_gen']
      ext v
      simp only [Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a ∘ finCongr hdim, ?_⟩
        ext j; simp only [Matrix.vecMul, dotProduct, H₂, Matrix.of_apply, Function.comp_apply]
        rw [← Equiv.sum_comp (finCongr hdim)]
        refine Finset.sum_congr rfl fun i _ ↦ by simp
      · rintro ⟨a, rfl⟩
        refine ⟨a ∘ finCongr hdim.symm, ?_⟩
        ext j; simp only [Matrix.vecMul, dotProduct, H₂, Matrix.of_apply, Function.comp_apply]
        rw [← Equiv.sum_comp (finCongr hdim.symm)]
    have hH₁_pc : C₁.IsParityCheckMatrix H₁ := by
      rw [LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_eq_euclideanDual_generatedBy, hH₁_eq,
        hSC]
    have hH₁_li : LinearIndependent F H₁.row := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hpi := congrFun hc (p₁ i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
        at hpi
      rw [Finset.sum_eq_single i] at hpi
      · simpa [hp₁ i i] using hpi
      · intro k _ hki; simp [hp₁ k i, hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hH₂_li : LinearIndependent F H₂.row := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hpi := congrFun hc (p₂ (finCongr hdim.symm i))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
        at hpi
      rw [Finset.sum_eq_single i] at hpi
      · have h1 : H₂ i (p₂ (finCongr hdim.symm i)) = 1 := by
          change H₂' (finCongr hdim.symm i) (p₂ (finCongr hdim.symm i)) = 1
          rw [hp₂]; simp
        rw [h1, mul_one] at hpi
        exact hpi
      · intro k _ hki
        have h0 : H₂ k (p₂ (finCongr hdim.symm i)) = 0 := by
          change H₂' (finCongr hdim.symm k) (p₂ (finCongr hdim.symm i)) = 0
          rw [hp₂]; simp [hki]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hex_U : ∀ U : T, ∃ (M : GL (Fin r) F) (π : Equiv.Perm ι) (c : ℂ),
        ‖c‖ = 1 ∧ (M, π) ∈ validUPPairs H₁ H₂ ∧
        IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (Φ π) ∧
        ∀ ψ : QuditSpace F (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim),
          Φ π (B.encode ψ : QuditSpace F (ι ⊕ ι)) =
            c • (B.encode (U.1 ψ) : QuditSpace F (ι ⊕ ι)) := by
      intro U
      obtain ⟨π, hlog, c, hc, hact⟩ := himpl U.1 U.2
      have hiso' : IsLinearCodePermIso H₂.generatedBy H₁.generatedBy π := by
        rw [hH₁_eq, hH₂_eq]; exact hiso π hlog
      obtain ⟨M, hM⟩ := (isMatrixPermIso_iff_generatedBy hH₂_li hH₁_li π).mpr hiso'
      exact ⟨M, π, c, hc, hM, hlog, hact⟩
    choose Mof πof cof hcof hpair hlogof hact using hex_U
    let f : T → validUMatrices H₁ H₂ := fun U ↦ ⟨Mof U, ⟨(Mof U, πof U), hpair U, rfl⟩⟩
    have hf_inj : Function.Injective f := by
      intro U₁ U₂ heq
      by_contra hne
      have hMeq : Mof U₁ = Mof U₂ := congrArg Subtype.val heq
      have hpair₂ : (Mof U₁, πof U₂) ∈ validUPPairs H₁ H₂ := hMeq ▸ hpair U₂
      have hcoset : (πof U₁)⁻¹ * πof U₂ ∈ colSymGroup H₁ :=
        (mem_validUPPairs_same_U_iff_colSymGroup (hpair U₁) (πof U₂)).mp hpair₂
      have hid₁ := hid_col hH₁_pc hcoset
      have hid₂ : IsUnitaryLogicalIdentity (cssCodespace Q₂)
          (permUnitary F (1 : Equiv.Perm ι)) := by
        rw [permUnitary_one]; intro _ _; rfl
      have hΦ_eq : ∀ ψ : QuditSpace F (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim),
          Φ (πof U₂) (B.encode ψ : QuditSpace F (ι ⊕ ι)) =
            Φ (πof U₁) (B.encode ψ : QuditSpace F (ι ⊕ ι)) := by
        intro ψ
        have hcomp : πof U₂ = 1 * πof U₁ * ((πof U₁)⁻¹ * πof U₂) := by simp
        rw [hcomp]
        exact global_perm_invariant_of_conj Q₁ Q₂ Φ hconj (hlogof U₁) hid₁ hid₂
          (B.encode ψ) (B.encode ψ).2
      have hne_val : U₁.1 ≠ U₂.1 := fun h ↦ hne (Subtype.ext h)
      have hc10 : cof U₁ ≠ 0 := by
        intro hz; have h := hcof U₁; rw [hz, norm_zero] at h; norm_num at h
      let μ : ℂ := (cof U₁)⁻¹ * cof U₂
      have hμ : ‖μ‖ = 1 := by
        rw [norm_mul, norm_inv, hcof U₁, hcof U₂, inv_one, mul_one]
      apply hnoncol U₁.1 U₁.2 U₂.1 U₂.2 hne_val μ hμ
      apply LinearIsometryEquiv.ext; intro ψ
      rw [smulUnitary_apply]
      have h1 := hact U₁ ψ
      have h2 := hact U₂ ψ
      rw [hΦ_eq ψ] at h2
      have h3 : cof U₁ • (B.encode (U₁.1 ψ) : QuditSpace F (ι ⊕ ι)) =
          cof U₂ • (B.encode (U₂.1 ψ) : QuditSpace F (ι ⊕ ι)) := h1.symm.trans h2
      have h4 := congrArg ((cof U₁)⁻¹ • ·) h3
      simp only [smul_smul, inv_mul_cancel₀ hc10, one_smul] at h4
      have h5 : B.encode (U₁.1 ψ) = B.encode (μ • U₂.1 ψ) := by
        apply Subtype.ext; simpa [μ] using h4
      exact B.encode.injective h5
    have hle1 : Nat.card {U // U ∈ T} ≤ Nat.card (validUMatrices H₁ H₂) :=
      Nat.card_le_card_of_injective f hf_inj
    have hle2 : Nat.card (validUMatrices H₁ H₂) ≤
        (Fintype.card ι).factorial / (Fintype.card ι - r).factorial :=
      card_validUMatrices_le_factorial_div (H₁ := H₁) hH₂_li
    have hdim_eq : Fintype.card ι - r = Module.finrank F C₁ := by
      have hdu := Submodule.finrank_add_finrank_euclideanDual S₁
      rw [hSC] at hdu
      change Fintype.card ι - Module.finrank F S₁ = Module.finrank F C₁
      omega
    rw [hdim_eq] at hle2
    have hTcard : Nat.card {U // U ∈ T} = T.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hTcard] at hle1
    exact le_trans hle1 hle2
  have hbx := hside Q₁.xStabilizer Q₁.xCode S₂X Q₁.euclideanDual_xStabilizer hdimX hisoX
    (fun {_} hH {_} hσ ↦ permUnitary_logicalIdentity_of_mem_colSymGroup_xCode Q₁ hd₁ hH hσ)
  have hbz := hside Q₁.zStabilizer Q₁.zCode S₂Z Q₁.euclideanDual_zStabilizer hdimZ hisoZ
    (fun {_} hH {_} hσ ↦ permUnitary_logicalIdentity_of_mem_colSymGroup_zCode Q₁ hd₁ hH hσ)
  rcases le_total (Module.finrank F Q₁.xCode) (Module.finrank F Q₁.zCode) with hxz | hzx
  · rw [max_eq_right hxz]; exact hbz
  · rw [max_eq_left hzx]; exact hbx

omit [DecidableEq F] [DecidableEq ι] in
/-- Transport an operator on `Fin k ⊕ Fin k` across `twoBlockLogicalEquiv Q₁ Q₂` when
`Q₁.logicalDim = k` and `Q₂.logicalDim = k`. -/
noncomputable def reindexLogicalUnitary {k : ℕ}
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (hk₁ : Q₁.logicalDim = k) (hk₂ : Q₂.logicalDim = k)
    (U : UnitaryOp F (Fin k ⊕ Fin k)) :
    UnitaryOp F (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim) :=
  let e : Fin k ⊕ Fin k ≃ Fin (twoBlockCSSCode Q₁ Q₂).logicalDim :=
    (Equiv.sumCongr (finCongr hk₁.symm) (finCongr hk₂.symm)).trans (twoBlockLogicalEquiv Q₁ Q₂)
  let eqv : QuditSpace F (Fin k ⊕ Fin k) ≃ₗᵢ[ℂ]
      QuditSpace F (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl F))
  (eqv.symm.trans U).trans eqv

omit [DecidableEq F] [DecidableEq ι] in
theorem reindexLogicalUnitary_nonCollinear {k : ℕ}
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (hk₁ : Q₁.logicalDim = k) (hk₂ : Q₂.logicalDim = k)
    {U V : UnitaryOp F (Fin k ⊕ Fin k)}
    (hnc : ∀ (c : ℂ) (hc : ‖c‖ = 1), U ≠ smulUnitary c hc V)
    (c : ℂ) (hc : ‖c‖ = 1) :
    reindexLogicalUnitary Q₁ Q₂ hk₁ hk₂ U ≠
      smulUnitary c hc (reindexLogicalUnitary Q₁ Q₂ hk₁ hk₂ V) := by
  intro heq
  apply hnc c hc
  let e : Fin k ⊕ Fin k ≃ Fin (twoBlockCSSCode Q₁ Q₂).logicalDim :=
    (Equiv.sumCongr (finCongr hk₁.symm) (finCongr hk₂.symm)).trans (twoBlockLogicalEquiv Q₁ Q₂)
  let eqv : QuditSpace F (Fin k ⊕ Fin k) ≃ₗᵢ[ℂ]
      QuditSpace F (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl F))
  apply LinearIsometryEquiv.ext; intro ψ
  have h := congrArg (fun (W : UnitaryOp F (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim)) ↦
    eqv.symm (W (eqv ψ))) heq
  rw [smulUnitary_apply, map_smul] at h
  have hU : reindexLogicalUnitary Q₁ Q₂ hk₁ hk₂ U = (eqv.symm.trans U).trans eqv := rfl
  have hV : reindexLogicalUnitary Q₁ Q₂ hk₁ hk₂ V = (eqv.symm.trans V).trans eqv := rfl
  rw [hU, hV] at h
  simpa using h

omit [DecidableEq F] in
/-- Distinct logical `globalCNOT F σ` matchings on `Fin k ⊕ Fin k` are pairwise non-collinear. -/
theorem globalCNOT_nonCollinear {k : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin k)} (hne : σ₁ ≠ σ₂)
    (c : ℂ) (hc : ‖c‖ = 1) :
    globalCNOT F σ₁ ≠ smulUnitary c hc (globalCNOT F σ₂) := by
  classical
  intro heq
  have hex : ∃ i : Fin k, σ₁ i ≠ σ₂ i := by
    by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  let x : Fin k ⊕ Fin k → F := Sum.elim (Pi.single i (1 : F)) 0
  let y : Fin k ⊕ Fin k → F := Sum.elim (Pi.single i (1 : F)) (Pi.single (σ₁ i) (1 : F))
  have hval := congrArg (fun (U : UnitaryOp F (Fin k ⊕ Fin k)) ↦
    (U (EuclideanSpace.single x (1 : ℂ))).ofLp y) heq
  simp only [globalCNOT_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul] at hval
  have h1 : Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (σ₁.symm j))) = x := by
    ext z; cases z with
    | inl j => rfl
    | inr j =>
      simp only [Sum.elim_inr, y, x, Pi.single_apply, Pi.zero_apply]
      by_cases hj : j = σ₁ i
      · subst hj; simp
      · have hne' : σ₁.symm j ≠ i := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
        simp [hj, hne']
  have h2 : Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (σ₂.symm j))) ≠ x := by
    intro h
    have hat := congrFun h (Sum.inr (σ₁ i))
    simp only [Sum.elim_inr, Sum.elim_inl, y, x, Pi.single_apply, ↓reduceIte, Pi.zero_apply] at hat
    have hne' : σ₂.symm (σ₁ i) ≠ i := fun h' ↦ hi (by simpa using congrArg σ₂ h')
    simp only [hne', ↓reduceIte, sub_zero] at hat
    exact one_ne_zero hat
  have he1 : (EuclideanSpace.single x (1 : ℂ)).ofLp
      (Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (σ₁.symm j)))) = 1 := by
    rw [h1]; simp [EuclideanSpace.single]
  have he2 : (EuclideanSpace.single x (1 : ℂ)).ofLp
      (Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (σ₂.symm j)))) = 0 := by
    rw [EuclideanSpace.single]
    exact @Pi.single_eq_of_ne (Fin k ⊕ Fin k → F) (fun _ ↦ ℂ) _ _ x _ h2 1
  rw [he1, he2, mul_zero] at hval
  exact one_ne_zero hval

omit [DecidableEq F] in
/-- Distinct logical `globalCZ F σ` matchings on `Fin k ⊕ Fin k` are pairwise non-collinear. -/
theorem globalCZ_nonCollinear {k : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin k)} (hne : σ₁ ≠ σ₂)
    (c : ℂ) (hc : ‖c‖ = 1) :
    globalCZ F σ₁ ≠ smulUnitary c hc (globalCZ F σ₂) := by
  classical
  intro heq
  let χ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hprim : ∃ α : F, χ α ≠ 1 := by
    have hp := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
    have hne1 : χ.mulShift (1 : F) ≠ 1 := hp one_ne_zero
    by_contra hall; push Not at hall
    apply hne1; ext t; simpa using hall t
  obtain ⟨α, hα⟩ := hprim
  have hc1 : c = 1 := by
    have h0 := congrArg (fun (U : UnitaryOp F (Fin k ⊕ Fin k)) ↦
      (U (EuclideanSpace.single (0 : Fin k ⊕ Fin k → F) (1 : ℂ))).ofLp 0) heq
    have hsingle0 : (EuclideanSpace.single (0 : Fin k ⊕ Fin k → F) (1 : ℂ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    simp only [globalCZ_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, AddChar.map_zero_eq_one,
      hsingle0, mul_one] at h0
    exact h0.symm
  subst hc1
  have hex : ∃ i : Fin k, σ₁ i ≠ σ₂ i := by
    by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  let y : Fin k ⊕ Fin k → F := Sum.elim (Pi.single i α) (Pi.single (σ₁ i) (1 : F))
  have hval := congrArg (fun (U : UnitaryOp F (Fin k ⊕ Fin k)) ↦
    (U (EuclideanSpace.single y (1 : ℂ))).ofLp y) heq
  have hsingley : (EuclideanSpace.single y (1 : ℂ)).ofLp y = 1 := by
    simp [EuclideanSpace.single]
  simp only [globalCZ_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
    hsingley, mul_one] at hval
  have hs1 : ∑ j : Fin k, y (Sum.inl j) * y (Sum.inr (σ₁ j)) = α := by
    rw [Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hji; simp [y, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hs2 : ∑ j : Fin k, y (Sum.inl j) * y (Sum.inr (σ₂ j)) = 0 := by
    rw [Finset.sum_eq_single i]
    · simp [y, hi.symm]
    · intro j _ hji; simp [y, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hs1, hs2, χ.map_zero_eq_one] at hval
  exact hα hval

/-- **Proposition `prop:no-global-cnot` (arbitrary finite field `F`, repaired with equal stabilizer
dimensions and uniform rate gap `ε > 0`)** (`main.tex:1023-1042`):
On any two families of qudit CSS codes `Q₁ n, Q₂ n` of length `n`, equal logical dimension `k`,
equal stabilizer dimensions `dim (Q₁ n).xStabilizer = dim (Q₂ n).xStabilizer` (automatic whenever
`Q₁ n = Q₂ n`), minimum distance `≥ 3`, and asymptotic rate `codeRate (Q₁ n) ≥ 1/3 + ε` (`ε > 0`),
for all sufficiently large `n` and any logical basis `B`, depth-one global `CNOT(π)` circuits
cannot implement all `k!` bijective parallel logical `CNOT` matchings between the two blocks. -/
theorem not_globalCNOT_parallelAddressable_of_rate_gt_one_third
    {mX₁ mZ₁ mX₂ mZ₂ : ℕ → Type*}
    [∀ n, Fintype (mX₁ n)] [∀ n, Fintype (mZ₁ n)]
    [∀ n, Fintype (mX₂ n)] [∀ n, Fintype (mZ₂ n)]
    (Q₁ : ∀ n : ℕ, CSSCode F (mX₁ n) (mZ₁ n) (Fin n))
    (Q₂ : ∀ n : ℕ, CSSCode F (mX₂ n) (mZ₂ n) (Fin n))
    {ε : ℝ} (hε : 0 < ε) (n₁ : ℕ)
    (hd₁ : ∀ n ≥ n₁, 3 ≤ (Q₁ n).minDistance)
    (hk : ∀ n ≥ n₁, (Q₁ n).logicalDim = (Q₂ n).logicalDim)
    (hdimX : ∀ n ≥ n₁,
      Module.finrank F (Q₁ n).xStabilizer = Module.finrank F (Q₂ n).xStabilizer)
    (hrate : ∀ n ≥ n₁, (1 / 3 : ℝ) + ε ≤ codeRate (Q₁ n)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (twoBlockCSSCode (Q₁ n) (Q₂ n)),
      ¬ (∀ (hn₁ : n₁ ≤ n) (σ : Equiv.Perm (Fin (Q₁ n).logicalDim)),
          ∃ π : Equiv.Perm (Fin n),
            HasLogicalActionUpToPhase B (globalCNOT F π)
              (reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn₁).symm
                (globalCNOT F σ))) := by
  classical
  let a : ℕ → ℕ := fun n ↦ (Q₁ n).logicalDim
  let b : ℕ → ℕ := fun n ↦
    max (Module.finrank F (Q₁ n).xCode) (Module.finrank F (Q₁ n).zCode)
  have hb_le : ∀ n ≥ n₁, b n ≤ n := by
    intro n _
    dsimp [b]
    refine max_le ?_ ?_
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q₁ n).xCode
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q₁ n).zCode
  have hrate_ab : ∀ n ≥ max n₁ 1,
      (1 : ℝ) + (3 / 2 : ℝ) * ε ≤ (a n : ℝ) / (n : ℝ) + (b n : ℝ) / (n : ℝ) := by
    intro n hn
    have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    have : Nonempty (Fin n) := ⟨⟨0, le_trans (le_max_right _ _) hn⟩⟩
    have hsum := css_codeRate_eq_add_sub_one (Q₁ n)
    have hr := hrate n hn1
    have hmin_le : min (classicalCodeRate (Q₁ n).xCode) (classicalCodeRate (Q₁ n).zCode) ≤
        max (classicalCodeRate (Q₁ n).xCode) (classicalCodeRate (Q₁ n).zCode) := min_le_max
    have hcr : codeRate (Q₁ n) = (a n : ℝ) / (n : ℝ) := by simp [codeRate_eq_div, a]
    have hmax : max (classicalCodeRate (Q₁ n).xCode) (classicalCodeRate (Q₁ n).zCode) =
        (b n : ℝ) / (n : ℝ) := by
      simp only [classicalCodeRate_eq_div, Fintype.card_fin, b]
      rw [max_div_div_right (le_of_lt hn_pos), Nat.cast_max]
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_factorial_div_lt_factorial (by linarith : 0 < (3 / 2 : ℝ) * ε)
    (max n₁ 1) (fun n hn ↦ hb_le n (le_trans (le_max_left _ _) hn)) hrate_ab
  refine ⟨max n₀ n₁, fun n hn B hall ↦ ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : n₁ ≤ n := le_trans (le_max_right _ _) hn
  have hdimZ : Module.finrank F (Q₂ n).zStabilizer = Module.finrank F (Q₁ n).zStabilizer := by
    have h1 := Submodule.finrank_add_finrank_euclideanDual (Q₁ n).zStabilizer
    have h2 := Submodule.finrank_add_finrank_euclideanDual (Q₂ n).zStabilizer
    rw [(Q₁ n).euclideanDual_zStabilizer] at h1
    rw [(Q₂ n).euclideanDual_zStabilizer] at h2
    have hle1 : Module.finrank F (Q₁ n).xStabilizer ≤ Module.finrank F (Q₁ n).zCode :=
      Submodule.finrank_mono (Q₁ n).xStabilizer_le_zCode
    have hle2 : Module.finrank F (Q₂ n).xStabilizer ≤ Module.finrank F (Q₂ n).zCode :=
      Submodule.finrank_mono (Q₂ n).xStabilizer_le_zCode
    have hkx := hk n hn1
    have hx := hdimX n hn1
    change Module.finrank F (Q₁ n).zCode - Module.finrank F (Q₁ n).xStabilizer =
      Module.finrank F (Q₂ n).zCode - Module.finrank F (Q₂ n).xStabilizer at hkx
    omega
  let T : Finset (UnitaryOp F (Fin (twoBlockCSSCode (Q₁ n) (Q₂ n)).logicalDim)) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin (Q₁ n).logicalDim) ↦
      reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn1).symm (globalCNOT F σ))
  have hcardT : T.card = (Q₁ n).logicalDim.factorial := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro σ₁ σ₂ heq
      by_contra hne
      have h1 : smulUnitary (1 : ℂ) norm_one
          (reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn1).symm (globalCNOT F σ₂)) =
          reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn1).symm (globalCNOT F σ₂) := by
        ext ψ y; simp
      exact reindexLogicalUnitary_nonCollinear (Q₁ n) (Q₂ n) rfl (hk n hn1).symm
        (globalCNOT_nonCollinear hne) 1 norm_one (heq.trans h1.symm)
  have hnoncol : ∀ U ∈ T, ∀ V ∈ T, U ≠ V → ∀ (c : ℂ) (hc : ‖c‖ = 1), U ≠ smulUnitary c hc V := by
    intro U hU V hV hne c hc
    obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp hV
    exact reindexLogicalUnitary_nonCollinear (Q₁ n) (Q₂ n) rfl (hk n hn1).symm
      (globalCNOT_nonCollinear (fun h ↦ hne (congrArg
        (fun σ ↦ reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn1).symm (globalCNOT F σ)) h)))
      c hc
  have himpl : ∀ U ∈ T, ∃ π : Equiv.Perm (Fin n),
      HasLogicalActionUpToPhase B (globalCNOT F π) U := by
    intro U hU
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hU
    exact hall hn1 σ
  have hisoX : ∀ π : Equiv.Perm (Fin n),
      IsLogicalOp (cssCodespace (twoBlockCSSCode (Q₁ n) (Q₂ n))) (globalCNOT F π) →
      IsLinearCodePermIso (Q₂ n).xStabilizer (Q₁ n).xStabilizer π := by
    intro π hlog
    have hsub := ((isLogicalOp_globalCNOT_iff (Q₁ n) (Q₂ n) π).mp hlog).1
    exact isLinearCodePermIso_iff_inv.mpr
      (isLinearCodePermIso_of_subset_and_finrank (hdimX n hn1) hsub)
  have hisoZ : ∀ π : Equiv.Perm (Fin n),
      IsLogicalOp (cssCodespace (twoBlockCSSCode (Q₁ n) (Q₂ n))) (globalCNOT F π) →
      IsLinearCodePermIso (Q₂ n).zStabilizer (Q₁ n).zStabilizer π := by
    intro π hlog
    have hsub := ((isLogicalOp_globalCNOT_iff (Q₁ n) (Q₂ n) π).mp hlog).2
    exact isLinearCodePermIso_of_subset_and_finrank hdimZ hsub
  have hle := card_nonCollinear_global_le (Q₁ n) (Q₂ n) (hd₁ n hn1) (globalCNOT F)
    conjUnitary_perm_globalCNOT (Q₂ n).xStabilizer (Q₂ n).zStabilizer
    (hdimX n hn1).symm hdimZ hisoX hisoZ B T hnoncol himpl
  rw [hcardT, Fintype.card_fin] at hle
  exact not_lt_of_ge hle (hn₀ n hn0)

/-- **Proposition `prop:no-global-CZ` (arbitrary finite field `F`, covering qudit Remark
`main.tex:1061-1072`, repaired under balanced stabilizer dimensions)** (`main.tex:1046-1059`):
On any two families of qudit CSS codes `Q₁ n, Q₂ n` of length `n`, equal logical dimension `k`,
balanced stabilizer dimensions `dim (Q₁ n).xStabilizer = dim (Q₂ n).zStabilizer` (e.g., self-dual
or balanced X/Z stabilizer codes), minimum distance `≥ 3`, and asymptotic rate
`codeRate (Q₁ n) ≥ 1/3 + ε` (`ε > 0`), for all sufficiently large `n` and any logical basis `B`,
depth-one global `CZ(π)` circuits cannot implement all `k!` bijective parallel logical `CZ`
matchings between the two blocks. -/
theorem not_globalCZ_parallelAddressable_of_rate_gt_one_third
    {mX₁ mZ₁ mX₂ mZ₂ : ℕ → Type*}
    [∀ n, Fintype (mX₁ n)] [∀ n, Fintype (mZ₁ n)]
    [∀ n, Fintype (mX₂ n)] [∀ n, Fintype (mZ₂ n)]
    (Q₁ : ∀ n : ℕ, CSSCode F (mX₁ n) (mZ₁ n) (Fin n))
    (Q₂ : ∀ n : ℕ, CSSCode F (mX₂ n) (mZ₂ n) (Fin n))
    {ε : ℝ} (hε : 0 < ε) (n₁ : ℕ)
    (hd₁ : ∀ n ≥ n₁, 3 ≤ (Q₁ n).minDistance)
    (hk : ∀ n ≥ n₁, (Q₁ n).logicalDim = (Q₂ n).logicalDim)
    (hbal : ∀ n ≥ n₁,
      Module.finrank F (Q₁ n).xStabilizer = Module.finrank F (Q₂ n).zStabilizer)
    (hrate : ∀ n ≥ n₁, (1 / 3 : ℝ) + ε ≤ codeRate (Q₁ n)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (twoBlockCSSCode (Q₁ n) (Q₂ n)),
      ¬ (∀ (hn₁ : n₁ ≤ n) (σ : Equiv.Perm (Fin (Q₁ n).logicalDim)),
          ∃ π : Equiv.Perm (Fin n),
            HasLogicalActionUpToPhase B (globalCZ F π)
              (reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn₁).symm
                (globalCZ F σ))) := by
  classical
  let a : ℕ → ℕ := fun n ↦ (Q₁ n).logicalDim
  let b : ℕ → ℕ := fun n ↦
    max (Module.finrank F (Q₁ n).xCode) (Module.finrank F (Q₁ n).zCode)
  have hb_le : ∀ n ≥ n₁, b n ≤ n := by
    intro n _
    dsimp [b]
    refine max_le ?_ ?_
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q₁ n).xCode
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q₁ n).zCode
  have hrate_ab : ∀ n ≥ max n₁ 1,
      (1 : ℝ) + (3 / 2 : ℝ) * ε ≤ (a n : ℝ) / (n : ℝ) + (b n : ℝ) / (n : ℝ) := by
    intro n hn
    have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    have : Nonempty (Fin n) := ⟨⟨0, le_trans (le_max_right _ _) hn⟩⟩
    have hsum := css_codeRate_eq_add_sub_one (Q₁ n)
    have hr := hrate n hn1
    have hmin_le : min (classicalCodeRate (Q₁ n).xCode) (classicalCodeRate (Q₁ n).zCode) ≤
        max (classicalCodeRate (Q₁ n).xCode) (classicalCodeRate (Q₁ n).zCode) := min_le_max
    have hcr : codeRate (Q₁ n) = (a n : ℝ) / (n : ℝ) := by simp [codeRate_eq_div, a]
    have hmax : max (classicalCodeRate (Q₁ n).xCode) (classicalCodeRate (Q₁ n).zCode) =
        (b n : ℝ) / (n : ℝ) := by
      simp only [classicalCodeRate_eq_div, Fintype.card_fin, b]
      rw [max_div_div_right (le_of_lt hn_pos), Nat.cast_max]
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_factorial_div_lt_factorial (by linarith : 0 < (3 / 2 : ℝ) * ε)
    (max n₁ 1) (fun n hn ↦ hb_le n (le_trans (le_max_left _ _) hn)) hrate_ab
  refine ⟨max n₀ n₁, fun n hn B hall ↦ ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : n₁ ≤ n := le_trans (le_max_right _ _) hn
  have hbal2 : Module.finrank F (Q₂ n).xStabilizer = Module.finrank F (Q₁ n).zStabilizer := by
    have h1 := Submodule.finrank_add_finrank_euclideanDual (Q₁ n).zStabilizer
    have h2 := Submodule.finrank_add_finrank_euclideanDual (Q₂ n).zStabilizer
    rw [(Q₁ n).euclideanDual_zStabilizer] at h1
    rw [(Q₂ n).euclideanDual_zStabilizer] at h2
    have hle1 : Module.finrank F (Q₁ n).xStabilizer ≤ Module.finrank F (Q₁ n).zCode :=
      Submodule.finrank_mono (Q₁ n).xStabilizer_le_zCode
    have hle2 : Module.finrank F (Q₂ n).xStabilizer ≤ Module.finrank F (Q₂ n).zCode :=
      Submodule.finrank_mono (Q₂ n).xStabilizer_le_zCode
    have hkx := hk n hn1
    have hbx := hbal n hn1
    change Module.finrank F (Q₁ n).zCode - Module.finrank F (Q₁ n).xStabilizer =
      Module.finrank F (Q₂ n).zCode - Module.finrank F (Q₂ n).xStabilizer at hkx
    omega
  let T : Finset (UnitaryOp F (Fin (twoBlockCSSCode (Q₁ n) (Q₂ n)).logicalDim)) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin (Q₁ n).logicalDim) ↦
      reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn1).symm (globalCZ F σ))
  have hcardT : T.card = (Q₁ n).logicalDim.factorial := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro σ₁ σ₂ heq
      by_contra hne
      have h1 : smulUnitary (1 : ℂ) norm_one
          (reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn1).symm (globalCZ F σ₂)) =
          reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn1).symm (globalCZ F σ₂) := by
        ext ψ y; simp
      exact reindexLogicalUnitary_nonCollinear (Q₁ n) (Q₂ n) rfl (hk n hn1).symm
        (globalCZ_nonCollinear hne) 1 norm_one (heq.trans h1.symm)
  have hnoncol : ∀ U ∈ T, ∀ V ∈ T, U ≠ V → ∀ (c : ℂ) (hc : ‖c‖ = 1), U ≠ smulUnitary c hc V := by
    intro U hU V hV hne c hc
    obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp hV
    exact reindexLogicalUnitary_nonCollinear (Q₁ n) (Q₂ n) rfl (hk n hn1).symm
      (globalCZ_nonCollinear (fun h ↦ hne (congrArg
        (fun σ ↦ reindexLogicalUnitary (Q₁ n) (Q₂ n) rfl (hk n hn1).symm (globalCZ F σ)) h)))
      c hc
  have himpl : ∀ U ∈ T, ∃ π : Equiv.Perm (Fin n), HasLogicalActionUpToPhase B (globalCZ F π) U := by
    intro U hU
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hU
    exact hall hn1 σ
  have hisoX : ∀ π : Equiv.Perm (Fin n),
      IsLogicalOp (cssCodespace (twoBlockCSSCode (Q₁ n) (Q₂ n))) (globalCZ F π) →
      IsLinearCodePermIso (Q₂ n).zStabilizer (Q₁ n).xStabilizer π := by
    intro π hlog
    have hsub := ((isLogicalOp_globalCZ_iff (Q₁ n) (Q₂ n) π).mp hlog).1
    exact isLinearCodePermIso_iff_inv.mpr
      (isLinearCodePermIso_of_subset_and_finrank (hbal n hn1) hsub)
  have hisoZ : ∀ π : Equiv.Perm (Fin n),
      IsLogicalOp (cssCodespace (twoBlockCSSCode (Q₁ n) (Q₂ n))) (globalCZ F π) →
      IsLinearCodePermIso (Q₂ n).xStabilizer (Q₁ n).zStabilizer π := by
    intro π hlog
    have hsub := ((isLogicalOp_globalCZ_iff (Q₁ n) (Q₂ n) π).mp hlog).2
    exact isLinearCodePermIso_of_subset_and_finrank hbal2 hsub
  have hle := card_nonCollinear_global_le (Q₁ n) (Q₂ n) (hd₁ n hn1) (globalCZ F)
    conjUnitary_perm_globalCZ (Q₂ n).zStabilizer (Q₂ n).xStabilizer
    (hbal n hn1).symm hbal2 hisoX hisoZ B T hnoncol himpl
  rw [hcardT, Fintype.card_fin] at hle
  exact not_lt_of_ge hle (hn₀ n hn0)

end GlobalNoGo

/-! ### 6. Direct `IsParallelAddressable` specializations for binary `gateCNOT` and `gateCZ` -/

section BinaryParallelAddressable

private def crossPairEmb {k K : ℕ} (e : Fin k ⊕ Fin k ≃ Fin K)
    (σ : Equiv.Perm (Fin k)) (i : Fin k) : Fin 2 ↪ Fin K where
  toFun a := if a = 0 then e (Sum.inl i) else e (Sum.inr (σ i))
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma crossPairEmb_zero {k K : ℕ} (e : Fin k ⊕ Fin k ≃ Fin K)
    (σ : Equiv.Perm (Fin k)) (i : Fin k) : crossPairEmb e σ i 0 = e (Sum.inl i) := rfl

private lemma crossPairEmb_one {k K : ℕ} (e : Fin k ⊕ Fin k ≃ Fin K)
    (σ : Equiv.Perm (Fin k)) (i : Fin k) : crossPairEmb e σ i 1 = e (Sum.inr (σ i)) := rfl

private lemma pairwiseDisjoint_crossPairEmb {k K : ℕ} (e : Fin k ⊕ Fin k ≃ Fin K)
    (σ : Equiv.Perm (Fin k)) (s : Finset (Fin k)) :
    PairwiseDisjointTuples (s.image (crossPairEmb e σ)) := by
  intro t₁ ht₁ t₂ ht₂ hne
  obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ht₁
  obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp ht₂
  have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg (crossPairEmb e σ) h)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨a₁, _, ha₁⟩ := Finset.mem_image.mp hx₁
  obtain ⟨a₂, _, ha₂⟩ := Finset.mem_image.mp hx₂
  have heq : crossPairEmb e σ i₁ a₁ = crossPairEmb e σ i₂ a₂ := ha₁.trans ha₂.symm
  fin_cases a₁ <;> fin_cases a₂
  · change e (Sum.inl i₁) = e (Sum.inl i₂) at heq; exact hi (Sum.inl.inj (e.injective heq))
  · change e (Sum.inl i₁) = e (Sum.inr (σ i₂)) at heq; cases e.injective heq
  · change e (Sum.inr (σ i₁)) = e (Sum.inl i₂) at heq; cases e.injective heq
  · change e (Sum.inr (σ i₁)) = e (Sum.inr (σ i₂)) at heq
    exact hi (σ.injective (Sum.inr.inj (e.injective heq)))

private lemma crossPairEmb_injective {k K : ℕ} (e : Fin k ⊕ Fin k ≃ Fin K)
    (σ : Equiv.Perm (Fin k)) : Function.Injective (crossPairEmb e σ) := by
  intro i₁ i₂ h
  have h0 : crossPairEmb e σ i₁ 0 = crossPairEmb e σ i₂ 0 := congrArg (fun t ↦ t 0) h
  rw [crossPairEmb_zero, crossPairEmb_zero] at h0
  exact Sum.inl.inj (e.injective h0)

private lemma placeUnitary_gateCNOT_apply {K : ℕ} (t : Fin 2 ↪ Fin K)
    (ψ : QuditSpace (ZMod 2) (Fin K)) (y : Fin K → ZMod 2) :
    (placeUnitary t gateCNOT ψ).ofLp y =
      ψ.ofLp (Function.update y (t 1) (y (t 1) + y (t 0))) := by
  classical
  rw [placeUnitary_apply_sum]
  let a₀ : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then y (t 0) else y (t 1) + y (t 0)
  rw [Finset.sum_eq_single a₀]
  · simp only [gateCNOT_apply, Function.comp_apply]
    have h1 : (EuclideanSpace.single a₀ (1 : ℂ)).ofLp
        (fun i ↦ if i = 0 then y (t 0) else y (t 1) + y (t 0)) = 1 := by
      simp [a₀, EuclideanSpace.single]
    rw [h1, one_mul]
    refine congrArg ψ.ofLp ?_
    ext j
    by_cases h0 : j = t 0
    · subst h0
      have h01 : t 0 ≠ t 1 := fun h ↦ absurd (t.injective h) (by decide)
      rw [mergeTuple_apply_emb, Function.update_of_ne h01]
      simp [a₀]
    · by_cases h1' : j = t 1
      · subst h1'
        rw [mergeTuple_apply_emb, Function.update_self]
        simp [a₀]
      · have hnot : j ∉ Finset.univ.image t := by
          intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
          fin_cases i
          · exact h0 hi.symm
          · exact h1' hi.symm
        rw [mergeTuple_apply_not_mem _ _ _ hnot, Function.update_of_ne h1']
  · intro a _ hne
    simp only [gateCNOT_apply, Function.comp_apply]
    have hne' : (fun i : Fin 2 ↦ if i = 0 then y (t 0) else y (t 1) + y (t 0)) ≠ a :=
      fun h ↦ hne h.symm
    have h0 : (EuclideanSpace.single a (1 : ℂ)).ofLp
        (fun i ↦ if i = 0 then y (t 0) else y (t 1) + y (t 0)) = 0 := by
      rw [EuclideanSpace.single]
      exact @Pi.single_eq_of_ne (Fin 2 → ZMod 2) (fun _ ↦ ℂ) _ _ a _ hne' 1
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma placeUnitary_gateCZ_apply {K : ℕ} (t : Fin 2 ↪ Fin K)
    (ψ : QuditSpace (ZMod 2) (Fin K)) (y : Fin K → ZMod 2) :
    (placeUnitary t gateCZ ψ).ofLp y =
      (if y (t 0) = 1 ∧ y (t 1) = 1 then (-1 : ℂ) else 1) * ψ.ofLp y := by
  classical
  rw [placeUnitary_apply_sum]
  rw [Finset.sum_eq_single (y ∘ t)]
  · simp only [gateCZ_apply, Function.comp_apply]
    have h1 : (EuclideanSpace.single (y ∘ t) (1 : ℂ)).ofLp (y ∘ t) = 1 := by
      simp [EuclideanSpace.single]
    rw [h1, mul_one]
    congr 1
    refine congrArg ψ.ofLp ?_
    ext j
    by_cases hmem : j ∈ Finset.univ.image t
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      rw [mergeTuple_apply_emb]; rfl
    · rw [mergeTuple_apply_not_mem _ _ _ hmem]
  · intro a _ hne
    simp only [gateCZ_apply]
    have h0 : (EuclideanSpace.single a (1 : ℂ)).ofLp (y ∘ t) = 0 := by
      rw [EuclideanSpace.single]
      exact @Pi.single_eq_of_ne (Fin 2 → ZMod 2) (fun _ ↦ ℂ) _ _ a _ (Ne.symm hne) 1
    rw [h0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma placeDisjointTuples_crossPair_gateCNOT_eq {mX₁ mZ₁ mX₂ mZ₂ ι : Type*}
    [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂] [Fintype ι]
    {k : ℕ} (Q₁ : CSSCode (ZMod 2) mX₁ mZ₁ ι) (Q₂ : CSSCode (ZMod 2) mX₂ mZ₂ ι)
    (hk₁ : Q₁.logicalDim = k) (hk₂ : Q₂.logicalDim = k) (σ : Equiv.Perm (Fin k)) :
    let e : Fin k ⊕ Fin k ≃ Fin (twoBlockCSSCode Q₁ Q₂).logicalDim :=
      (Equiv.sumCongr (finCongr hk₁.symm) (finCongr hk₂.symm)).trans (twoBlockLogicalEquiv Q₁ Q₂)
    placeDisjointTuples (Finset.univ.image (crossPairEmb e σ)) gateCNOT =
      reindexLogicalUnitary Q₁ Q₂ hk₁ hk₂ (globalCNOT (ZMod 2) σ) := by
  intro e
  have hsub : ∀ (s : Finset (Fin k)) (ψ : QuditSpace (ZMod 2)
      (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim))
      (y : Fin (twoBlockCSSCode Q₁ Q₂).logicalDim → ZMod 2),
      (placeDisjointTuples (s.image (crossPairEmb e σ)) gateCNOT ψ).ofLp y =
        ψ.ofLp (fun j ↦ match e.symm j with
          | Sum.inl _ => y j
          | Sum.inr b => if σ.symm b ∈ s then y j + y (e (Sum.inl (σ.symm b))) else y j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ψ y
      simp only [Finset.image_empty, placeDisjointTuples_empty, Finset.notMem_empty, ↓reduceIte]
      change ψ.ofLp y = _
      refine congrArg ψ.ofLp ?_
      ext j; cases e.symm j <;> rfl
    | @insert a s ha ih =>
      intro ψ y
      have hnot : crossPairEmb e σ a ∉ s.image (crossPairEmb e σ) := by
        intro hm
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hm
        exact ha ((crossPairEmb_injective e σ hab) ▸ hb)
      rw [Finset.image_insert,
        placeDisjointTuples_insert hnot
          (by rw [← Finset.image_insert]; exact pairwiseDisjoint_crossPairEmb e σ (insert a s)),
        compUnitary_apply, placeUnitary_gateCNOT_apply, ih]
      refine congrArg ψ.ofLp ?_
      ext j
      cases he : e.symm j with
      | inl i =>
        have hne : j ≠ crossPairEmb e σ a 1 := by
          intro h; rw [h, crossPairEmb_one, Equiv.symm_apply_apply] at he; cases he
        simp [Function.update_of_ne hne]
      | inr b =>
        have hjb : j = e (Sum.inr b) := by rw [← he, Equiv.apply_symm_apply]
        by_cases hba : σ.symm b = a
        · have hj1 : j = crossPairEmb e σ a 1 := by
            rw [crossPairEmb_one, hjb, ← hba, Equiv.apply_symm_apply]
          have h10 : crossPairEmb e σ a 0 = e (Sum.inl a) := crossPairEmb_zero e σ a
          simp [hj1, hba, ha, h10]
        · have hjne : j ≠ crossPairEmb e σ a 1 := by
            intro h
            rw [crossPairEmb_one] at h
            have h2 : b = σ a := Sum.inr.inj (e.injective (hjb.symm.trans h))
            exact hba (by simp [h2])
          have hne_inl : e (Sum.inl (σ.symm b)) ≠ crossPairEmb e σ a 1 := by
            intro h; rw [crossPairEmb_one] at h; cases e.injective h
          simp [hjne, hne_inl, hba]
  ext ψ y
  rw [hsub Finset.univ ψ y]
  let eqv : QuditSpace (ZMod 2) (Fin k ⊕ Fin k) ≃ₗᵢ[ℂ]
      QuditSpace (ZMod 2) (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl (ZMod 2)))
  have hre : reindexLogicalUnitary Q₁ Q₂ hk₁ hk₂ (globalCNOT (ZMod 2) σ) =
      (eqv.symm.trans (globalCNOT (ZMod 2) σ)).trans eqv := rfl
  have heqv_symm : ∀ z : Fin k ⊕ Fin k → ZMod 2, (eqv.symm ψ).ofLp z = ψ.ofLp (z ∘ e.symm) := by
    intro z; simp only [eqv, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply]; exact congrArg ψ.ofLp (by ext x; simp)
  have heqv_apply : ∀ (v : QuditSpace (ZMod 2) (Fin k ⊕ Fin k)),
      (eqv v).ofLp y = v.ofLp (y ∘ e) := by
    intro v; simp only [eqv, LinearIsometryEquiv.piLpCongrLeft_apply]
    exact congrArg v.ofLp (by ext x; simp)
  rw [hre, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, heqv_apply,
    globalCNOT_apply, heqv_symm]
  refine congrArg ψ.ofLp ?_
  ext j
  simp only [Finset.mem_univ, ↓reduceIte, Function.comp_apply]
  cases he : e.symm j with
  | inl i =>
    have hje : e (Sum.inl i) = j := by rw [← he, Equiv.apply_symm_apply]
    simp only [Sum.elim_inl, Function.comp_apply, hje]
  | inr b =>
    have hjb : y (e (Sum.inr b)) = y j := congrArg y (by rw [← he, Equiv.apply_symm_apply])
    have hsub_add : y j - y (e (Sum.inl (σ.symm b))) = y j + y (e (Sum.inl (σ.symm b))) := by
      rcases zmod2_cases (y j) with h1 | h1 <;>
        rcases zmod2_cases (y (e (Sum.inl (σ.symm b)))) with h2 | h2 <;>
        rw [h1, h2] <;> decide
    simp only [Sum.elim_inr, hjb, hsub_add]

private lemma placeDisjointTuples_crossPair_gateCZ_eq {mX₁ mZ₁ mX₂ mZ₂ ι : Type*}
    [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂] [Fintype ι]
    {k : ℕ} (Q₁ : CSSCode (ZMod 2) mX₁ mZ₁ ι) (Q₂ : CSSCode (ZMod 2) mX₂ mZ₂ ι)
    (hk₁ : Q₁.logicalDim = k) (hk₂ : Q₂.logicalDim = k) (σ : Equiv.Perm (Fin k)) :
    let e : Fin k ⊕ Fin k ≃ Fin (twoBlockCSSCode Q₁ Q₂).logicalDim :=
      (Equiv.sumCongr (finCongr hk₁.symm) (finCongr hk₂.symm)).trans (twoBlockLogicalEquiv Q₁ Q₂)
    placeDisjointTuples (Finset.univ.image (crossPairEmb e σ)) gateCZ =
      reindexLogicalUnitary Q₁ Q₂ hk₁ hk₂ (globalCZ (ZMod 2) σ) := by
  intro e
  have hsub : ∀ (s : Finset (Fin k)) (ψ : QuditSpace (ZMod 2)
      (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim))
      (y : Fin (twoBlockCSSCode Q₁ Q₂).logicalDim → ZMod 2),
      (placeDisjointTuples (s.image (crossPairEmb e σ)) gateCZ ψ).ofLp y =
        (∏ i ∈ s,
          (if y (e (Sum.inl i)) = 1 ∧ y (e (Sum.inr (σ i))) = 1 then (-1 : ℂ) else 1)) *
          ψ.ofLp y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ψ y
      simp
    | @insert a s ha ih =>
      intro ψ y
      have hnot : crossPairEmb e σ a ∉ s.image (crossPairEmb e σ) := by
        intro hm
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hm
        exact ha ((crossPairEmb_injective e σ hab) ▸ hb)
      rw [Finset.image_insert,
        placeDisjointTuples_insert hnot
          (by rw [← Finset.image_insert]; exact pairwiseDisjoint_crossPairEmb e σ (insert a s)),
        compUnitary_apply, placeUnitary_gateCZ_apply, ih, Finset.prod_insert ha, ← mul_assoc]
      rfl
  ext ψ y
  rw [hsub Finset.univ ψ y]
  let eqv : QuditSpace (ZMod 2) (Fin k ⊕ Fin k) ≃ₗᵢ[ℂ]
      QuditSpace (ZMod 2) (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl (ZMod 2)))
  have hre : reindexLogicalUnitary Q₁ Q₂ hk₁ hk₂ (globalCZ (ZMod 2) σ) =
      (eqv.symm.trans (globalCZ (ZMod 2) σ)).trans eqv := rfl
  have heqv_symm : ∀ z : Fin k ⊕ Fin k → ZMod 2, (eqv.symm ψ).ofLp z = ψ.ofLp (z ∘ e.symm) := by
    intro z; simp only [eqv, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply]; exact congrArg ψ.ofLp (by ext x; simp)
  have heqv_apply : ∀ (v : QuditSpace (ZMod 2) (Fin k ⊕ Fin k)),
      (eqv v).ofLp y = v.ofLp (y ∘ e) := by
    intro v; simp only [eqv, LinearIsometryEquiv.piLpCongrLeft_apply]
    exact congrArg v.ofLp (by ext x; simp)
  rw [hre, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, heqv_apply,
    globalCZ_apply, heqv_symm]
  have harg : (y ∘ e) ∘ e.symm = y := by ext j; simp
  rw [harg]
  congr 1
  let χ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  have hχ_sum : ∀ (s : Finset (Fin k)) (f : Fin k → ZMod 2),
      χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [χ.map_zero_eq_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, χ.map_add_eq_mul, ih]
  change ∏ i : Fin k, _ = χ (∑ i : Fin k, y (e (Sum.inl i)) * y (e (Sum.inr (σ i))))
  rw [hχ_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [primitiveChar_zmod2_apply]
  rcases zmod2_cases (y (e (Sum.inl i))) with h1 | h1 <;>
    rcases zmod2_cases (y (e (Sum.inr (σ i)))) with h2 | h2 <;>
    rw [h1, h2] <;> simp

/-- **Proposition `prop:no-global-cnot` (`IsParallelAddressable` for binary `gateCNOT`)**
(`main.tex:1023-1042`): for any two families of binary CSS codes `Q₁ n, Q₂ n` with equal logical
dimensions, equal `X`-stabilizer dimensions, distance `≥ 3`, and asymptotic rate `≥ 1/3 + ε`,
for all sufficiently large `n` and any logical basis `B`, `gateCNOT` is not parallel addressable
by depth-one global `CNOT(π)` circuits. -/
theorem not_isParallelAddressable_globalCNOT_zmod2
    {mX₁ mZ₁ mX₂ mZ₂ : ℕ → Type*}
    [∀ n, Fintype (mX₁ n)] [∀ n, Fintype (mZ₁ n)]
    [∀ n, Fintype (mX₂ n)] [∀ n, Fintype (mZ₂ n)]
    (Q₁ : ∀ n : ℕ, CSSCode (ZMod 2) (mX₁ n) (mZ₁ n) (Fin n))
    (Q₂ : ∀ n : ℕ, CSSCode (ZMod 2) (mX₂ n) (mZ₂ n) (Fin n))
    {ε : ℝ} (hε : 0 < ε) (n₁ : ℕ)
    (hd₁ : ∀ n ≥ n₁, 3 ≤ (Q₁ n).minDistance)
    (hk : ∀ n ≥ n₁, (Q₁ n).logicalDim = (Q₂ n).logicalDim)
    (hdimX : ∀ n ≥ n₁,
      Module.finrank (ZMod 2) (Q₁ n).xStabilizer = Module.finrank (ZMod 2) (Q₂ n).xStabilizer)
    (hrate : ∀ n ≥ n₁, (1 / 3 : ℝ) + ε ≤ codeRate (Q₁ n)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (twoBlockCSSCode (Q₁ n) (Q₂ n)),
      ¬ IsParallelAddressable B (Set.range (globalCNOT (ZMod 2))) gateCNOT := by
  obtain ⟨n₀, hn₀⟩ := not_globalCNOT_parallelAddressable_of_rate_gt_one_third
    Q₁ Q₂ hε n₁ hd₁ hk hdimX hrate
  refine ⟨max (max n₀ n₁) 1, fun n hn B hpar ↦ ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : n₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hk_pos : 0 < (Q₁ n).logicalDim := by
    have hr := hrate n hn1
    have hcr : (0 : ℝ) < codeRate (Q₁ n) := by linarith
    simp only [codeRate_eq_div, Fintype.card_fin] at hcr
    have : (0 : ℝ) < ((Q₁ n).logicalDim : ℝ) := by
      by_contra hle; push Not at hle
      have hdiv : ((Q₁ n).logicalDim : ℝ) / (n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg n)
      linarith
    exact_mod_cast this
  apply hn₀ n hn0 B
  intro hn1' σ
  let e : Fin (Q₁ n).logicalDim ⊕ Fin (Q₁ n).logicalDim ≃
      Fin (twoBlockCSSCode (Q₁ n) (Q₂ n)).logicalDim :=
    (Equiv.sumCongr (finCongr rfl) (finCongr (hk n hn1').symm.symm)).trans
      (twoBlockLogicalEquiv (Q₁ n) (Q₂ n))
  let I := Finset.univ.image (crossPairEmb e σ)
  have hne : I.Nonempty := by
    have : Nonempty (Fin (Q₁ n).logicalDim) := ⟨⟨0, hk_pos⟩⟩
    exact Finset.univ_nonempty.image _
  have hdisj : PairwiseDisjointTuples I := pairwiseDisjoint_crossPairEmb e σ Finset.univ
  obtain ⟨G, ⟨π, rfl⟩, hact⟩ := hpar I hne hdisj
  refine ⟨π, ?_⟩
  have heq := placeDisjointTuples_crossPair_gateCNOT_eq (Q₁ n) (Q₂ n) rfl (hk n hn1').symm σ
  rw [heq] at hact
  exact hact.toUpToPhase

/-- **Proposition `prop:no-global-CZ` (`IsParallelAddressable` formulation for binary `gateCZ`)**
(`main.tex:1046-1059`): for any two families of binary CSS codes `Q₁ n, Q₂ n` with equal logical
dimensions, balanced stabilizer dimensions `dim (Q₁ n).xStabilizer = dim (Q₂ n).zStabilizer`,
distance `≥ 3`, and asymptotic rate `≥ 1/3 + ε`, for all sufficiently large `n` and any logical
basis `B`, `gateCZ` is not parallel addressable by depth-one global `CZ(π)` circuits. -/
theorem not_isParallelAddressable_globalCZ_zmod2
    {mX₁ mZ₁ mX₂ mZ₂ : ℕ → Type*}
    [∀ n, Fintype (mX₁ n)] [∀ n, Fintype (mZ₁ n)]
    [∀ n, Fintype (mX₂ n)] [∀ n, Fintype (mZ₂ n)]
    (Q₁ : ∀ n : ℕ, CSSCode (ZMod 2) (mX₁ n) (mZ₁ n) (Fin n))
    (Q₂ : ∀ n : ℕ, CSSCode (ZMod 2) (mX₂ n) (mZ₂ n) (Fin n))
    {ε : ℝ} (hε : 0 < ε) (n₁ : ℕ)
    (hd₁ : ∀ n ≥ n₁, 3 ≤ (Q₁ n).minDistance)
    (hk : ∀ n ≥ n₁, (Q₁ n).logicalDim = (Q₂ n).logicalDim)
    (hbal : ∀ n ≥ n₁,
      Module.finrank (ZMod 2) (Q₁ n).xStabilizer = Module.finrank (ZMod 2) (Q₂ n).zStabilizer)
    (hrate : ∀ n ≥ n₁, (1 / 3 : ℝ) + ε ≤ codeRate (Q₁ n)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (twoBlockCSSCode (Q₁ n) (Q₂ n)),
      ¬ IsParallelAddressable B (Set.range (globalCZ (ZMod 2))) gateCZ := by
  obtain ⟨n₀, hn₀⟩ := not_globalCZ_parallelAddressable_of_rate_gt_one_third
    Q₁ Q₂ hε n₁ hd₁ hk hbal hrate
  refine ⟨max (max n₀ n₁) 1, fun n hn B hpar ↦ ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : n₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hk_pos : 0 < (Q₁ n).logicalDim := by
    have hr := hrate n hn1
    have hcr : (0 : ℝ) < codeRate (Q₁ n) := by linarith
    simp only [codeRate_eq_div, Fintype.card_fin] at hcr
    have : (0 : ℝ) < ((Q₁ n).logicalDim : ℝ) := by
      by_contra hle; push Not at hle
      have hdiv : ((Q₁ n).logicalDim : ℝ) / (n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg n)
      linarith
    exact_mod_cast this
  apply hn₀ n hn0 B
  intro hn1' σ
  let e : Fin (Q₁ n).logicalDim ⊕ Fin (Q₁ n).logicalDim ≃
      Fin (twoBlockCSSCode (Q₁ n) (Q₂ n)).logicalDim :=
    (Equiv.sumCongr (finCongr rfl) (finCongr (hk n hn1').symm.symm)).trans
      (twoBlockLogicalEquiv (Q₁ n) (Q₂ n))
  let I := Finset.univ.image (crossPairEmb e σ)
  have hne : I.Nonempty := by
    have : Nonempty (Fin (Q₁ n).logicalDim) := ⟨⟨0, hk_pos⟩⟩
    exact Finset.univ_nonempty.image _
  have hdisj : PairwiseDisjointTuples I := pairwiseDisjoint_crossPairEmb e σ Finset.univ
  obtain ⟨G, ⟨π, rfl⟩, hact⟩ := hpar I hne hdisj
  refine ⟨π, ?_⟩
  have heq := placeDisjointTuples_crossPair_gateCZ_eq (Q₁ n) (Q₂ n) rfl (hk n hn1').symm σ
  rw [heq] at hact
  exact hact.toUpToPhase

end BinaryParallelAddressable

end

end Papers.arxiv_2502_13889
