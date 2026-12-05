module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13208.VarElimCompleteStep

import Mathlib.Tactic

/-!
# Completeness of the Variable Elimination Subalgorithm `varelimsu`

This module completes the proof of completeness for the variable elimination subalgorithm
`varelimsu` (`TR-DK-Fuzzy-hopu.tex`, Section 3,
lines 703–710):

- `varElimStep_complete_ve2`: single-step completeness for rule `VE2`, constructing the witness
  substitution on the fresh head variable via `NormalTerm.abstractBVar` and
  `NormalTerm.BVarInSubset.inter`, proving `1 ≥ d` on `F₁` and `≥ d` on `G₁` using
  `etaLongBetaNorm_subst_projFlexTerm` and `unifDegree_ge_of_subst_ge`.
- `varElimStep_complete_step`: unified single-step completeness across `abs`, `ve1`, and `ve2`.
- `exists_varElimStep_of_sim_pos`: progress lemma showing `varelimStepDet` cannot halt on a
  non-empty problem whose equations have positive unification degree under `VarElimInv`.
- `varelimsu_complete_aux`, `varelimsu_complete`: full completeness of `varelimsu` on any
  equation `F₀(xs) ≃^? rhs` (`F₀ ∉ rhs.fv`) with positive unification degree, yielding
  `res.1 = []` and a witness substitution `τ_final` with support, `U_avoid`-isolation, and
  free-variable provenance invariants.

## Main declarations

- `varElimStep_complete_ve2`: single-step completeness for `VarElimStep.ve2`.
- `varElimStep_complete_step`: single-step completeness for `VarElimStep`.
- `exists_varElimStep_of_sim_pos`: progress lemma ruling out premature termination.
- `varelimsu_complete`: completeness of `varelimsu` for the `LF` rule.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{lem:completeness:stepsu}`, lines 703–710): completeness of $\varelimsu$.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section VarElimComplete

variable {B : Type u} {F : Type v} {V : Type w}

private lemma etaLongBetaNorm_cast_ty'' {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ₁ τ₂ : SimpleType B} (heq : τ₁ = τ₂)
    (ht₁ : HasType sig Γ t τ₁) (ht₂ : HasType sig Γ t τ₂) :
    etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ := by
  subst heq; exact etaLongBetaNorm_irrel ht₁ ht₂

private lemma etaLongBetaNorm_subst_cast'' {sig : Signature B F V} {τ : Subst B F V}
    (hτ : IsWellTypedSubst sig τ) {Γ₁ Γ₂ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (hσ : τ₁ = τ₂)
    (ht₁ : HasType sig Γ₁ t₁ τ₁) (ht₂ : HasType sig Γ₂ t₂ τ₂) :
    etaLongBetaNorm (hasType_subst hτ ht₁) = etaLongBetaNorm (hasType_subst hτ ht₂) := by
  subst hΓ; subst ht; subst hσ; exact etaLongBetaNorm_irrel _ _

private lemma toUnifEq_lhs_def' {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.toUnifEq.lhs = eq.lhs.toTerm := rfl

private lemma toUnifEq_rhs_def' {sig : Signature B F V} (eq : PatternUnifEq sig) :
    eq.toUnifEq.rhs = eq.rhs.toTerm := rfl

private lemma ve2Subst_apply''' [DecidableEq V] (F₀ G₀ : V) (tF tG : NipkowTerm B F V) (X : V) :
    ve2Subst F₀ G₀ tF tG X = if X = F₀ then some tF else if X = G₀ then some tG else none :=
  rfl

private lemma projFlexTerm_def'' (F : Type v) (xs : List ℕ) (τs : List (SimpleType B))
    (H : V) (zs : List ℕ) :
    projFlexTerm F xs τs H zs = NipkowTerm.lams τs (.flex H (posInBoundVars xs zs)) := rfl

private lemma PatternSubst.toSubst_fv_subset_of_fv [DecidableEq V] {ϑ : PatternSubst B F V}
    {X : V} : (ϑ.toSubst X).fv ⊆ match ϑ X with | some t => t.toTerm.fv | none => {X} := by
  rw [PatternSubst.toSubst_apply]
  cases ϑ X <;> simp

private lemma subst_fvar_comp_id {sig : Signature B F V}
    {τ₁ τ₂ : Subst B F V} (hτ₁ : IsWellTypedSubst sig τ₁) (hτ₂ : IsWellTypedSubst sig τ₂)
    {X : V} :
    etaLongBetaNorm (hasType_subst hτ₁ (hτ₂ X)) =
      etaLongBetaNorm ((hτ₂.comp hτ₁) X) := by
  refine etaLongBetaNorm_irrel _ _

/-- Single-step completeness for `VarElimStep.ve2`. -/
theorem varElimStep_complete_ve2 [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {V₀ avoid₀ : Finset V} {k : ℕ} {eq₁ : PatternUnifEq sig} {Q₀ : PatternUnifProb sig}
    {φ : PatternSubst B F V} {avoid U_avoid : Finset V}
    {F₁ G₁ : V} {xs₁ ys₁ : List ℕ} {τs σs : List (SimpleType B)} {δ : B} {H : V}
    (hinv : VarElimInv sig V₀ avoid₀ k (eq₁ :: Q₀) φ avoid)
    (hlhs₁ : eq₁.lhs = .flex F₁ xs₁) (hrhs₁ : eq₁.rhs = .flex G₁ ys₁) (hty₁ : eq₁.ty = .base δ)
    (hF_ne_G : F₁ ≠ G₁)
    (hF : sig.varType F₁ = mkArrow τs (.base δ)) (hlen_xs : xs₁.length = τs.length)
    (hG : sig.varType G₁ = mkArrow σs (.base δ)) (hlen_ys : ys₁.length = σs.length)
    (hH_fresh : H ∉ avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
    (hwt₂ : IsWellTypedPatternSubst sig
      (ve2Subst F₁ G₁
        (projFlexTerm F xs₁ τs H (commonBoundVars xs₁ ys₁))
        (projFlexTerm F ys₁ σs H (commonBoundVars xs₁ ys₁))))
    (hpat₂ : IsPatternPatternSubst
      (ve2Subst F₁ G₁
        (projFlexTerm F xs₁ τs H (commonBoundVars xs₁ ys₁))
        (projFlexTerm F ys₁ σs H (commonBoundVars xs₁ ys₁))))
    {d : unitInterval} (hd_pos : 0 < d)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (eq₁ :: Q₀)) hτ)
    (hτ_none : ∀ X ∉ avoid, τ X = .fvar X)
    (hτ_ran : ∀ X ∈ avoid, ∀ Z ∈ (τ X).fv, Z ∈ U_avoid → Z ∈ avoid₀) :
    let zs := commonBoundVars xs₁ ys₁
    let ϑ := ve2Subst F₁ G₁ (projFlexTerm F xs₁ τs H zs) (projFlexTerm F ys₁ σs H zs)
    let avoid' := insert H (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
    ∃ (τ₁ : Subst B F V) (hτ₁ : IsWellTypedSubst sig τ₁),
      (∀ X ∈ avoid, (ϑ.toSubst X).fv ⊆ avoid') ∧
      d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (Q₀.subst hwt₂ hpat₂)) hτ₁ ∧
      (∀ X ∉ avoid', τ₁ X = .fvar X) ∧
      (∀ X ∈ avoid', ∀ Z ∈ (τ₁ X).fv, Z ∈ U_avoid → Z ∈ avoid₀) ∧
      (∀ X Z, Z ∈ (τ₁ X).fv → ∃ Y, Z ∈ (τ Y).fv) ∧
      (∀ X ∈ avoid, τ₁ X = τ X) ∧
      (∀ X ∈ avoid,
        d ≤ termSim TNorm.godel R_A (hasType_subst hτ₁ (hwt₂.toSubst X)) (hτ X)) := by
  have hQfv_av : PatternUnifProb.fv (eq₁ :: Q₀) ⊆ avoid := hinv.2.2.2.2.2.2.2.1
  let zs := commonBoundVars xs₁ ys₁
  let ϑ := ve2Subst F₁ G₁ (projFlexTerm F xs₁ τs H zs) (projFlexTerm F ys₁ σs H zs)
  let avoid' := insert H (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
  have hdeg' := hdeg
  rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, TNorm.godel_apply] at hdeg'
  have hd_eq₁ : d ≤ termSim TNorm.godel R_A
      (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt) :=
    hdeg'.trans (min_le_left _ _)
  have hd_Q₀ : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb Q₀) hτ :=
    hdeg'.trans (min_le_right _ _)
  have hwt_l : NipkowTerm.WellTyped sig eq₁.ctx (.flex F₁ xs₁) (.base δ) :=
    hty₁ ▸ hlhs₁ ▸ eq₁.lhs_wt
  have hwt_r : NipkowTerm.WellTyped sig eq₁.ctx (.flex G₁ ys₁) (.base δ) :=
    hty₁ ▸ hrhs₁ ▸ eq₁.rhs_wt
  have hxs : ∀ (k : ℕ) (hk : k < xs₁.length), eq₁.ctx[xs₁[k]]? = some (τs[k]'(hlen_xs ▸ hk)) := by
    cases hwt_l with
    | @flex _ _ τs' _ _ hF' hlen' hxs' =>
      have hτs : τs' = τs := (mkArrow_base_inj (hF'.symm.trans hF)).1
      subst hτs; exact hxs'
  have hys : ∀ (k : ℕ) (hk : k < ys₁.length), eq₁.ctx[ys₁[k]]? = some (σs[k]'(hlen_ys ▸ hk)) := by
    cases hwt_r with
    | @flex _ _ σs' _ _ hG' hlen' hys' =>
      have hσs : σs' = σs := (mkArrow_base_inj (hG'.symm.trans hG)).1
      subst hσs; exact hys'
  have hxs_nodup : xs₁.Nodup := by
    have hp := eq₁.lhs_pat; rw [hlhs₁, isNipkowPattern_flex] at hp; exact hp
  have hys_nodup : ys₁.Nodup := by
    have hp := eq₁.rhs_pat; rw [hrhs₁, isNipkowPattern_flex] at hp; exact hp
  have hzs_sub_xs : ∀ z ∈ zs, z ∈ xs₁ := fun z hz ↦ (commonBoundVars_mem_iff.mp hz).1
  have hzs_sub_ys : ∀ z ∈ zs, z ∈ ys₁ := fun z hz ↦ (commonBoundVars_mem_iff.mp hz).2
  have hwt_projF :
      NipkowTerm.WellTyped sig [] (projFlexTerm F xs₁ τs H zs) (mkArrow τs (.base δ)) := by
    have h1 := hwt₂ F₁ (projFlexTerm F xs₁ τs H (commonBoundVars xs₁ ys₁))
      (by simp [ve2Subst_apply'''])
    exact hF ▸ h1
  have hwt_projG :
      NipkowTerm.WellTyped sig [] (projFlexTerm F ys₁ σs H zs) (mkArrow σs (.base δ)) := by
    have h1 := hwt₂ G₁ (projFlexTerm F ys₁ σs H (commonBoundVars xs₁ ys₁))
      (by simp [ve2Subst_apply''', hF_ne_G.symm])
    exact hG ▸ h1
  obtain ⟨ζs, hlen_zs, hH, hzs⟩ :=
    projFlexTerm_wellTyped_inv hlen_xs hxs hzs_sub_xs hwt_projF
  let ntF := etaLongBetaNorm (hτ F₁)
  let bodyF := NormalTerm.stripLams τs.length ntF
  have hntF_wt : NormalTerm.WellTyped sig [] ntF (mkArrow τs (.base δ)) :=
    hF ▸ etaLongBetaNorm_wellTyped (hτ F₁)
  have hbodyF_wt : NormalTerm.WellTyped sig τs.reverse bodyF (.base δ) := by
    simpa [bodyF] using hntF_wt.stripLams
  have hntF_eq : ntF = NormalTerm.lams τs bodyF :=
    NormalTerm.WellTyped.eq_lams_stripLams hntF_wt
  let ntG := etaLongBetaNorm (hτ G₁)
  let bodyG := NormalTerm.stripLams σs.length ntG
  have hntG_wt : NormalTerm.WellTyped sig [] ntG (mkArrow σs (.base δ)) :=
    hG ▸ etaLongBetaNorm_wellTyped (hτ G₁)
  have hbodyG_wt : NormalTerm.WellTyped sig σs.reverse bodyG (.base δ) := by
    simpa [bodyG] using hntG_wt.stripLams
  have hntG_eq : ntG = NormalTerm.lams σs bodyG :=
    NormalTerm.WellTyped.eq_lams_stripLams hntG_wt
  have hL_norm : etaLongBetaNorm (hasType_subst hτ hwt_l.toTerm_hasType) =
      bodyF.instBVar xs₁ :=
    etaLongBetaNorm_subst_flex hτ hF hlen_xs hxs hwt_l
  have hR_norm : etaLongBetaNorm (hasType_subst hτ hwt_r.toTerm_hasType) =
      bodyG.instBVar ys₁ :=
    etaLongBetaNorm_subst_flex hτ hG hlen_ys hys hwt_r
  have hL_eq : etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.lhs_wt) =
      etaLongBetaNorm (hasType_subst hτ hwt_l.toTerm_hasType) :=
    etaLongBetaNorm_subst_cast'' hτ rfl (by rw [← hlhs₁]; rfl) hty₁
      eq₁.toUnifEq.lhs_wt hwt_l.toTerm_hasType
  have hR_eq : etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.rhs_wt) =
      etaLongBetaNorm (hasType_subst hτ hwt_r.toTerm_hasType) :=
    etaLongBetaNorm_subst_cast'' hτ rfl (by rw [← hrhs₁]; rfl) hty₁
      eq₁.toUnifEq.rhs_wt hwt_r.toTerm_hasType
  have hd_bodies :
      d ≤ normalTermSim TNorm.godel R_A (bodyF.instBVar xs₁) (bodyG.instBVar ys₁) := by
    change d ≤ normalTermSim TNorm.godel R_A _ _ at hd_eq₁
    rwa [hL_eq, hL_norm, hR_eq, hR_norm] at hd_eq₁
  have hpos_bodies :
      0 < normalTermSim TNorm.godel R_A (bodyF.instBVar xs₁) (bodyG.instBVar ys₁) :=
    lt_of_lt_of_le hd_pos hd_bodies
  have hsub_zs : NormalTerm.BVarInSubset zs 0 (bodyF.instBVar xs₁) :=
    normalTerm_bVarInSubset_commonBoundVars_of_sim_pos hA hR.isProximityRel
      hlen_xs hlen_ys hbodyF_wt hbodyG_wt hpos_bodies
  have hinstF_wt : NormalTerm.WellTyped sig eq₁.ctx (bodyF.instBVar xs₁) (.base δ) :=
    NormalTerm.WellTyped.instBVar hlen_xs hxs hbodyF_wt
  let u_H := (bodyF.instBVar xs₁).abstractBVar 0 zs
  have hu_H_wt : NormalTerm.WellTyped sig ζs.reverse u_H (.base δ) :=
    NormalTerm.WellTyped.abstractBVar_nil hlen_zs hzs hinstF_wt hsub_zs
  have hlams_H_wt : NormalTerm.WellTyped sig [] (NormalTerm.lams ζs u_H) (mkArrow ζs (.base δ)) :=
    NormalTerm.WellTyped.lams (by simpa using hu_H_wt)
  let τ₁ : Subst B F V := fun X ↦ if X = H then (NormalTerm.lams ζs u_H).toTerm else τ X
  have hτ₁ : IsWellTypedSubst sig τ₁ := fun X ↦ by
    dsimp only [τ₁]
    split_ifs with hX
    · subst hX; exact hH.symm ▸ hlams_H_wt.toTerm_hasType
    · exact hτ X
  have hF₁_av : F₁ ∈ avoid := hQfv_av (by
    simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁,
      nipkowTerm_toTerm_fv_flex, Finset.mem_union, Finset.mem_singleton]
    exact Or.inl (Or.inl trivial))
  have hH_fv_sub : (NormalTerm.lams ζs u_H).toTerm.fv ⊆ (τ F₁).fv := by
    intro Z hZ
    simp only [u_H, NormalTerm.fv_toTerm, NormalTerm.fv_lams, NormalTerm.fv_abstractBVar,
      NormalTerm.fv_instBVar] at hZ
    have hsub1 := NormalTerm.fv_stripLams_subset τs.length ntF hZ
    exact etaLongBetaNorm_fv_subset (hτ F₁) hsub1
  have hsim_avoid : ∀ X ∈ avoid,
      d ≤ termSim TNorm.godel R_A (hasType_subst hτ₁ (hwt₂.toSubst X)) (hτ X) := by
    intro X hX
    have hτ₁H : τ₁ H = (NormalTerm.lams ζs u_H).toTerm := ite_eq_left rfl
    by_cases hXF : X = F₁
    · subst hXF
      have hsub_F : ϑ.toSubst X = (projFlexTerm F xs₁ τs H zs).toTerm := by
        simp [PatternSubst.toSubst_apply, ϑ, ve2Subst_apply''']
      have hL1 := etaLongBetaNorm_subst_congr hτ₁ (hwt₂.toSubst X)
        (hF ▸ hwt_projF.toTerm_hasType) (etaLongBetaNorm_congr_term hsub_F _ _)
      have hL15 := etaLongBetaNorm_subst_cast'' hτ₁ rfl rfl hF
        (hF ▸ hwt_projF.toTerm_hasType) hwt_projF.toTerm_hasType
      have hL2 := etaLongBetaNorm_subst_projFlexTerm hτ₁ hH hlen_zs hu_H_wt hτ₁H hwt_projF
      change d ≤ normalTermSim TNorm.godel R_A
        (etaLongBetaNorm (hasType_subst hτ₁ (hwt₂.toSubst X))) ntF
      rw [hL1, hL15, hL2, hntF_eq, normalTermSim_lams]
      have hinst_wt : NormalTerm.WellTyped sig τs.reverse
          (u_H.instBVar (posInBoundVars xs₁ zs)) (.base δ) := by
        have hs := (etaLongBetaNorm_wellTyped
          (hasType_subst hτ₁ hwt_projF.toTerm_hasType)).stripLams
        rw [hL2, NormalTerm.stripLams_lams, List.append_nil] at hs
        exact hs
      rw [← normalTermSim_instBVar_eq_of_nodup TNorm.godel hA hR.isProximityRel
          hxs_nodup hlen_xs hinst_wt hbodyF_wt,
        show u_H = (bodyF.instBVar xs₁).abstractBVar 0 zs from rfl,
        NormalTerm.instBVar_posInBoundVars_abstractBVar xs₁ zs hzs_sub_xs hsub_zs,
        (normalTermSim_proximity TNorm.godel hR.isProximityRel).refl _]
      exact le_top
    · by_cases hXG : X = G₁
      · subst hXG
        have hsub_G : ϑ.toSubst X = (projFlexTerm F ys₁ σs H zs).toTerm := by
          simp [PatternSubst.toSubst_apply, ϑ, ve2Subst_apply''', hF_ne_G.symm]
        have hL1 := etaLongBetaNorm_subst_congr hτ₁ (hwt₂.toSubst X)
          (hG ▸ hwt_projG.toTerm_hasType) (etaLongBetaNorm_congr_term hsub_G _ _)
        have hL15 := etaLongBetaNorm_subst_cast'' hτ₁ rfl rfl hG
          (hG ▸ hwt_projG.toTerm_hasType) hwt_projG.toTerm_hasType
        have hL2 := etaLongBetaNorm_subst_projFlexTerm hτ₁ hH hlen_zs hu_H_wt hτ₁H hwt_projG
        change d ≤ normalTermSim TNorm.godel R_A
          (etaLongBetaNorm (hasType_subst hτ₁ (hwt₂.toSubst X))) ntG
        rw [hL1, hL15, hL2, hntG_eq, normalTermSim_lams]
        have hinst_wt : NormalTerm.WellTyped sig σs.reverse
            (u_H.instBVar (posInBoundVars ys₁ zs)) (.base δ) := by
          have hs := (etaLongBetaNorm_wellTyped
            (hasType_subst hτ₁ hwt_projG.toTerm_hasType)).stripLams
          rw [hL2, NormalTerm.stripLams_lams, List.append_nil] at hs
          exact hs
        rw [← normalTermSim_instBVar_eq_of_nodup TNorm.godel hA hR.isProximityRel
            hys_nodup hlen_ys hinst_wt hbodyG_wt,
          show u_H = (bodyF.instBVar xs₁).abstractBVar 0 zs from rfl,
          NormalTerm.instBVar_posInBoundVars_abstractBVar ys₁ zs hzs_sub_ys hsub_zs]
        exact hd_bodies
      · have hX_ne_H : X ≠ H := fun heq ↦ hH_fresh (Finset.mem_union_left _ (heq ▸ hX))
        have hsub_id : ϑ.toSubst X = .fvar X := by
          simp [PatternSubst.toSubst_apply, ϑ, ve2Subst_apply''', hXF, hXG]
        have hτ_eq : (ϑ.toSubst X).subst τ₁ = τ X := by
          dsimp only [τ₁]; rw [hsub_id, Term.subst_fvar, ite_eq_right hX_ne_H]
        have hsim_one :
            termSim TNorm.godel R_A (hasType_subst hτ₁ (hwt₂.toSubst X)) (hτ X) = 1 :=
          termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
            (etaLongBetaNorm_congr_term hτ_eq _ _)
        rw [hsim_one]; exact le_top
  refine ⟨τ₁, hτ₁, ?_, ?_, ?_, ?_, ?_, ?_, hsim_avoid⟩
  · intro X hX
    rw [PatternSubst.toSubst_apply]
    simp only [ve2Subst_apply''']
    split_ifs
    · rw [projFlexTerm_toTerm_fv, Finset.singleton_subset_iff]; exact Finset.mem_insert_self _ _
    · rw [projFlexTerm_toTerm_fv, Finset.singleton_subset_iff]; exact Finset.mem_insert_self _ _
    · simp only [Term.fv_fvar, Finset.singleton_subset_iff]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
  · rw [unifDegree_subst_patternSubst TNorm.godel R_A hwt₂ hpat₂ Q₀ hτ₁]
    have hge := unifDegree_ge_of_subst_ge hA hR hτ (hwt₂.toSubst.comp hτ₁)
      (P := Q₀.toUnifProb) (d₁ := d) (d₂ := d) ?_ hd_Q₀
    · simpa only [min_self] using hge
    · intro e he X hX
      have he' : e ∈ (PatternUnifProb.toUnifProb (eq₁ :: Q₀)) := by
        rw [PatternUnifProb.toUnifProb_cons]; exact List.mem_cons_of_mem _ he
      have hX_av : X ∈ avoid := by
        apply hQfv_av
        rw [PatternUnifProb.fv_cons]
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        exact Finset.mem_union_right _ (by
          have hmem : ∀ {P : PatternUnifProb sig}, e₀ ∈ P → e₀.fv ⊆ P.fv := by
            intro P h
            induction P with
            | nil => cases h
            | cons _ _ ih =>
              rw [PatternUnifProb.fv_cons]
              rcases List.mem_cons.mp h with rfl | h
              · exact Finset.subset_union_left
              · exact (ih h).trans Finset.subset_union_right
          exact hmem he₀ hX)
      have hsymm := (termSim_proximity TNorm.godel hR.isProximityRel
        (hτ X) ((hwt₂.toSubst.comp hτ₁) X)).2
      have hirrel := termSim_congr_eta TNorm.godel R_A
        (hasType_subst hτ₁ (hwt₂.toSubst X)) (hτ X)
        ((hwt₂.toSubst.comp hτ₁) X) (hτ X)
        (subst_fvar_comp_id hτ₁ hwt₂.toSubst) rfl
      rw [hsymm, ← hirrel]
      exact hsim_avoid X hX_av
  · intro X hX
    have hX_ne_H : X ≠ H := fun heq ↦ hX (heq ▸ Finset.mem_insert_self _ _)
    have hX_av : X ∉ avoid := fun h ↦
      hX (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    dsimp only [τ₁]
    rw [ite_eq_right hX_ne_H, hτ_none X hX_av]
  · intro X hX Z hZ hZU
    dsimp only [τ₁] at hZ
    by_cases hXH : X = H
    · rw [ite_eq_left hXH] at hZ
      exact hτ_ran F₁ hF₁_av Z (hH_fv_sub hZ) hZU
    · rw [ite_eq_right hXH] at hZ
      have hX_av : X ∈ avoid := by
        rcases Finset.mem_insert.mp hX with rfl | h1
        · exact False.elim (hXH rfl)
        · rcases Finset.mem_union.mp h1 with h | hQ
          · exact h
          · exact hQfv_av hQ
      exact hτ_ran X hX_av Z hZ hZU
  · intro X Z hZ
    dsimp only [τ₁] at hZ
    by_cases hXH : X = H
    · rw [ite_eq_left hXH] at hZ
      exact ⟨F₁, hH_fv_sub hZ⟩
    · rw [ite_eq_right hXH] at hZ
      exact ⟨X, hZ⟩
  · intro X hX
    have hXH : X ≠ H := fun heq ↦ hH_fresh (Finset.mem_union_left _ (heq ▸ hX))
    dsimp only [τ₁]
    exact ite_eq_right hXH

/-- Unified single-step completeness across all rules (`abs`, `ve1`, `ve2`) of `VarElimStep`. -/
theorem varElimStep_complete_step [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {V₀ avoid₀ : Finset V} {k : ℕ} {Q : PatternUnifProb sig}
    {φ : PatternSubst B F V} {avoid U_avoid : Finset V}
    {s' : PatternUnifProb sig × PatternSubst B F V × Finset V}
    (hinv : VarElimInv sig V₀ avoid₀ k Q φ avoid)
    (hstep : VarElimStep sig (Q, φ, avoid) s')
    {d : unitInterval} (hd_pos : 0 < d)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb Q) hτ)
    (hτ_none : ∀ X ∉ avoid, τ X = .fvar X)
    (hτ_ran : ∀ X ∈ avoid, ∀ Z ∈ (τ X).fv, Z ∈ U_avoid → Z ∈ avoid₀) :
    ∃ (ϑ : PatternSubst B F V) (hwt_ϑ : IsWellTypedPatternSubst sig ϑ),
      IsPatternPatternSubst ϑ ∧
      s'.2.1 = compPatternSubst φ ϑ ∧
      avoid ⊆ s'.2.2 ∧
      ∃ (τ₁ : Subst B F V) (hτ₁ : IsWellTypedSubst sig τ₁),
      (∀ X ∈ avoid, (ϑ.toSubst X).fv ⊆ s'.2.2) ∧
      d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb s'.1) hτ₁ ∧
      (∀ X ∉ s'.2.2, τ₁ X = .fvar X) ∧
      (∀ X ∈ s'.2.2, ∀ Z ∈ (τ₁ X).fv, Z ∈ U_avoid → Z ∈ avoid₀) ∧
      (∀ X Z, Z ∈ (τ₁ X).fv → ∃ Y, Z ∈ (τ Y).fv) ∧
      (∀ X ∈ avoid, τ₁ X = τ X) ∧
      (∀ X ∈ avoid,
        d ≤ termSim TNorm.godel R_A (hasType_subst hτ₁ (hwt_ϑ.toSubst X)) (hτ X)) := by
  cases hstep with
  | @abs eq₁ Q₀ _ _ τ₁' τ₂' lhs' rhs' hlhs₁ hrhs₁ hty₁ hlhs_wt hrhs_wt hlhs_pat hrhs_pat =>
    have hwt_id : IsWellTypedPatternSubst sig idPatternSubst :=
      fun _ _ h ↦ by simp [idPatternSubst_apply] at h
    have hpat_id : IsPatternPatternSubst (B := B) (F := F) (V := V) idPatternSubst :=
      fun _ _ h ↦ by simp [idPatternSubst_apply] at h
    refine ⟨idPatternSubst, hwt_id, hpat_id, ?_, Finset.Subset.rfl, τ, hτ,
      ?_, ?_, hτ_none, hτ_ran, fun X Z hZ ↦ ⟨X, hZ⟩, fun _ _ ↦ rfl, ?_⟩
    · funext X
      simp only [compPatternSubst_apply, idPatternSubst_apply]
      cases φ X with
      | none => rfl
      | some u => simp
    · intro X hX
      simpa [PatternSubst.toSubst_apply, idPatternSubst_apply] using hX
    · let eq₁' : PatternUnifEq sig :=
        ⟨τ₁' :: eq₁.ctx, lhs', rhs', τ₂', hlhs_wt, hrhs_wt, hlhs_pat, hrhs_pat⟩
      have hdeg' := hdeg
      rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons] at hdeg'
      rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons]
      have hL :
          etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.lhs_wt) =
            .lam τ₁' (etaLongBetaNorm (hasType_subst hτ eq₁'.toUnifEq.lhs_wt)) :=
        (etaLongBetaNorm_subst_cast'' hτ rfl
          (by rw [toUnifEq_lhs_def', toUnifEq_lhs_def', hlhs₁, NipkowTerm.toTerm_lam]) hty₁
          eq₁.toUnifEq.lhs_wt (HasType.lam eq₁'.toUnifEq.lhs_wt)).trans
          (etaLongBetaNorm_subst_lam hτ eq₁'.toUnifEq.lhs_wt)
      have hR' :
          etaLongBetaNorm (hasType_subst hτ eq₁.toUnifEq.rhs_wt) =
            .lam τ₁' (etaLongBetaNorm (hasType_subst hτ eq₁'.toUnifEq.rhs_wt)) :=
        (etaLongBetaNorm_subst_cast'' hτ rfl
          (by rw [toUnifEq_rhs_def', toUnifEq_rhs_def', hrhs₁, NipkowTerm.toTerm_lam]) hty₁
          eq₁.toUnifEq.rhs_wt (HasType.lam eq₁'.toUnifEq.rhs_wt)).trans
          (etaLongBetaNorm_subst_lam hτ eq₁'.toUnifEq.rhs_wt)
      have hsim_eq :
          termSim TNorm.godel R_A
              (hasType_subst hτ eq₁'.toUnifEq.lhs_wt)
              (hasType_subst hτ eq₁'.toUnifEq.rhs_wt) =
            termSim TNorm.godel R_A
              (hasType_subst hτ eq₁.toUnifEq.lhs_wt)
              (hasType_subst hτ eq₁.toUnifEq.rhs_wt) := by
        change normalTermSim TNorm.godel R_A _ _ = normalTermSim TNorm.godel R_A _ _
        rw [hL, hR', normalTermSim_lam_lam, ite_eq_left rfl]
      rw [hsim_eq]
      exact hdeg'
    · intro X _
      have hsim_one :
          termSim TNorm.godel R_A (hasType_subst hτ (hwt_id.toSubst X)) (hτ X) = 1 :=
        termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
          (etaLongBetaNorm_congr_term
            (by simp [PatternSubst.toSubst_apply, idPatternSubst_apply]) _ _)
      rw [hsim_one]; exact le_top
  | @ve1 eq₁ Q₀ _ _ F₁ xs₁ τs δ a ss σs Hs hlhs₁ hrhs₁ hty₁ hF hlen_xs hxs hr ha hin
      hlen_ss hss hHs_len hHs_nodup hHs_fresh hHs_ty hxs_nodup hss_pat =>
    let t₁ := ve1Term xs₁ τs a σs Hs hHs_len
    let ϑ := singlePatternSubst F₁ t₁
    obtain ⟨hwt_ϑ, hpat_ϑ, τ₁, hτ₁, hϑ_fv, hd₁, hτ₁_none, hτ₁_ran, hτ₁_prov, hτ₁_eq, hsim⟩ :=
      varElimStep_complete_ve1 hA hR.isProximityRel hinv hlhs₁ hrhs₁ hty₁ hF hlen_xs hxs
        hr ha hin hlen_ss hss hHs_len hHs_nodup hHs_fresh hHs_ty hxs_nodup hss_pat
        hd_pos hτ hdeg hτ_none hτ_ran
    exact ⟨ϑ, hwt_ϑ, hpat_ϑ, rfl, Finset.subset_union_left.trans Finset.subset_union_left,
      τ₁, hτ₁, hϑ_fv, hd₁, hτ₁_none, hτ₁_ran, hτ₁_prov, hτ₁_eq, hsim⟩
  | @ve2 eq₁ Q₀ _ _ F₁ G₁ xs₁ ys₁ τs σs δ H hlhs₁ hrhs₁ hty₁ hF_ne_G hF hlen_xs hG hlen_ys
      hH_fresh hwt₂ hpat₂ =>
    let zs := commonBoundVars xs₁ ys₁
    let ϑ := ve2Subst F₁ G₁ (projFlexTerm F xs₁ τs H zs) (projFlexTerm F ys₁ σs H zs)
    obtain ⟨τ₁, hτ₁, hϑ_fv, hd₁, hτ₁_none, hτ₁_ran, hτ₁_prov, hτ₁_eq, hsim⟩ :=
      varElimStep_complete_ve2 hA hR hinv hlhs₁ hrhs₁ hty₁ hF_ne_G hF hlen_xs hG hlen_ys
        hH_fresh hwt₂ hpat₂ hd_pos hτ hdeg hτ_none hτ_ran
    exact ⟨ϑ, hwt₂, hpat₂, rfl, Finset.subset_union_left.trans (Finset.subset_insert _ _),
      τ₁, hτ₁, hϑ_fv, hd₁, hτ₁_none, hτ₁_ran, hτ₁_prov, hτ₁_eq, hsim⟩

/-- Progress lemma: under `VarElimInv`, if `eq₁ :: Q₀` has positive unification degree under `τ`,
then `varelimStepDet` cannot return `none`. -/
theorem exists_varElimStep_of_sim_pos [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hfresh : HasFreshVars sig)
    {V₀ avoid₀ : Finset V} {k : ℕ} {eq₁ : PatternUnifEq sig} {Q₀ : PatternUnifProb sig}
    {φ : PatternSubst B F V} {avoid : Finset V}
    (hinv : VarElimInv sig V₀ avoid₀ k (eq₁ :: Q₀) φ avoid)
    {d : unitInterval} (hd_pos : 0 < d)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb (eq₁ :: Q₀)) hτ) :
    ∃ s', VarElimStep sig (eq₁ :: Q₀, φ, avoid) s' := by
  have hdeg' := hdeg
  rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, TNorm.godel_apply] at hdeg'
  have hd_eq₁ : d ≤ termSim TNorm.godel R_A
      (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt) :=
    hdeg'.trans (min_le_left _ _)
  have hpos_eq₁ : 0 < termSim TNorm.godel R_A
      (hasType_subst hτ eq₁.toUnifEq.lhs_wt) (hasType_subst hτ eq₁.toUnifEq.rhs_wt) :=
    lt_of_lt_of_le hd_pos hd_eq₁
  obtain ⟨Δ, F₁, xs₁, hΔ⟩ := hinv.2.2.1 eq₁ List.mem_cons_self
  cases Δ with
  | cons τ' Δ' =>
    rw [NipkowTerm.lams_cons] at hΔ
    have hlhs_wt := eq₁.lhs_wt
    have hrhs_wt := eq₁.rhs_wt
    cases hty : eq₁.ty with
    | base _ =>
      rw [hΔ, hty] at hlhs_wt
      cases hlhs_wt
    | arrow _ _ =>
      rw [hΔ, hty] at hlhs_wt
      cases hlhs_wt with
      | @lam _ _ _ _ hlhs_lam =>
        cases hrhs : eq₁.rhs with
        | rigid _ _ | flex _ _ =>
          rw [hrhs, hty] at hrhs_wt
          cases hrhs_wt
        | lam _ rhs' =>
          rw [hrhs, hty] at hrhs_wt
          cases hrhs_wt with
          | lam hrhs_lam =>
            have hp_l := eq₁.lhs_pat; rw [hΔ, isNipkowPattern_lam] at hp_l
            have hp_r := eq₁.rhs_pat; rw [hrhs, isNipkowPattern_lam] at hp_r
            exact ⟨_, VarElimStep.abs hΔ hrhs hty hlhs_lam hrhs_lam hp_l hp_r⟩
  | nil =>
    rw [NipkowTerm.lams_nil] at hΔ
    have hlhs_wt := eq₁.lhs_wt
    have hrhs_wt := eq₁.rhs_wt
    cases hty : eq₁.ty with
    | arrow _ _ =>
      rw [hΔ, hty] at hlhs_wt
      cases hlhs_wt
    | base δ =>
      rw [hΔ, hty] at hlhs_wt
      cases hlhs_wt with
      | @flex _ _ τs _ _ hF₁ hlen_xs hxs =>
        cases hrhs : eq₁.rhs with
        | lam _ _ =>
          rw [hrhs, hty] at hrhs_wt
          cases hrhs_wt
        | rigid a ss =>
          rw [hrhs, hty] at hrhs_wt
          cases hrhs_wt with
          | @rigid _ _ σs _ _ hr ha hlen_ss hss =>
            have hin : a.inContext xs₁ := by
              cases a with
              | const _ => trivial
              | fvar _ => exact False.elim hr
              | bvar j =>
                have hj : eq₁.ctx[j]? = some (mkArrow σs (.base δ)) := ha
                have hwt_l : NipkowTerm.WellTyped sig eq₁.ctx (.flex F₁ xs₁) (.base δ) :=
                  hty ▸ hΔ ▸ eq₁.lhs_wt
                have hwt_r : NipkowTerm.WellTyped sig eq₁.ctx (.rigid (.bvar j) ss) (.base δ) :=
                  hty ▸ hrhs ▸ eq₁.rhs_wt
                have hpos' : 0 < termSim TNorm.godel R_A
                    (hasType_subst hτ hwt_l.toTerm_hasType)
                    (hasType_subst hτ hwt_r.toTerm_hasType) := by
                  have hcongr := termSim_congr_eta TNorm.godel R_A
                    (hasType_subst hτ eq₁.toUnifEq.lhs_wt)
                    (hasType_subst hτ eq₁.toUnifEq.rhs_wt)
                    (hasType_subst hτ hwt_l.toTerm_hasType)
                    (hasType_subst hτ hwt_r.toTerm_hasType)
                    (etaLongBetaNorm_subst_cast'' hτ rfl
                      (by change eq₁.lhs.toTerm = _; rw [hΔ]) hty
                      eq₁.toUnifEq.lhs_wt hwt_l.toTerm_hasType)
                    (etaLongBetaNorm_subst_cast'' hτ rfl
                      (by change eq₁.rhs.toTerm = _; rw [hrhs]) hty
                      eq₁.toUnifEq.rhs_wt hwt_r.toTerm_hasType)
                  exact lt_of_lt_of_eq hpos_eq₁ hcongr
                exact mem_xs_of_flex_rigid_bvar_sim_pos hA TNorm.godel hF₁ hlen_xs hxs hwt_l
                  hj hlen_ss hss hwt_r hτ hpos'
            let Hs_sub := hfresh.freshVarList (σs.map (mkArrow τs))
              (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
            have hHs_len : Hs_sub.1.length = σs.length := by simpa using Hs_sub.2.1
            have hxs_nodup : xs₁.Nodup := by
              have hp := eq₁.lhs_pat; rw [hΔ, isNipkowPattern_flex] at hp; exact hp
            have hss_pat : ∀ u ∈ ss, IsNipkowPattern u := by
              have hp := eq₁.rhs_pat; rw [hrhs, isNipkowPattern_rigid] at hp; exact hp.2
            exact ⟨_, VarElimStep.ve1 hΔ hrhs hty hF₁ hlen_xs hxs hr ha hin hlen_ss hss hHs_len
              Hs_sub.2.2.1 Hs_sub.2.2.2.1 Hs_sub.2.2.2.2 hxs_nodup hss_pat⟩
        | flex G₁ ys₁ =>
          rw [hrhs, hty] at hrhs_wt
          cases hrhs_wt with
          | @flex _ _ σs _ _ hG₁ hlen_ys hys =>
            have hF_ne_G : F₁ ≠ G₁ := by
              intro hEq; subst hEq
              have hL_fv : F₁ ∈ eq₁.lhs.toTerm.fv := by
                rw [hΔ, nipkowTerm_toTerm_fv_flex]; exact Finset.mem_singleton_self _
              have hR_fv : F₁ ∈ eq₁.rhs.toTerm.fv := by
                rw [hrhs, nipkowTerm_toTerm_fv_flex]; exact Finset.mem_singleton_self _
              exact Finset.disjoint_left.mp hinv.2.2.2.2.1
                (mem_lhsVars_of_mem' (Q := eq₁ :: Q₀) List.mem_cons_self hL_fv)
                (mem_rhsVars_of_mem' (Q := eq₁ :: Q₀) List.mem_cons_self hR_fv)
            let zs := commonBoundVars xs₁ ys₁
            let ζs := svTargetTypes δ xs₁ τs hlen_xs zs
            let H_sub := hfresh.freshVar (mkArrow ζs (.base δ))
              (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
            have hzs_sub_xs : ∀ z ∈ zs, z ∈ xs₁ := fun z hz ↦ (commonBoundVars_mem_iff.mp hz).1
            have hzs_len : zs.length = ζs.length :=
              (svTargetTypes_length δ xs₁ τs hlen_xs zs).symm
            have hzs : ∀ (k : ℕ) (hk : k < zs.length),
                eq₁.ctx[zs[k]]? = some (ζs[k]'(hzs_len ▸ hk)) :=
              svTargetTypes_lookup hlen_xs hxs zs hzs_sub_xs
            have hxs_nodup : xs₁.Nodup := by
              have hp := eq₁.lhs_pat; rw [hΔ, isNipkowPattern_flex] at hp; exact hp
            have hzs_nodup : zs.Nodup := commonBoundVars_nodup hxs_nodup
            have hwt_F : NipkowTerm.WellTyped sig [] (projFlexTerm F xs₁ τs H_sub.1 zs)
                (mkArrow τs (.base δ)) :=
              projFlexTerm_wellTyped H_sub.2.2 hlen_xs hxs hzs_len hzs_sub_xs hzs
            have hwt_G : NipkowTerm.WellTyped sig [] (projFlexTerm F ys₁ σs H_sub.1 zs)
                (mkArrow σs (.base δ)) :=
              projFlexTerm_wellTyped H_sub.2.2 hlen_ys hys hzs_len
                (fun z hz ↦ (commonBoundVars_mem_iff.mp hz).2) hzs
            have hwt₂ : IsWellTypedPatternSubst sig
                (ve2Subst F₁ G₁ (projFlexTerm F xs₁ τs H_sub.1 zs)
                  (projFlexTerm F ys₁ σs H_sub.1 zs)) := by
              intro X t ht
              simp only [ve2Subst_apply'''] at ht
              split_ifs at ht with hXF hXG
              · subst hXF; cases ht; exact hF₁ ▸ hwt_F
              · subst hXG; cases ht; exact hG₁ ▸ hwt_G
            have hpat₂ : IsPatternPatternSubst
                (ve2Subst F₁ G₁ (projFlexTerm F xs₁ τs H_sub.1 zs)
                  (projFlexTerm F ys₁ σs H_sub.1 zs)) := by
              intro X t ht
              simp only [ve2Subst_apply'''] at ht
              split_ifs at ht with hXF hXG
              · cases ht; exact projFlexTerm_isNipkowPattern xs₁ τs H_sub.1 hzs_nodup hzs_sub_xs
              · cases ht; exact projFlexTerm_isNipkowPattern ys₁ σs H_sub.1 hzs_nodup
                  (fun z hz ↦ (commonBoundVars_mem_iff.mp hz).2)
            exact ⟨_, VarElimStep.ve2 hΔ hrhs hty hF_ne_G hF₁ hlen_xs hG₁ hlen_ys
              H_sub.2.1 hwt₂ hpat₂⟩

/-- Recursive completeness of `varelimsu` under `VarElimInv` with witness isolation and
provenance. -/
theorem varelimsu_complete_aux [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    (hfresh : HasFreshVars sig)
    (V₀ avoid₀ : Finset V) (k : ℕ) (U_avoid : Finset V) :
    ∀ (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V)
      (hinv : VarElimInv sig V₀ avoid₀ k Q φ avoid)
      {d : unitInterval} (_hd_pos : 0 < d)
      {τ : Subst B F V} (_hτ : IsWellTypedSubst sig τ)
      (_hdeg : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb Q) _hτ)
      (_hτ_none : ∀ X ∉ avoid, τ X = .fvar X)
      (_hτ_ran : ∀ X ∈ avoid, ∀ Z ∈ (τ X).fv, Z ∈ U_avoid → Z ∈ avoid₀),
      let res := varelimsu sig Q φ avoid
      res.1 = [] ∧
      ∃ (ψ : PatternSubst B F V) (hwt_ψ : IsWellTypedPatternSubst sig ψ),
        IsPatternPatternSubst ψ ∧
        (∀ X, etaLongBetaNorm ((varelimsu_inv sig V₀ avoid₀ k Q φ avoid hinv).1.toSubst X) =
          etaLongBetaNorm ((hinv.1.comp hwt_ψ).toSubst X)) ∧
        ∃ (τ_final : Subst B F V) (hτ_final : IsWellTypedSubst sig τ_final),
        (∀ X ∉ res.2.2, τ_final X = .fvar X) ∧
        (∀ X ∈ res.2.2, ∀ Z ∈ (τ_final X).fv, Z ∈ U_avoid → Z ∈ avoid₀) ∧
        (∀ X Z, Z ∈ (τ_final X).fv → ∃ Y, Z ∈ (τ Y).fv) ∧
        (∀ X ∈ avoid, τ_final X = τ X) ∧
        (∀ X ∈ avoid,
          d ≤ termSim TNorm.godel R_A (hasType_subst hτ_final (hwt_ψ.toSubst X)) (_hτ X)) := by
  intro Q
  induction Q using (InvImage.wf PatternUnifProb.rhsSizeMultiset
    Multiset.wellFounded_isDershowitzMannaLT).induction with
  | h Q ih =>
    intro φ avoid hinv d hd_pos τ hτ hdeg hτ_none hτ_ran
    have hve_eq := varelimsu_eq sig Q φ avoid
    cases hdet : varelimStepDet sig (Q, φ, avoid) with
    | none =>
      have hnil : Q = [] := by
        cases Q with
        | nil => rfl
        | cons eq₁ Q₀ =>
          exfalso
          obtain ⟨s', hstep⟩ := exists_varElimStep_of_sim_pos hA hfresh hinv hd_pos hτ hdeg
          rw [varelimStepDet_eq_none_iff] at hdet
          exact hdet ⟨s', hstep⟩
      subst hnil
      have hve : varelimsu sig [] φ avoid = ([], φ, avoid) := by rw [hve_eq, hdet]
      have hwt_id : IsWellTypedPatternSubst sig idPatternSubst :=
        fun _ _ h ↦ by simp [idPatternSubst_apply] at h
      have hpat_id : IsPatternPatternSubst (B := B) (F := F) (V := V) idPatternSubst :=
        fun _ _ h ↦ by simp [idPatternSubst_apply] at h
      refine ⟨by rw [hve], idPatternSubst, hwt_id, hpat_id, ?_,
        τ, hτ, by simpa [hve] using hτ_none, by simpa [hve] using hτ_ran,
        fun X Z hZ ↦ ⟨X, hZ⟩, fun _ _ ↦ rfl, fun X _ ↦ ?_⟩
      · intro X
        refine etaLongBetaNorm_congr_term ?_ _ _
        simp only [PatternSubst.toSubst_apply, hve, compPatternSubst_apply]
        cases φ X with
        | none => rfl
        | some u => simp only [NipkowTerm.subst_id]
      · have hsim_one :
            termSim TNorm.godel R_A (hasType_subst hτ (hwt_id.toSubst X)) (hτ X) = 1 :=
          termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
            (etaLongBetaNorm_congr_term
              (by simp [PatternSubst.toSubst_apply, idPatternSubst_apply]) _ _)
        rw [hsim_one]; exact le_top
    | some p =>
      rcases p with ⟨s', hstep⟩
      have hve : varelimsu sig Q φ avoid = varelimsu sig s'.1 s'.2.1 s'.2.2 := by
        rw [hve_eq, hdet]
      have hinv' := varElimStep_inv hinv hstep
      obtain ⟨ϑ, hwt_ϑ, hpat_ϑ, hφ', hsub_av, τ₁, hτ₁, hϑ_fv, hd₁, hτ₁_none, hτ₁_ran, hτ₁_prov,
        hτ₁_eq, hϑ_sim⟩ :=
        varElimStep_complete_step hA hR hinv hstep hd_pos hτ hdeg hτ_none hτ_ran
      obtain ⟨hs'_nil, ψ', hwt_ψ', hpat_ψ', hres_eq, τ_final, hτ_final, hτf_none, hτf_ran,
        hτf_prov, hτf_eq, hψ'_sim⟩ :=
        ih s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2 hinv' hd_pos hτ₁ hd₁ hτ₁_none hτ₁_ran
      let ψ := compPatternSubst ϑ ψ'
      have hwt_ψ : IsWellTypedPatternSubst sig ψ := hwt_ϑ.comp hwt_ψ'
      have hpat_ψ : IsPatternPatternSubst ψ :=
        IsPatternPatternSubst.comp hwt_ϑ hpat_ϑ hwt_ψ' hpat_ψ'
      refine ⟨by simpa [hve] using hs'_nil, ψ, hwt_ψ, hpat_ψ, ?_,
        τ_final, hτ_final, by simpa [hve] using hτf_none, by simpa [hve] using hτf_ran,
        fun X Z hZ ↦ ?_, fun X hX ↦ (hτf_eq X (hsub_av hX)).trans (hτ₁_eq X hX), fun X hX ↦ ?_⟩
      · intro X
        have h1 := hres_eq X
        have h0 : etaLongBetaNorm ((varelimsu_inv sig V₀ avoid₀ k Q φ avoid hinv).1.toSubst X) =
            etaLongBetaNorm
              ((varelimsu_inv sig V₀ avoid₀ k s'.1 s'.2.1 s'.2.2 hinv').1.toSubst X) :=
          etaLongBetaNorm_congr_term (by rw [hve]) _ _
        have h2 : etaLongBetaNorm ((hinv'.1.comp hwt_ψ').toSubst X) =
            etaLongBetaNorm (((hinv.1.comp hwt_ϑ).comp hwt_ψ').toSubst X) :=
          etaLongBetaNorm_congr_term (by rw [hφ']) _ _
        have h3 := etaLongBetaNorm_compPatternSubst (hinv.1.comp hwt_ϑ) hwt_ψ' X
        have h5 : etaLongBetaNorm (hasType_subst hwt_ψ'.toSubst ((hinv.1.comp hwt_ϑ).toSubst X)) =
            etaLongBetaNorm
              (hasType_subst hwt_ψ'.toSubst ((hinv.1.toSubst.comp hwt_ϑ.toSubst) X)) :=
          etaLongBetaNorm_subst_congr hwt_ψ'.toSubst _ _
            (etaLongBetaNorm_compPatternSubst hinv.1 hwt_ϑ X)
        have h6 :
            etaLongBetaNorm ((hinv.1.toSubst.comp (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst)) X) =
              etaLongBetaNorm (((hinv.1.toSubst.comp hwt_ϑ.toSubst).comp hwt_ψ'.toSubst) X) :=
          etaLongBetaNorm_congr_term (congrFun (compSubst_assoc _ _ _) X).symm _ _
        have h7 :
            etaLongBetaNorm
                (hasType_subst hwt_ψ'.toSubst ((hinv.1.toSubst.comp hwt_ϑ.toSubst) X)) =
              etaLongBetaNorm (((hinv.1.toSubst.comp hwt_ϑ.toSubst).comp hwt_ψ'.toSubst) X) := by
          have hc := etaLongBetaNorm_compSubst (hinv.1.toSubst.comp hwt_ϑ.toSubst)
            hwt_ψ'.toSubst (HasType.fvar : HasType sig [] (.fvar X) (sig.varType X))
          refine (etaLongBetaNorm_congr_term rfl _ _).trans
            (hc.symm.trans (etaLongBetaNorm_congr_term rfl _ _))
        have h8 : etaLongBetaNorm ((hinv.1.toSubst.comp hwt_ψ.toSubst) X) =
            etaLongBetaNorm ((hinv.1.toSubst.comp (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst)) X) := by
          have hsub_fv := etaLongBetaNorm_subst_congr_fv hwt_ψ.toSubst
            (hwt_ϑ.toSubst.comp hwt_ψ'.toSubst) (hinv.1.toSubst X)
            fun Y _ ↦ etaLongBetaNorm_compPatternSubst hwt_ϑ hwt_ψ' Y
          exact (etaLongBetaNorm_congr_term rfl _ _).trans
            (hsub_fv.trans (etaLongBetaNorm_congr_term rfl _ _))
        have h9 := etaLongBetaNorm_compPatternSubst hinv.1 hwt_ψ X
        exact h0.trans (h1.trans (h2.trans (h3.trans
          (h5.trans (h7.trans (h6.symm.trans (h8.symm.trans h9.symm)))))))
      · obtain ⟨W, hZW⟩ := hτf_prov X Z hZ
        exact hτ₁_prov W Z hZW
      · have hnorm_L :
            etaLongBetaNorm (hasType_subst hτ_final (hwt_ψ.toSubst X)) =
              etaLongBetaNorm (hasType_subst (hwt_ψ'.toSubst.comp hτ_final) (hwt_ϑ.toSubst X)) := by
          have h1 := etaLongBetaNorm_subst_congr hτ_final (hwt_ψ.toSubst X)
            ((hwt_ϑ.toSubst.comp hwt_ψ'.toSubst) X)
            (etaLongBetaNorm_compPatternSubst hwt_ϑ hwt_ψ' X)
          have h2 := etaLongBetaNorm_compSubst hwt_ψ'.toSubst hτ_final (hwt_ϑ.toSubst X)
          exact h1.trans ((etaLongBetaNorm_irrel _ _).trans h2.symm)
        have hmid :
            d ≤ termSim TNorm.godel R_A
              (hasType_subst (hwt_ψ'.toSubst.comp hτ_final) (hwt_ϑ.toSubst X))
              (hasType_subst hτ₁ (hwt_ϑ.toSubst X)) := by
          refine termSim_subst_congr_fv hA hR.isProximityRel
            (hwt_ψ'.toSubst.comp hτ_final) hτ₁ (hwt_ϑ.toSubst X) fun Y hY ↦ ?_
          have hY' := hϑ_fv X hX hY
          have hir := termSim_congr_eta TNorm.godel R_A
            (hasType_subst hτ_final (hwt_ψ'.toSubst Y)) (hτ₁ Y)
            ((hwt_ψ'.toSubst.comp hτ_final) Y) (hτ₁ Y)
            (etaLongBetaNorm_irrel _ _) rfl
          exact (hψ'_sim Y hY').trans_eq hir
        have hright := hϑ_sim X hX
        have htr := (termSim_similarity TNorm.godel hR
          (hasType_subst (hwt_ψ'.toSubst.comp hτ_final) (hwt_ϑ.toSubst X))
          (hasType_subst hτ₁ (hwt_ϑ.toSubst X)) (hτ X)).2.2
        rw [TNorm.godel_apply] at htr
        have hres_sim := (le_min hmid hright).trans htr
        have hcongr := termSim_congr_eta TNorm.godel R_A
          (hasType_subst hτ_final (hwt_ψ.toSubst X)) (hτ X)
          (hasType_subst (hwt_ψ'.toSubst.comp hτ_final) (hwt_ϑ.toSubst X)) (hτ X)
          hnorm_L rfl
        exact hres_sim.trans_eq hcongr.symm

private lemma varelimsu_none_of_mem_sdiff [DecidableEq V] (sig : Signature B F V)
    (V₀ avoid₀ : Finset V) (k : ℕ) {X : V} (hX0 : X ∈ avoid₀) (hXV : X ∉ V₀) :
    ∀ (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V),
      VarElimInv sig V₀ avoid₀ k Q φ avoid → φ X = none →
      (varelimsu sig Q φ avoid).2.1 X = none := by
  intro Q
  induction Q using (InvImage.wf PatternUnifProb.rhsSizeMultiset
    Multiset.wellFounded_isDershowitzMannaLT).induction with
  | h Q ih =>
    intro φ avoid hinv hφX
    rw [varelimsu_eq]
    cases hdet : varelimStepDet sig (Q, φ, avoid) with
    | none => exact hφX
    | some p =>
      rcases p with ⟨s', hstep⟩
      refine ih s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2
        (varElimStep_inv hinv hstep) ?_
      have hQ_fv : PatternUnifProb.fv Q ⊆ V₀ ∪ (avoid \ avoid₀) := hinv.2.2.2.2.2.2.2.2.1
      have hX_not_Q : X ∉ PatternUnifProb.fv Q := fun hm ↦ by
        rcases Finset.mem_union.mp (hQ_fv hm) with h | h
        · exact hXV h
        · exact (Finset.mem_sdiff.mp h).2 hX0
      cases hstep with
      | abs => exact hφX
      | @ve1 eq₁ Q₀ _ _ F₁ _ _ _ _ _ _ _ hlhs₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have hF₁ : F₁ ∈ PatternUnifProb.fv (eq₁ :: Q₀) := by
          rw [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁,
            nipkowTerm_toTerm_fv_flex]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        have hXF : X ≠ F₁ := fun heq ↦ hX_not_Q (heq ▸ hF₁)
        simp [compPatternSubst_apply, hφX, singlePatternSubst_apply, hXF]
      | @ve2 eq₁ Q₀ _ _ F₁ G₁ _ _ _ _ _ _ hlhs₁ hrhs₁ _ _ _ _ _ _ _ _ _ =>
        have hF₁ : F₁ ∈ PatternUnifProb.fv (eq₁ :: Q₀) := by
          rw [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁,
            nipkowTerm_toTerm_fv_flex]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        have hG₁ : G₁ ∈ PatternUnifProb.fv (eq₁ :: Q₀) := by
          rw [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hrhs₁,
            nipkowTerm_toTerm_fv_flex]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        have hXF : X ≠ F₁ := fun heq ↦ hX_not_Q (heq ▸ hF₁)
        have hXG : X ≠ G₁ := fun heq ↦ hX_not_Q (heq ▸ hG₁)
        simp [compPatternSubst_apply, hφX, ve2Subst_apply''', hXF, hXG]

/-- Completeness of `varelimsu` (`TR-DK-Fuzzy-hopu.tex`,
lines 703–710): if `eq : F₀(xs) ≃^? rhs` (`F₀ ∉ fv(rhs)`) has similarity `≥ d > 0` under a
well-typed substitution `τ` whose support lies in `avoid₀` and whose range inside `U_avoid` lies
in `avoid₀`, then `varelimsu sig [eq] idPatternSubst avoid₀` succeeds (`res.1 = []`) and its
restricted substitution `ϑ` extends via `τ_final` to agree with `τ` up to similarity `≥ d` on
`avoid₀`. -/
theorem varelimsu_complete [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    (hfresh : HasFreshVars sig)
    (eq : PatternUnifEq sig) (F₀ : V) (xs : List ℕ) (avoid₀ U_avoid : Finset V)
    (hlhs : eq.lhs = .flex F₀ xs) (hnotmem : F₀ ∉ eq.rhs.toTerm.fv)
    (hsub : insert F₀ eq.rhs.toTerm.fv ⊆ avoid₀)
    {d : unitInterval} (hd_pos : 0 < d)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg : d ≤ termSim TNorm.godel R_A (hasType_subst hτ eq.lhs_wt.toTerm_hasType)
      (hasType_subst hτ eq.rhs_wt.toTerm_hasType))
    (hτ_none : ∀ X ∉ avoid₀, τ X = .fvar X)
    (hτ_ran : ∀ X ∈ avoid₀, ∀ Z ∈ (τ X).fv, Z ∈ U_avoid → Z ∈ avoid₀) :
    let res := varelimsu sig [eq] idPatternSubst avoid₀
    let V₀ := insert F₀ eq.rhs.toTerm.fv
    let ϑ := restrictPatternSubst V₀ res.2.1
    res.1 = [] ∧
    ∃ (hwt_ϑ : IsWellTypedPatternSubst sig ϑ), IsPatternPatternSubst ϑ ∧
      ∃ (τ_final : Subst B F V) (hτ_final : IsWellTypedSubst sig τ_final),
      (∀ X ∈ avoid₀, (ϑ.toSubst X).fv ⊆ res.2.2) ∧
      (∀ X ∉ res.2.2, τ_final X = .fvar X) ∧
      (∀ X ∈ res.2.2, ∀ Z ∈ (τ_final X).fv, Z ∈ U_avoid → Z ∈ avoid₀) ∧
      (∀ X Z, Z ∈ (τ_final X).fv → ∃ Y, Z ∈ (τ Y).fv) ∧
      (∀ X ∈ avoid₀, τ_final X = τ X) ∧
      (∀ X ∈ avoid₀,
        d ≤ termSim TNorm.godel R_A (hasType_subst hτ_final (hwt_ϑ.toSubst X)) (hτ X)) := by
  let V₀ := insert F₀ eq.rhs.toTerm.fv
  have hinv := varElimInv_init sig eq F₀ xs avoid₀ hlhs hnotmem hsub
  have hdeg_prob : d ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb [eq]) hτ := by
    rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil,
      unifDegree_cons, unifDegree_nil, TNorm.one_right]
    exact hdeg
  obtain ⟨hnil, ψ, hwt_ψ, hpat_ψ, hres_eq, τ_final, hτ_final, hτf_none, hτf_ran, hτf_prov,
    hτf_eq, hsim⟩ :=
    varelimsu_complete_aux hA hR hfresh V₀ avoid₀ eq.rhs.toTerm.fv.card U_avoid
      [eq] idPatternSubst avoid₀ hinv hd_pos hτ hdeg_prob hτ_none hτ_ran
  have hspec := varelimsu_spec sig eq F₀ xs avoid₀ hlhs hnotmem hsub
  dsimp only at hspec
  refine ⟨hnil, hspec.1, hspec.2.1, τ_final, hτ_final, ?_, hτf_none, hτf_ran, hτf_prov, hτf_eq,
    ?_⟩
  · intro X hX
    rw [PatternSubst.toSubst_apply]
    cases h1 : restrictPatternSubst V₀ (varelimsu sig [eq] idPatternSubst avoid₀).2.1 X with
    | none =>
      simp only [Term.fv_fvar, Finset.singleton_subset_iff]
      exact hspec.2.2.1 hX
    | some u =>
      intro Y hY
      rcases Finset.mem_union.mp (hspec.2.2.2.1 X u h1 hY) with hYV | hYs
      · exact hspec.2.2.1 (hsub hYV)
      · exact (Finset.mem_sdiff.mp hYs).1
  · intro X hX
    have hcomp_id : (compPatternSubst idPatternSubst ψ).toSubst X = ψ.toSubst X := by
      simp [PatternSubst.toSubst_apply, compPatternSubst_apply, idPatternSubst_apply]
    have hrest_eq :
        (restrictPatternSubst V₀ (varelimsu sig [eq] idPatternSubst avoid₀).2.1).toSubst X =
          (varelimsu sig [eq] idPatternSubst avoid₀).2.1.toSubst X := by
      simp only [PatternSubst.toSubst_apply, restrictPatternSubst_apply]
      by_cases hXV : X ∈ V₀
      · rw [ite_eq_left hXV]
      · rw [ite_eq_right hXV, varelimsu_none_of_mem_sdiff sig V₀ avoid₀ eq.rhs.toTerm.fv.card
          hX hXV [eq] idPatternSubst avoid₀ hinv rfl]
    have hnorm_eq :
        etaLongBetaNorm (hspec.1.toSubst X) = etaLongBetaNorm (hwt_ψ.toSubst X) :=
      (etaLongBetaNorm_congr_term hrest_eq _ _).trans
        ((hres_eq X).trans (etaLongBetaNorm_congr_term hcomp_id _ _))
    have hcongr := termSim_congr_eta TNorm.godel R_A
      (hasType_subst hτ_final (hspec.1.toSubst X)) (hτ X)
      (hasType_subst hτ_final (hwt_ψ.toSubst X)) (hτ X)
      (etaLongBetaNorm_subst_congr hτ_final _ _ hnorm_eq) rfl
    exact (hsim X hX).trans_eq hcongr.symm

end VarElimComplete

end Papers.arxiv_2507_13208
