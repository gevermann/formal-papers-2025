module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.KZInjectivity

/-!
# Proofs of Lemma `\ref{keylem}`, Proposition `\ref{P1}`, and Proposition `\ref{P2}`

This module formalizes Subsection 3.1 (`\label{Mnstruct}`, lines 577–721) of Dan Segal's
*On some relatively free pro-$p$ groups* (`arXiv:2505.04816`), establishing:

1. **Lemma `\ref{keylem}` (`quotientD2D3_inter_zeta`, `quotientD2D3_inter_delta`)**:
   $M_2 \cap S\zeta = M_2(x - 1)$ and $M_2 \cap \Delta = M_2(X - 1)$ inside
   $S = \mathbb{Z}_p[[X \times X]]$.
2. **Proposition `\ref{MxiintersectMeta}` & Proposition `\ref{P1}`(ii)–(v)**:
   - $M_2$ is torsion-free as an $R$-module (`prop_P1_ii`).
   - $M_i(x - 1) \cap M_i(y - 1) = M_i(x - 1)(y - 1)$ for $i = 1, 2$
     (`prop_P1_iii_M1`, `prop_MxiintersectMeta`).
   - $\bigcap_{1 \neq g \in X} M_i(g - 1) = 0$ for $i = 1, 2$
     (`prop_P1_iv_M1`, `prop_P1_iv_M2`).
   - $M_2 / [M_2, F]$ is torsion-free as a $\mathbb{Z}_p$-module (`prop_P1_v`).
3. **Proposition `\ref{P2}` (`subgroupC`, `subgroupN`)**:
   The symmetric and anti-symmetric subspaces $R_+ = \{r \in R \mid r = r^\ast\}$ and
   $R_- = \{r \in R \mid r = -r^\ast\}$ lift to subgroups $C, N \le D$ containing $D_2$ such
   that $C/Q = \mathrm{C}_{D/Q}(uQ) = \mathrm{C}_{D/Q}(aQ)$ for all $a \in C \setminus D_2$,
   $N/Q = \mathrm{C}_{D/Q}(bQ)$ for all $b \in N \setminus D_2$, $C \cap N = D_2$, and
   $D^2 \subseteq C N D_2$.

## Main declarations

* `Papers.arxiv_2505_04816.quotientD2D3_inter_zeta`,
  `Papers.arxiv_2505_04816.quotientD2D3_inter_zeta_iff`,
  `Papers.arxiv_2505_04816.range_kzTheta_inter_diagZeta`,
  `Papers.arxiv_2505_04816.quotientD2D3_inter_delta`,
  `Papers.arxiv_2505_04816.quotientD2D3_inter_delta_iff`,
  `Papers.arxiv_2505_04816.range_kzTheta_inter_delta`: Lemma `\ref{keylem}`.
* `Papers.arxiv_2505_04816.prop_P1_ii`, `Papers.arxiv_2505_04816.prop_MxiintersectMeta`,
  `Papers.arxiv_2505_04816.prop_P1_iii_M1`, `Papers.arxiv_2505_04816.prop_P1_iv_M1`,
  `Papers.arxiv_2505_04816.prop_P1_iv_M2`, `Papers.arxiv_2505_04816.prop_P1_v`:
  Proposition `\ref{P1}`(ii)–(v) and Proposition `\ref{MxiintersectMeta}`.
* `Papers.arxiv_2505_04816.starInv`, `Papers.arxiv_2505_04816.augPi`,
  `Papers.arxiv_2505_04816.subgroupC`, `Papers.arxiv_2505_04816.subgroupN`:
  involution $\ast$, augmentation $\pi : S \to R$, and subgroups $C, N$ of Proposition `\ref{P2}`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, lines 577–721):
  - Lemma `\ref{keylem}` (lines 593–600): `quotientD2D3_inter_zeta`, `quotientD2D3_inter_zeta_iff`,
    `range_kzTheta_inter_diagZeta`, `quotientD2D3_inter_delta`, `quotientD2D3_inter_delta_iff`,
    `range_kzTheta_inter_delta`.
  - Proposition `\ref{MxiintersectMeta}` (lines 605–634): `prop_MxiintersectMeta`.
  - Proposition `\ref{P1}`(ii)–(v) (lines 104–126 & 638–657): `prop_P1_ii`, `prop_P1_iii_M1`,
    `prop_P1_iv_M1`, `prop_P1_iv_M2`, `prop_P1_v`.
  - Proposition `\ref{P2}` (lines 131–146 & 659–721): `starInv`, `augPi`, `subgroupC`,
    `subgroupN`, `commU_mem_subgroupC`, `subgroupC_inf_subgroupN`,
    `sq_mem_subgroupC_mul_subgroupN`, `centralizer_mod_Q_iff_subgroupC`,
    `centralizer_mod_Q_iff_subgroupN`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti Multiplicative Additive
open scoped MvPowerSeries.WithPiTopology commutatorElement

namespace Papers.arxiv_2505_04816

/-! ### 1. Lemma `\ref{keylem}`: Intersections $M_2 \cap S\zeta$ and $M_2 \cap \Delta$ -/

section KeyLemma

variable (p : ℕ) [Fact p.Prime]

private lemma renameEquiv_apply_eq {R : Type*} [CommRing R] {σ τ : Type*}
    (e : σ ≃ τ) (f : MvPowerSeries σ R) :
    MvPowerSeries.renameEquiv R e f = MvPowerSeries.rename e f := rfl

private lemma diagIwasawaTwo_mul_comm (a b : DiagIwasawaTwo p) : a * b = b * a :=
  (iwasawaTwoProdMvPowerSeriesEquiv p).injective (by simp [mul_comm])

private lemma iwasawaAlgebraTwo_mul_comm (a b : IwasawaAlgebraTwo p) : a * b = b * a :=
  (iwasawaTwoMvPowerSeriesEquiv p).injective (by simp [mul_comm])

private lemma continuous_iwasawaTwoProdMvPowerSeriesEquiv :
    Continuous (iwasawaTwoProdMvPowerSeriesEquiv p) := by
  let _ : CompactSpace (AbelianQuot p) :=
    Homeomorph.compactSpace (abelianQuotTopEquiv p).symm.toHomeomorph
  let _ : T2Space (AbelianQuot p) :=
    Homeomorph.t2Space (abelianQuotTopEquiv p).symm.toHomeomorph
  let _ : CompactSpace (MvPowerSeries (Fin 4) ℤ_[p]) :=
    inferInstanceAs (CompactSpace ((Fin 4 →₀ ℕ) → ℤ_[p]))
  have hsymm_cont : Continuous (iwasawaTwoProdMvPowerSeriesEquiv p).symm := by
    have heq : ⇑(iwasawaTwoProdMvPowerSeriesEquiv p).symm =
        ⇑(completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotProdTopEquiv p).symm) ∘
          ⇑(mvEvalCoord p 4) := by
      funext x
      rw [iwasawaTwoProdMvPowerSeriesEquiv_def, AlgEquiv.symm_trans_apply,
        completedGroupAlgebra.domCongr_symm]
      rfl
    rw [heq]
    have hdom : Continuous
        (completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotProdTopEquiv p).symm) := by
      rw [completedGroupAlgebra.coe_domCongr]
      exact completedGroupAlgebra.continuous_map ℤ_[p] _ _
    exact hdom.comp (MvPowerSeries.continuous_aeval (R := ℤ_[p]) (evalCoordHasEval p 4))
  exact (hsymm_cont.homeoOfEquivCompactToT2
    (f := (iwasawaTwoProdMvPowerSeriesEquiv p).symm.toEquiv)).symm.continuous

private def diagToSSeriesPerm : Equiv.Perm (Fin 4) :=
  { toFun := ![2, 0, 3, 1]
    invFun := ![1, 3, 0, 2]
    left_inv := fun i ↦ by fin_cases i <;> decide
    right_inv := fun i ↦ by fin_cases i <;> decide }

private noncomputable def diagToSSeriesEquiv : DiagIwasawaTwo p ≃ₐ[ℤ_[p]] SSeries p 2 :=
  (iwasawaTwoProdMvPowerSeriesEquiv p).trans
    (MvPowerSeries.renameEquiv ℤ_[p] diagToSSeriesPerm)

private lemma diagEmbed_xBar_sub_one :
    diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) = diagZeta p := by
  rw [map_sub, diagEmbed_of, map_one, diagZeta_def]

private lemma diagEmbed_yBar_sub_one :
    diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) = diagTau p := by
  rw [map_sub, diagEmbed_of, map_one, diagTau_def]

private lemma diagToSSeriesEquiv_diagZeta :
    diagToSSeriesEquiv p (diagZeta p) = zetaElem p 2 := by
  have hof : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (xBar p, xBar p) =
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) ((genX p : AbelianQuot p), 1) *
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
          (1, (genX p : AbelianQuot p)) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]; rfl
  have h0 : diagToSSeriesPerm 0 = idxX1 2 := by decide
  have h2 : diagToSSeriesPerm 2 = idxX2 2 := by decide
  dsimp only [diagToSSeriesEquiv]
  rw [AlgEquiv.trans_apply, diagZeta_def, hof, map_sub, map_mul, map_one,
    iwasawaTwoProdMvPowerSeriesEquiv_genX_fst, iwasawaTwoProdMvPowerSeriesEquiv_genX_snd,
    map_sub, map_mul, map_add, map_add, map_one, renameEquiv_apply_eq, renameEquiv_apply_eq,
    MvPowerSeries.rename_X, MvPowerSeries.rename_X, h0, h2, zetaElem_def, varXi1_def, varXi2_def]
  ring

private lemma diagToSSeriesEquiv_diagTau :
    diagToSSeriesEquiv p (diagTau p) = tauElem p := by
  have hof : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (yBar p, yBar p) =
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) ((genY p : AbelianQuot p), 1) *
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
          (1, (genY p : AbelianQuot p)) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]; rfl
  have h1 : diagToSSeriesPerm 1 = 0 := by decide
  have h3 : diagToSSeriesPerm 3 = 1 := by decide
  dsimp only [diagToSSeriesEquiv]
  rw [AlgEquiv.trans_apply, diagTau_def, hof, map_sub, map_mul, map_one,
    iwasawaTwoProdMvPowerSeriesEquiv_genY_fst, iwasawaTwoProdMvPowerSeriesEquiv_genY_snd,
    map_sub, map_mul, map_add, map_add, map_one, renameEquiv_apply_eq, renameEquiv_apply_eq,
    MvPowerSeries.rename_X, MvPowerSeries.rename_X, h1, h3, tauElem_def]
  ring

private lemma diagToSSeriesEquiv_diagSwap (s : DiagIwasawaTwo p) :
    diagToSSeriesEquiv p (diagSwap p s) = gammaAlgEquiv sigmaTwo (diagToSSeriesEquiv p s) := by
  let lhs : DiagIwasawaTwo p →ₐ[ℤ_[p]] SSeries p 2 :=
    (diagToSSeriesEquiv p).toAlgHom.comp (diagSwap p).toAlgHom
  let rhs : DiagIwasawaTwo p →ₐ[ℤ_[p]] SSeries p 2 :=
    (gammaAlgEquiv sigmaTwo).toAlgHom.comp (diagToSSeriesEquiv p).toAlgHom
  have hgen4 :
      (lhs (completedGroupAlgebra.of ℤ_[p] _ ((genX p : AbelianQuot p), 1)) =
        rhs (completedGroupAlgebra.of ℤ_[p] _ ((genX p : AbelianQuot p), 1))) ∧
      (lhs (completedGroupAlgebra.of ℤ_[p] _ ((genY p : AbelianQuot p), 1)) =
        rhs (completedGroupAlgebra.of ℤ_[p] _ ((genY p : AbelianQuot p), 1))) ∧
      (lhs (completedGroupAlgebra.of ℤ_[p] _ (1, (genX p : AbelianQuot p))) =
        rhs (completedGroupAlgebra.of ℤ_[p] _ (1, (genX p : AbelianQuot p)))) ∧
      (lhs (completedGroupAlgebra.of ℤ_[p] _ (1, (genY p : AbelianQuot p))) =
        rhs (completedGroupAlgebra.of ℤ_[p] _ (1, (genY p : AbelianQuot p)))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : diagToSSeriesPerm 0 = 2 := by decide
      have h2 : diagToSSeriesPerm 2 = 3 := by decide
      have hs : gammaSwap sigmaTwo 2 = 3 := by decide
      dsimp only [lhs, rhs, diagToSSeriesEquiv]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
        Function.comp_apply, diagSwap_of, iwasawaTwoProdMvPowerSeriesEquiv_genX_snd,
        iwasawaTwoProdMvPowerSeriesEquiv_genX_fst, map_add, map_one, renameEquiv_apply_eq,
        MvPowerSeries.rename_X, h2, h0, gammaAlgEquiv_def, hs]
    · have h1 : diagToSSeriesPerm 1 = 0 := by decide
      have h3 : diagToSSeriesPerm 3 = 1 := by decide
      have hs : gammaSwap sigmaTwo 0 = 1 := by decide
      dsimp only [lhs, rhs, diagToSSeriesEquiv]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
        Function.comp_apply, diagSwap_of, iwasawaTwoProdMvPowerSeriesEquiv_genY_snd,
        iwasawaTwoProdMvPowerSeriesEquiv_genY_fst, map_add, map_one, renameEquiv_apply_eq,
        MvPowerSeries.rename_X, h3, h1, gammaAlgEquiv_def, hs]
    · have h0 : diagToSSeriesPerm 0 = 2 := by decide
      have h2 : diagToSSeriesPerm 2 = 3 := by decide
      have hs : gammaSwap sigmaTwo 3 = 2 := by decide
      dsimp only [lhs, rhs, diagToSSeriesEquiv]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
        Function.comp_apply, diagSwap_of, iwasawaTwoProdMvPowerSeriesEquiv_genX_fst,
        iwasawaTwoProdMvPowerSeriesEquiv_genX_snd, map_add, map_one, renameEquiv_apply_eq,
        MvPowerSeries.rename_X, h0, h2, gammaAlgEquiv_def, hs]
    · have h1 : diagToSSeriesPerm 1 = 0 := by decide
      have h3 : diagToSSeriesPerm 3 = 1 := by decide
      have hs : gammaSwap sigmaTwo 1 = 0 := by decide
      dsimp only [lhs, rhs, diagToSSeriesEquiv]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
        Function.comp_apply, diagSwap_of, iwasawaTwoProdMvPowerSeriesEquiv_genY_fst,
        iwasawaTwoProdMvPowerSeriesEquiv_genY_snd, map_add, map_one, renameEquiv_apply_eq,
        MvPowerSeries.rename_X, h1, h3, gammaAlgEquiv_def, hs]
  have hcont_lhs : Continuous ⇑lhs :=
    ((continuous_renameEquiv_fin diagToSSeriesPerm).comp
      (continuous_iwasawaTwoProdMvPowerSeriesEquiv p)).comp (continuous_diagSwap p)
  have hcont_rhs : Continuous ⇑rhs :=
    (continuous_renameEquiv_fin (gammaSwap sigmaTwo)).comp
      ((continuous_renameEquiv_fin diagToSSeriesPerm).comp
        (continuous_iwasawaTwoProdMvPowerSeriesEquiv p))
  have hall_ab : ∀ a : AbelianQuot p,
      lhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a, 1)) =
        rhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a, 1)) := by
    let E_eq : Subgroup (AbelianQuot p) :=
      { carrier := {a |
            lhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a, 1)) =
            rhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a, 1))}
        one_mem' := by
          change lhs (completedGroupAlgebra.of ℤ_[p] _ (1 : AbelianQuot p × AbelianQuot p)) =
            rhs (completedGroupAlgebra.of ℤ_[p] _ (1 : AbelianQuot p × AbelianQuot p))
          rw [map_one, map_one, map_one]
        mul_mem' := fun {a b} ha hb ↦ by
          have hm : ((a * b : AbelianQuot p), (1 : AbelianQuot p)) = (a, 1) * (b, 1) := by
            rw [Prod.mk_mul_mk, mul_one]
          change lhs (completedGroupAlgebra.of ℤ_[p] _ (a * b, 1)) =
            rhs (completedGroupAlgebra.of ℤ_[p] _ (a * b, 1))
          rw [hm, map_mul, map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha ↦ by
          have hi : ((a⁻¹ : AbelianQuot p), (1 : AbelianQuot p)) = (a, 1)⁻¹ := by
            rw [Prod.inv_mk, inv_one]
          have hm1 : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a, 1) *
              completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a⁻¹, 1) = 1 := by
            rw [← map_mul, hi, mul_inv_cancel, map_one]
          have hm2 : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a⁻¹, 1) *
              completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a, 1) = 1 := by
            rw [← map_mul, hi, inv_mul_cancel, map_one]
          have hu : IsUnit (lhs (completedGroupAlgebra.of ℤ_[p]
              (AbelianQuot p × AbelianQuot p) (a, 1))) :=
            ⟨⟨lhs (completedGroupAlgebra.of ℤ_[p] _ (a, 1)),
              lhs (completedGroupAlgebra.of ℤ_[p] _ (a⁻¹, 1)),
              by rw [← map_mul, hm1, map_one],
              by rw [← map_mul, hm2, map_one]⟩, rfl⟩
          apply hu.mul_left_cancel
          rw [← map_mul, hm1, map_one, ha, ← map_mul, hm1, map_one] }
    have hE_cl : IsClosed (E_eq : Set (AbelianQuot p)) :=
      isClosed_eq
        (hcont_lhs.comp ((completedGroupAlgebra.continuous_of ℤ_[p] _).comp
          (continuous_id.prodMk continuous_const)))
        (hcont_rhs.comp ((completedGroupAlgebra.continuous_of ℤ_[p] _).comp
          (continuous_id.prodMk continuous_const)))
    have hE_top : (⊤ : Subgroup (AbelianQuot p)) ≤ E_eq := by
      have hgen_ab : (Subgroup.closure ({(genX p : AbelianQuot p), (genY p : AbelianQuot p)} :
          Set (AbelianQuot p))).topologicalClosure = ⊤ := by
        rw [eq_top_iff]; intro x _
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
        have hf := topologicalClosure_closure_genX_genY p
        rw [eq_top_iff] at hf
        let q := QuotientGroup.mk' (derivedSubgroup p)
        have hmap_le :
            (Subgroup.closure ({genX p, genY p} : Set (freeProPTwo p))).topologicalClosure.map q ≤
              (Subgroup.closure ({(genX p : AbelianQuot p), (genY p : AbelianQuot p)} :
                Set (AbelianQuot p))).topologicalClosure := by
          rw [Subgroup.map_le_iff_le_comap]
          refine Subgroup.topologicalClosure_minimal _ ?_
            ((Subgroup.isClosed_topologicalClosure _).preimage QuotientGroup.continuous_mk)
          rw [Subgroup.closure_le]
          rintro z (rfl | rfl) <;>
            exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp [q]))
        exact hmap_le ⟨f, hf (Subgroup.mem_top f), rfl⟩
      rw [← hgen_ab]
      refine Subgroup.topologicalClosure_minimal _ ?_ hE_cl
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact hgen4.1
      · exact hgen4.2.1
    exact fun a ↦ hE_top (Subgroup.mem_top a)
  have hall_ab2 : ∀ b : AbelianQuot p,
      lhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, b)) =
        rhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, b)) := by
    intro b
    have h1 := congrArg (gammaAlgEquiv sigmaTwo) (hall_ab b)
    have hlhs_swap : gammaAlgEquiv sigmaTwo
        (lhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (b, 1))) =
        rhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, b)) := by
      simp only [lhs, rhs, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        diagSwap_of]
    have hrhs_swap : gammaAlgEquiv sigmaTwo
        (rhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (b, 1))) =
        lhs (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, b)) := by
      simp only [lhs, rhs, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        diagSwap_of, gammaAlgEquiv_involutive sigmaTwo_involutive]
    rw [hlhs_swap, hrhs_swap] at h1; exact h1.symm
  have hsub : ((Submodule.span ℤ_[p]
      (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)))) :
        Set (DiagIwasawaTwo p)) ⊆ {x | lhs x = rhs x} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨g, rfl⟩ := hg
      have hg_split : g = (g.1, 1) * (1, g.2) := by
        rw [Prod.mk_mul_mk, mul_one, one_mul]
      change lhs (completedGroupAlgebra.of ℤ_[p] _ g) = rhs (completedGroupAlgebra.of ℤ_[p] _ g)
      rw [hg_split, map_mul, map_mul, map_mul, hall_ab g.1, hall_ab2 g.2]
    | zero => simp
    | add _ _ _ _ ih1 ih2 =>
      rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add, ih1, ih2, map_add]
    | smul c _ _ ih =>
      rw [Set.mem_ofPred_eq] at ih ⊢; rw [map_smul, ih, map_smul]
  change s ∈ {x | lhs x = rhs x}
  rw [← (isClosed_eq hcont_lhs hcont_rhs).closure_eq]
  exact closure_mono hsub
    ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p × AbelianQuot p)).closure_eq ▸
      Set.mem_univ s)

private lemma gammaAlgEquiv_tauElem_local :
    gammaAlgEquiv sigmaTwo (tauElem p) = tauElem p := by
  have hdt : diagSwap p (diagTau p) = diagTau p := by
    rw [diagTau_def, map_sub, diagSwap_of, map_one]
  rw [← diagToSSeriesEquiv_diagTau, ← diagToSSeriesEquiv_diagSwap, hdt]

/-- **Lemma `\ref{keylem}`(i)**: `M₂ ∩ Sζ = M₂(x - 1)` inside `DiagIwasawaTwo p`. -/
theorem quotientD2D3_inter_zeta (m : Additive (QuotientD2D3 p)) (a : DiagIwasawaTwo p)
    (h : kzTheta p m = a * diagZeta p) :
    let _ := moduleQuotientD2D3 p
    ∃ c : Additive (QuotientD2D3 p),
      m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c := by
  let _ := moduleQuotientD2D3 p
  obtain ⟨s, hs⟩ := (range_kzTheta p).subset ⟨m, rfl⟩
  dsimp only at hs
  rw [← hs] at h
  have hS := congrArg (diagToSSeriesEquiv p) h
  rw [map_sub, diagToSSeriesEquiv_diagSwap, map_mul, diagToSSeriesEquiv_diagZeta] at hS
  obtain ⟨c0, hc0⟩ := skewSym_inter_zeta sigmaTwo_involutive hS
  let cS : DiagIwasawaTwo p := (diagToSSeriesEquiv p).symm c0
  have ha_eq : a = cS - diagSwap p cS := by
    apply (diagToSSeriesEquiv p).injective
    rw [map_sub, diagToSSeriesEquiv_diagSwap, AlgEquiv.apply_symm_apply]; exact hc0
  obtain ⟨c, hc⟩ := (range_kzTheta p).symm.subset ⟨cS, rfl⟩
  dsimp only at hc
  refine ⟨c, ?_⟩
  apply kzTheta_injective p
  rw [kzTheta_smul, diagEmbed_xBar_sub_one, hc, ← ha_eq, ← h, hs]

/-- **Lemma `\ref{keylem}`(ii)**: `M₂ ∩ Δ = M₂(X - 1)` inside `DiagIwasawaTwo p`. -/
theorem quotientD2D3_inter_delta (m : Additive (QuotientD2D3 p)) (a b : DiagIwasawaTwo p)
    (h : kzTheta p m = a * diagZeta p + b * diagTau p) :
    let _ := moduleQuotientD2D3 p
    ∃ c₁ c₂ : Additive (QuotientD2D3 p),
      m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c₁ +
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c₂ := by
  let _ := moduleQuotientD2D3 p
  obtain ⟨s, hs⟩ := (range_kzTheta p).subset ⟨m, rfl⟩
  dsimp only at hs
  rw [← hs] at h
  have hS : skew sigmaTwo (diagToSSeriesEquiv p s) =
      diagToSSeriesEquiv p b * tauElem p + diagToSSeriesEquiv p a * zetaElem p 2 := by
    have h0 := congrArg (diagToSSeriesEquiv p) h
    rw [map_sub, diagToSSeriesEquiv_diagSwap, map_add, map_mul, map_mul,
      diagToSSeriesEquiv_diagZeta, diagToSSeriesEquiv_diagTau] at h0
    rw [skew_def, h0, add_comm]
  obtain ⟨u0, v0, huv0⟩ := skewSym_inter_tau_add_zeta hS
  let uS : DiagIwasawaTwo p := (diagToSSeriesEquiv p).symm v0
  let vS : DiagIwasawaTwo p := (diagToSSeriesEquiv p).symm u0
  obtain ⟨c₁, hc₁⟩ := (range_kzTheta p).symm.subset ⟨uS, rfl⟩
  obtain ⟨c₂, hc₂⟩ := (range_kzTheta p).symm.subset ⟨vS, rfl⟩
  dsimp only at hc₁ hc₂
  have hab_eq : a * diagZeta p + b * diagTau p =
      (uS - diagSwap p uS) * diagZeta p + (vS - diagSwap p vS) * diagTau p := by
    apply (diagToSSeriesEquiv p).injective
    have hlhs : diagToSSeriesEquiv p (a * diagZeta p + b * diagTau p) =
        skew sigmaTwo (diagToSSeriesEquiv p s) := by
      rw [map_add, map_mul, map_mul, diagToSSeriesEquiv_diagZeta, diagToSSeriesEquiv_diagTau,
        add_comm, ← hS]
    have hu : diagToSSeriesEquiv p uS = v0 := (diagToSSeriesEquiv p).apply_symm_apply v0
    have hv : diagToSSeriesEquiv p vS = u0 := (diagToSSeriesEquiv p).apply_symm_apply u0
    have hrhs : diagToSSeriesEquiv p
        ((uS - diagSwap p uS) * diagZeta p + (vS - diagSwap p vS) * diagTau p) =
        skew sigmaTwo (u0 * tauElem p + v0 * zetaElem p 2) := by
      have h1 : diagToSSeriesEquiv p (uS - diagSwap p uS) = v0 - gammaAlgEquiv sigmaTwo v0 := by
        rw [map_sub, diagToSSeriesEquiv_diagSwap, hu]
      have h2 : diagToSSeriesEquiv p (vS - diagSwap p vS) = u0 - gammaAlgEquiv sigmaTwo u0 := by
        rw [map_sub, diagToSSeriesEquiv_diagSwap, hv]
      have h3 : skew sigmaTwo (u0 * tauElem p) =
          (u0 - gammaAlgEquiv sigmaTwo u0) * tauElem p := by
        rw [skew_def, map_mul, gammaAlgEquiv_tauElem_local p, sub_mul]
      have h4 : skew sigmaTwo (v0 * zetaElem p 2) =
          (v0 - gammaAlgEquiv sigmaTwo v0) * zetaElem p 2 := by
        rw [skew_def, map_mul, gammaAlgEquiv_zetaElem, sub_mul]
      have hskew_add : skew sigmaTwo (u0 * tauElem p + v0 * zetaElem p 2) =
          skew sigmaTwo (u0 * tauElem p) + skew sigmaTwo (v0 * zetaElem p 2) := by
        simp only [skew_def, map_add]; abel
      rw [map_add, map_mul, map_mul, h1, h2, diagToSSeriesEquiv_diagZeta,
        diagToSSeriesEquiv_diagTau, hskew_add, h3, h4, add_comm]
    rw [hlhs, hrhs, huv0]
  refine ⟨c₁, c₂, ?_⟩
  apply kzTheta_injective p
  rw [map_add, kzTheta_smul, kzTheta_smul, diagEmbed_xBar_sub_one, diagEmbed_yBar_sub_one,
    hc₁, hc₂, ← hs, h, hab_eq]

/-- **Lemma `\ref{keylem}`(i)** (elementwise biconditional): `kzTheta p m ∈ Sζ` if and only if
`m ∈ M₂(x - 1)`. -/
theorem quotientD2D3_inter_zeta_iff (m : Additive (QuotientD2D3 p)) :
    let _ := moduleQuotientD2D3 p
    (∃ a : DiagIwasawaTwo p, kzTheta p m = a * diagZeta p) ↔
      ∃ c : Additive (QuotientD2D3 p),
        m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c := by
  let _ := moduleQuotientD2D3 p
  refine ⟨fun ⟨a, ha⟩ ↦ quotientD2D3_inter_zeta p m a ha, ?_⟩
  rintro ⟨c, rfl⟩
  exact ⟨kzTheta p c, by rw [kzTheta_smul, diagEmbed_xBar_sub_one]⟩

/-- **Lemma `\ref{keylem}`(i)** (set equality): `M₂ ∩ Sζ = M₂(x - 1)` inside
`DiagIwasawaTwo p`. -/
theorem range_kzTheta_inter_diagZeta :
    let _ := moduleQuotientD2D3 p
    Set.range (kzTheta p) ∩ {s : DiagIwasawaTwo p | ∃ a, s = a * diagZeta p} =
      kzTheta p '' {m : Additive (QuotientD2D3 p) |
        ∃ c : Additive (QuotientD2D3 p),
          m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c} := by
  let _ := moduleQuotientD2D3 p
  ext s
  constructor
  · rintro ⟨⟨m, rfl⟩, a, ha⟩
    exact ⟨m, (quotientD2D3_inter_zeta_iff p m).mp ⟨a, ha⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, rfl⟩, (quotientD2D3_inter_zeta_iff p m).mpr hm⟩

/-- **Lemma `\ref{keylem}`(ii)** (elementwise biconditional): `kzTheta p m ∈ Δ = Sζ + Sτ` if and
only if `m ∈ M₂(x - 1) + M₂(y - 1) = M₂(X - 1)`. -/
theorem quotientD2D3_inter_delta_iff (m : Additive (QuotientD2D3 p)) :
    let _ := moduleQuotientD2D3 p
    (∃ a b : DiagIwasawaTwo p, kzTheta p m = a * diagZeta p + b * diagTau p) ↔
      ∃ c₁ c₂ : Additive (QuotientD2D3 p),
        m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c₁ +
          (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c₂ := by
  let _ := moduleQuotientD2D3 p
  refine ⟨fun ⟨a, b, hab⟩ ↦ quotientD2D3_inter_delta p m a b hab, ?_⟩
  rintro ⟨c₁, c₂, rfl⟩
  refine ⟨kzTheta p c₁, kzTheta p c₂, ?_⟩
  rw [map_add, kzTheta_smul, kzTheta_smul, diagEmbed_xBar_sub_one, diagEmbed_yBar_sub_one]

/-- **Lemma `\ref{keylem}`(ii)** (set equality): `M₂ ∩ Δ = M₂(X - 1)` inside
`DiagIwasawaTwo p`. -/
theorem range_kzTheta_inter_delta :
    let _ := moduleQuotientD2D3 p
    Set.range (kzTheta p) ∩
        {s : DiagIwasawaTwo p | ∃ a b, s = a * diagZeta p + b * diagTau p} =
      kzTheta p '' {m : Additive (QuotientD2D3 p) |
        ∃ c₁ c₂ : Additive (QuotientD2D3 p),
          m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c₁ +
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c₂} := by
  let _ := moduleQuotientD2D3 p
  ext s
  constructor
  · rintro ⟨⟨m, rfl⟩, a, b, hab⟩
    exact ⟨m, (quotientD2D3_inter_delta_iff p m).mp ⟨a, b, hab⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, rfl⟩, (quotientD2D3_inter_delta_iff p m).mpr hm⟩

end KeyLemma

/-! ### 2. Proposition `\ref{MxiintersectMeta}` and Proposition `\ref{P1}`(ii)–(v) -/

section PropositionP1

variable (p : ℕ) [Fact p.Prime]

/-- **Proposition `\ref{P1}`(ii)**: `M₂ = Additive (QuotientD2D3 p)` is torsion-free as an
`IwasawaAlgebraTwo p`-module. -/
theorem prop_P1_ii (r : IwasawaAlgebraTwo p) (m : Additive (QuotientD2D3 p))
    (h : let _ := moduleQuotientD2D3 p; r • m = 0) : r = 0 ∨ m = 0 := by
  let _ := moduleQuotientD2D3 p
  dsimp only at h
  have hθ := congrArg (kzTheta p) h
  rw [kzTheta_smul, map_zero, diagIwasawaTwo_mul_comm] at hθ
  rcases diagIwasawaTwo_torsionFree p r (kzTheta p m) hθ with hr | hm
  · exact Or.inl hr
  · exact Or.inr (kzTheta_injective p (hm.trans (map_zero (kzTheta p)).symm))

private lemma xBar_sub_one_ne_zero :
    completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1 ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (iwasawaTwoMvPowerSeriesEquiv p) h0
  rw [map_sub, map_one, xBar_def, iwasawaTwoMvPowerSeriesEquiv_genX, add_sub_cancel_left,
    map_zero] at h1
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h1
  simp at hc

private lemma yBar_sub_one_ne_zero :
    completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1 ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (iwasawaTwoMvPowerSeriesEquiv p) h0
  rw [map_sub, map_one, yBar_def, iwasawaTwoMvPowerSeriesEquiv_genY, add_sub_cancel_left,
    map_zero] at h1
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 1 1)) h1
  simp at hc

/-- **Proposition `\ref{MxiintersectMeta}`** and **Proposition `\ref{P1}`(iii)** for `i = 2`:
if `a(x - 1) = b(y - 1)` in `M₂`, then `a = c(y - 1)` and `b = c(x - 1)` for some `c ∈ M₂`. -/
theorem prop_MxiintersectMeta (a b : Additive (QuotientD2D3 p))
    (h : let _ := moduleQuotientD2D3 p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • a =
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • b) :
    let _ := moduleQuotientD2D3 p
    ∃ c : Additive (QuotientD2D3 p),
      a = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c ∧
      b = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c := by
  let _ := moduleQuotientD2D3 p
  dsimp only at h
  have hθ := congrArg (kzTheta p) h
  rw [kzTheta_smul, kzTheta_smul, diagEmbed_xBar_sub_one, diagEmbed_yBar_sub_one] at hθ
  obtain ⟨s, hs⟩ := (diagIwasawaTwo_inter_zeta_tau p (kzTheta p b * diagTau p)).mp
    ⟨⟨kzTheta p a, hθ.symm⟩, ⟨kzTheta p b, rfl⟩⟩
  have hτ_ne := yBar_sub_one_ne_zero p
  have hζ_ne := xBar_sub_one_ne_zero p
  have hb_eq : kzTheta p b = s * diagZeta p := by
    have hsub : diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) *
        (kzTheta p b - s * diagZeta p) = 0 := by
      rw [diagEmbed_yBar_sub_one, mul_sub,
        diagIwasawaTwo_mul_comm p (diagTau p) (kzTheta p b), hs,
        diagIwasawaTwo_mul_comm p (diagTau p) (s * diagZeta p), mul_assoc s, sub_self]
    rcases diagIwasawaTwo_torsionFree p _ _ hsub with h0 | h0
    · exact absurd h0 hτ_ne
    · exact sub_eq_zero.mp h0
  obtain ⟨c, hc⟩ := quotientD2D3_inter_zeta p b s hb_eq
  refine ⟨c, ?_, hc⟩
  apply kzTheta_injective p
  have hc_θ : kzTheta p c = s := by
    have h1 := congrArg (kzTheta p) hc
    rw [kzTheta_smul, diagEmbed_xBar_sub_one, hb_eq] at h1
    have hsub : diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) *
        (kzTheta p c - s) = 0 := by
      rw [diagEmbed_xBar_sub_one, mul_sub, diagIwasawaTwo_mul_comm p (diagZeta p) (kzTheta p c),
        diagIwasawaTwo_mul_comm p (diagZeta p) s, h1, sub_self]
    rcases diagIwasawaTwo_torsionFree p _ _ hsub with h0 | h0
    · exact absurd h0 hζ_ne
    · exact sub_eq_zero.mp h0
  have hsub_a : diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) *
      (kzTheta p a -
        kzTheta p ((completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c)) = 0 := by
    rw [diagEmbed_xBar_sub_one, mul_sub, ← diagEmbed_xBar_sub_one,
      diagIwasawaTwo_mul_comm p _ (kzTheta p a), ← kzTheta_smul, h,
      diagIwasawaTwo_mul_comm p _ (kzTheta p _), ← kzTheta_smul, hc, smul_smul, smul_smul,
      iwasawaAlgebraTwo_mul_comm p, sub_self]
  rcases diagIwasawaTwo_torsionFree p _ _ hsub_a with h0 | h0
  · exact absurd h0 hζ_ne
  · exact sub_eq_zero.mp h0

/-- **Proposition `\ref{P1}`(iii)** for `i = 1`:
if `a(x - 1) = b(y - 1)` in `M₁ = Additive (QuotientD1D2 p)`, then `a = c(y - 1)` and
`b = c(x - 1)` for some `c ∈ M₁`. -/
theorem prop_P1_iii_M1 (a b : Additive (QuotientD1D2 p))
    (h : let _ := moduleQuotientD1D2 p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • a =
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • b) :
    let _ := moduleQuotientD1D2 p
    ∃ c : Additive (QuotientD1D2 p),
      a = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c ∧
      b = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c := by
  let _ := moduleQuotientD1D2 p
  dsimp only at h
  let Φ := iwasawaTwoMvPowerSeriesEquiv p
  let ra : MvPowerSeries (Fin 2) ℤ_[p] := Φ ((freeCyclicActionEquiv p).symm a)
  let rb : MvPowerSeries (Fin 2) ℤ_[p] := Φ ((freeCyclicActionEquiv p).symm b)
  have hsymm : Φ ((completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) *
      (freeCyclicActionEquiv p).symm a) =
      Φ ((completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) *
        (freeCyclicActionEquiv p).symm b) := by
    have ha := congrArg (freeCyclicActionEquiv p).symm h
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul, smul_eq_mul, smul_eq_mul] at ha
    exact congrArg Φ ha
  rw [map_mul, map_mul] at hsymm
  have hx : Φ (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) =
      MvPowerSeries.X (0 : Fin 2) := by
    rw [map_sub, map_one, xBar_def, iwasawaTwoMvPowerSeriesEquiv_genX]; ring
  have hy : Φ (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) =
      MvPowerSeries.X (1 : Fin 2) := by
    rw [map_sub, map_one, yBar_def, iwasawaTwoMvPowerSeriesEquiv_genY]; ring
  rw [hx, hy] at hsymm
  change MvPowerSeries.X 0 * ra = MvPowerSeries.X 1 * rb at hsymm
  have hb_split := divVar_mul_X_add_zeroVarHom (0 : Fin 2) rb
  have hz0 : zeroVarHom (R := ℤ_[p]) (0 : Fin 2) rb * MvPowerSeries.X 1 = 0 := by
    have h0 := congrArg (zeroVarHom (R := ℤ_[p]) (0 : Fin 2)) hsymm
    simp only [map_mul, zeroVarHom_X_self, zero_mul,
      zeroVarHom_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h0
    rw [mul_comm]; exact h0.symm
  have hX1_ne : (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 1 1)) h0; simp at hc
  have hzb : zeroVarHom (R := ℤ_[p]) (0 : Fin 2) rb = 0 := (mul_eq_zero.mp hz0).resolve_right hX1_ne
  rw [hzb, add_zero] at hb_split
  let rc : MvPowerSeries (Fin 2) ℤ_[p] := divVar (0 : Fin 2) rb
  let c : Additive (QuotientD1D2 p) := freeCyclicActionEquiv p (Φ.symm rc)
  have hX0_ne : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h0; simp at hc
  have ha_eq : ra = rc * MvPowerSeries.X 1 := by
    apply mul_right_cancel₀ hX0_ne
    rw [mul_comm ra, hsymm, ← hb_split]; ring
  have hc_symm : (freeCyclicActionEquiv p).symm c = Φ.symm rc :=
    (freeCyclicActionEquiv p).symm_apply_apply (Φ.symm rc)
  refine ⟨c, ?_, ?_⟩
  · apply (freeCyclicActionEquiv p).symm.injective; apply Φ.injective
    rw [LinearEquiv.map_smul, smul_eq_mul, map_mul, hy, hc_symm, Φ.apply_symm_apply, mul_comm]
    exact ha_eq
  · apply (freeCyclicActionEquiv p).symm.injective; apply Φ.injective
    rw [LinearEquiv.map_smul, smul_eq_mul, map_mul, hx, hc_symm, Φ.apply_symm_apply, mul_comm]
    exact hb_split.symm

/-- **Proposition `\ref{P1}`(iv)** for `i = 2`: `⋂_{1 ≠ g ∈ X} M₂(g - 1) = 0`. -/
theorem prop_P1_iv_M2 :
    let _ := moduleQuotientD2D3 p
    (⋂ (g : AbelianQuot p) (_ : g ≠ 1),
      Set.range (fun m : Additive (QuotientD2D3 p) ↦
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g - 1) • m)) = {0} := by
  let _ := moduleQuotientD2D3 p
  ext m
  simp only [Set.mem_iInter, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun hm ↦ ?_, fun h0 g _ ↦ ⟨0, by simp [h0]⟩⟩
  have hS : kzTheta p m ∈
      (⋂ (g : AbelianQuot p) (_ : g ≠ 1),
        Set.range (fun s : DiagIwasawaTwo p ↦
          s * (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g, g) - 1))) := by
    simp only [Set.mem_iInter, Set.mem_range]
    intro g hg
    obtain ⟨c, hc⟩ := hm g hg
    refine ⟨kzTheta p c, ?_⟩
    rw [← hc, kzTheta_smul, map_sub, diagEmbed_of, map_one]
  rw [diagIwasawaTwo_iInter_sub_one_eq_zero p, Set.mem_singleton_iff] at hS
  exact kzTheta_injective p (hS.trans (map_zero (kzTheta p)).symm)

/-- **Proposition `\ref{P1}`(iv)** for `i = 1`: `⋂_{1 ≠ g ∈ X} M₁(g - 1) = 0`. -/
theorem prop_P1_iv_M1 :
    let _ := moduleQuotientD1D2 p
    (⋂ (g : AbelianQuot p) (_ : g ≠ 1),
      Set.range (fun m : Additive (QuotientD1D2 p) ↦
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g - 1) • m)) = {0} := by
  let _ := moduleQuotientD1D2 p
  ext m
  simp only [Set.mem_iInter, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun hm ↦ ?_, fun h0 g _ ↦ ⟨0, by simp [h0]⟩⟩
  let r := (freeCyclicActionEquiv p).symm m
  have hS : diagEmbed p r ∈
      (⋂ (g : AbelianQuot p) (_ : g ≠ 1),
        Set.range (fun s : DiagIwasawaTwo p ↦
          s * (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g, g) - 1))) := by
    simp only [Set.mem_iInter, Set.mem_range]
    intro g hg
    obtain ⟨c, hc⟩ := hm g hg
    refine ⟨diagEmbed p ((freeCyclicActionEquiv p).symm c), ?_⟩
    have hrc : r = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g - 1) *
        (freeCyclicActionEquiv p).symm c := by
      dsimp only [r]; rw [← hc, map_smul, smul_eq_mul]
    rw [hrc, map_mul, map_sub, diagEmbed_of, map_one, diagIwasawaTwo_mul_comm]
  rw [diagIwasawaTwo_iInter_sub_one_eq_zero p, Set.mem_singleton_iff] at hS
  have hr0 : r = 0 := diagEmbed_injective p (hS.trans (map_zero (diagEmbed p)).symm)
  exact (freeCyclicActionEquiv p).symm.injective (hr0.trans (map_zero _).symm)

/-! ### 3. Augmentation $\pi : S \to R$, Involution $\ast$, and Proposition `\ref{P2}` -/

private lemma abelianQuot_mul_comm (a b : AbelianQuot p) : a * b = b * a :=
  (abelianQuotTopEquiv p).injective (by simp [mul_comm])

/-- Ring involution `*` on `IwasawaAlgebraTwo p` induced by `g ↦ g⁻¹` on `AbelianQuot p`. -/
noncomputable def starInv : IwasawaAlgebraTwo p ≃ₐ[ℤ_[p]] IwasawaAlgebraTwo p :=
  completedGroupAlgebra.domCongr ℤ_[p]
    { toFun := (·⁻¹)
      invFun := (·⁻¹)
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun a b ↦ by rw [mul_inv_rev, abelianQuot_mul_comm p]
      continuous_toFun := continuous_inv
      continuous_invFun := continuous_inv }

@[simp]
theorem starInv_of (g : AbelianQuot p) :
    starInv p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) =
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ := by
  rw [starInv]
  exact completedGroupAlgebra.domCongr_of ℤ_[p] _ g

theorem starInv_involutive (r : IwasawaAlgebraTwo p) : starInv p (starInv p r) = r := by
  have h : (starInv p).symm = starInv p := by
    rw [starInv, completedGroupAlgebra.domCongr_symm]; rfl
  have h2 := (starInv p).symm_apply_apply r
  rw [h] at h2; exact h2

theorem continuous_starInv : Continuous (starInv p) := by
  rw [starInv, completedGroupAlgebra.coe_domCongr]
  exact completedGroupAlgebra.continuous_map ℤ_[p] _ _

/-- Augmentation homomorphism `π : S →ₐ[ℤ_[p]] R` sending `(g₁, g₂) ↦ g₁ * g₂⁻¹`
(`main.tex` lines 638–645). -/
noncomputable def augPi : DiagIwasawaTwo p →ₐ[ℤ_[p]] IwasawaAlgebraTwo p :=
  completedGroupAlgebra.map ℤ_[p]
    { toFun := fun q : AbelianQuot p × AbelianQuot p ↦ q.1 * q.2⁻¹
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, mul_inv_rev]
        rw [abelianQuot_mul_comm p b.2⁻¹ a.2⁻¹, ← mul_assoc (a.1 * b.1), mul_assoc a.1 b.1 a.2⁻¹,
          abelianQuot_mul_comm p b.1 a.2⁻¹, ← mul_assoc a.1 a.2⁻¹ b.1,
          mul_assoc (a.1 * a.2⁻¹) b.1 b.2⁻¹] }
    (continuous_fst.mul continuous_snd.inv)

theorem continuous_augPi : Continuous (augPi p) :=
  completedGroupAlgebra.continuous_map ℤ_[p] _ _

@[simp]
theorem augPi_of (g₁ g₂ : AbelianQuot p) :
    augPi p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g₁, g₂)) =
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (g₁ * g₂⁻¹) :=
  completedGroupAlgebra.map_of ℤ_[p] _ _ (g₁, g₂)

private lemma iwasawaAlg_algHom_ext_of
    {f₁ f₂ : IwasawaAlgebraTwo p →ₐ[ℤ_[p]] IwasawaAlgebraTwo p}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : ∀ g : AbelianQuot p, f₁ (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) =
      f₂ (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)) : f₁ = f₂ := by
  refine AlgHom.ext fun x ↦ ?_
  have hsub : ((Submodule.span ℤ_[p]
      (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)))) :
        Set (IwasawaAlgebraTwo p)) ⊆ {y | f₁ y = f₂ y} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hg => obtain ⟨g, rfl⟩ := hg; exact h g
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add, ih1, ih2, map_add]
    | smul c _ _ ih => rw [Set.mem_ofPred_eq] at ih ⊢; rw [map_smul, ih, map_smul]
  change x ∈ {y | f₁ y = f₂ y}
  rw [← (isClosed_eq hf₁ hf₂).closure_eq]
  exact closure_mono hsub
    ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p)).closure_eq ▸ Set.mem_univ x)

@[simp]
theorem augPi_leftEmbed (r : IwasawaAlgebraTwo p) : augPi p (leftEmbed p r) = r := by
  let lhs : IwasawaAlgebraTwo p →ₐ[ℤ_[p]] IwasawaAlgebraTwo p :=
    (augPi p).comp (completedGroupAlgebra.map ℤ_[p]
      (MonoidHom.inl (AbelianQuot p) (AbelianQuot p)) (continuous_id.prodMk continuous_const))
  change lhs r = AlgHom.id ℤ_[p] (IwasawaAlgebraTwo p) r
  refine DFunLike.congr_fun (iwasawaAlg_algHom_ext_of p
    ((continuous_augPi p).comp (continuous_leftEmbed p)) continuous_id fun g ↦ ?_) r
  change augPi p (leftEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)) =
    completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g
  rw [leftEmbed_of, augPi_of, inv_one, mul_one]

@[simp]
theorem augPi_rightEmbed (s : IwasawaAlgebraTwo p) : augPi p (rightEmbed p s) = starInv p s := by
  let lhs : IwasawaAlgebraTwo p →ₐ[ℤ_[p]] IwasawaAlgebraTwo p :=
    (augPi p).comp (completedGroupAlgebra.map ℤ_[p]
      (MonoidHom.inr (AbelianQuot p) (AbelianQuot p)) (continuous_const.prodMk continuous_id))
  change lhs s = (starInv p).toAlgHom s
  refine DFunLike.congr_fun (iwasawaAlg_algHom_ext_of p
    ((continuous_augPi p).comp (continuous_rightEmbed p)) (continuous_starInv p) fun g ↦ ?_) s
  change augPi p (rightEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)) =
    starInv p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)
  rw [rightEmbed_of, augPi_of, one_mul, starInv_of]

@[simp]
theorem augPi_diagZeta : augPi p (diagZeta p) = 0 := by
  rw [diagZeta_def, map_sub, augPi_of, mul_inv_cancel, map_one, map_one, sub_self]

@[simp]
theorem augPi_diagTau : augPi p (diagTau p) = 0 := by
  rw [diagTau_def, map_sub, augPi_of, mul_inv_cancel, map_one, map_one, sub_self]

/-- `ker(augPi p) = Sζ + Sτ` in `DiagIwasawaTwo p` (`main.tex` line 638). -/
theorem augPi_eq_zero_iff (s : DiagIwasawaTwo p) :
    augPi p s = 0 ↔ ∃ a b : DiagIwasawaTwo p, s = a * diagZeta p + b * diagTau p := by
  constructor
  · intro hs
    let Δ : AddSubgroup (DiagIwasawaTwo p) :=
      { carrier := {x | ∃ a b : DiagIwasawaTwo p, x = a * diagZeta p + b * diagTau p}
        zero_mem' := ⟨0, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by simp only [add_mul]; abel⟩
        neg_mem' := by
          rintro _ ⟨a, b, rfl⟩
          exact ⟨-a, -b, by simp only [neg_mul]; abel⟩ }
    have hΔ_closed : IsClosed (Δ : Set (DiagIwasawaTwo p)) := by
      have himg : (Δ : Set (DiagIwasawaTwo p)) =
          Set.range (fun q : DiagIwasawaTwo p × DiagIwasawaTwo p ↦
            q.1 * diagZeta p + q.2 * diagTau p) := by
        ext x; simp [Δ, eq_comm]
      rw [himg]
      exact (isCompact_range
        ((continuous_fst.mul continuous_const).add
          (continuous_snd.mul continuous_const))).isClosed
    have hΔ_mul : ∀ (u x : DiagIwasawaTwo p), x ∈ Δ → u * x ∈ Δ := by
      rintro u _ ⟨a, b, rfl⟩
      exact ⟨u * a, u * b, by rw [mul_add, mul_assoc, mul_assoc]⟩
    have hdiag_mem : ∀ g : AbelianQuot p,
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g, g) - 1 ∈ Δ := by
      let H_ab : Subgroup (AbelianQuot p) :=
        { carrier := {g |
            completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g, g) - 1 ∈ Δ}
          one_mem' := by
            have h1 : ((1 : AbelianQuot p), (1 : AbelianQuot p)) = 1 := rfl
            rw [Set.mem_ofPred_eq, h1, map_one, sub_self]; exact Δ.zero_mem
          mul_mem' := fun {a b} ha hb ↦ by
            have hm : ((a * b : AbelianQuot p), (a * b : AbelianQuot p)) = (a, a) * (b, b) := by
              rw [Prod.mk_mul_mk]
            have hid : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
                  (a * b, a * b) - 1 =
                completedGroupAlgebra.of ℤ_[p] _ (a, a) *
                  (completedGroupAlgebra.of ℤ_[p] _ (b, b) - 1) +
                  (completedGroupAlgebra.of ℤ_[p] _ (a, a) - 1) := by
              rw [hm, map_mul, mul_sub, mul_one, sub_add_sub_cancel]
            rw [Set.mem_ofPred_eq, hid]
            exact Δ.add_mem (hΔ_mul _ _ hb) ha
          inv_mem' := fun {a} ha ↦ by
            have hi : ((a⁻¹ : AbelianQuot p), (a⁻¹ : AbelianQuot p)) = (a, a)⁻¹ := by
              rw [Prod.inv_mk]
            have hid : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
                  (a⁻¹, a⁻¹) - 1 =
                -(completedGroupAlgebra.of ℤ_[p] _ (a⁻¹, a⁻¹) *
                  (completedGroupAlgebra.of ℤ_[p] _ (a, a) - 1)) := by
              rw [mul_sub, mul_one, ← map_mul, hi, inv_mul_cancel, map_one, neg_sub]
            rw [Set.mem_ofPred_eq, hid]
            exact Δ.neg_mem (hΔ_mul _ _ ha) }
      have hH_cl : IsClosed (H_ab : Set (AbelianQuot p)) :=
        hΔ_closed.preimage (((completedGroupAlgebra.continuous_of ℤ_[p] _).comp
          (continuous_id.prodMk continuous_id)).sub continuous_const)
      have hH_top : (⊤ : Subgroup (AbelianQuot p)) ≤ H_ab := by
        have hgen_ab : (Subgroup.closure ({(genX p : AbelianQuot p), (genY p : AbelianQuot p)} :
            Set (AbelianQuot p))).topologicalClosure = ⊤ := by
          rw [eq_top_iff]; intro x _
          obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
          have hf := topologicalClosure_closure_genX_genY p
          rw [eq_top_iff] at hf
          let q := QuotientGroup.mk' (derivedSubgroup p)
          have hmap_le :
              (Subgroup.closure ({genX p, genY p} : Set (freeProPTwo p))).topologicalClosure.map q ≤
                (Subgroup.closure ({(genX p : AbelianQuot p), (genY p : AbelianQuot p)} :
                  Set (AbelianQuot p))).topologicalClosure := by
            rw [Subgroup.map_le_iff_le_comap]
            refine Subgroup.topologicalClosure_minimal _ ?_
              ((Subgroup.isClosed_topologicalClosure _).preimage QuotientGroup.continuous_mk)
            rw [Subgroup.closure_le]
            rintro z (rfl | rfl) <;>
              exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp [q]))
          exact hmap_le ⟨f, hf (Subgroup.mem_top f), rfl⟩
        rw [← hgen_ab]
        refine Subgroup.topologicalClosure_minimal _ ?_ hH_cl
        rw [Subgroup.closure_le]
        rintro z (rfl | rfl)
        · exact ⟨1, 0, by simp [diagZeta_def, xBar_def]⟩
        · exact ⟨0, 1, by simp [diagTau_def, yBar_def]⟩
      exact fun g ↦ hH_top (Subgroup.mem_top g)
    let L_map : DiagIwasawaTwo p →ₗ[ℤ_[p]] DiagIwasawaTwo p :=
      { toFun := fun x ↦ x - leftEmbed p (augPi p x)
        map_add' := fun x y ↦ by simp only [map_add]; abel
        map_smul' := fun c x ↦ by
          dsimp only [RingHom.id_apply]
          have h1 : augPi p (c • x) = c • augPi p x := map_smul (augPi p) c x
          let leftAlg : IwasawaAlgebraTwo p →ₐ[ℤ_[p]] DiagIwasawaTwo p :=
            completedGroupAlgebra.map ℤ_[p] (MonoidHom.inl (AbelianQuot p) (AbelianQuot p))
              (continuous_id.prodMk continuous_const)
          have h2 : leftEmbed p (c • augPi p x) = c • leftEmbed p (augPi p x) :=
            map_smul leftAlg c (augPi p x)
          rw [h1, h2, smul_sub] }
    have hL_cont : Continuous L_map :=
      continuous_id.sub ((continuous_leftEmbed p).comp (continuous_augPi p))
    have hsub : ((Submodule.span ℤ_[p]
        (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)))) :
          Set (DiagIwasawaTwo p)) ⊆ {x | L_map x ∈ Δ} := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hg =>
        obtain ⟨g, rfl⟩ := hg
        change completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) g -
            leftEmbed p (augPi p (completedGroupAlgebra.of ℤ_[p]
              (AbelianQuot p × AbelianQuot p) g)) ∈ Δ
        have hof : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) g -
            leftEmbed p (augPi p (completedGroupAlgebra.of ℤ_[p]
              (AbelianQuot p × AbelianQuot p) g)) =
            completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g.1 * g.2⁻¹, 1) *
              (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g.2, g.2) - 1) := by
          rw [augPi_of, leftEmbed_of, mul_sub, mul_one, ← map_mul, Prod.mk_mul_mk,
            inv_mul_cancel_right, one_mul]
        rw [hof]
        exact hΔ_mul _ _ (hdiag_mem g.2)
      | zero => change L_map 0 ∈ Δ; rw [map_zero]; exact Δ.zero_mem
      | add _ _ _ _ ih1 ih2 =>
        rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add]; exact Δ.add_mem ih1 ih2
      | smul c _ _ ih =>
        rw [Set.mem_ofPred_eq] at ih ⊢; rw [map_smul, Algebra.smul_def]
        exact hΔ_mul _ _ ih
    have hs_mem : L_map s ∈ Δ := by
      have hcl : IsClosed {x | L_map x ∈ Δ} := hΔ_closed.preimage hL_cont
      change s ∈ {x | L_map x ∈ Δ}
      rw [← hcl.closure_eq]
      exact closure_mono hsub
        ((completedGroupAlgebra.dense_span_range_of ℤ_[p]
          (AbelianQuot p × AbelianQuot p)).closure_eq ▸ Set.mem_univ s)
    change s - leftEmbed p (augPi p s) ∈ Δ at hs_mem
    rw [hs, map_zero, sub_zero] at hs_mem
    exact hs_mem
  · rintro ⟨a, b, rfl⟩
    rw [map_add, map_mul, map_mul, augPi_diagZeta, augPi_diagTau, mul_zero, mul_zero, add_zero]

/-- **Equation (`\ref{ker_pi}`)**: `augPi p (kzTheta p m) = 0 ↔ m ∈ M₂(x - 1) + M₂(y - 1)`. -/
theorem augPi_kzTheta_eq_zero_iff (m : Additive (QuotientD2D3 p)) :
    let _ := moduleQuotientD2D3 p
    augPi p (kzTheta p m) = 0 ↔
      ∃ c₁ c₂ : Additive (QuotientD2D3 p),
        m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c₁ +
          (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c₂ := by
  let _ := moduleQuotientD2D3 p
  rw [augPi_eq_zero_iff]
  refine ⟨fun ⟨a, b, hab⟩ ↦ quotientD2D3_inter_delta p m a b hab, ?_⟩
  rintro ⟨c₁, c₂, rfl⟩
  refine ⟨kzTheta p c₁, kzTheta p c₂, ?_⟩
  rw [map_add, kzTheta_smul, kzTheta_smul, diagEmbed_xBar_sub_one, diagEmbed_yBar_sub_one]

/-- **Proposition `\ref{P1}`(v)**: `M₂ / [M₂, F]` is torsion-free as a `ℤ_[p]`-module. -/
theorem prop_P1_v (c : ℤ_[p]) (hc : c ≠ 0) (m : Additive (QuotientD2D3 p))
    (h : let _ := moduleQuotientD2D3 p
      ∃ c₁ c₂ : Additive (QuotientD2D3 p),
        c • m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c₁ +
          (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c₂) :
    let _ := moduleQuotientD2D3 p
    ∃ c₁ c₂ : Additive (QuotientD2D3 p),
      m = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c₁ +
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c₂ := by
  let _ := moduleQuotientD2D3 p
  dsimp only at h
  have hcm : augPi p (kzTheta p (c • m)) = 0 := (augPi_kzTheta_eq_zero_iff p (c • m)).mpr h
  rw [map_smul, map_smul] at hcm
  exact (augPi_kzTheta_eq_zero_iff p m).mp ((smul_eq_zero.mp hcm).resolve_left hc)

/-- **Equation (`\ref{bracketpi}`)**:
`augPi p (kzTheta p (commBracket p r s)) = r * s* - s * r*`. -/
theorem augPi_kzTheta_commBracket (r s : IwasawaAlgebraTwo p) :
    augPi p (kzTheta p (commBracket p r s)) = r * starInv p s - s * starInv p r := by
  rw [kzTheta_commBracket, map_sub, map_mul, map_mul, augPi_leftEmbed, augPi_rightEmbed,
    augPi_leftEmbed, augPi_rightEmbed]

/-- Symmetric subspace `R_+ = {r ∈ R | r = r*}` (`main.tex` line 684). -/
noncomputable def RPlus : AddSubgroup (IwasawaAlgebraTwo p) where
  carrier := {r | starInv p r = r}
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, map_add, ha, hb]
  neg_mem' {a} ha := by rw [Set.mem_ofPred_eq, map_neg, ha]

/-- Anti-symmetric subspace `R_- = {r ∈ R | r = -r*}` (`main.tex` line 685). -/
noncomputable def RMinus : AddSubgroup (IwasawaAlgebraTwo p) where
  carrier := {r | starInv p r = -r}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, map_add, ha, hb]; abel
  neg_mem' {a} ha := by rw [Set.mem_ofPred_eq, map_neg, ha]

/-- Subgroup `C ≤ D` of `freeProPTwo p` corresponding to `ũ R_+ = C / D₂` (`main.tex` line 707). -/
noncomputable def subgroupC : Subgroup (freeProPTwo p) :=
  (Subgroup.comap (QuotientGroup.mk' ((secondDerivedSubgroup p).subgroupOf (derivedSubgroup p)))
    { carrier := {q | (freeCyclicActionEquiv p).symm (Additive.ofMul q) ∈ RPlus p}
      one_mem' := by simp [RPlus]
      mul_mem' := fun {a b} ha hb ↦ by
        have hq : Additive.ofMul (a * b) = Additive.ofMul a + Additive.ofMul b := by simp
        rw [Set.mem_ofPred_eq, hq, map_add]; exact (RPlus p).add_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        have hq : Additive.ofMul a⁻¹ = -(Additive.ofMul a) := by simp
        rw [Set.mem_ofPred_eq, hq, map_neg]; exact (RPlus p).neg_mem ha }).map
    (derivedSubgroup p).subtype

/-- Subgroup `N ≤ D` of `freeProPTwo p` corresponding to `ũ R_- = N / D₂` (`main.tex` line 708). -/
noncomputable def subgroupN : Subgroup (freeProPTwo p) :=
  (Subgroup.comap (QuotientGroup.mk' ((secondDerivedSubgroup p).subgroupOf (derivedSubgroup p)))
    { carrier := {q | (freeCyclicActionEquiv p).symm (Additive.ofMul q) ∈ RMinus p}
      one_mem' := by simp [RMinus]
      mul_mem' := fun {a b} ha hb ↦ by
        have hq : Additive.ofMul (a * b) = Additive.ofMul a + Additive.ofMul b := by simp
        rw [Set.mem_ofPred_eq, hq, map_add]; exact (RMinus p).add_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        have hq : Additive.ofMul a⁻¹ = -(Additive.ofMul a) := by simp
        rw [Set.mem_ofPred_eq, hq, map_neg]; exact (RMinus p).neg_mem ha }).map
    (derivedSubgroup p).subtype

theorem subgroupC_le_derivedSubgroup : subgroupC p ≤ derivedSubgroup p :=
  Subgroup.map_subtype_le _

theorem subgroupN_le_derivedSubgroup : subgroupN p ≤ derivedSubgroup p :=
  Subgroup.map_subtype_le _

theorem secondDerivedSubgroup_le_subgroupC : secondDerivedSubgroup p ≤ subgroupC p := by
  intro d hd
  refine ⟨⟨d, secondDerivedSubgroup_le_derivedSubgroup p hd⟩, ?_, rfl⟩
  have hq1 : (QuotientGroup.mk ⟨d, secondDerivedSubgroup_le_derivedSubgroup p hd⟩ :
      QuotientD1D2 p) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hd)
  change (freeCyclicActionEquiv p).symm
    (Additive.ofMul (QuotientGroup.mk ⟨d, secondDerivedSubgroup_le_derivedSubgroup p hd⟩ :
      QuotientD1D2 p)) ∈ RPlus p
  rw [hq1]; simp [RPlus]

theorem secondDerivedSubgroup_le_subgroupN : secondDerivedSubgroup p ≤ subgroupN p := by
  intro d hd
  refine ⟨⟨d, secondDerivedSubgroup_le_derivedSubgroup p hd⟩, ?_, rfl⟩
  have hq1 : (QuotientGroup.mk ⟨d, secondDerivedSubgroup_le_derivedSubgroup p hd⟩ :
      QuotientD1D2 p) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hd)
  change (freeCyclicActionEquiv p).symm
    (Additive.ofMul (QuotientGroup.mk ⟨d, secondDerivedSubgroup_le_derivedSubgroup p hd⟩ :
      QuotientD1D2 p)) ∈ RMinus p
  rw [hq1]; simp [RMinus]

theorem mem_subgroupC_iff {d : freeProPTwo p} (hd : d ∈ derivedSubgroup p) :
    d ∈ subgroupC p ↔
      starInv p ((freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩))) =
        (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩)) := by
  constructor
  · rintro ⟨d', hd', hdd'⟩
    have heq : d' = ⟨d, hd⟩ := Subtype.ext hdd'
    subst heq; exact hd'
  · intro hr
    exact ⟨⟨d, hd⟩, hr, rfl⟩

theorem mem_subgroupN_iff {d : freeProPTwo p} (hd : d ∈ derivedSubgroup p) :
    d ∈ subgroupN p ↔
      starInv p ((freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩))) =
        -((freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩))) := by
  constructor
  · rintro ⟨d', hd', hdd'⟩
    have heq : d' = ⟨d, hd⟩ := Subtype.ext hdd'
    subst heq; exact hd'
  · intro hr
    exact ⟨⟨d, hd⟩, hr, rfl⟩

theorem commU_mem_subgroupC : commU p ∈ subgroupC p := by
  have huD : commU p ∈ derivedSubgroup p :=
    Subgroup.le_topologicalClosure _
      (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  rw [mem_subgroupC_iff p huD]
  have h1 : (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨commU p, huD⟩)) = 1 :=
    (freeCyclicActionEquiv p).injective (by simp [freeCyclicActionEquiv_apply, uBar_def])
  rw [h1, map_one]

/-- **Proposition `\ref{P2}`**: `C ∩ N = D₂`. -/
theorem subgroupC_inf_subgroupN : subgroupC p ⊓ subgroupN p = secondDerivedSubgroup p := by
  refine le_antisymm ?_ (le_inf (secondDerivedSubgroup_le_subgroupC p)
    (secondDerivedSubgroup_le_subgroupN p))
  intro d ⟨hdC, hdN⟩
  have hdD : d ∈ derivedSubgroup p := subgroupC_le_derivedSubgroup p hdC
  have hC := (mem_subgroupC_iff p hdD).mp hdC
  have hN := (mem_subgroupN_iff p hdD).mp hdN
  let r := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hdD⟩))
  have hr2 : (2 : ℤ_[p]) • r = 0 := by
    have h1 : starInv p r = r := hC
    have h2 : starInv p r = -r := hN
    have hsum : r + r = 0 := by nth_rw 2 [← h1]; rw [h2, add_neg_cancel]
    rwa [← two_smul ℤ_[p] r] at hsum
  have hr0 : r = 0 := (smul_eq_zero.mp hr2).resolve_left (by norm_num)
  have hmk0 : Additive.ofMul (QuotientGroup.mk ⟨d, hdD⟩ : QuotientD1D2 p) = 0 :=
    (freeCyclicActionEquiv p).symm.injective (hr0.trans (map_zero _).symm)
  have hq1 : (QuotientGroup.mk ⟨d, hdD⟩ : QuotientD1D2 p) = 1 := by
    have h := congrArg Additive.toMul hmk0
    rwa [toMul_ofMul, toMul_zero] at h
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq1)

/-- **Proposition `\ref{P2}` (`\ref{CXN}`)**: `d ^ 2 ∈ C * N` for every `d ∈ D`. -/
theorem sq_mem_subgroupC_mul_subgroupN {d : freeProPTwo p} (hd : d ∈ derivedSubgroup p) :
    ∃ c ∈ subgroupC p, ∃ n ∈ subgroupN p, d ^ 2 = c * n := by
  let r := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩))
  let rp : IwasawaAlgebraTwo p := r + starInv p r
  let rn : IwasawaAlgebraTwo p := r - starInv p r
  obtain ⟨qc, hqc⟩ := Additive.ofMul.surjective (freeCyclicActionEquiv p rp)
  obtain ⟨dc, hdc⟩ := QuotientGroup.mk_surjective qc
  obtain ⟨qn, hqn⟩ := Additive.ofMul.surjective (freeCyclicActionEquiv p rn)
  obtain ⟨dn, hdn⟩ := QuotientGroup.mk_surjective qn
  have hc_mem : (dc : freeProPTwo p) ∈ subgroupC p := by
    rw [mem_subgroupC_iff p dc.2]
    have heq : (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk dc)) = rp := by
      rw [hdc, hqc, (freeCyclicActionEquiv p).symm_apply_apply]
    rw [heq]; dsimp only [rp]; rw [map_add, starInv_involutive, add_comm]
  have hn_mem : (dn : freeProPTwo p) ∈ subgroupN p := by
    rw [mem_subgroupN_iff p dn.2]
    have heq : (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk dn)) = rn := by
      rw [hdn, hqn, (freeCyclicActionEquiv p).symm_apply_apply]
    rw [heq]; dsimp only [rn]; rw [map_sub, starInv_involutive]; abel
  have hdiff : ((dc : freeProPTwo p) * (dn : freeProPTwo p))⁻¹ * (d ^ 2) ∈
      secondDerivedSubgroup p := by
    have hq_eq : (QuotientGroup.mk (dc * dn) : QuotientD1D2 p) =
        QuotientGroup.mk (⟨d, hd⟩ ^ 2 : derivedSubgroup p) := by
      apply Additive.ofMul.injective
      have hmul : Additive.ofMul (QuotientGroup.mk (dc * dn) : QuotientD1D2 p) =
          Additive.ofMul (QuotientGroup.mk dc : QuotientD1D2 p) +
            Additive.ofMul (QuotientGroup.mk dn : QuotientD1D2 p) := by simp
      have hpow : Additive.ofMul (QuotientGroup.mk (⟨d, hd⟩ ^ 2 : derivedSubgroup p) :
            QuotientD1D2 p) =
          Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩ : QuotientD1D2 p) +
            Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩ : QuotientD1D2 p) := by
        have h2 : (⟨d, hd⟩ ^ 2 : derivedSubgroup p) = ⟨d, hd⟩ * ⟨d, hd⟩ := sq _
        rw [h2, QuotientGroup.mk_mul]; simp
      rw [hmul, hpow, hdc, hqc, hdn, hqn, ← map_add,
        ← (freeCyclicActionEquiv p).apply_symm_apply
          (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩ : QuotientD1D2 p)), ← map_add]
      congr 1
      change (r + starInv p r) + (r - starInv p r) = r + r
      abel
    exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq_eq)
  refine ⟨dc, hc_mem, (dn : freeProPTwo p) * (((dc : freeProPTwo p) * (dn : freeProPTwo p))⁻¹ *
    (d ^ 2)), (subgroupN p).mul_mem hn_mem (secondDerivedSubgroup_le_subgroupN p hdiff), ?_⟩
  group

/-- Characterization of `[d₁, d₂] ∈ Q` via `r₁ * r₂* - r₂ * r₁* = 0` (`main.tex` line 672). -/
theorem commElem_mem_Q_iff_bracket_eq_zero {d₁ d₂ : freeProPTwo p}
    (hd₁ : d₁ ∈ derivedSubgroup p) (hd₂ : d₂ ∈ derivedSubgroup p) :
    commElem d₁ d₂ ∈ centerByMetabelianKernel p ↔
      let r₁ := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d₁, hd₁⟩))
      let r₂ := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d₂, hd₂⟩))
      r₁ * starInv p r₂ - r₂ * starInv p r₁ = 0 := by
  dsimp only
  let r₁ := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d₁, hd₁⟩))
  let r₂ := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d₂, hd₂⟩))
  have hbr := commBracket_eq_of_mk p (r₁ := r₁) (r₂ := r₂)
    (w₁ := ⟨d₁, hd₁⟩) (w₂ := ⟨d₂, hd₂⟩)
    ((freeCyclicActionEquiv p).apply_symm_apply _).symm
    ((freeCyclicActionEquiv p).apply_symm_apply _).symm
  have hcomm_D2 : commElem d₁ d₂ ∈ secondDerivedSubgroup p :=
    Subgroup.le_topologicalClosure _ (commElem_mem_commutator hd₁ hd₂)
  let m0 : Additive (QuotientD2D3 p) := Additive.ofMul (QuotientGroup.mk ⟨commElem d₁ d₂, hcomm_D2⟩)
  have hbr' : commBracket p r₁ r₂ = m0 := hbr
  rw [← augPi_kzTheta_commBracket p r₁ r₂, hbr']
  constructor
  · intro hQ
    apply (augPi_kzTheta_eq_zero_iff p m0).mpr
    rw [centerByMetabelianKernel_eq_commutator] at hQ
    obtain ⟨m₁, m₂, hm⟩ := commutator_quotientD2D3_eq p (commElem d₁ d₂) hQ
    exact ⟨m₁, m₂, hm⟩
  · intro h0
    obtain ⟨c₁, c₂, hc⟩ := (augPi_kzTheta_eq_zero_iff p m0).mp h0
    let _ := moduleQuotientD2D3 p
    obtain ⟨q₁, hq₁⟩ := Additive.ofMul.surjective c₁
    obtain ⟨z₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨q₂, hq₂⟩ := Additive.ofMul.surjective c₂
    obtain ⟨z₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have heq_mod : (QuotientGroup.mk ⟨commElem d₁ d₂, hcomm_D2⟩ : QuotientD2D3 p) =
        QuotientGroup.mk ⟨commElem (z₁ : freeProPTwo p) (genX p) *
          commElem (z₂ : freeProPTwo p) (genY p),
          Subgroup.mul_mem _
            (Subgroup.commutator_le_left (secondDerivedSubgroup p) ⊤
              (commElem_mem_commutator z₁.2 (Subgroup.mem_top _)))
            (Subgroup.commutator_le_left (secondDerivedSubgroup p) ⊤
              (commElem_mem_commutator z₂.2 (Subgroup.mem_top _)))⟩ := by
      apply Additive.ofMul.injective
      change m0 = _
      rw [hc, ← hq₁, ← hq₂, sub_smul, one_smul, sub_smul, one_smul,
        moduleQuotientD2D3_of_smul, moduleQuotientD2D3_of_smul]
      apply Additive.toMul.injective
      simp only [sub_eq_add_neg, toMul_ofMul, toMul_add, toMul_neg]
      rw [xBar_def, yBar_def]
      have hsingle : ∀ (d : secondDerivedSubgroup p) (f : freeProPTwo p)
          (hmem : commElem (d : freeProPTwo p) f ∈ secondDerivedSubgroup p),
          (f : AbelianQuot p) • (QuotientGroup.mk d : QuotientD2D3 p) *
            (QuotientGroup.mk d : QuotientD2D3 p)⁻¹ =
          QuotientGroup.mk ⟨commElem (d : freeProPTwo p) f, hmem⟩ := by
        intro d f hmem
        rw [smul_quotientD2D3_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        apply Subgroup.mem_subgroupOf.mpr
        have hid : ((conjD2 p f d : freeProPTwo p) * (d : freeProPTwo p)⁻¹)⁻¹ *
            commElem (d : freeProPTwo p) f =
            commElem (d : freeProPTwo p)⁻¹ (conjD2 p f d : freeProPTwo p) := by
          have hcj : (conjD2 p f d : freeProPTwo p) = f⁻¹ * (d : freeProPTwo p) * f := rfl
          rw [commElem_def, commElem_def, hcj]; group
        change ((conjD2 p f d : freeProPTwo p) * (d : freeProPTwo p)⁻¹)⁻¹ *
          commElem (d : freeProPTwo p) f ∈ thirdDerivedSubgroup p
        rw [hid]
        exact Subgroup.le_topologicalClosure _
          (commElem_mem_commutator ((secondDerivedSubgroup p).inv_mem d.2)
            (secondDerivedSubgroup_le_derivedSubgroup p (conjD2 p f d).2))
      change ((genX p : AbelianQuot p) • (QuotientGroup.mk z₁ : QuotientD2D3 p) *
          (QuotientGroup.mk z₁ : QuotientD2D3 p)⁻¹) *
        ((genY p : AbelianQuot p) • (QuotientGroup.mk z₂ : QuotientD2D3 p) *
          (QuotientGroup.mk z₂ : QuotientD2D3 p)⁻¹) =
        QuotientGroup.mk ⟨commElem (z₁ : freeProPTwo p) (genX p) *
          commElem (z₂ : freeProPTwo p) (genY p),
          Subgroup.mul_mem _
            (Subgroup.commutator_le_left (secondDerivedSubgroup p) ⊤
              (commElem_mem_commutator z₁.2 (Subgroup.mem_top _)))
            (Subgroup.commutator_le_left (secondDerivedSubgroup p) ⊤
              (commElem_mem_commutator z₂.2 (Subgroup.mem_top _)))⟩
      rw [hsingle z₁ (genX p) _, hsingle z₂ (genY p) _, ← QuotientGroup.mk_mul]
      · rfl
      · exact Subgroup.commutator_le_left (secondDerivedSubgroup p) ⊤
          (commElem_mem_commutator z₂.2 (Subgroup.mem_top _))
      · exact Subgroup.commutator_le_left (secondDerivedSubgroup p) ⊤
          (commElem_mem_commutator z₁.2 (Subgroup.mem_top _))
    have hdiff : (commElem z₁.1 (genX p) * commElem z₂.1 (genY p))⁻¹ * commElem d₁ d₂ ∈
        thirdDerivedSubgroup p := by
      have h := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp heq_mod.symm)
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h
    have hprod : commElem d₁ d₂ = (commElem z₁.1 (genX p) * commElem z₂.1 (genY p)) *
        ((commElem z₁.1 (genX p) * commElem z₂.1 (genY p))⁻¹ * commElem d₁ d₂) := by group
    rw [hprod]
    exact (centerByMetabelianKernel p).mul_mem
      ((centerByMetabelianKernel p).mul_mem
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₁.2 (Subgroup.mem_top _)))
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₂.2 (Subgroup.mem_top _))))
      (thirdDerivedSubgroup_le_centerByMetabelianKernel p hdiff)

/-- **Proposition `\ref{P2}`(i)**: for every `a ∈ C \ D₂` and `d ∈ D`,
`[a, d] ∈ Q ↔ d ∈ C`. -/
theorem centralizer_mod_Q_iff_subgroupC {a d : freeProPTwo p}
    (haC : a ∈ subgroupC p) (haD2 : a ∉ secondDerivedSubgroup p) (hd : d ∈ derivedSubgroup p) :
    commElem a d ∈ centerByMetabelianKernel p ↔ d ∈ subgroupC p := by
  have haD : a ∈ derivedSubgroup p := subgroupC_le_derivedSubgroup p haC
  rw [commElem_mem_Q_iff_bracket_eq_zero p haD hd, mem_subgroupC_iff p hd]
  let ra := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨a, haD⟩))
  let rd := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩))
  have hra_star : starInv p ra = ra := (mem_subgroupC_iff p haD).mp haC
  have hra_ne : ra ≠ 0 := by
    intro hr0
    have hmk0 : Additive.ofMul (QuotientGroup.mk ⟨a, haD⟩ : QuotientD1D2 p) = 0 :=
      (freeCyclicActionEquiv p).symm.injective (hr0.trans (map_zero _).symm)
    have hq1 : (QuotientGroup.mk ⟨a, haD⟩ : QuotientD1D2 p) = 1 := by
      have h := congrArg Additive.toMul hmk0
      rwa [toMul_ofMul, toMul_zero] at h
    exact haD2 (Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq1))
  change ra * starInv p rd - rd * starInv p ra = 0 ↔ starInv p rd = rd
  rw [hra_star]
  have hfact : ra * starInv p rd - rd * ra = ra * (starInv p rd - rd) := by
    rw [iwasawaAlgebraTwo_mul_comm p rd ra, mul_sub]
  rw [hfact]
  let Φ := iwasawaTwoMvPowerSeriesEquiv p
  constructor
  · intro h0
    have hΦ := congrArg Φ h0
    rw [map_mul, map_zero] at hΦ
    rcases mul_eq_zero.mp hΦ with hra0 | hrd0
    · exact absurd (Φ.injective (hra0.trans (map_zero Φ).symm)) hra_ne
    · exact sub_eq_zero.mp (Φ.injective (hrd0.trans (map_zero Φ).symm))
  · intro h; rw [h, sub_self, mul_zero]

/-- **Proposition `\ref{P2}`(ii)**: for every `b ∈ N \ D₂` and `d ∈ D`,
`[b, d] ∈ Q ↔ d ∈ N`. -/
theorem centralizer_mod_Q_iff_subgroupN {b d : freeProPTwo p}
    (hbN : b ∈ subgroupN p) (hbD2 : b ∉ secondDerivedSubgroup p) (hd : d ∈ derivedSubgroup p) :
    commElem b d ∈ centerByMetabelianKernel p ↔ d ∈ subgroupN p := by
  have hbD : b ∈ derivedSubgroup p := subgroupN_le_derivedSubgroup p hbN
  rw [commElem_mem_Q_iff_bracket_eq_zero p hbD hd, mem_subgroupN_iff p hd]
  let rb := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨b, hbD⟩))
  let rd := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩))
  have hrb_star : starInv p rb = -rb := (mem_subgroupN_iff p hbD).mp hbN
  have hrb_ne : rb ≠ 0 := by
    intro hr0
    have hmk0 : Additive.ofMul (QuotientGroup.mk ⟨b, hbD⟩ : QuotientD1D2 p) = 0 :=
      (freeCyclicActionEquiv p).symm.injective (hr0.trans (map_zero _).symm)
    have hq1 : (QuotientGroup.mk ⟨b, hbD⟩ : QuotientD1D2 p) = 1 := by
      have h := congrArg Additive.toMul hmk0
      rwa [toMul_ofMul, toMul_zero] at h
    exact hbD2 (Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq1))
  change rb * starInv p rd - rd * starInv p rb = 0 ↔ starInv p rd = -rd
  rw [hrb_star]
  have hfact : rb * starInv p rd - rd * (-rb) = rb * (starInv p rd + rd) := by
    rw [mul_neg, sub_neg_eq_add, iwasawaAlgebraTwo_mul_comm p rd rb, mul_add]
  rw [hfact]
  let Φ := iwasawaTwoMvPowerSeriesEquiv p
  constructor
  · intro h0
    have hΦ := congrArg Φ h0
    rw [map_mul, map_zero] at hΦ
    rcases mul_eq_zero.mp hΦ with hrb0 | hrd0
    · exact absurd (Φ.injective (hrb0.trans (map_zero Φ).symm)) hrb_ne
    · exact eq_neg_of_add_eq_zero_left (Φ.injective (hrd0.trans (map_zero Φ).symm))
  · intro h; rw [h, neg_add_cancel, mul_zero]

/-- **Proposition `\ref{P1}`(iii)** (set equality for `i = 1`):
`M₁(x - 1) ∩ M₁(y - 1) = M₁(x - 1)(y - 1)`. -/
theorem prop_P1_iii_set_M1 :
    let _ := moduleQuotientD1D2 p
    let rx := completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1
    let ry := completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1
    (Set.range (fun a : Additive (QuotientD1D2 p) ↦ rx • a)) ∩
        (Set.range (fun b : Additive (QuotientD1D2 p) ↦ ry • b)) =
      Set.range (fun c : Additive (QuotientD1D2 p) ↦ (rx * ry) • c) := by
  intro _ rx ry
  ext d
  simp only [Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨c, ha, -⟩ := prop_P1_iii_M1 p a b hb.symm
    exact ⟨c, by rw [ha, ← mul_smul]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨⟨ry • c, by rw [← mul_smul]⟩, ⟨rx • c, ?_⟩⟩
    rw [← mul_smul, iwasawaAlgebraTwo_mul_comm p rx ry]

/-- **Proposition `\ref{P1}`(iii)** (set equality for `i = 2`):
`M₂(x - 1) ∩ M₂(y - 1) = M₂(x - 1)(y - 1)`. -/
theorem prop_P1_iii_set_M2 :
    let _ := moduleQuotientD2D3 p
    let rx := completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1
    let ry := completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1
    (Set.range (fun a : Additive (QuotientD2D3 p) ↦ rx • a)) ∩
        (Set.range (fun b : Additive (QuotientD2D3 p) ↦ ry • b)) =
      Set.range (fun c : Additive (QuotientD2D3 p) ↦ (rx * ry) • c) := by
  intro _ rx ry
  ext d
  simp only [Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨c, ha, -⟩ := prop_MxiintersectMeta p a b hb.symm
    exact ⟨c, by rw [ha, ← mul_smul]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨⟨ry • c, by rw [← mul_smul]⟩, ⟨rx • c, ?_⟩⟩
    rw [← mul_smul, iwasawaAlgebraTwo_mul_comm p rx ry]

theorem commU_not_mem_secondDerivedSubgroup :
    commU p ∉ secondDerivedSubgroup p := by
  intro hmem
  have huD : commU p ∈ derivedSubgroup p :=
    Subgroup.le_topologicalClosure _
      (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hmk : Additive.ofMul (QuotientGroup.mk ⟨commU p, huD⟩ : QuotientD1D2 p) = 0 := by
    change Additive.ofMul (QuotientGroup.mk ⟨commU p, huD⟩ : QuotientD1D2 p) =
      Additive.ofMul (1 : QuotientD1D2 p)
    congr 1; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hmem)
  have h1 : (1 : IwasawaAlgebraTwo p) = 0 := by
    apply (freeCyclicActionEquiv p).injective
    rw [freeCyclicActionEquiv_apply, one_smul, uBar_def, hmk, map_zero]
  exact one_ne_zero h1

/-- **Proposition `\ref{P2}`**: for every `d ∈ D`, `[u, d] ∈ Q ↔ d ∈ C`. -/
theorem centralizer_commU_mod_Q_iff_subgroupC {d : freeProPTwo p} (hd : d ∈ derivedSubgroup p) :
    commElem (commU p) d ∈ centerByMetabelianKernel p ↔ d ∈ subgroupC p :=
  centralizer_mod_Q_iff_subgroupC p (commU_mem_subgroupC p)
    (commU_not_mem_secondDerivedSubgroup p) hd

/-- **Proposition `\ref{P2}`**: `N < D`. -/
theorem subgroupN_lt_derivedSubgroup : subgroupN p < derivedSubgroup p := by
  refine lt_of_le_of_ne (subgroupN_le_derivedSubgroup p) fun hND ↦ ?_
  have huD : commU p ∈ derivedSubgroup p :=
    Subgroup.le_topologicalClosure _
      (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have huN : commU p ∈ subgroupN p := hND.symm ▸ huD
  have huD2 : commU p ∈ secondDerivedSubgroup p := by
    rw [← subgroupC_inf_subgroupN p]
    exact ⟨commU_mem_subgroupC p, huN⟩
  exact commU_not_mem_secondDerivedSubgroup p huD2

private lemma continuous_freeCyclicActionEquiv_symm :
    Continuous (freeCyclicActionEquiv p).symm := by
  let _ : T2Space (AbelianQuot p) :=
    Homeomorph.t2Space (abelianQuotTopEquiv p).symm.toHomeomorph
  let _ : CompactSpace (AbelianQuot p) :=
    Homeomorph.compactSpace (abelianQuotTopEquiv p).symm.toHomeomorph
  let _ : T2Space (Additive (QuotientD1D2 p)) := by
    have _ : IsClosed (((secondDerivedSubgroup p).subgroupOf (derivedSubgroup p) :
        Subgroup (derivedSubgroup p)) : Set (derivedSubgroup p)) :=
      (isClosed_secondDerivedSubgroup p).preimage continuous_subtype_val
    exact inferInstance
  let _ := moduleQuotientD1D2 p
  let _ := continuousSMul_moduleQuotientD1D2 p
  have hcont : Continuous (freeCyclicActionEquiv p) := by
    have heq : ⇑(freeCyclicActionEquiv p) = fun r : IwasawaAlgebraTwo p ↦ r • uBar p :=
      funext (freeCyclicActionEquiv_apply p)
    rw [heq]; exact continuous_id.smul continuous_const
  exact (hcont.homeoOfEquivCompactToT2 (f := (freeCyclicActionEquiv p).toEquiv)).symm.continuous

theorem isClosed_subgroupC : IsClosed (subgroupC p : Set (freeProPTwo p)) := by
  let _ : CompactSpace (derivedSubgroup p) :=
    isCompact_iff_compactSpace.mp (isClosed_derivedSubgroup p).isCompact
  have hRPlus : IsClosed (RPlus p : Set (IwasawaAlgebraTwo p)) :=
    isClosed_eq (continuous_starInv p) continuous_id
  let S_sub : Set (derivedSubgroup p) :=
    (fun d : derivedSubgroup p ↦ (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk d))) ⁻¹' (RPlus p : Set (IwasawaAlgebraTwo p))
  have hS_closed : IsClosed S_sub :=
    hRPlus.preimage ((continuous_freeCyclicActionEquiv_symm p).comp
      (continuous_ofMul.comp QuotientGroup.continuous_mk))
  have himg : (subgroupC p : Set (freeProPTwo p)) = Subtype.val '' S_sub := by
    ext d; simp [subgroupC, S_sub, RPlus]
  rw [himg]; exact (hS_closed.isCompact.image continuous_subtype_val).isClosed

theorem isClosed_subgroupN : IsClosed (subgroupN p : Set (freeProPTwo p)) := by
  let _ : CompactSpace (derivedSubgroup p) :=
    isCompact_iff_compactSpace.mp (isClosed_derivedSubgroup p).isCompact
  have hRMinus : IsClosed (RMinus p : Set (IwasawaAlgebraTwo p)) :=
    isClosed_eq (continuous_starInv p) continuous_neg
  let S_sub : Set (derivedSubgroup p) :=
    (fun d : derivedSubgroup p ↦ (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk d))) ⁻¹' (RMinus p : Set (IwasawaAlgebraTwo p))
  have hS_closed : IsClosed S_sub :=
    hRMinus.preimage ((continuous_freeCyclicActionEquiv_symm p).comp
      (continuous_ofMul.comp QuotientGroup.continuous_mk))
  have himg : (subgroupN p : Set (freeProPTwo p)) = Subtype.val '' S_sub := by
    ext d; simp [subgroupN, S_sub, RMinus]
  rw [himg]; exact (hS_closed.isCompact.image continuous_subtype_val).isClosed

end PropositionP1

end Papers.arxiv_2505_04816
