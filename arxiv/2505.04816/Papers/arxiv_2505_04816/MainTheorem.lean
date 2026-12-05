module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.CentreByMetabelian

import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.Hopfian
import TauCeti.Topology.Algebra.Group.Profinite.Free.ULift

/-!
# Finite Axiomatizability of $F/D_3$ and Main Theorem (`\ref{mainthm}`)

This module completes the proof of Theorem `\ref{mainthm}` of Dan Segal's
*On some relatively free pro-$p$ groups* (`arXiv:2505.04816`), proving finite axiomatizability
among all profinite groups for the free 2-generator $\mathfrak{N}_2$-by-abelian pro-$p$ group
`FreeN2ByAbelianProP p` ($F/D_3$) and combining it with `FreeCentreByMetabelianProP p` ($F/Q$)
from `CentreByMetabelian`.

## Main declarations

* `Papers.arxiv_2505_04816.instTotallyDisconnectedSpace_freeN2ByAbelianProP`,
  `Papers.arxiv_2505_04816.isProP_freeN2ByAbelianProP`: profinite and pro-$p$ structure on
  `FreeN2ByAbelianProP p`.
* `Papers.arxiv_2505_04816.center_derived_freeN2ByAbelianProP_eq`:
  $\mathrm{Z}(D/D_3) = D_2/D_3$ inside `FreeN2ByAbelianProP p`.
* `Papers.arxiv_2505_04816.eq_bot_of_p1_p2`: Nakayama-type uniqueness criterion
  (`main.tex` lines 282–315) forcing $K = D_3$ for normal $D_3 \le K \le Q$ satisfying P1 and P2.
* `Papers.arxiv_2505_04816.n2ByAbelianProPSentence`,
  `Papers.arxiv_2505_04816.n2ByAbelianFASentence`: first-order sentences $\sigma$ and
  $\sigma \wedge \mathrm{C1} \wedge \mathrm{C2} \wedge \mathrm{C3}$ characterizing $F/D_3$.
* `Papers.arxiv_2505_04816.realize_n2ByAbelianFASentence_freeN2ByAbelianProP`,
  `Papers.arxiv_2505_04816.nonempty_continuousMulEquiv_freeN2ByAbelianProP_of_realize`,
  `Papers.arxiv_2505_04816.isFinitelyAxiomatizableAmongProfinite_freeN2ByAbelianProP`:
  second claim of Theorem `\ref{mainthm}`.
* `Papers.arxiv_2505_04816.theorem_mainthm`: full statement of Theorem `\ref{mainthm}`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Theorem `\ref{mainthm}` lines
  41–45 and Section 2 lines 268–408).

## Formalization Notes

None.
-/

public section

open FirstOrder FirstOrder.Language TauCeti Multiplicative Additive
open scoped MvPowerSeries.WithPiTopology commutatorElement

namespace Papers.arxiv_2505_04816

/-! ### 1. Structure of $F/D_3$ and Nakayama Criterion (`eq_bot_of_p1_p2`) -/

section N2ByAbelianStructure

/-- `FreeN2ByAbelianProP p` (`F/D₃`) is totally disconnected. -/
scoped instance instTotallyDisconnectedSpace_freeN2ByAbelianProP (p : ℕ) :
    TotallyDisconnectedSpace (FreeN2ByAbelianProP p) :=
  let _ : IsClosed (thirdDerivedSubgroup p : Set (freeProPTwo p)) :=
    isClosed_thirdDerivedSubgroup p
  TauCeti.QuotientGroup.instTotallyDisconnectedSpace

/-- `FreeN2ByAbelianProP p` (`F/D₃`) is a pro-$p$ group. -/
theorem isProP_freeN2ByAbelianProP (p : ℕ) : IsProP p (FreeN2ByAbelianProP p) :=
  (isProP_freeProP p (Fin 2)).quotient (thirdDerivedSubgroup p)

private lemma mul_comm_iff_commElem_eq_one {G : Type*} [Group G] (a b : G) :
    a * b = b * a ↔ commElem a b = 1 := by
  rw [commElem_def]; exact ⟨fun h ↦ by rw [mul_assoc, h]; group,
    fun h ↦ by rw [show a * b = b * a * (a⁻¹ * b⁻¹ * a * b) by group, h, mul_one]⟩

private lemma commElem_mem_normal {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {a : G} (ha : a ∈ N) (g : G) : commElem a g ∈ N := by
  simpa [commElem_def, mul_assoc] using N.mul_mem (N.inv_mem ha) (‹N.Normal›.conj_mem a ha g⁻¹)

private lemma commElem_inv_left_of_abelian_normal {G : Type*} [Group G]
    {M : Subgroup G} [M.Normal] (hM : ∀ a ∈ M, ∀ b ∈ M, Commute a b)
    {a : G} (ha : a ∈ M) (g : G) : commElem a⁻¹ g = (commElem a g)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← commElem_mul_left_of_abelian_normal hM (m₁ := ⟨a⁻¹, M.inv_mem ha⟩)
      (m₂ := ⟨a, ha⟩) g, inv_mul_cancel, commElem_one_left]

private lemma continuousMulEquiv_map_commElem {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (a b : G) :
    e (commElem a b) = commElem (e a) (e b) := by simp only [commElem_def, map_mul, map_inv]

private lemma mulEquiv_map_commElem {G H : Type*} [Group G] [Group H] (e : G ≃* H) (a b : G) :
    e (commElem a b) = commElem (e a) (e b) := by simp only [commElem_def, map_mul, map_inv]

private lemma mulEquiv_mem_commutator_iff {G : Type*} [Group G] (e : G ≃* G) (z : G) :
    z ∈ commutator G ↔ e.symm z ∈ commutator G := by
  rw [commutator_def]
  have himg (f : G ≃* G) : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆.map f.toMonoidHom =
      ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ f.surjective]
  exact ⟨fun hz ↦ by rw [← himg e.symm]; exact ⟨z, hz, rfl⟩,
    fun hz ↦ by rw [← himg e]; exact ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩

private lemma isClosed_map_of_isClosed {G H : Type*} [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace H] [T2Space H] [Group G] [Group H]
    (K : Subgroup G) (hK : IsClosed (K : Set G)) (f : G →* H) (hf : Continuous f) :
    IsClosed ((K.map f : Subgroup H) : Set H) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  rw [show ((K.map f : Subgroup H) : Set H) = Set.range (fun d : K ↦ f d) by ext z; simp]
  exact (isCompact_range (hf.comp continuous_subtype_val)).isClosed

private noncomputable def witnessW (p : ℕ) : freeProPTwo p :=
  commElem (commU p) (commElem (commU p) (genX p))

private lemma witnessW_mem_secondDerivedSubgroup (p : ℕ) :
    witnessW p ∈ secondDerivedSubgroup p :=
  let hD := Subgroup.le_topologicalClosure _
    (commElem_mem_commutator (Subgroup.mem_top (commU p)) (Subgroup.mem_top (genX p)))
  Subgroup.le_topologicalClosure _ (commElem_mem_commutator (Subgroup.le_topologicalClosure _
    (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))) hD)

private lemma coeff_two_iwasawa_one_sub_xBar_sq (p : ℕ) [Fact p.Prime] :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)
      (iwasawaTwoMvPowerSeriesEquiv p
        (1 - (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)) ^ 2)) = -1 := by
  rw [map_sub, map_one, map_pow, xBar_def, iwasawaTwoMvPowerSeriesEquiv_genX,
    show (1 - (1 + MvPowerSeries.X (0 : Fin 2)) ^ 2 : MvPowerSeries (Fin 2) ℤ_[p]) =
      -((2 : ℕ) • MvPowerSeries.X (0 : Fin 2)) - MvPowerSeries.X 0 ^ 2 by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring,
    map_sub, map_neg, map_nsmul, MvPowerSeries.coeff_X, ite_eq_right_iff.mpr fun he ↦ by
      have h0' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) he; simp at h0',
    MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same, nsmul_zero, neg_zero, zero_sub]

private lemma one_sub_xBar_sq_ne_zero (p : ℕ) [Fact p.Prime] :
    (1 : IwasawaAlgebraTwo p) -
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)) ^ 2 ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun r ↦ MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)
    (iwasawaTwoMvPowerSeriesEquiv p r)) h0
  rw [coeff_two_iwasawa_one_sub_xBar_sq p, map_zero, map_zero] at hc; norm_num at hc

private lemma one_sub_xBar_ne_zero (p : ℕ) [Fact p.Prime] :
    completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1 ≠ 0 := fun hx1 ↦
  one_sub_xBar_sq_ne_zero p <| by
    rw [show completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) = 1 from sub_eq_zero.mp hx1,
      one_pow, sub_self]

private lemma one_sub_yBar_ne_zero (p : ℕ) [Fact p.Prime] :
    completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1 ≠ 0 := fun hy1 ↦ by
  have h1 := congrArg (iwasawaTwoMvPowerSeriesEquiv p) hy1
  rw [map_sub, map_one, yBar_def, iwasawaTwoMvPowerSeriesEquiv_genY, add_sub_cancel_left,
    map_zero] at h1
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 1 1)) h1; simp at hc

private lemma completedGroupAlgebra_of_sub_one_ne_zero (p : ℕ) [Fact p.Prime]
    {g : AbelianQuot p} (hg : g ≠ 1) :
    completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g - 1 ≠ 0 := fun h0 ↦ by
  let _ : CompactSpace (AbelianQuot p) :=
    Homeomorph.compactSpace (abelianQuotTopEquiv p).symm.toHomeomorph
  let _ : TotallyDisconnectedSpace (AbelianQuot p) :=
    Homeomorph.totallyDisconnectedSpace (abelianQuotTopEquiv p).symm.toHomeomorph
  obtain ⟨U, hgU⟩ : ∃ U : OpenNormalSubgroup (AbelianQuot p), g ∉ U.toSubgroup := by
    by_contra hall; push Not at hall; exact hg (Subgroup.eq_one_of_mem_iInf_openNormalSubgroup hall)
  have hproj := congrArg (completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p) U) h0
  rw [map_sub, map_one, completedGroupAlgebra.proj_of, map_zero] at hproj
  have hc := congrArg (fun x : MonoidAlgebra ℤ_[p] (AbelianQuot p ⧸ U.toSubgroup) ↦
    x.coeff (1 : AbelianQuot p ⧸ U.toSubgroup)) hproj
  have hne : (g : AbelianQuot p ⧸ U.toSubgroup) ≠ 1 := fun h1 ↦
    hgU ((QuotientGroup.eq_one_iff g).mp h1)
  rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero] at hc; simp [hne.symm] at hc

private lemma augPi_kzTheta_witnessW (p : ℕ) [Fact p.Prime] :
    augPi p (kzTheta p (Additive.ofMul (QuotientGroup.mk
      ⟨witnessW p, witnessW_mem_secondDerivedSubgroup p⟩ : QuotientD2D3 p))) =
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)⁻¹ -
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) := by
  let u := commU p; let ux := commElem u (genX p)
  have huD : u ∈ derivedSubgroup p := Subgroup.le_topologicalClosure _
    (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have huxD : ux ∈ derivedSubgroup p := Subgroup.le_topologicalClosure _
    (commElem_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top _))
  have hr1 : (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨u, huD⟩ : QuotientD1D2 p)) = 1 :=
    (freeCyclicActionEquiv p).injective (by simp [freeCyclicActionEquiv_apply, uBar_def, u])
  have hr2 : (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨ux, huxD⟩ : QuotientD1D2 p)) =
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1 := by
    let _ := moduleQuotientD1D2 p; apply (freeCyclicActionEquiv p).injective
    rw [(freeCyclicActionEquiv p).apply_symm_apply, freeCyclicActionEquiv_apply,
      sub_smul, one_smul, moduleQuotientD1D2_of_smul, xBar_def, uBar_def]
    apply Additive.toMul.injective
    simp only [sub_eq_add_neg, toMul_ofMul, toMul_add, toMul_neg, Additive.toMul_smul]
    rw [smul_quotientD1D2_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    apply Subgroup.mem_subgroupOf.mpr
    have hid : (ux)⁻¹ * ((conjD1 p (genX p) ⟨u, huD⟩ : freeProPTwo p) * u⁻¹) =
        commElem (conjD1 p (genX p) ⟨u, huD⟩ : freeProPTwo p) u⁻¹ := by
      have hcj : (conjD1 p (genX p) ⟨u, huD⟩ : freeProPTwo p) = (genX p)⁻¹ * u * genX p := rfl
      dsimp only [ux]; rw [hcj, commElem_def, commElem_def]; group
    change (ux)⁻¹ * ((conjD1 p (genX p) ⟨u, huD⟩ : freeProPTwo p) * u⁻¹) ∈ secondDerivedSubgroup p
    rw [hid]; exact Subgroup.le_topologicalClosure _
      (commElem_mem_commutator (conjD1 p (genX p) ⟨u, huD⟩).2 ((derivedSubgroup p).inv_mem huD))
  have hmw_eq : commBracket p 1 (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) =
      Additive.ofMul (QuotientGroup.mk
        ⟨witnessW p, witnessW_mem_secondDerivedSubgroup p⟩ : QuotientD2D3 p) :=
    (congrArg₂ (commBracket p) hr1.symm hr2.symm).trans (commBracket_eq_of_mk p
      (w₁ := ⟨u, huD⟩) (w₂ := ⟨ux, huxD⟩)
      ((freeCyclicActionEquiv p).apply_symm_apply _).symm
      ((freeCyclicActionEquiv p).apply_symm_apply _).symm)
  rw [← hmw_eq, augPi_kzTheta_commBracket, one_mul, map_sub, map_one, starInv_of, mul_one]; abel

private lemma quotientD2D3_smul_of_sub_one {p : ℕ} [Fact p.Prime]
    (w : secondDerivedSubgroup p) (f : freeProPTwo p)
    (hmem : commElem (w : freeProPTwo p) f ∈ secondDerivedSubgroup p :=
      centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator w.2 (Subgroup.mem_top f)))) :
    let _ := moduleQuotientD2D3 p
    (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p) - 1) •
      Additive.ofMul (QuotientGroup.mk w : QuotientD2D3 p) =
      Additive.ofMul (QuotientGroup.mk ⟨commElem (w : freeProPTwo p) f, hmem⟩ :
        QuotientD2D3 p) := by
  intro _; rw [sub_smul, one_smul, moduleQuotientD2D3_of_smul]; apply Additive.toMul.injective
  simp only [sub_eq_add_neg, toMul_ofMul, toMul_add, toMul_neg]
  change (f : AbelianQuot p) • (QuotientGroup.mk w : QuotientD2D3 p) *
      (QuotientGroup.mk w : QuotientD2D3 p)⁻¹ =
    QuotientGroup.mk ⟨commElem (w : freeProPTwo p) f, hmem⟩
  rw [smul_quotientD2D3_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  apply Subgroup.mem_subgroupOf.mpr
  have hid : ((conjD2 p f w : freeProPTwo p) * (w : freeProPTwo p)⁻¹)⁻¹ *
      commElem (w : freeProPTwo p) f =
      commElem (w : freeProPTwo p)⁻¹ (conjD2 p f w : freeProPTwo p) := by
    have hcj : (conjD2 p f w : freeProPTwo p) = f⁻¹ * (w : freeProPTwo p) * f := rfl
    rw [commElem_def, commElem_def, hcj]; group
  change ((conjD2 p f w : freeProPTwo p) * (w : freeProPTwo p)⁻¹)⁻¹ *
    commElem (w : freeProPTwo p) f ∈ thirdDerivedSubgroup p
  rw [hid]; exact Subgroup.le_topologicalClosure _ (commElem_mem_commutator
    ((secondDerivedSubgroup p).inv_mem w.2)
    (secondDerivedSubgroup_le_derivedSubgroup p (conjD2 p f w).2))

private lemma quotientD2D3_ofMul_mk_eq_zero_iff (p : ℕ) (w : secondDerivedSubgroup p) :
    Additive.ofMul (QuotientGroup.mk w : QuotientD2D3 p) = 0 ↔
      (w : freeProPTwo p) ∈ thirdDerivedSubgroup p :=
  ⟨fun h0 ↦ Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff w).mp <| by
      have h := congrArg Additive.toMul h0; rwa [toMul_ofMul, toMul_zero] at h),
   fun hw ↦ by rw [(QuotientGroup.eq_one_iff w).mpr (Subgroup.mem_subgroupOf.mpr hw)]; rfl⟩

private lemma witnessW_not_mem_thirdDerivedSubgroup (p : ℕ) [Fact p.Prime] :
    witnessW p ∉ thirdDerivedSubgroup p := fun hw ↦ by
  have h0 := (quotientD2D3_ofMul_mk_eq_zero_iff p
    ⟨witnessW p, witnessW_mem_secondDerivedSubgroup p⟩).mpr hw
  have haug := augPi_kzTheta_witnessW p
  change augPi p (kzTheta p _) = _ at haug; rw [h0, map_zero, map_zero] at haug
  have hmul := congrArg (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) * ·) haug
  rw [mul_zero, mul_sub, ← map_mul, mul_inv_cancel, map_one, ← sq] at hmul
  exact one_sub_xBar_sq_ne_zero p hmul.symm

private lemma abelianQuot_eq_one_of_commElem_mem_D3 {p : ℕ} [Fact p.Prime]
    {w : secondDerivedSubgroup p} {f : freeProPTwo p}
    (hw : (w : freeProPTwo p) ∉ thirdDerivedSubgroup p)
    (hwf : commElem (w : freeProPTwo p) f ∈ thirdDerivedSubgroup p) :
    (f : AbelianQuot p) = 1 := by
  let _ := moduleQuotientD2D3 p
  let mw : Additive (QuotientD2D3 p) := Additive.ofMul (QuotientGroup.mk w)
  have hsm : (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p) - 1) • mw =
      0 := by
    rw [quotientD2D3_smul_of_sub_one w f]; exact (quotientD2D3_ofMul_mk_eq_zero_iff p _).mpr hwf
  by_contra hne
  exact hw ((quotientD2D3_ofMul_mk_eq_zero_iff p w).mp
    ((prop_P1_ii p _ mw hsm).resolve_left (completedGroupAlgebra_of_sub_one_ne_zero p hne)))

private lemma exists_mem_subgroupN_not_secondDerived (p : ℕ) [Fact p.Prime] :
    ∃ b₀ ∈ subgroupN p, b₀ ∉ secondDerivedSubgroup p := by
  let r₀ : IwasawaAlgebraTwo p := completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) -
    completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)⁻¹
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ one_sub_xBar_sq_ne_zero p <| by
    have hmul := congrArg (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) * ·) h0
    rw [mul_sub, ← sq, ← map_mul, mul_inv_cancel, map_one, mul_zero] at hmul
    rwa [← neg_eq_zero, neg_sub]
  obtain ⟨q, hq⟩ := Additive.ofMul.surjective (freeCyclicActionEquiv p r₀)
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨(b : freeProPTwo p), (mem_subgroupN_iff p b.2).mpr ?_, fun hbD2 ↦ hr₀_ne ?_⟩
  · have hr : (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk b)) = r₀ := by
      rw [hq, (freeCyclicActionEquiv p).symm_apply_apply]
    rw [hr]; dsimp only [r₀]; rw [map_sub, starInv_of, starInv_of, inv_inv]; abel
  · have h0 : Additive.ofMul (QuotientGroup.mk b : QuotientD1D2 p) = 0 := by
      rw [(QuotientGroup.eq_one_iff b).mpr (Subgroup.mem_subgroupOf.mpr hbD2)]; rfl
    rw [hq] at h0; exact (freeCyclicActionEquiv p).injective (h0.trans (map_zero _).symm)

private lemma mem_secondDerived_of_forall_commElem_mem_Q {p : ℕ} [Fact p.Prime]
    {d : freeProPTwo p} (hd : d ∈ derivedSubgroup p)
    (hcomm : ∀ b ∈ derivedSubgroup p, commElem d b ∈ centerByMetabelianKernel p) :
    d ∈ secondDerivedSubgroup p := by
  have hdC : d ∈ subgroupC p := by
    rw [← centralizer_commU_mod_Q_iff_subgroupC p hd, ← Subgroup.inv_mem_iff, commElem_inv_eq]
    exact hcomm (commU p) (Subgroup.le_topologicalClosure _
      (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
  obtain ⟨b₀, hb₀N, hb₀_not_D2⟩ := exists_mem_subgroupN_not_secondDerived p
  have hdN : d ∈ subgroupN p := by
    rw [← centralizer_mod_Q_iff_subgroupN p hb₀N hb₀_not_D2 hd, ← Subgroup.inv_mem_iff,
      commElem_inv_eq]
    exact hcomm b₀ (subgroupN_le_derivedSubgroup p hb₀N)
  rw [← subgroupC_inf_subgroupN p]; exact ⟨hdC, hdN⟩

/-- The center of `D/D₃` inside `FreeN2ByAbelianProP p` (`F/D₃`) is `D₂/D₃` (`main.tex`
lines 78–79, 269–270). -/
theorem center_derived_freeN2ByAbelianProP_eq (p : ℕ) [Fact p.Prime] :
    (Subgroup.center ((derivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)))).map
        ((derivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p))).subtype =
      (secondDerivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)) := by
  let qD₃ := QuotientGroup.mk' (thirdDerivedSubgroup p)
  apply le_antisymm
  · rintro _ ⟨⟨z, hzD⟩, hzZ, rfl⟩; obtain ⟨d, hdD, rfl⟩ := hzD
    refine ⟨d, mem_secondDerived_of_forall_commElem_mem_Q hdD fun b hbD ↦ ?_, rfl⟩
    have hcomm_eq := congrArg Subtype.val ((Subgroup.mem_center_iff.mp hzZ) ⟨qD₃ b, ⟨b, hbD, rfl⟩⟩)
    refine thirdDerivedSubgroup_le_centerByMetabelianKernel p ((QuotientGroup.eq_one_iff _).mp ?_)
    change qD₃ (commElem d b) = 1
    rw [map_commElem, ← mul_comm_iff_commElem_eq_one]; exact hcomm_eq.symm
  · rintro _ ⟨w, hwD₂, rfl⟩
    have hwD : qD₃ w ∈ (derivedSubgroup p).map qD₃ :=
      ⟨w, secondDerivedSubgroup_le_derivedSubgroup p hwD₂, rfl⟩
    refine ⟨⟨qD₃ w, hwD⟩, Subgroup.mem_center_iff.mpr fun ⟨_, d, hdD, rfl⟩ ↦ Subtype.ext ?_, rfl⟩
    change qD₃ d * qD₃ w = qD₃ w * qD₃ d
    rw [eq_comm, mul_comm_iff_commElem_eq_one, ← map_commElem]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.le_topologicalClosure _ (commElem_mem_commutator hwD₂ hdD))

private lemma commElem_commElem_comm_of_abelian_centralized {G : Type*} [Group G]
    {M : Subgroup G} [M.Normal] (hM_comm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    {x y : G} (hM_u : ∀ a ∈ M, commElem y x * a = a * commElem y x) {c : G} (hc : c ∈ M) :
    commElem (commElem c x) y = commElem (commElem c y) x := by
  let cx := x⁻¹ * c * x; let cy := y⁻¹ * c * y
  have hcxM : cx ∈ M := by simpa [cx, mul_assoc] using ‹M.Normal›.conj_mem c hc x⁻¹
  have hcyM : cy ∈ M := by simpa [cy, mul_assoc] using ‹M.Normal›.conj_mem c hc y⁻¹
  have hc_conj_eq : y⁻¹ * cx * y = x⁻¹ * cy * x := by
    have hcu' : commElem y x * (x⁻¹ * y⁻¹ * c * y * x) * (commElem y x)⁻¹ =
        x⁻¹ * y⁻¹ * c * y * x := by
      rw [hM_u _ (by simpa [mul_assoc] using ‹M.Normal›.conj_mem c hc (x⁻¹ * y⁻¹)),
        mul_inv_cancel_right]
    calc y⁻¹ * cx * y = (x * y)⁻¹ * c * (x * y) := by simp only [cx]; group
      _ = (y * x * (commElem y x)⁻¹)⁻¹ * c * (y * x * (commElem y x)⁻¹) := by
          rw [show x * y = y * x * (commElem y x)⁻¹ by simp only [commElem_def]; group]
      _ = commElem y x * (x⁻¹ * y⁻¹ * c * y * x) * (commElem y x)⁻¹ := by group
      _ = x⁻¹ * cy * x := by rw [hcu']; simp only [cy]; group
  rw [show commElem (commElem c x) y = cx⁻¹ * c * cy⁻¹ * (y⁻¹ * cx * y) by
        simp only [commElem_def, cx, cy]; group,
    show commElem (commElem c y) x = cy⁻¹ * c * cx⁻¹ * (x⁻¹ * cy * x) by
        simp only [commElem_def, cx, cy]; group, hc_conj_eq]
  congr 1; rw [mul_assoc, hM_comm c hc cy⁻¹ (M.inv_mem hcyM), ← mul_assoc,
    hM_comm _ (M.inv_mem hcxM) _ (M.inv_mem hcyM), mul_assoc,
    hM_comm _ (M.inv_mem hcxM) c hc, ← mul_assoc]

/-- **Uniqueness criterion (`main.tex` lines 282–315)**: if `K` is a normal subgroup of
`freeProPTwo p` with `D₃ ≤ K ≤ Q` satisfying properties P1 (`a ↦ [a, x]` and `a ↦ [a, y]`
injective on `M₂ π`) and P2 (`[M₂, x]π ∩ [M₂, y]π ⊆ [M₂, x, y]π`), then `K = D₃`. -/
theorem eq_bot_of_p1_p2 {p : ℕ} [Fact p.Prime] (K : Subgroup (freeProPTwo p)) [K.Normal]
    (hD3_le : thirdDerivedSubgroup p ≤ K) (hK_le : K ≤ centerByMetabelianKernel p)
    (hP1x : ∀ a ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' K),
      commElem a (genX p : freeProPTwo p ⧸ K) = 1 → a = 1)
    (hP1y : ∀ a ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' K),
      commElem a (genY p : freeProPTwo p ⧸ K) = 1 → a = 1)
    (hP2 : ∀ w : freeProPTwo p ⧸ K,
      (∃ a ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' K),
        w = commElem a (genX p : freeProPTwo p ⧸ K)) →
      (∃ b ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' K),
        w = commElem b (genY p : freeProPTwo p ⧸ K)) →
      ∃ c ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' K),
        w = commElem (commElem c (genX p : freeProPTwo p ⧸ K))
          (genY p : freeProPTwo p ⧸ K)) :
    K = thirdDerivedSubgroup p := by
  let D₃ := thirdDerivedSubgroup p; let qD₃ := QuotientGroup.mk' D₃; let qK := QuotientGroup.mk' K
  let π : FreeN2ByAbelianProP p →* freeProPTwo p ⧸ K :=
    QuotientGroup.map D₃ K (MonoidHom.id _) hD3_le
  have hπ_mk (f : freeProPTwo p) : π (qD₃ f) = qK f := rfl
  let xD3 : FreeN2ByAbelianProP p := qD₃ (genX p); let yD3 : FreeN2ByAbelianProP p := qD₃ (genY p)
  let xK : freeProPTwo p ⧸ K := qK (genX p); let yK : freeProPTwo p ⧸ K := qK (genY p)
  let MD3 : Subgroup (FreeN2ByAbelianProP p) := (secondDerivedSubgroup p).map qD₃
  let MK : Subgroup (freeProPTwo p ⧸ K) := (secondDerivedSubgroup p).map qK
  have hMD3_norm : MD3.Normal :=
    (instNormal_secondDerivedSubgroup p).map qD₃ (QuotientGroup.mk'_surjective D₃)
  have hMK_norm : MK.Normal :=
    (instNormal_secondDerivedSubgroup p).map qK (QuotientGroup.mk'_surjective K)
  have hMD3_comm : ∀ a ∈ MD3, ∀ b ∈ MD3, Commute a b := by
    rintro _ ⟨a₀, ha₀, rfl⟩ _ ⟨b₀, hb₀, rfl⟩
    change qD₃ a₀ * qD₃ b₀ = qD₃ b₀ * qD₃ a₀
    rw [mul_comm_iff_commElem_eq_one, ← map_commElem]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.le_topologicalClosure _
      (commElem_mem_commutator ha₀ (secondDerivedSubgroup_le_derivedSubgroup p hb₀)))
  have hMK_comm : ∀ a ∈ MK, ∀ b ∈ MK, Commute a b := by
    rintro _ ⟨a₀, ha₀, rfl⟩ _ ⟨b₀, hb₀, rfl⟩
    have h := congrArg π (hMD3_comm (qD₃ a₀) ⟨a₀, ha₀, rfl⟩ (qD₃ b₀) ⟨b₀, hb₀, rfl⟩).eq
    rwa [map_mul, map_mul, hπ_mk, hπ_mk] at h
  have hMD3_u : ∀ a ∈ MD3, commElem yD3 xD3 * a = a * commElem yD3 xD3 := by
    rintro _ ⟨a₀, ha₀, rfl⟩
    have h1 : qD₃ (commElem a₀ (commU p)) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.le_topologicalClosure _ (commElem_mem_commutator ha₀
        (Subgroup.le_topologicalClosure _
          (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))))
    rw [map_commElem, commU_def, map_commElem, ← mul_comm_iff_commElem_eq_one] at h1; exact h1.symm
  let Ktilde : Subgroup (FreeN2ByAbelianProP p) := K.map qD₃
  have hKtilde_ker (w : FreeN2ByAbelianProP p) : w ∈ Ktilde ↔ π w = 1 := by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective D₃ w; rw [hπ_mk]
    change qD₃ f ∈ Ktilde ↔ (f : freeProPTwo p ⧸ K) = 1; rw [QuotientGroup.eq_one_iff]
    refine ⟨fun ⟨k, hk, hkf⟩ ↦ ?_, fun hfK ↦ ⟨f, hfK, rfl⟩⟩
    have hdiff : f * k⁻¹ ∈ D₃ := (QuotientGroup.eq_one_iff _).mp <| by
      change qD₃ (f * k⁻¹) = 1; rw [map_mul, map_inv, hkf, mul_inv_cancel]
    rw [show f = f * k⁻¹ * k by group]; exact K.mul_mem (hD3_le hdiff) hk
  have hKtilde_le : Ktilde ≤ ⁅Ktilde, (⊤ : Subgroup (FreeN2ByAbelianProP p))⁆ := by
    rintro w ⟨k₀, hk₀K, rfl⟩
    have hk₀Q : (k₀ : freeProPTwo p) ∈ (centerByMetabelianKernel p : Set (freeProPTwo p)) :=
      hK_le hk₀K
    rw [centerByMetabelianKernel_coe_eq_twoGenCommSet p] at hk₀Q
    obtain ⟨a₀, ha₀, b₀, hb₀, hk₀_eq⟩ := hk₀Q
    let a : FreeN2ByAbelianProP p := qD₃ a₀; let b : FreeN2ByAbelianProP p := qD₃ b₀
    have haMD3 : a ∈ MD3 := ⟨a₀, ha₀, rfl⟩; have hbMD3 : b ∈ MD3 := ⟨b₀, hb₀, rfl⟩
    have hw_eq : qD₃ k₀ = commElem a xD3 * commElem b yD3 := by
      rw [hk₀_eq, map_mul, map_commElem, map_commElem]
    have hπw := (hKtilde_ker _).mp ⟨k₀, hk₀K, rfl⟩
    rw [hw_eq, map_mul, map_commElem, map_commElem, hπ_mk, hπ_mk] at hπw
    have hπa_MK : π a ∈ MK := ⟨a₀, ha₀, rfl⟩; have hπb_MK : π b ∈ MK := ⟨b₀, hb₀, rfl⟩
    have hinv_b : (commElem (π b) yK)⁻¹ = commElem (π b)⁻¹ yK :=
      (commElem_inv_left_of_abelian_normal hMK_comm hπb_MK yK).symm
    have heq_xy : commElem (π a) xK = commElem (π b)⁻¹ yK :=
      hinv_b ▸ eq_inv_of_mul_eq_one_left hπw
    obtain ⟨cK, ⟨c₀, hc₀, hπc⟩, hcK_eq⟩ :=
      hP2 (commElem (π a) xK) ⟨π a, hπa_MK, rfl⟩ ⟨(π b)⁻¹, MK.inv_mem hπb_MK, heq_xy⟩
    change commElem (π a) xK = commElem (commElem cK xK) yK at hcK_eq
    let c : FreeN2ByAbelianProP p := qD₃ c₀; have hcMD3 : c ∈ MD3 := ⟨c₀, hc₀, rfl⟩
    have hcK_mem : cK ∈ MK := ⟨c₀, hc₀, hπc⟩
    have hcomm_c_xy : commElem (commElem c xD3) yD3 = commElem (commElem c yD3) xD3 :=
      commElem_commElem_comm_of_abelian_centralized (fun _ ha _ hb ↦ (hMD3_comm _ ha _ hb).eq)
        hMD3_u hcMD3
    have hcomm_cK_xy : commElem (commElem cK xK) yK = commElem (commElem cK yK) xK := by
      have h := congrArg π hcomm_c_xy; dsimp only [c, xD3, yD3] at h
      rwa [map_commElem, map_commElem, map_commElem, map_commElem,
        hπ_mk, hπ_mk, hπ_mk, hπc] at h
    have hπa_eq : π a = π (commElem c yD3) := by
      have hcyK : commElem cK yK ∈ MK := commElem_mem_normal hcK_mem yK
      have hdiff1 := hP1x _ (MK.mul_mem hπa_MK (MK.inv_mem hcyK)) <| by
        change commElem (π a * (commElem cK yK)⁻¹) xK = 1
        rw [commElem_mul_left_of_abelian_normal hMK_comm
          (m₁ := ⟨π a, hπa_MK⟩) (m₂ := ⟨(commElem cK yK)⁻¹, MK.inv_mem hcyK⟩) xK,
          hcK_eq, hcomm_cK_xy, commElem_inv_left_of_abelian_normal hMK_comm hcyK xK, mul_inv_cancel]
      rw [mul_inv_eq_one.mp hdiff1, ← hπc]; dsimp only [c, yD3, yK]; rw [map_commElem, hπ_mk, hπ_mk]
    have hπb_eq : π b = π (commElem c xD3)⁻¹ := by
      have hcxK : commElem cK xK ∈ MK := commElem_mem_normal hcK_mem xK
      have hdiff1 := hP1y _ (MK.mul_mem hπb_MK hcxK) <| by
        change commElem (π b * commElem cK xK) yK = 1
        rw [commElem_mul_left_of_abelian_normal hMK_comm
          (m₁ := ⟨π b, hπb_MK⟩) (m₂ := ⟨commElem cK xK, hcxK⟩) yK,
          ← hcK_eq, heq_xy, ← hinv_b, mul_inv_cancel]
      rw [mul_eq_one_iff_eq_inv.mp hdiff1, ← hπc]; dsimp only [c, xD3, xK]
      rw [map_inv, map_commElem, hπ_mk, hπ_mk]
    let α : FreeN2ByAbelianProP p := a * (commElem c yD3)⁻¹
    let β : FreeN2ByAbelianProP p := b * commElem c xD3
    have hαK : α ∈ Ktilde := (hKtilde_ker α).mpr <| by
      simp only [α, map_mul, map_inv, hπa_eq, mul_inv_cancel]
    have hβK : β ∈ Ktilde := (hKtilde_ker β).mpr <| by
      change π (b * commElem c xD3) = 1; rw [map_mul, hπb_eq, ← map_mul, inv_mul_cancel, map_one]
    have hinv_cx := commElem_inv_left_of_abelian_normal hMD3_comm
      (commElem_mem_normal hcMD3 xD3) yD3
    have hαMD3 : α ∈ MD3 := MD3.mul_mem haMD3 (MD3.inv_mem (commElem_mem_normal hcMD3 yD3))
    have hβMD3 : β ∈ MD3 := MD3.mul_mem hbMD3 (commElem_mem_normal hcMD3 xD3)
    have hmid := hMD3_comm _ (commElem_mem_normal (commElem_mem_normal hcMD3 xD3) yD3) _
      (commElem_mem_normal hβMD3 yD3)
    rw [hw_eq, show a = α * commElem c yD3 by simp [α],
      show b = β * (commElem c xD3)⁻¹ by simp [β],
      commElem_mul_left_of_abelian_normal hMD3_comm
        (m₁ := ⟨α, hαMD3⟩) (m₂ := ⟨commElem c yD3, commElem_mem_normal hcMD3 yD3⟩) xD3,
      commElem_mul_left_of_abelian_normal hMD3_comm
        (m₁ := ⟨β, hβMD3⟩)
        (m₂ := ⟨(commElem c xD3)⁻¹, MD3.inv_mem (commElem_mem_normal hcMD3 xD3)⟩) yD3,
      hinv_cx, ← hcomm_c_xy, mul_assoc, ← mul_assoc (commElem (commElem c xD3) yD3),
      hmid.eq, mul_assoc, mul_inv_cancel, mul_one]
    exact Subgroup.mul_mem _ (commElem_mem_commutator hαK (Subgroup.mem_top xD3))
      (commElem_mem_commutator hβK (Subgroup.mem_top yD3))
  have hKtilde_bot : Ktilde = ⊥ :=
    (isProP_freeN2ByAbelianProP p).eq_bot_of_le_pLowerCentralStep Fact.out
      (hKtilde_le.trans (commutator_le_pLowerCentralStep Ktilde))
  exact le_antisymm (fun k hk ↦ (QuotientGroup.eq_one_iff k).mp
    (Subgroup.mem_bot.mp (hKtilde_bot ▸ ⟨k, hk, rfl⟩))) hD3_le

end N2ByAbelianStructure

/-! ### 2. Forward Realization on $F/D_3$ -/

section N2ByAbelianForward

/-- **Axiom $\sigma$ for `FreeN2ByAbelianProP p` (`F/D₃`)**: `B1 ⊓ B2 ⊓ B3 ⊓ B4 ⊓ B5`
(`main.tex` lines 318–335). -/
@[expose] def n2ByAbelianProPSentence (p : ℕ) : Language.group.Sentence :=
  twoGenRankSentence p ⊓ axiomB2Sentence p ⊓
    axiomB3Sentence p (centreByMetabelianFASentence p) ⊓
    axiomB4Sentence p ⊓ axiomB5Sentence p

/-- Definitional unfolding lemma for `n2ByAbelianProPSentence`. -/
theorem n2ByAbelianProPSentence_def (p : ℕ) :
    n2ByAbelianProPSentence p =
      twoGenRankSentence p ⊓ axiomB2Sentence p ⊓
        axiomB3Sentence p (centreByMetabelianFASentence p) ⊓
        axiomB4Sentence p ⊓ axiomB5Sentence p := rfl

/-- **Characterizing sentence for `FreeN2ByAbelianProP p` (`F/D₃`) among profinite groups**:
`σ ⊓ C1 ⊓ C2 ⊓ C3` (`main.tex` lines 382–400). -/
@[expose] def n2ByAbelianFASentence (p : ℕ) : Language.group.Sentence :=
  n2ByAbelianProPSentence p ⊓ axiomC1Sentence ⊓ axiomC2Sentence p ⊓
    axiomC3Sentence (metabelianFASentence p)

/-- Definitional unfolding lemma for `n2ByAbelianFASentence`. -/
theorem n2ByAbelianFASentence_def (p : ℕ) :
    n2ByAbelianFASentence p =
      n2ByAbelianProPSentence p ⊓ axiomC1Sentence ⊓ axiomC2Sentence p ⊓
        axiomC3Sentence (metabelianFASentence p) := rfl

private lemma realize_formula_of_mulEquiv.{u, v} {G : Type u} {H : Type v}
    [Group G] [Group H] (e : H ≃* G) {α : Type*} (φ : Language.group.Formula α) (w : α → H) :
    (let _ := TauCeti.Group.structureOfGroup H; φ.Realize w) ↔
      (let _ := TauCeti.Group.structureOfGroup G; φ.Realize (e ∘ w)) := by
  let _ := TauCeti.Group.structureOfGroup H; let _ := TauCeti.Group.structureOfGroup G
  let eL : H ≃[Language.group] G :=
    { toEquiv := e.toEquiv
      map_fun' := fun {n} f x ↦ by
        have h := (MonoidHom.groupLanguageHom e.toMonoidHom).map_fun f x
        simp only [Function.comp_def, MonoidHom.groupLanguageHom_apply] at h; exact h
      map_rel' := fun {_} r _ ↦ nomatch r }
  exact (StrongHomClass.realize_formula eL φ).symm

private lemma topologicalClosure_pair_eq_top_of_surjective' {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {x y : G} (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    (f : G →* H) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    (Subgroup.closure ({f x, f y} : Set H)).topologicalClosure = ⊤ := by
  have himg : f '' ({x, y} : Set G) = {f x, f y} := by simp [Set.image_insert_eq]
  rw [← himg]; exact topologicalClosure_closure_image_eq_top hgen hf_cont hf_surj.denseRange

private lemma card_quotient_proPFrattini_eq_sq_of_le_derived {p : ℕ} [Fact p.Prime]
    (N : Subgroup (freeProPTwo p)) [N.Normal] (hN_closed : IsClosed (N : Set (freeProPTwo p)))
    (hN_le : N ≤ derivedSubgroup p) :
    Nat.card ((freeProPTwo p ⧸ N) ⧸ TauCeti.proPFrattini p (freeProPTwo p ⧸ N)) = p ^ 2 := by
  have hp : Nat.Prime p := Fact.out
  let G := freeProPTwo p ⧸ N
  let _ : CompactSpace G := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace G := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  let qN : freeProPTwo p →* G := QuotientGroup.mk' N
  let xN : G := qN (genX p); let yN : G := qN (genY p)
  have hgen : (Subgroup.closure ({xN, yN} : Set G)).topologicalClosure = ⊤ :=
    topologicalClosure_pair_eq_top_of_surjective' (topologicalClosure_closure_genX_genY p)
      qN QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)
  let Φ := TauCeti.proPFrattini p G; let πΦ := QuotientGroup.mk' Φ
  have hcommΦ : IsMulCommutative (G ⧸ Φ) := isMulCommutative_quotient_proPFrattini hp
  have hexpΦ : ∀ u : G ⧸ Φ, u ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp exponent_quotient_proPFrattini_dvd
  have _ : IsClosed (Φ : Set G) := isClosed_proPFrattini
  let _ : CompactSpace (G ⧸ Φ) := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace (G ⧸ Φ) := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  let f : Fin p × Fin p → G ⧸ Φ := fun ab ↦ πΦ (xN ^ ab.1.1 * yN ^ ab.2.1)
  have hpow_mod (z : G ⧸ Φ) (k : ℕ) : z ^ (k % p) = z ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hexpΦ z, one_pow, one_mul]
  have hf_surj : Function.Surjective f := by
    let H₀ : Subgroup G :=
      { carrier := {w | πΦ w ∈ Set.range f}
        one_mem' := ⟨(⟨0, hp.pos⟩, ⟨0, hp.pos⟩), by simp [f]⟩
        mul_mem' := fun {w₁ w₂} ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ ↦
          ⟨(⟨(a₁.1 + a₂.1) % p, Nat.mod_lt _ hp.pos⟩, ⟨(b₁.1 + b₂.1) % p, Nat.mod_lt _ hp.pos⟩),
           by change πΦ (xN ^ ((a₁.1 + a₂.1) % p) * yN ^ ((b₁.1 + b₂.1) % p)) = πΦ (w₁ * w₂)
              rw [map_mul, map_mul, ← h₁, ← h₂]; simp only [f, map_mul, map_pow, hpow_mod, pow_add]
              rw [mul_assoc, ← mul_assoc (πΦ xN ^ a₂.1), hcommΦ.is_comm.comm (πΦ xN ^ a₂.1),
                mul_assoc, ← mul_assoc]⟩
        inv_mem' := fun {w} ⟨⟨a, b⟩, hw⟩ ↦
          ⟨(⟨(p - a.1) % p, Nat.mod_lt _ hp.pos⟩, ⟨(p - b.1) % p, Nat.mod_lt _ hp.pos⟩), by
            have hpow_inv (z : G ⧸ Φ) (k : Fin p) : z ^ ((p - k.1) % p) = (z ^ k.1)⁻¹ := by
              rw [hpow_mod, eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel k.isLt.le,
                hexpΦ z]
            change πΦ (xN ^ ((p - a.1) % p) * yN ^ ((p - b.1) % p)) = πΦ w⁻¹
            rw [map_inv, ← hw]; simp only [f, map_mul, map_pow, hpow_inv, mul_inv_rev]
            exact hcommΦ.is_comm.comm _ _⟩ }
    have hH₀_top : (⊤ : Subgroup G) ≤ H₀ := by
      rw [← hgen]; refine Subgroup.topologicalClosure_minimal _ ?_
        ((Set.finite_range f).isClosed.preimage QuotientGroup.continuous_mk)
      rw [Subgroup.closure_le]; rintro z (rfl | rfl)
      · exact ⟨(⟨1 % p, Nat.mod_lt _ hp.pos⟩, ⟨0, hp.pos⟩), by simp [f, hpow_mod (πΦ xN) 1]⟩
      · exact ⟨(⟨0, hp.pos⟩, ⟨1 % p, Nat.mod_lt _ hp.pos⟩), by simp [f, hpow_mod (πΦ yN) 1]⟩
    intro u; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u; exact hH₀_top (Subgroup.mem_top g)
  let _ : Finite (G ⧸ Φ) := Finite.of_surjective f hf_surj
  have hcard_le : Nat.card (G ⧸ Φ) ≤ p ^ 2 :=
    (Nat.card_le_card_of_surjective f hf_surj).trans_eq (by simp [sq])
  let qAbN : G →* AbelianQuot p := QuotientGroup.lift N (QuotientGroup.mk' (derivedSubgroup p))
    (fun d hd ↦ (QuotientGroup.eq_one_iff d).mpr (hN_le hd))
  let toZModFun : (Fin 2 → ℤ_[p]) →+ (Fin 2 → ZMod p) :=
    { toFun := fun v i ↦ PadicInt.toZMod (v i)
      map_zero' := by ext i; simp
      map_add' := fun _ _ ↦ by ext i; simp }
  let ψ : G →* Multiplicative (Fin 2 → ZMod p) :=
    ((AddMonoidHom.toMultiplicative toZModFun).comp (abelianQuotTopEquiv p).toMonoidHom).comp qAbN
  have hψ_cont : Continuous ψ :=
    ((continuous_ofAdd.comp (continuous_pi fun i ↦
      PadicInt.continuous_toZMod.comp ((continuous_apply i).comp continuous_toAdd))).comp
      (abelianQuotTopEquiv p).continuous).comp (continuous_quot_lift _ QuotientGroup.continuous_mk)
  have hψ_surj : Function.Surjective ψ := fun v ↦ by
    obtain ⟨z, hz⟩ := (abelianQuotTopEquiv p).surjective
      (Multiplicative.ofAdd fun i ↦ ((v.toAdd i).val : ℤ_[p]))
    obtain ⟨f0, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨qN f0, Multiplicative.toAdd.injective (funext fun i ↦ ?_)⟩
    have hq : qAbN (qN f0) = QuotientGroup.mk' (derivedSubgroup p) f0 := rfl
    have hto : (ψ (qN f0)).toAdd i =
        toZModFun (abelianQuotTopEquiv p (qAbN (qN f0))).toAdd i := rfl
    rw [hto, hq, QuotientGroup.mk'_apply, hz, toAdd_ofAdd]; simp [toZModFun]
  have hΦ_le_ker : Φ ≤ ψ.ker := proPFrattini_le_ker_of_exponent_dvd hp ψ
    (isClosed_singleton.preimage hψ_cont) (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun u ↦
      Multiplicative.toAdd.injective (funext fun i ↦ by simp [CharP.cast_eq_zero]))
  let qKer : G ⧸ Φ →* G ⧸ ψ.ker := QuotientGroup.map Φ ψ.ker (MonoidHom.id _) hΦ_le_ker
  have hcard_ge : p ^ 2 ≤ Nat.card (G ⧸ Φ) := by
    have heq : Nat.card (G ⧸ ψ.ker) = p ^ 2 :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv).trans
        (by simp [ZMod.card])
    exact heq ▸ Nat.card_le_card_of_surjective qKer fun u ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u; exact ⟨(g : G ⧸ Φ), rfl⟩
  exact le_antisymm hcard_le hcard_ge

private lemma twoGenCommSet_eq_commutator_of_axiomC1 {G : Type*} [Group G] {x y : G}
    (hc1 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : G,
      commElem a₁ b₁ * commElem a₂ b₂ * commElem a₃ b₃ ∈ twoGenCommSet Set.univ x y) :
    twoGenCommSet Set.univ x y = (commutator G : Set G) := by
  have hmul_comm : ∀ s ∈ twoGenCommSet Set.univ x y, ∀ a b : G,
      s * commElem a b ∈ twoGenCommSet Set.univ x y := by
    rintro _ ⟨g₁, _, g₂, _, rfl⟩ a b; exact hc1 g₁ x g₂ y a b
  let Dstar : Subgroup G :=
    { carrier := twoGenCommSet Set.univ x y
      one_mem' := ⟨1, trivial, 1, trivial, by simp⟩
      mul_mem' := by
        rintro s₁ _ hs₁ ⟨h₁, _, h₂, _, rfl⟩
        rw [← mul_assoc]; exact hmul_comm _ (hmul_comm s₁ hs₁ h₁ x) h₂ y
      inv_mem' := by
        rintro _ ⟨g₁, _, g₂, _, rfl⟩
        have hid : (commElem g₁ x * commElem g₂ y)⁻¹ =
            commElem y g₂ * commElem x g₁ * commElem 1 1 := by
          rw [mul_inv_rev, commElem_inv_eq, commElem_inv_eq, commElem_one_left, mul_one]
        exact hid ▸ hc1 y g₂ x g₁ 1 1 }
  have heq : commutator G = Dstar := by
    apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]; intro a _ b _
      change ⁅a, b⁆ ∈ twoGenCommSet Set.univ x y
      have he : ⁅a, b⁆ = commElem a⁻¹ b⁻¹ * commElem 1 1 * commElem 1 1 := by
        simp [commElem_def, commutatorElement_def]
      rw [he]; exact hc1 a⁻¹ b⁻¹ 1 1 1 1
    · rintro _ ⟨g₁, _, g₂, _, rfl⟩
      exact Subgroup.mul_mem _ (commElem_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top x))
        (commElem_mem_commutator (Subgroup.mem_top g₂) (Subgroup.mem_top y))
  rw [heq]; rfl

private lemma freeN2ByAbelianProP_basis_aut (p : ℕ) [Fact p.Prime] {x' y' : FreeN2ByAbelianProP p}
    (hbasis :
      let _ := TauCeti.Group.structureOfGroup (FreeN2ByAbelianProP p)
      (twoGenBasisFormula p).Realize ![x', y']) :
    ∃ α : FreeN2ByAbelianProP p ≃ₜ* FreeN2ByAbelianProP p,
      α (QuotientGroup.mk' (thirdDerivedSubgroup p) (genX p)) = x' ∧
        α (QuotientGroup.mk' (thirdDerivedSubgroup p) (genY p)) = y' := by
  let G := FreeN2ByAbelianProP p; let D₃ := thirdDerivedSubgroup p
  let qD₃ : freeProPTwo p →* G := QuotientGroup.mk' D₃
  have hgen₀ : (Subgroup.closure ({qD₃ (genX p), qD₃ (genY p)} : Set G)).topologicalClosure = ⊤ :=
    topologicalClosure_pair_eq_top_of_surjective' (topologicalClosure_closure_genX_genY p)
      qD₃ QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective D₃)
  have hgen' := topologicalClosure_eq_top_of_realize_twoGenBasisFormula
    (isProP_freeN2ByAbelianProP p) hbasis
  let fPair : Fin 2 → G := fun i ↦ if i = 0 then x' else y'
  let φ : freeProPTwo p →ₜ* G := freeProP.lift (isProP_freeN2ByAbelianProP p) fPair
  have hφX : φ (genX p) = x' := by simp [φ, fPair, genX_def]
  have hφY : φ (genY p) = y' := by simp [φ, fPair, genY_def]
  have hφ_surj : Function.Surjective φ := freeProP.lift_surjective (isProP_freeN2ByAbelianProP p)
    (by have hrange : Set.range fPair = {x', y'} := by
          ext z; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
            Set.mem_singleton_iff, fPair]
          exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
        rw [hrange, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hgen',
          Subgroup.coe_top])
  have hD_le : derivedSubgroup p ≤ ((derivedSubgroup p).map qD₃).comap φ.toMonoidHom := by
    refine Subgroup.topologicalClosure_minimal _ ?_ ((isClosed_map_of_isClosed (derivedSubgroup p)
      (isClosed_derivedSubgroup p) qD₃ QuotientGroup.continuous_mk).preimage φ.continuous)
    rw [Subgroup.commutator_le]; intro a _ b _
    have hcomm_eq : (derivedSubgroup p).map qD₃ = commutator G := by
      rw [commutator_def, derivedSubgroup_eq_commutator_top, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective qD₃ (QuotientGroup.mk'_surjective D₃)]
    change φ ⁅a, b⁆ ∈ (derivedSubgroup p).map qD₃
    rw [map_commutatorElement, hcomm_eq, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hD2_le : secondDerivedSubgroup p ≤
      ((secondDerivedSubgroup p).map qD₃).comap φ.toMonoidHom := by
    refine Subgroup.topologicalClosure_minimal _ ?_ ((isClosed_map_of_isClosed
      (secondDerivedSubgroup p) (isClosed_secondDerivedSubgroup p) qD₃
      QuotientGroup.continuous_mk).preimage φ.continuous)
    rw [Subgroup.commutator_le]; intro d₁ hd₁ d₂ hd₂
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := hD_le hd₁; obtain ⟨u₂, hu₂, hu₂_eq⟩ := hD_le hd₂
    change φ ⁅d₁, d₂⁆ ∈ (secondDerivedSubgroup p).map qD₃
    have h1 : φ d₁ = qD₃ u₁ := hu₁_eq.symm; have h2 : φ d₂ = qD₃ u₂ := hu₂_eq.symm
    rw [map_commutatorElement, h1, h2, ← map_commutatorElement]
    exact ⟨⁅u₁, u₂⁆, Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator hu₁ hu₂), rfl⟩
  have hD3_le : D₃ ≤ φ.toMonoidHom.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ φ.isClosed_ker
    rw [Subgroup.commutator_le]; intro w hw d hd
    obtain ⟨w₀, hw₀, hw₀_eq⟩ := hD2_le hw; obtain ⟨d₀, hd₀, hd₀_eq⟩ := hD_le hd
    rw [MonoidHom.mem_ker]; change φ ⁅w, d⁆ = 1
    have h1 : φ w = qD₃ w₀ := hw₀_eq.symm; have h2 : φ d = qD₃ d₀ := hd₀_eq.symm
    rw [map_commutatorElement, h1, h2, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hw₀ hd₀))
  let αHom : G →ₜ* G := φ.quotientLift D₃ hD3_le
  have hα_surj : Function.Surjective αHom := fun z ↦ by
    obtain ⟨f, rfl⟩ := hφ_surj z; exact ⟨qD₃ f, ContinuousMonoidHom.quotientLift_mk φ D₃ hD3_le f⟩
  have htfg : IsTopologicallyFinitelyGenerated G :=
    ((Set.finite_singleton (qD₃ (genY p))).insert (qD₃ (genX p))).isTopologicallyFinitelyGenerated
      hgen₀
  let α : G ≃ₜ* G := htfg.continuousMulEquivOfSurjective αHom.continuous hα_surj
  refine ⟨α, ?_, ?_⟩ <;> dsimp only [α] <;>
    rw [IsTopologicallyFinitelyGenerated.continuousMulEquivOfSurjective_apply]
  · exact (ContinuousMonoidHom.quotientLift_mk φ D₃ hD3_le (genX p)).trans hφX
  · exact (ContinuousMonoidHom.quotientLift_mk φ D₃ hD3_le (genY p)).trans hφY

private lemma freeN2ByAbelianProP_centralizer_D2_iff (p : ℕ) [Fact p.Prime]
    (g : FreeN2ByAbelianProP p) :
    (∀ a ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)),
        g⁻¹ * a * g = a) ↔
      g ∈ (derivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)) := by
  let qD₃ := QuotientGroup.mk' (thirdDerivedSubgroup p)
  constructor
  · intro hcent; obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (thirdDerivedSubgroup p) g
    have hwf : commElem (witnessW p) f ∈ thirdDerivedSubgroup p :=
      (QuotientGroup.eq_one_iff _).mp <| by
        have hgw := hcent _ ⟨witnessW p, witnessW_mem_secondDerivedSubgroup p, rfl⟩
        have hid : (qD₃ (witnessW p))⁻¹ * (qD₃ f)⁻¹ * qD₃ (witnessW p) * qD₃ f =
            (qD₃ (witnessW p))⁻¹ * ((qD₃ f)⁻¹ * qD₃ (witnessW p) * qD₃ f) := by group
        change qD₃ (commElem (witnessW p) f) = 1
        rw [map_commElem, commElem_def, hid, hgw, inv_mul_cancel]
    exact ⟨f, (QuotientGroup.eq_one_iff f).mp (abelianQuot_eq_one_of_commElem_mem_D3
      (w := ⟨witnessW p, witnessW_mem_secondDerivedSubgroup p⟩)
      (witnessW_not_mem_thirdDerivedSubgroup p) hwf), rfl⟩
  · rintro ⟨f, hfD, rfl⟩ _ ⟨a₀, ha₀, rfl⟩
    have h1 : qD₃ (commElem a₀ f) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.le_topologicalClosure _ (commElem_mem_commutator ha₀ hfD))
    rw [map_commElem, ← mul_comm_iff_commElem_eq_one] at h1; rw [mul_assoc]
    change (qD₃ f)⁻¹ * (qD₃ a₀ * qD₃ f) = qD₃ a₀; rw [h1, inv_mul_cancel_left]

private lemma freeN2ByAbelianProP_M_eq (p : ℕ) [Fact p.Prime] :
    (derivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)) =
      commutator (FreeN2ByAbelianProP p) ∧
    twoGenCommSet Set.univ (QuotientGroup.mk' (thirdDerivedSubgroup p) (genX p))
        (QuotientGroup.mk' (thirdDerivedSubgroup p) (genY p)) =
      (((derivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)) :
        Subgroup (FreeN2ByAbelianProP p)) : Set (FreeN2ByAbelianProP p)) ∧
    ∀ z : FreeN2ByAbelianProP p,
      (z ∈ (derivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)) ∧
        ∀ d ∈ (derivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)),
          d * z = z * d) ↔
      z ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' (thirdDerivedSubgroup p)) := by
  let qD₃ := QuotientGroup.mk' (thirdDerivedSubgroup p)
  have hsurj := QuotientGroup.mk'_surjective (thirdDerivedSubgroup p)
  have hgen₀ : (Subgroup.closure ({qD₃ (genX p), qD₃ (genY p)} :
      Set (FreeN2ByAbelianProP p))).topologicalClosure = ⊤ :=
    topologicalClosure_pair_eq_top_of_surjective' (topologicalClosure_closure_genX_genY p)
      qD₃ QuotientGroup.continuous_mk hsurj
  have hD_eq : (derivedSubgroup p).map qD₃ = commutator (FreeN2ByAbelianProP p) := by
    rw [commutator_def, derivedSubgroup_eq_commutator_top, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective qD₃ hsurj]
  have htwoGen : twoGenCommSet Set.univ (qD₃ (genX p)) (qD₃ (genY p)) =
      (((derivedSubgroup p).map qD₃ : Subgroup (FreeN2ByAbelianProP p)) :
        Set (FreeN2ByAbelianProP p)) := by
    rw [hD_eq, commutator_def, ← Subgroup.coe_top]
    exact (twoGenCommSet_eq_commutator (isProP_freeN2ByAbelianProP p) hgen₀ ⊤ isClosed_univ).symm
  refine ⟨hD_eq, htwoGen, fun z ↦ ?_⟩
  have hzZ : z ∈ (Subgroup.center ((derivedSubgroup p).map qD₃)).map
      ((derivedSubgroup p).map qD₃).subtype ↔
      z ∈ (derivedSubgroup p).map qD₃ ∧ ∀ d ∈ (derivedSubgroup p).map qD₃, d * z = z * d := by
    simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_center_iff, Subtype.exists,
      Subtype.forall, Subtype.ext_iff, Subgroup.coe_mul]
    exact ⟨fun ⟨w, hw, hwall, hwz⟩ ↦ hwz ▸ ⟨hw, hwall⟩, fun ⟨hz, hzall⟩ ↦ ⟨z, hz, hzall, rfl⟩⟩
  rw [← hzZ]; exact SetLike.ext_iff.mp (center_derived_freeN2ByAbelianProP_eq p) z

private lemma freeN2ByAbelianProP_realize_B1_B5 (p : ℕ) [Fact p.Prime] :
    let _ := TauCeti.Group.structureOfGroup (FreeN2ByAbelianProP p)
    FreeN2ByAbelianProP p ⊨ n2ByAbelianProPSentence p := by
  let _ := TauCeti.Group.structureOfGroup (FreeN2ByAbelianProP p)
  let G := FreeN2ByAbelianProP p; let D₃ := thirdDerivedSubgroup p
  let qD₃ : freeProPTwo p →* G := QuotientGroup.mk' D₃
  let xD₃ : G := qD₃ (genX p); let yD₃ : G := qD₃ (genY p)
  have hqD₃_surj : Function.Surjective qD₃ := QuotientGroup.mk'_surjective D₃
  have hgen₀ : (Subgroup.closure ({xD₃, yD₃} : Set G)).topologicalClosure = ⊤ :=
    topologicalClosure_pair_eq_top_of_surjective' (topologicalClosure_closure_genX_genY p)
      qD₃ QuotientGroup.continuous_mk hqD₃_surj
  let D_D3 : Subgroup G := (derivedSubgroup p).map qD₃
  let D2_D3 : Subgroup G := (secondDerivedSubgroup p).map qD₃
  have hD2_D3_closed : IsClosed (D2_D3 : Set G) := isClosed_map_of_isClosed
    (secondDerivedSubgroup p) (isClosed_secondDerivedSubgroup p) qD₃ QuotientGroup.continuous_mk
  have hD_D3_eq_comm : D_D3 = commutator G := (freeN2ByAbelianProP_M_eq p).1
  have htwoGen_x0y0 : twoGenCommSet Set.univ xD₃ yD₃ = (D_D3 : Set G) :=
    (freeN2ByAbelianProP_M_eq p).2.1
  have hM_eq_D2_of_D : ∀ z : G, (z ∈ D_D3 ∧ ∀ d ∈ D_D3, d * z = z * d) ↔ z ∈ D2_D3 :=
    (freeN2ByAbelianProP_M_eq p).2.2
  have htwoGen_basis : ∀ {x' y' : G}, (twoGenBasisFormula p).Realize ![x', y'] →
      twoGenCommSet Set.univ x' y' = (D_D3 : Set G) := fun {x' y'} hbasis ↦ by
    obtain ⟨α, hαX, hαY⟩ := freeN2ByAbelianProP_basis_aut p hbasis
    ext z; constructor
    · rintro ⟨g₁, _, g₂, _, rfl⟩; rw [hD_D3_eq_comm, SetLike.mem_coe, commutator_def]
      exact Subgroup.mul_mem _ (commElem_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top x'))
        (commElem_mem_commutator (Subgroup.mem_top g₂) (Subgroup.mem_top y'))
    · intro hz
      have hα_comm : α.symm z ∈ twoGenCommSet Set.univ xD₃ yD₃ := by
        rw [htwoGen_x0y0, SetLike.mem_coe, hD_D3_eq_comm]
        exact (mulEquiv_mem_commutator_iff α.toMulEquiv z).mp (hD_D3_eq_comm ▸ hz)
      obtain ⟨g₁, _, g₂, _, hg_eq⟩ := hα_comm; refine ⟨α g₁, trivial, α g₂, trivial, ?_⟩
      have h := congrArg α hg_eq
      rwa [ContinuousMulEquiv.apply_symm_apply, map_mul, continuousMulEquiv_map_commElem,
        continuousMulEquiv_map_commElem, hαX, hαY] at h
  have hM_mem_basis : ∀ {x' y' : G}, (twoGenBasisFormula p).Realize ![x', y'] → ∀ m : G,
      (m ∈ twoGenCommSet Set.univ x' y' ∧ ∀ d ∈ twoGenCommSet Set.univ x' y', d * m = m * d) ↔
        m ∈ D2_D3 := fun hbasis m ↦ by rw [htwoGen_basis hbasis]; exact hM_eq_D2_of_D m
  have hB1 : G ⊨ twoGenRankSentence p := realize_twoGenRankSentence_of_isProP_twoGen
    (isProP_freeN2ByAbelianProP p) hgen₀ (card_quotient_proPFrattini_eq_sq_of_le_derived D₃
      (isClosed_thirdDerivedSubgroup p) ((thirdDerivedSubgroup_le_secondDerivedSubgroup p).trans
        (secondDerivedSubgroup_le_derivedSubgroup p)))
  have hB2 : G ⊨ axiomB2Sentence p := by
    rw [realize_axiomB2Sentence_iff]; intro x' y' hbasis d₁ hd₁ d₂ hd₂
    rw [htwoGen_basis hbasis, SetLike.mem_coe] at hd₁ hd₂
    obtain ⟨f₁, hf₁, rfl⟩ := hd₁; obtain ⟨f₂, hf₂, rfl⟩ := hd₂
    simpa only [htwoGen_basis hbasis, SetLike.mem_coe] using (hM_eq_D2_of_D _).mpr ⟨commElem f₁ f₂,
      Subgroup.le_topologicalClosure _ (commElem_mem_commutator hf₁ hf₂), map_commElem qD₃ f₁ f₂⟩
  have hB3 : G ⊨ axiomB3Sentence p (centreByMetabelianFASentence p) := by
    rw [realize_axiomB3Sentence_iff]; intro x' y' hbasis
    let N : Subgroup G := ⁅D2_D3, (⊤ : Subgroup G)⁆
    have hN_coe : (N : Set G) = twoGenCommSet {m | m ∈ twoGenCommSet Set.univ x' y' ∧
          ∀ d ∈ twoGenCommSet Set.univ x' y', d * m = m * d} x' y' := by
      rw [show {m | m ∈ twoGenCommSet Set.univ x' y' ∧
          ∀ d ∈ twoGenCommSet Set.univ x' y', d * m = m * d} = (D2_D3 : Set G) from
        Set.ext (hM_mem_basis hbasis)]
      exact twoGenCommSet_eq_commutator (isProP_freeN2ByAbelianProP p)
        (topologicalClosure_eq_top_of_realize_twoGenBasisFormula
          (isProP_freeN2ByAbelianProP p) hbasis) D2_D3 hD2_D3_closed
    have hN_eq : N = (centerByMetabelianKernel p).map qD₃ := by
      dsimp only [N, D2_D3]; rw [centerByMetabelianKernel_eq_commutator p, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective qD₃ hqD₃_surj]
    let eN : (G ⧸ N) ≃ₜ* FreeCentreByMetabelianProP p := (Subgroup.quotientContinuousMulEquivOfEq
      hN_eq).trans (Subgroup.quotientQuotientContinuousMulEquiv D₃ (centerByMetabelianKernel p)
        (thirdDerivedSubgroup_le_centerByMetabelianKernel p))
    rw [realize_quotientTwoGenMComm_iff x' y' N hN_coe (centreByMetabelianFASentence p)]
    exact (realize_sentence_of_mulEquiv eN.toMulEquiv (centreByMetabelianFASentence p)).mpr
      (realize_centreByMetabelianFASentence_freeCentreByMetabelianProP p)
  have hα_D2 (α : G ≃ₜ* G) (z : G) : z ∈ D2_D3 ↔ α.symm z ∈ D2_D3 := by
    have hα_D (u : G) : u ∈ D_D3 ↔ α.symm u ∈ D_D3 := by
      rw [hD_D3_eq_comm]; exact mulEquiv_mem_commutator_iff α.toMulEquiv u
    rw [← hM_eq_D2_of_D, ← hM_eq_D2_of_D, hα_D]
    refine and_congr_right fun _ ↦ ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩
    · simpa only [map_mul, ContinuousMulEquiv.symm_apply_apply] using congrArg α.symm (h (α d)
        ((hα_D (α d)).mpr (by simpa only [ContinuousMulEquiv.symm_apply_apply] using hd)))
    · simpa only [map_mul, ContinuousMulEquiv.apply_symm_apply] using
        congrArg α (h (α.symm d) ((hα_D d).mp hd))
  have hB4 : G ⊨ axiomB4Sentence p := by
    rw [realize_axiomB4Sentence_iff]; intro x' y' hbasis a ha
    obtain ⟨α, hαX, hαY⟩ := freeN2ByAbelianProP_basis_aut p hbasis
    obtain ⟨w, hwD2, hw_eq⟩ := (hα_D2 α a).mp ((hM_mem_basis hbasis a).mp ha)
    let _ := moduleQuotientD2D3 p
    let mw : Additive (QuotientD2D3 p) := Additive.ofMul (QuotientGroup.mk ⟨w, hwD2⟩)
    have hstep (f : freeProPTwo p) (hcomm1 : commElem a (α (qD₃ f)) = 1) :
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p) - 1) • mw = 0 := by
      have h1 : qD₃ (commElem w f) = 1 := α.injective <| by
        rw [map_commElem qD₃ w f, continuousMulEquiv_map_commElem α, hw_eq,
          ContinuousMulEquiv.apply_symm_apply, map_one]; exact hcomm1
      rw [quotientD2D3_smul_of_sub_one ⟨w, hwD2⟩ f]
      exact (quotientD2D3_ofMul_mk_eq_zero_iff p _).mpr ((QuotientGroup.eq_one_iff _).mp h1)
    have hmw0 (h : mw = 0) : a = 1 := by
      have hqw1 : qD₃ w = 1 := (QuotientGroup.eq_one_iff _).mpr
        ((quotientD2D3_ofMul_mk_eq_zero_iff p ⟨w, hwD2⟩).mp h)
      rw [hqw1] at hw_eq; exact α.symm.injective (hw_eq.symm.trans (map_one α.symm).symm)
    exact ⟨fun hax ↦ hmw0 ((prop_P1_ii p _ mw
        (hstep (genX p) (hαX.symm ▸ hax))).resolve_left (one_sub_xBar_ne_zero p)),
      fun hay ↦ hmw0 ((prop_P1_ii p _ mw
        (hstep (genY p) (hαY.symm ▸ hay))).resolve_left (one_sub_yBar_ne_zero p))⟩
  have hB5 : G ⊨ axiomB5Sentence p := by
    rw [realize_axiomB5Sentence_iff]; intro x' y' hbasis w
    obtain ⟨α, hαX, hαY⟩ := freeN2ByAbelianProP_basis_aut p hbasis
    let _ := moduleQuotientD2D3 p
    have hcomm_D2_iff (z₀ : secondDerivedSubgroup p) (f : freeProPTwo p) :
        (∃ a ∈ D2_D3, qD₃ (z₀ : freeProPTwo p) = commElem a (qD₃ f)) →
        ∃ m : Additive (QuotientD2D3 p), Additive.ofMul (QuotientGroup.mk z₀ : QuotientD2D3 p) =
          (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p) - 1) • m := by
      rintro ⟨_, ⟨a₀, ha₀, rfl⟩, hzeq⟩
      have hmem := centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator ha₀ (Subgroup.mem_top f)))
      refine ⟨Additive.ofMul (QuotientGroup.mk ⟨a₀, ha₀⟩ : QuotientD2D3 p), ?_⟩
      rw [quotientD2D3_smul_of_sub_one ⟨a₀, ha₀⟩ f hmem]; apply Additive.toMul.injective
      rw [toMul_ofMul, toMul_ofMul, QuotientGroup.eq]
      exact Subgroup.mem_subgroupOf.mpr ((QuotientGroup.eq_one_iff _).mp <| by
        change qD₃ ((z₀ : freeProPTwo p)⁻¹ * commElem a₀ f) = 1
        rw [map_mul, map_inv, map_commElem, hzeq, inv_mul_cancel])
    simp only [hM_mem_basis hbasis]; constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hwb⟩⟩
      obtain ⟨z₀, hz₀D2, hz₀_eq⟩ := (hα_D2 α _).mp (commElem_mem_normal (N := D2_D3) ha x')
      obtain ⟨mx, hmx⟩ := hcomm_D2_iff ⟨z₀, hz₀D2⟩ (genX p) ⟨α.symm a, (hα_D2 α a).mp ha, by
        rw [hz₀_eq, continuousMulEquiv_map_commElem α.symm, ← hαX,
          ContinuousMulEquiv.symm_apply_apply]⟩
      obtain ⟨my, hmy⟩ := hcomm_D2_iff ⟨z₀, hz₀D2⟩ (genY p) ⟨α.symm b, (hα_D2 α b).mp hb, by
        rw [hz₀_eq, hwb, continuousMulEquiv_map_commElem α.symm, ← hαY,
          ContinuousMulEquiv.symm_apply_apply]⟩
      have hinter : Additive.ofMul (QuotientGroup.mk ⟨z₀, hz₀D2⟩ : QuotientD2D3 p) ∈
          (Set.range fun u : Additive (QuotientD2D3 p) ↦
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • u) ∩
          (Set.range fun v : Additive (QuotientD2D3 p) ↦
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • v) :=
        ⟨⟨mx, hmx.symm⟩, ⟨my, hmy.symm⟩⟩
      rw [prop_P1_iii_set_M2 p] at hinter; obtain ⟨mc, hmc⟩ := hinter
      obtain ⟨qc, hqc⟩ := Additive.ofMul.surjective mc
      obtain ⟨c₀, rfl⟩ := QuotientGroup.mk_surjective qc
      have hcx_mem := centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _
          (commElem_mem_commutator c₀.2 (Subgroup.mem_top (genX p))))
      have hcxy_mem := centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _
          (commElem_mem_commutator hcx_mem (Subgroup.mem_top (genY p))))
      have hmul_xy : (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) *
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) =
          (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) *
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) :=
        (iwasawaTwoMvPowerSeriesEquiv p).injective (by rw [map_mul, map_mul, mul_comm])
      have hcxy_eq : Additive.ofMul (QuotientGroup.mk ⟨commElem (commElem c₀.1 (genX p))
            (genY p), hcxy_mem⟩ : QuotientD2D3 p) =
          ((completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) *
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1)) • mc := by
        rw [hmul_xy, mul_smul, ← hqc, xBar_def, yBar_def,
          quotientD2D3_smul_of_sub_one c₀ (genX p) hcx_mem,
          quotientD2D3_smul_of_sub_one ⟨commElem c₀.1 (genX p), hcx_mem⟩ (genY p) hcxy_mem]
      dsimp only at hmc; rw [hmc] at hcxy_eq
      have hdiff : z₀⁻¹ * commElem (commElem c₀.1 (genX p)) (genY p) ∈ D₃ :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (Additive.ofMul.injective hcxy_eq.symm))
      have hq_eq : α.symm (commElem a x') = qD₃ (commElem (commElem c₀.1 (genX p)) (genY p)) := by
        rw [← hz₀_eq]; have h1 : qD₃ (z₀⁻¹ * commElem (commElem c₀.1 (genX p)) (genY p)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hdiff
        rw [map_mul, map_inv] at h1; exact inv_mul_eq_one.mp h1
      refine ⟨α (qD₃ c₀.1), (hα_D2 α _).mpr
        ⟨c₀.1, c₀.2, (ContinuousMulEquiv.symm_apply_apply α _).symm⟩, α.symm.injective ?_⟩
      rw [hq_eq, continuousMulEquiv_map_commElem α.symm, continuousMulEquiv_map_commElem α.symm,
        ContinuousMulEquiv.symm_apply_apply, ← hαX, ← hαY, ContinuousMulEquiv.symm_apply_apply,
        ContinuousMulEquiv.symm_apply_apply, map_commElem, map_commElem]
    · rintro ⟨c, hc, rfl⟩; obtain ⟨c₀, hc₀, hc₀_eq⟩ := (hα_D2 α c).mp hc
      have hD3_comm : ∀ u ∈ D2_D3, ∀ v ∈ D2_D3, u * v = v * u := by
        rintro _ ⟨u₀, hu₀, rfl⟩ _ ⟨v₀, hv₀, rfl⟩
        rw [mul_comm_iff_commElem_eq_one, ← map_commElem]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.le_topologicalClosure _
          (commElem_mem_commutator hu₀ (secondDerivedSubgroup_le_derivedSubgroup p hv₀)))
      have hD3_u : ∀ u ∈ D2_D3, commElem yD₃ xD₃ * u = u * commElem yD₃ xD₃ := fun u hu ↦ by
        have h := (freeN2ByAbelianProP_centralizer_D2_iff p (commElem yD₃ xD₃)).mpr
          ⟨commU p, Subgroup.le_topologicalClosure _
            (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)),
            (map_commElem qD₃ (genY p) (genX p)).trans rfl⟩ u hu
        nth_rw 1 [← h]; group
      have hcomm_xy' : commElem (commElem c x') y' = commElem (commElem c y') x' := by
        have h := congrArg α
          (commElem_commElem_comm_of_abelian_centralized hD3_comm hD3_u ⟨c₀, hc₀, rfl⟩)
        have hc_eq : c = α (qD₃ c₀) := by rw [hc₀_eq, ContinuousMulEquiv.apply_symm_apply]
        dsimp only [xD₃, yD₃, qD₃, D₃] at h
        rwa [continuousMulEquiv_map_commElem α, continuousMulEquiv_map_commElem α,
          continuousMulEquiv_map_commElem α, continuousMulEquiv_map_commElem α, hαX, hαY,
          ← hc_eq] at h
      exact ⟨⟨commElem c y', commElem_mem_normal (N := D2_D3) hc y', hcomm_xy'⟩,
        ⟨commElem c x', commElem_mem_normal (N := D2_D3) hc x', rfl⟩⟩
  rw [n2ByAbelianProPSentence_def]; simp only [Sentence.realize_inf]
  exact ⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩

private lemma freeN2ByAbelianProP_realize_C1_C2_C3 (p : ℕ) [Fact p.Prime] :
    let _ := TauCeti.Group.structureOfGroup (FreeN2ByAbelianProP p)
    FreeN2ByAbelianProP p ⊨
      (axiomC1Sentence ⊓ axiomC2Sentence p ⊓ axiomC3Sentence (metabelianFASentence p)) := by
  let _ := TauCeti.Group.structureOfGroup (FreeN2ByAbelianProP p)
  let G := FreeN2ByAbelianProP p; let D₃ := thirdDerivedSubgroup p
  let qD₃ : freeProPTwo p →* G := QuotientGroup.mk' D₃
  let xD₃ : G := qD₃ (genX p); let yD₃ : G := qD₃ (genY p)
  let D_D3 : Subgroup G := (derivedSubgroup p).map qD₃
  let D2_D3 : Subgroup G := (secondDerivedSubgroup p).map qD₃
  have hD_D3_eq_comm : D_D3 = commutator G := (freeN2ByAbelianProP_M_eq p).1
  have htwoGen_x0y0 : twoGenCommSet Set.univ xD₃ yD₃ = (D_D3 : Set G) :=
    (freeN2ByAbelianProP_M_eq p).2.1
  have hM_eq_D2_of_D : ∀ z : G, (z ∈ D_D3 ∧ ∀ d ∈ D_D3, d * z = z * d) ↔ z ∈ D2_D3 :=
    (freeN2ByAbelianProP_M_eq p).2.2
  have hC1 : G ⊨ axiomC1Sentence := realize_axiomC1Sentence_iff.mpr
    ⟨xD₃, yD₃, fun a₁ b₁ a₂ b₂ a₃ b₃ ↦ by
      rw [htwoGen_x0y0, SetLike.mem_coe, hD_D3_eq_comm, commutator_def]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (commElem_mem_commutator (Subgroup.mem_top _)
        (Subgroup.mem_top _)) (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
        (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))⟩
  have hM_of_C1 (x' y' : G) (hc1 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : G,
        commElem a₁ b₁ * commElem a₂ b₂ * commElem a₃ b₃ ∈ twoGenCommSet Set.univ x' y') :
      (D2_D3 : Set G) = {m : G | m ∈ twoGenCommSet Set.univ x' y' ∧
        ∀ d ∈ twoGenCommSet Set.univ x' y', d * m = m * d} := by
    have hD_coe : twoGenCommSet Set.univ x' y' = (D_D3 : Set G) := by
      rw [twoGenCommSet_eq_commutator_of_axiomC1 hc1, hD_D3_eq_comm]
    ext m; simp only [Set.mem_ofPred_eq, hD_coe, SetLike.mem_coe, hM_eq_D2_of_D]
  have hC2 : G ⊨ axiomC2Sentence p := by
    rw [realize_axiomC2Sentence_iff]; intro x' y' hc1; have hM_coe := hM_of_C1 x' y' hc1
    refine ⟨⟨xD₃, yD₃, ?_, ⟨qD₃ (witnessW p),
        by rw [← hM_coe]; exact ⟨witnessW p, witnessW_mem_secondDerivedSubgroup p, rfl⟩, ?_⟩⟩,
        ?_, ?_⟩
    · rw [realize_quotientTwoGenBasis_iff p x' y' xD₃ yD₃ D2_D3 hM_coe]
      let eM : (G ⧸ D2_D3) ≃ₜ* FreeMetabelianProP p := Subgroup.quotientQuotientContinuousMulEquiv
        D₃ (secondDerivedSubgroup p) (thirdDerivedSubgroup_le_secondDerivedSubgroup p)
      let qM := QuotientGroup.mk' (secondDerivedSubgroup p)
      have hcomp : eM.toMulEquiv ∘ ![(xD₃ : G ⧸ D2_D3), (yD₃ : G ⧸ D2_D3)] =
          ![qM (genX p), qM (genY p)] := by
        ext i; fin_cases i <;> exact Subgroup.quotientQuotientContinuousMulEquiv_mk D₃
          (secondDerivedSubgroup p) (thirdDerivedSubgroup_le_secondDerivedSubgroup p) _
      rw [realize_formula_of_mulEquiv eM.toMulEquiv (twoGenBasisFormula p) _, hcomp]
      exact realize_twoGenBasisFormula_of_isProP_twoGen (isProP_freeMetabelianProP p)
        (topologicalClosure_pair_eq_top_of_surjective' (topologicalClosure_closure_genX_genY p)
          qM QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective _))
        (card_quotient_proPFrattini_eq_sq_of_le_derived (secondDerivedSubgroup p)
          (isClosed_secondDerivedSubgroup p) (secondDerivedSubgroup_le_derivedSubgroup p))
    · rintro a ha b₁ hb₁ b₂ hb₂ heq; rw [← hM_coe] at ha hb₁ hb₂
      obtain ⟨a₀, ha₀, rfl⟩ := ha; obtain ⟨b₁₀, hb₁₀, rfl⟩ := hb₁; obtain ⟨b₂₀, hb₂₀, rfl⟩ := hb₂
      let _ := moduleQuotientD2D3 p
      have hdiff_D3 : (witnessW p)⁻¹ *
          (a₀ ^ p * commElem b₁₀ (genX p) * commElem b₂₀ (genY p)) ∈ D₃ :=
        (QuotientGroup.eq_one_iff _).mp <| by
          change qD₃ ((witnessW p)⁻¹ * (a₀ ^ p * commElem b₁₀ (genX p) * commElem b₂₀ (genY p))) = 1
          rw [map_mul, map_inv, map_mul, map_mul, map_pow, map_commElem, map_commElem, ← heq,
            inv_mul_cancel]
      have hb1_mem := centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _
          (commElem_mem_commutator hb₁₀ (Subgroup.mem_top (genX p))))
      have hb2_mem := centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _
          (commElem_mem_commutator hb₂₀ (Subgroup.mem_top (genY p))))
      have hq_add := congrArg Additive.ofMul (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr
        hdiff_D3) : (QuotientGroup.mk ⟨witnessW p, witnessW_mem_secondDerivedSubgroup p⟩ :
          QuotientD2D3 p) = QuotientGroup.mk (⟨a₀, ha₀⟩ ^ p *
            ⟨commElem b₁₀ (genX p), hb1_mem⟩ * ⟨commElem b₂₀ (genY p), hb2_mem⟩))
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_pow, ofMul_mul,
        ofMul_mul, ofMul_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p], add_assoc,
        ← quotientD2D3_smul_of_sub_one ⟨b₁₀, hb₁₀⟩ (genX p) hb1_mem,
        ← quotientD2D3_smul_of_sub_one ⟨b₂₀, hb₂₀⟩ (genY p) hb2_mem,
        ← xBar_def, ← yBar_def] at hq_add
      have haug := congrArg (fun x ↦ augPi p (kzTheta p x)) hq_add
      rw [map_add, map_add, (augPi_kzTheta_eq_zero_iff p _).mpr ⟨_, _, rfl⟩, add_zero,
        map_smul, map_smul, augPi_kzTheta_witnessW p] at haug
      have hprod := congrArg (fun r : IwasawaAlgebraTwo p ↦ iwasawaTwoMvPowerSeriesEquiv p
        (r * completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p))) haug
      rw [sub_mul, ← map_mul, inv_mul_cancel, map_one, ← sq, smul_mul_assoc, map_smul] at hprod
      have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)) hprod
      rw [coeff_two_iwasawa_one_sub_xBar_sq p, map_smul, smul_eq_mul] at hc
      exact PadicInt.p_nonunit (isUnit_of_dvd_one ⟨-_, by rw [mul_neg, ← hc, neg_neg]⟩)
    · intro m hm hcov; rw [← hM_coe] at hm; obtain ⟨w, hwD2, rfl⟩ := hm
      let _ := moduleQuotientD2D3 p
      let mw : Additive (QuotientD2D3 p) := Additive.ofMul (QuotientGroup.mk ⟨w, hwD2⟩)
      have hmw_inter : mw ∈ ⋂ (h : AbelianQuot p) (_ : h ≠ 1), Set.range
          (fun a : Additive (QuotientD2D3 p) ↦
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) h - 1) • a) := by
        simp only [Set.mem_iInter, Set.mem_range]; intro h hh1
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective h
        have hqf_not_D : qD₃ f ∉ D_D3 := fun ⟨d, hdD, hfd⟩ ↦
          hh1 ((QuotientGroup.eq_one_iff f).mpr <| by
            have hdiff : f * d⁻¹ ∈ D₃ := (QuotientGroup.eq_one_iff _).mp <| by
              change qD₃ (f * d⁻¹) = 1; rw [map_mul, map_inv, hfd, mul_inv_cancel]
            rw [show f = f * d⁻¹ * d by group]; exact (derivedSubgroup p).mul_mem
              (secondDerivedSubgroup_le_derivedSubgroup p
                (thirdDerivedSubgroup_le_secondDerivedSubgroup p hdiff)) hdD)
        have hnot_cent : ¬ ∀ a ∈ D2_D3, (qD₃ f)⁻¹ * a * qD₃ f = a := fun hcent ↦
          hqf_not_D ((freeN2ByAbelianProP_centralizer_D2_iff p (qD₃ f)).mp hcent)
        obtain ⟨b, hb, hmb⟩ := hcov (qD₃ f)
          (by simpa only [← hM_coe, SetLike.mem_coe] using hnot_cent)
        rw [← hM_coe] at hb; obtain ⟨b₀, hb₀, rfl⟩ := hb
        refine ⟨Additive.ofMul (QuotientGroup.mk ⟨b₀, hb₀⟩ : QuotientD2D3 p), ?_⟩
        rw [quotientD2D3_smul_of_sub_one ⟨b₀, hb₀⟩ f]; apply Additive.toMul.injective
        rw [toMul_ofMul, toMul_ofMul, QuotientGroup.eq]
        exact Subgroup.mem_subgroupOf.mpr ((QuotientGroup.eq_one_iff _).mp <| by
          change qD₃ ((commElem b₀ f)⁻¹ * w) = 1
          rw [map_mul, map_inv, map_commElem, ← hmb, inv_mul_cancel])
      rw [prop_P1_iv_M2 p, Set.mem_singleton_iff] at hmw_inter
      exact (QuotientGroup.eq_one_iff w).mpr
        ((quotientD2D3_ofMul_mk_eq_zero_iff p ⟨w, hwD2⟩).mp hmw_inter)
    · intro m hm hm1 g hgm a ha; rw [← hM_coe] at hm ha
      obtain ⟨w, hwD2, rfl⟩ := hm; obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective D₃ g
      have hwf : commElem w f ∈ D₃ := (QuotientGroup.eq_one_iff _).mp <| by
        change qD₃ (commElem w f) = 1
        rw [map_commElem, commElem_def, mul_assoc, mul_assoc, ← mul_assoc (qD₃ f)⁻¹, hgm,
          inv_mul_cancel]
      exact (freeN2ByAbelianProP_centralizer_D2_iff p (qD₃ f)).mpr
        ⟨f, (QuotientGroup.eq_one_iff f).mp (abelianQuot_eq_one_of_commElem_mem_D3
          (w := ⟨w, hwD2⟩) (fun hw3 ↦ hm1 ((QuotientGroup.eq_one_iff w).mpr hw3)) hwf), rfl⟩ a ha
  have hC3 : G ⊨ axiomC3Sentence (metabelianFASentence p) := by
    rw [realize_axiomC3Sentence_iff]; intro x' y' hc1
    let eM : (G ⧸ D2_D3) ≃ₜ* FreeMetabelianProP p := Subgroup.quotientQuotientContinuousMulEquiv
      D₃ (secondDerivedSubgroup p) (thirdDerivedSubgroup_le_secondDerivedSubgroup p)
    rw [realize_quotientInMTwoGen_iff x' y' D2_D3 (hM_of_C1 x' y' hc1) (metabelianFASentence p)]
    exact (realize_sentence_of_mulEquiv eM.toMulEquiv (metabelianFASentence p)).mpr
      (realize_metabelianFASentence_freeMetabelianProP p)
  simp only [Sentence.realize_inf]; exact ⟨⟨hC1, hC2⟩, hC3⟩

/-- **Forward direction of the second claim of Theorem `\ref{mainthm}` (`main.tex` lines 268–339,
378–403)**: `FreeN2ByAbelianProP p` satisfies `n2ByAbelianFASentence p`. -/
theorem realize_n2ByAbelianFASentence_freeN2ByAbelianProP (p : ℕ) [Fact p.Prime] :
    let _ := TauCeti.Group.structureOfGroup (FreeN2ByAbelianProP p)
    FreeN2ByAbelianProP p ⊨ n2ByAbelianFASentence p := by
  let _ := TauCeti.Group.structureOfGroup (FreeN2ByAbelianProP p)
  rw [n2ByAbelianFASentence_def]; simp only [Sentence.realize_inf]
  have hB := freeN2ByAbelianProP_realize_B1_B5 p; have hC := freeN2ByAbelianProP_realize_C1_C2_C3 p
  simp only [Sentence.realize_inf] at hC; exact ⟨⟨⟨hB, hC.1.1⟩, hC.1.2⟩, hC.2⟩

end N2ByAbelianForward

/-! ### 3. Reverse Direction, Finite Axiomatizability of $F/D_3$, and Theorem `\ref{mainthm}` -/

section N2ByAbelianReverse

private def centralInComm {G : Type*} [Group G] (Dstar : Subgroup G) : Subgroup G where
  carrier := {m : G | m ∈ Dstar ∧ ∀ d ∈ Dstar, d * m = m * d}
  one_mem' := ⟨Dstar.one_mem, fun _ _ ↦ by simp⟩
  mul_mem' := fun {a b} ⟨haD, haC⟩ ⟨hbD, hbC⟩ ↦ ⟨Dstar.mul_mem haD hbD, fun d hd ↦ by
    rw [← mul_assoc, haC d hd, mul_assoc, hbC d hd, ← mul_assoc]⟩
  inv_mem' := fun {a} ⟨haD, haC⟩ ↦ ⟨Dstar.inv_mem haD, fun d hd ↦
    mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, haC d hd, ← mul_assoc, inv_mul_cancel, one_mul])⟩

private lemma centralInComm_normal {G : Type*} [Group G] (Dstar : Subgroup G) [Dstar.Normal] :
    (centralInComm Dstar).Normal := ⟨fun m ⟨hmD, hmC⟩ g ↦
  ⟨‹Dstar.Normal›.conj_mem m hmD g, fun d hd ↦ by
    have hd' : g⁻¹ * d * g ∈ Dstar := by simpa [mul_assoc] using ‹Dstar.Normal›.conj_mem d hd g⁻¹
    rw [show d * (g * m * g⁻¹) = g * ((g⁻¹ * d * g) * m) * g⁻¹ by group, hmC _ hd']; group⟩⟩

private lemma centralInComm_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (Dstar : Subgroup G) (hD : IsClosed (Dstar : Set G)) :
    IsClosed (centralInComm Dstar : Set G) :=
  (show (centralInComm Dstar : Set G) = (Dstar : Set G) ∩ ⋂ d ∈ Dstar, {m : G | d * m = m * d} by
    ext m; simp [centralInComm]) ▸ hD.inter (isClosed_biInter fun d _ ↦
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))

private lemma centralInComm_coe {G : Type*} [Group G] {Dstar : Subgroup G} {x y : G}
    (hD : (Dstar : Set G) = twoGenCommSet Set.univ x y) :
    (centralInComm Dstar : Set G) = {m | m ∈ twoGenCommSet Set.univ x y ∧
      ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d} := by
  ext m; change (m ∈ Dstar ∧ ∀ d ∈ Dstar, d * m = m * d) ↔ _
  simp only [← SetLike.mem_coe, hD]; rfl

private lemma isProP_of_axiomC1_C2_C3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hC1 : let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomC1Sentence)
    (hC2 : let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomC2Sentence p)
    (hC3 : let _ := TauCeti.Group.structureOfGroup G
      G ⊨ axiomC3Sentence (metabelianFASentence p)) :
    IsProP p G := by
  rw [realize_axiomC1Sentence_iff] at hC1; obtain ⟨x, y, hc1⟩ := hC1
  let Dstar : Subgroup G := commutator G
  have hDstar_coe : twoGenCommSet Set.univ x y = (Dstar : Set G) :=
    twoGenCommSet_eq_commutator_of_axiomC1 hc1
  have hDstar_closed : IsClosed (Dstar : Set G) :=
    hDstar_coe ▸ twoGenCommSet_isClosed_of_isClosed ⊤ isClosed_univ x y
  let M : Subgroup G := centralInComm Dstar
  have hM_norm : M.Normal := centralInComm_normal Dstar
  have hM_closed : IsClosed (M : Set G) := centralInComm_isClosed Dstar hDstar_closed
  have hM_coe := centralInComm_coe hDstar_coe.symm
  have hM_mem (z : G) : z ∈ M ↔ z ∈ twoGenCommSet Set.univ x y ∧
      ∀ d ∈ twoGenCommSet Set.univ x y, d * z = z * d := by rw [← SetLike.mem_coe, hM_coe]; rfl
  have hGM_realize :
      let _ := TauCeti.Group.structureOfGroup (G ⧸ M); (G ⧸ M) ⊨ metabelianFASentence p := by
    rw [realize_axiomC3Sentence_iff] at hC3
    exact (realize_quotientInMTwoGen_iff x y M hM_coe (metabelianFASentence p)).mp (hC3 x y hc1)
  let _ : CompactSpace (G ⧸ M) := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace (G ⧸ M) := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  obtain ⟨eGM⟩ := nonempty_continuousMulEquiv_freeMetabelianProP_of_realize hGM_realize
  have hGM_proP : IsProP p (G ⧸ M) := (isProP_freeMetabelianProP p).of_equiv eGM.symm
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_closed.isCompact
  let _ : CommGroup M :=
    { (inferInstance : Group M) with mul_comm := fun a b ↦ Subtype.ext (b.2.2 a.1 a.2.1) }
  let _ : MulDistribMulAction G M :=
    { smul := fun g a ↦ ⟨g * (a : G) * g⁻¹, hM_norm.conj_mem a.1 a.2 g⟩
      one_smul := fun _ ↦ Subtype.ext (by change (1 : G) * _ * (1 : G)⁻¹ = _; simp)
      mul_smul := fun g h a ↦ Subtype.ext
        (by change (g * h) * (a : G) * (g * h)⁻¹ = g * (h * (a : G) * h⁻¹) * g⁻¹; group)
      smul_mul := fun g a b ↦ Subtype.ext
        (by change g * ((a : G) * (b : G)) * g⁻¹ = (g * (a : G) * g⁻¹) * (g * (b : G) * g⁻¹); group)
      smul_one := fun g ↦ Subtype.ext (by change g * (1 : G) * g⁻¹ = 1; simp) }
  let _ : ContinuousSMul G M := ⟨continuous_induced_rng.mpr
    ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv)⟩
  have hactionComm (a : M) (g : G) : ((actionComm a g : M) : G) = commElem (a : G) g⁻¹ := by
    change (a : G)⁻¹ * (g * (a : G) * g⁻¹) = (a : G)⁻¹ * (g⁻¹)⁻¹ * (a : G) * g⁻¹
    simp only [inv_inv, mul_assoc]
  have hC_iff (g : G) : g ∈ actionCentralizer G M ↔ ∀ a ∈ (M : Set G), g⁻¹ * a * g = a :=
    ⟨fun hg a ha ↦ by have hga : g * a * g⁻¹ = a := congrArg Subtype.val (hg ⟨a, ha⟩);
                       nth_rw 1 [← hga]; group,
     fun hg a ↦ Subtype.ext <| by change g * (a : G) * g⁻¹ = a.1; nth_rw 1 [← hg a.1 a.2]; group⟩
  rw [realize_axiomC2Sentence_iff] at hC2
  obtain ⟨⟨x₀, y₀, hbasis_quot, m₀, hm₀M, hm₀_ne⟩, hC2_2, hC2_3⟩ := hC2 x y hc1
  rw [realize_quotientTwoGenBasis_iff p x y x₀ y₀ M hM_coe] at hbasis_quot
  have hgen_quot :
      (Subgroup.closure ({(x₀ : G ⧸ M), (y₀ : G ⧸ M)} : Set (G ⧸ M))).topologicalClosure = ⊤ :=
    topologicalClosure_eq_top_of_realize_twoGenBasisFormula hGM_proP hbasis_quot
  have hM_comm_fn : ∀ a ∈ M, ∀ b ∈ M, Commute a b := fun _ ha _ hb ↦ hb.2 _ ha.1
  let φS : M × M × M →* M :=
    { toFun := fun t ↦ t.1 ^ p * ⟨commElem (t.2.1 : G) x₀, commElem_mem_normal t.2.1.2 x₀⟩ *
        ⟨commElem (t.2.2 : G) y₀, commElem_mem_normal t.2.2.2 y₀⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun t₁ t₂ ↦ by
        have hcM (w : G) (b₁ b₂ : M) :
            (⟨commElem ((b₁ * b₂ : M) : G) w, commElem_mem_normal (b₁ * b₂).2 w⟩ : M) =
              ⟨commElem (b₁ : G) w, commElem_mem_normal b₁.2 w⟩ *
                ⟨commElem (b₂ : G) w, commElem_mem_normal b₂.2 w⟩ := Subtype.ext <| by
          change commElem ((b₁ * b₂ : M) : G) w = commElem (b₁ : G) w * commElem (b₂ : G) w
          rw [Subgroup.coe_mul, commElem_mul_left_of_abelian_normal hM_comm_fn]
        change (t₁.1 * t₂.1 : M) ^ p * _ * _ = _; simp only [Prod.fst_mul, Prod.snd_mul]
        rw [mul_pow, hcM x₀, hcM y₀]; ac_rfl }
  have hφS_cont : Continuous φS := continuous_induced_rng.mpr <| by
    change Continuous fun t : M × M × M ↦
      (t.1 : G) ^ p * commElem (t.2.1 : G) x₀ * commElem (t.2.2 : G) y₀
    simp only [commElem_def]; fun_prop
  let S_pM : Subgroup M := φS.range
  have hS_pM_closed : IsClosed (S_pM : Set M) := (isCompact_range hφS_cont).isClosed
  have hS_pM_inv (g : G) : ∀ z ∈ S_pM, g • z ∈ S_pM := by
    rintro _ ⟨⟨a, b₁, b₂⟩, rfl⟩; refine ⟨(g • a, g • b₁, g • b₂), Subtype.ext ?_⟩
    have hconj_comm (b : M) (w : G) :
        g * commElem (b : G) w * g⁻¹ = commElem (g * (b : G) * g⁻¹) w := by
      have hcw_D : commElem w g⁻¹ ∈ Dstar :=
        commElem_mem_commutator (Subgroup.mem_top w) (Subgroup.mem_top g⁻¹)
      have hgb : g * (b : G) * g⁻¹ ∈ M := hM_norm.conj_mem b.1 b.2 g
      rw [show g * commElem (b : G) w * g⁻¹ = commElem (g * (b : G) * g⁻¹) (g * w * g⁻¹) by
          simp only [commElem_def]; group,
        show g * w * g⁻¹ = w * commElem w g⁻¹ by simp only [commElem_def]; group,
        commElem_mul_right, (mul_comm_iff_commElem_eq_one _ _).mp (hgb.2 _ hcw_D).symm,
        (mul_comm_iff_commElem_eq_one _ _).mp ((commElem_mem_normal hgb w).2 _ hcw_D).symm,
        mul_one, one_mul]
    change (g * (a : G) * g⁻¹) ^ p * commElem (g * (b₁ : G) * g⁻¹) x₀ *
        commElem (g * (b₂ : G) * g⁻¹) y₀ =
      g * ((a : G) ^ p * commElem (b₁ : G) x₀ * commElem (b₂ : G) y₀) * g⁻¹
    rw [← hconj_comm b₁ x₀, ← hconj_comm b₂ y₀, conj_pow]; group
  let H_act : Subgroup G :=
    { carrier := {g : G | ∀ b : M, actionComm b g ∈ S_pM}
      one_mem' := fun b ↦ by simp
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ b ↦
        (Subtype.ext (by
          change (b : G)⁻¹ * ((g₁ * g₂) * (b : G) * (g₁ * g₂)⁻¹) =
            ((b : G)⁻¹ * (g₁ * (b : G) * g₁⁻¹)) *
              (g₁ * ((b : G)⁻¹ * (g₂ * (b : G) * g₂⁻¹)) * g₁⁻¹)
          group) : actionComm b (g₁ * g₂) = actionComm b g₁ * (g₁ • actionComm b g₂)) ▸
          S_pM.mul_mem (hg₁ b) (hS_pM_inv g₁ _ (hg₂ b))
      inv_mem' := fun {g} hg b ↦
        (Subtype.ext (by change (b : G)⁻¹ * (g⁻¹ * (b : G) * (g⁻¹)⁻¹) =
          g⁻¹ * ((b : G)⁻¹ * (g * (b : G) * g⁻¹))⁻¹ * (g⁻¹)⁻¹; group) :
          actionComm b g⁻¹ = g⁻¹ • (actionComm b g)⁻¹) ▸ hS_pM_inv g⁻¹ _ (S_pM.inv_mem (hg b)) }
  have hH_closed : IsClosed (H_act : Set G) :=
    (show (H_act : Set G) = ⋂ b : M, (fun g : G ↦ actionComm b g) ⁻¹' (S_pM : Set M) by
      ext g; simp [H_act]) ▸ isClosed_iInter fun b ↦ hS_pM_closed.preimage
        (continuous_induced_rng.mpr (by
          change Continuous fun g : G ↦ (b : G)⁻¹ * (g * (b : G) * g⁻¹); fun_prop))
  have hM_le_H : M ≤ H_act := fun m hm b ↦ (actionComm_eq_one_iff b m).mpr
    (Subtype.ext (by change m * (b : G) * m⁻¹ = b.1; rw [b.2.2 m hm.1]; group)) ▸ S_pM.one_mem
  have hx₀_inv_H : x₀⁻¹ ∈ H_act := fun b ↦ ⟨(1, b, 1), Subtype.ext <| by
    rw [hactionComm b x₀⁻¹, inv_inv]; change (1 : G) ^ p * commElem (b : G) x₀ * commElem 1 y₀ = _
    rw [one_pow, commElem_one_left, one_mul, mul_one]⟩
  have hy₀_inv_H : y₀⁻¹ ∈ H_act := fun b ↦ ⟨(1, 1, b), Subtype.ext <| by
    rw [hactionComm b y₀⁻¹, inv_inv]; change (1 : G) ^ p * commElem 1 x₀ * commElem (b : G) y₀ = _
    rw [one_pow, commElem_one_left, one_mul, one_mul]⟩
  have hH_top : H_act = ⊤ := by
    have hmap_top : H_act.map (QuotientGroup.mk' M) = ⊤ := by
      rw [eq_top_iff, ← hgen_quot]; refine Subgroup.topologicalClosure_minimal _ ?_
        (isClosed_map_of_isClosed H_act hH_closed (QuotientGroup.mk' M) QuotientGroup.continuous_mk)
      rw [Subgroup.closure_le]; rintro z (rfl | rfl)
      · exact ⟨x₀, H_act.inv_mem_iff.mp hx₀_inv_H, rfl⟩
      · exact ⟨y₀, H_act.inv_mem_iff.mp hy₀_inv_H, rfl⟩
    rw [eq_top_iff]; intro g _; obtain ⟨h, hh, hgh⟩ := hmap_top ▸ Subgroup.mem_top (g : G ⧸ M)
    rw [show g = h * (h⁻¹ * g) by group]; exact H_act.mul_mem hh (hM_le_H (QuotientGroup.eq.mp hgh))
  have hM_proP : IsProP p M := by
    refine isProP_of_prof_criterion (G := G) (M := M) ?_ ?_ ?_
    · refine ⟨⟨m₀, (hM_mem m₀).mpr hm₀M⟩, fun a k gs bs hcontra ↦ ?_⟩
      have hprod_mem : a ^ p * ∏ i : Fin k, actionComm (bs i) (gs i) ∈ S_pM :=
        S_pM.mul_mem ⟨(a, 1, 1), Subtype.ext (by change (a : G) ^ p * _ * _ = _; simp)⟩
          (S_pM.prod_mem fun i _ ↦ (hH_top ▸ Subgroup.mem_top (gs i)) (bs i))
      rw [← hcontra] at hprod_mem; obtain ⟨⟨a', b₁', b₂'⟩, hval⟩ := hprod_mem
      exact hm₀_ne a' ((hM_mem _).mp a'.2) b₁' ((hM_mem _).mp b₁'.2) b₂' ((hM_mem _).mp b₂'.2)
        (congrArg Subtype.val hval).symm
    · intro m hm; apply Subtype.ext
      refine hC2_2 (m : G) ((hM_mem _).mp m.2) fun g hg ↦ ?_
      obtain ⟨b, hb⟩ := hm g⁻¹
        (by rw [Subgroup.inv_mem_iff, hC_iff]; simpa only [← hM_coe] using hg)
      have hval := congrArg Subtype.val hb
      rw [hactionComm, inv_inv] at hval; exact ⟨b.1, (hM_mem _).mp b.2, hval⟩
    · intro m hm g hgm; rw [hC_iff]
      have hgm' : g⁻¹ * (m : G) * g = (m : G) := by
        have h : g * (m : G) * g⁻¹ = (m : G) := congrArg Subtype.val hgm; nth_rw 1 [← h]; group
      simpa only [← hM_coe] using hC2_3 (m : G) ((hM_mem _).mp m.2)
        (fun h1 ↦ hm (Subtype.ext h1)) g hgm'
  let eker : (QuotientGroup.mk' M).ker ≃ₜ* M :=
    { toFun := fun z ↦ ⟨z.1, (QuotientGroup.ker_mk' M).le z.2⟩
      invFun := fun z ↦ ⟨z.1, (QuotientGroup.ker_mk' M).ge z.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  exact hGM_proP.of_ker_isProP QuotientGroup.isOpenQuotientMap_mk.isOpenMap
    (QuotientGroup.mk'_surjective M) (hM_proP.of_equiv eker.symm)

/-- **Reverse direction of the second claim of Theorem `\ref{mainthm}` (`main.tex` lines
337–407)**: every profinite group `G` realizing `n2ByAbelianFASentence p` is topologically
isomorphic to `FreeN2ByAbelianProP p` (`F / D₃`). -/
theorem nonempty_continuousMulEquiv_freeN2ByAbelianProP_of_realize
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : let _ := TauCeti.Group.structureOfGroup G; G ⊨ n2ByAbelianFASentence p) :
    Nonempty (G ≃ₜ* FreeN2ByAbelianProP p) := by
  rw [n2ByAbelianFASentence_def, n2ByAbelianProPSentence_def] at hG
  simp only [Sentence.realize_inf] at hG
  obtain ⟨⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hC1⟩, hC2⟩, hC3⟩ := hG
  have hG_proP : IsProP p G := isProP_of_axiomC1_C2_C3 hC1 hC2 hC3
  rw [realize_twoGenRankSentence_iff] at hB1; obtain ⟨x, y, hbasis_parts⟩ := hB1
  have hbasis :
      (let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) :=
    (realize_twoGenBasisFormula_iff p x y).mpr hbasis_parts
  have hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤ :=
    topologicalClosure_eq_top_of_realize_twoGenBasisFormula hG_proP hbasis
  let fPair : ULift (Fin 2) → G := fun k ↦ if k.down = 0 then x else y
  let θ : freeProPTwo p →ₜ* G := (freeProP.lift hG_proP fPair).comp
    ((freeProP.uliftEquiv p (Fin 2)).symm : freeProPTwo p →ₜ* freeProP p (ULift (Fin 2)))
  have hθX : θ (genX p) = x := by simp [θ, fPair, genX_def]
  have hθY : θ (genY p) = y := by simp [θ, fPair, genY_def]
  have hθ_surj : Function.Surjective θ := (freeProP.lift_surjective hG_proP <| by
    have hrange : Set.range fPair = {x, y} := by
      ext z; simp only [Set.mem_range, ULift.exists, Fin.exists_fin_two, Set.mem_insert_iff,
        Set.mem_singleton_iff, fPair]
      exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
    rw [hrange, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hgen,
      Subgroup.coe_top]).comp (freeProP.uliftEquiv p (Fin 2)).symm.surjective
  let K : Subgroup (freeProPTwo p) := θ.toMonoidHom.ker
  let _ : K.Normal := MonoidHom.normal_ker θ.toMonoidHom
  let Dstar : Subgroup G := commutator G
  have hDstar_coe : (Dstar : Set G) = twoGenCommSet Set.univ x y :=
    (Subgroup.coe_top (G := G)) ▸ twoGenCommSet_eq_commutator hG_proP hgen ⊤ isClosed_univ
  have hDstar_closed : IsClosed (Dstar : Set G) :=
    hDstar_coe ▸ twoGenCommSet_isClosed_of_isClosed ⊤ isClosed_univ x y
  have hD_map : (derivedSubgroup p).map θ.toMonoidHom = Dstar := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr <| Subgroup.topologicalClosure_minimal _
      (Subgroup.commutator_le.mpr fun a _ b _ ↦ by
        change θ ⁅a, b⁆ ∈ Dstar; rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (hDstar_closed.preimage θ.continuous)) fun z hz ↦ ?_
    rw [← SetLike.mem_coe, hDstar_coe] at hz; obtain ⟨g₁, _, g₂, _, rfl⟩ := hz
    obtain ⟨f₁, rfl⟩ := hθ_surj g₁; obtain ⟨f₂, rfl⟩ := hθ_surj g₂
    refine ⟨commElem f₁ (genX p) * commElem f₂ (genY p), ?_, by
      change θ (commElem f₁ (genX p) * commElem f₂ (genY p)) = _
      simp only [map_mul, commElem_def, map_inv, hθX, hθY]⟩
    rw [derivedSubgroup_eq_commutator_top]; exact Subgroup.mul_mem _
      (commElem_mem_commutator (Subgroup.mem_top f₁) (Subgroup.mem_top (genX p)))
      (commElem_mem_commutator (Subgroup.mem_top f₂) (Subgroup.mem_top (genY p)))
  let M : Subgroup G := centralInComm Dstar
  have hM_norm : M.Normal := centralInComm_normal Dstar
  have hM_closed : IsClosed (M : Set G) := centralInComm_isClosed Dstar hDstar_closed
  have hM_coe := centralInComm_coe hDstar_coe
  have hM_mem (z : G) : z ∈ M ↔ z ∈ twoGenCommSet Set.univ x y ∧
      ∀ d ∈ twoGenCommSet Set.univ x y, d * z = z * d := by rw [← SetLike.mem_coe, hM_coe]; rfl
  rw [realize_axiomB2Sentence_iff] at hB2
  have hD2_map_le : (secondDerivedSubgroup p).map θ.toMonoidHom ≤ M := by
    rw [Subgroup.map_le_iff_le_comap]; refine Subgroup.topologicalClosure_minimal _ ?_
      (hM_closed.preimage θ.continuous)
    rw [Subgroup.commutator_le]; intro d₁ hd₁ d₂ hd₂
    have hcomm := hB2 x y hbasis (θ d₁)⁻¹ (hDstar_coe ▸ Dstar.inv_mem (hD_map ▸ ⟨d₁, hd₁, rfl⟩))
      (θ d₂)⁻¹ (hDstar_coe ▸ Dstar.inv_mem (hD_map ▸ ⟨d₂, hd₂, rfl⟩))
    have hcomm' : commElem (θ d₁)⁻¹ (θ d₂)⁻¹ = θ ⁅d₁, d₂⁆ := by
      rw [map_commutatorElement, commutatorElement_def, commElem_def, inv_inv, inv_inv]
    change θ ⁅d₁, d₂⁆ ∈ M; rw [← hcomm', ← SetLike.mem_coe, hM_coe]; exact hcomm
  have hD3_le_K : thirdDerivedSubgroup p ≤ K := Subgroup.topologicalClosure_minimal _
    (Subgroup.commutator_le.mpr fun w hw d hd ↦ by
      rw [MonoidHom.mem_ker]; change θ ⁅w, d⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact ((hD2_map_le ⟨w, hw, rfl⟩).2 (θ d) (hD_map ▸ ⟨d, hd, rfl⟩)).symm) θ.isClosed_ker
  let N : Subgroup G := ⁅M, (⊤ : Subgroup G)⁆
  have hN_coe : (N : Set G) = twoGenCommSet
      {m | m ∈ twoGenCommSet Set.univ x y ∧ ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d}
      x y := by rw [← hM_coe]; exact twoGenCommSet_eq_commutator hG_proP hgen M hM_closed
  have hGN_realize :
      let _ := TauCeti.Group.structureOfGroup (G ⧸ N)
      (G ⧸ N) ⊨ centreByMetabelianFASentence p := by
    rw [realize_axiomB3Sentence_iff] at hB3
    exact (realize_quotientTwoGenMComm_iff x y N hN_coe (centreByMetabelianFASentence p)).mp
      (hB3 x y hbasis)
  have hN_closed : IsClosed (N : Set G) :=
    hN_coe ▸ hM_coe ▸ twoGenCommSet_isClosed_of_isClosed M hM_closed x y
  let _ : CompactSpace (G ⧸ N) := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace (G ⧸ N) := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  obtain ⟨eGN⟩ := nonempty_continuousMulEquiv_freeCentreByMetabelianProP_of_realize hGN_realize
  let ψN : freeProPTwo p →ₜ* FreeCentreByMetabelianProP p :=
    (eGN : G ⧸ N →ₜ* FreeCentreByMetabelianProP p).comp
      ((ContinuousMonoidHom.mk (QuotientGroup.mk' N) QuotientGroup.continuous_mk).comp θ)
  have hQ_le_ker : centerByMetabelianKernel p ≤ ψN.toMonoidHom.ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.mpr fun w hw f _ ↦ by
      have hwM : θ w ∈ M := hD2_map_le ⟨w, hw, rfl⟩
      rw [MonoidHom.mem_ker]; change eGN ((θ ⁅w, f⁆ : G) : G ⧸ N) = 1
      rw [map_commutatorElement, (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.commutator_mem_commutator hwM (Subgroup.mem_top (θ f))),
        map_one]) ψN.isClosed_ker
  let β : FreeCentreByMetabelianProP p →ₜ* FreeCentreByMetabelianProP p :=
    ψN.quotientLift (centerByMetabelianKernel p) hQ_le_ker
  have hβ_inj : Function.Injective β :=
    (((Set.finite_singleton _).insert _).isTopologicallyFinitelyGenerated
      (topologicalClosure_pair_eq_top_of_surjective' (topologicalClosure_closure_genX_genY p)
        (QuotientGroup.mk' (centerByMetabelianKernel p)) QuotientGroup.continuous_mk
        (QuotientGroup.mk'_surjective _))).injective_of_surjective β.continuous fun w ↦ by
      obtain ⟨f, rfl⟩ := (eGN.surjective.comp ((QuotientGroup.mk'_surjective N).comp hθ_surj)) w
      exact ⟨_, ContinuousMonoidHom.quotientLift_mk _ _ hQ_le_ker f⟩
  have hK_le_Q : K ≤ centerByMetabelianKernel p := fun k hk ↦ by
    have h1 : β (QuotientGroup.mk' (centerByMetabelianKernel p) k) = 1 := by
      rw [QuotientGroup.mk'_apply, ContinuousMonoidHom.quotientLift_mk]
      change eGN ((θ k : G) : G ⧸ N) = 1; rw [show θ k = 1 from hk, QuotientGroup.mk_one, map_one]
    exact (QuotientGroup.eq_one_iff k).mp (hβ_inj (h1.trans (map_one β).symm))
  have hD2_map_eq : (secondDerivedSubgroup p).map θ.toMonoidHom = M :=
    le_antisymm hD2_map_le fun m hm ↦ by
      have hmD := hm.1; rw [← hD_map] at hmD; obtain ⟨d, hdD, rfl⟩ := hmD
      refine ⟨d, mem_secondDerived_of_forall_commElem_mem_Q hdD fun b hbD ↦ hK_le_Q ?_, rfl⟩
      change θ.toMonoidHom (commElem d b) = 1; rw [map_commElem, ← mul_comm_iff_commElem_eq_one]
      exact (hm.2 (θ b) (hD_map ▸ ⟨b, hbD, rfl⟩)).symm
  let θK : (freeProPTwo p ⧸ K) →* G := QuotientGroup.lift K θ.toMonoidHom fun _ hk ↦ hk
  let eKG : (freeProPTwo p ⧸ K) ≃* G := MulEquiv.ofBijective θK
    ⟨(MonoidHom.ker_eq_bot_iff θK).mp <| eq_bot_iff.mpr fun z hz ↦ by
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective z
        rw [MonoidHom.mem_ker] at hz; exact (QuotientGroup.eq_one_iff f).mpr hz,
     fun g ↦ by obtain ⟨f, rfl⟩ := hθ_surj g; exact ⟨(f : freeProPTwo p ⧸ K), rfl⟩⟩
  have heKG_mk (f : freeProPTwo p) : eKG (f : freeProPTwo p ⧸ K) = θ f := rfl
  have heKG_M (a : freeProPTwo p ⧸ K) :
      a ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' K) ↔ eKG a ∈ M := by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a; constructor
    · rintro ⟨w, hw, hwf⟩
      rw [heKG_mk, show θ f = θ w from by
        simpa only [QuotientGroup.mk'_apply, heKG_mk] using (congrArg eKG hwf).symm]
      exact hD2_map_le ⟨w, hw, rfl⟩
    · intro hfm; rw [heKG_mk, ← hD2_map_eq] at hfm; obtain ⟨w, hw, hwf⟩ := hfm
      exact ⟨w, hw, QuotientGroup.eq.mpr (by
        change θ (w⁻¹ * f) = 1; rw [map_mul, map_inv]
        change (θ.toMonoidHom w)⁻¹ * θ f = 1; rw [hwf, inv_mul_cancel])⟩
  rw [realize_axiomB4Sentence_iff] at hB4; rw [realize_axiomB5Sentence_iff] at hB5
  have hP1 (g₀ : freeProPTwo p) (g : G) (hg₀ : θ g₀ = g)
      (hP1g : ∀ a ∈ M, commElem a g = 1 → a = 1) (a : freeProPTwo p ⧸ K)
      (ha : a ∈ (secondDerivedSubgroup p).map (QuotientGroup.mk' K))
      (hax : commElem a (g₀ : freeProPTwo p ⧸ K) = 1) : a = 1 := by
    have hax' : commElem (eKG a) g = 1 := by
      have h := congrArg eKG hax; rwa [mulEquiv_map_commElem, heKG_mk, hg₀, map_one] at h
    exact eKG.injective ((hP1g (eKG a) ((heKG_M a).mp ha) hax').trans (map_one eKG).symm)
  have hK_eq_D3 : K = thirdDerivedSubgroup p := eq_bot_of_p1_p2 K hD3_le_K hK_le_Q
    (hP1 (genX p) x hθX fun a ha ↦ (hB4 x y hbasis a ((hM_mem _).mp ha)).1)
    (hP1 (genY p) y hθY fun a ha ↦ (hB4 x y hbasis a ((hM_mem _).mp ha)).2) fun w ⟨a, ha, hwa⟩
        ⟨b, hb, hwb⟩ ↦ by
      obtain ⟨cG, hcGM, hcG_eq⟩ := (hB5 x y hbasis (eKG w)).mp
        ⟨⟨eKG a, (hM_mem _).mp ((heKG_M a).mp ha),
          by have h := congrArg eKG hwa; rwa [mulEquiv_map_commElem, heKG_mk, hθX] at h⟩,
         ⟨eKG b, (hM_mem _).mp ((heKG_M b).mp hb),
          by have h := congrArg eKG hwb; rwa [mulEquiv_map_commElem, heKG_mk, hθY] at h⟩⟩
      refine ⟨eKG.symm cG, (heKG_M _).mpr (by simpa only [MulEquiv.apply_symm_apply] using
        ((hM_mem _).mpr hcGM)), eKG.injective ?_⟩
      rw [hcG_eq, mulEquiv_map_commElem, mulEquiv_map_commElem, MulEquiv.apply_symm_apply,
        heKG_mk, heKG_mk, hθX, hθY]
  let b : FreeN2ByAbelianProP p ≃* G :=
    (Subgroup.quotientContinuousMulEquivOfEq hK_eq_D3.symm).toMulEquiv.trans eKG
  have hb_cont : Continuous b := (θ.quotientLift (thirdDerivedSubgroup p) hD3_le_K).continuous.congr
    fun z ↦ by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
      change (θ.quotientLift (thirdDerivedSubgroup p) hD3_le_K) (w : FreeN2ByAbelianProP p) =
        eKG (Subgroup.quotientContinuousMulEquivOfEq hK_eq_D3.symm (w : FreeN2ByAbelianProP p))
      rw [ContinuousMonoidHom.quotientLift_mk, Subgroup.quotientContinuousMulEquivOfEq_mk, heKG_mk]
  let _ : CompactSpace (FreeN2ByAbelianProP p) := Quotient.compactSpace
  exact ⟨(b.toContinuousMulEquiv
    (fun _ ↦ (hb_cont.homeoOfEquivCompactToT2 (f := b.toEquiv)).isOpen_preimage)).symm⟩

/-- **Second claim of Theorem `\ref{mainthm}` (`main.tex` lines 42–44)**:
`FreeN2ByAbelianProP p` (`F/D₃`) is finitely axiomatizable among all profinite groups. -/
theorem isFinitelyAxiomatizableAmongProfinite_freeN2ByAbelianProP.{v} (p : ℕ) [Fact p.Prime] :
    IsFinitelyAxiomatizableAmongProfinite.{0, v} (FreeN2ByAbelianProP p) :=
  ⟨inferInstance, Quotient.compactSpace, inferInstance, n2ByAbelianFASentence p,
    realize_n2ByAbelianFASentence_freeN2ByAbelianProP p, fun _ _ _ _ _ _ ↦
    ⟨fun hH ↦ nonempty_continuousMulEquiv_freeN2ByAbelianProP_of_realize hH,
     fun ⟨e⟩ ↦ (realize_sentence_of_mulEquiv e.toMulEquiv (n2ByAbelianFASentence p)).mpr
       (realize_n2ByAbelianFASentence_freeN2ByAbelianProP p)⟩⟩

/-- **Theorem `\ref{mainthm}` (`arXiv:2505.04816`, lines 41–45)**:
the free 2-generator centre-by-metabelian pro-$p$ group `FreeCentreByMetabelianProP p` (`F/Q`)
and the free 2-generator $\mathfrak{N}_2$-by-abelian pro-$p$ group `FreeN2ByAbelianProP p`
(`F/D₃`) are each finitely axiomatizable among all profinite groups. -/
theorem theorem_mainthm.{v} (p : ℕ) [Fact p.Prime] :
    IsFinitelyAxiomatizableAmongProfinite.{0, v} (FreeCentreByMetabelianProP p) ∧
      IsFinitelyAxiomatizableAmongProfinite.{0, v} (FreeN2ByAbelianProP p) :=
  ⟨isFinitelyAxiomatizableAmongProfinite_freeCentreByMetabelianProP p,
   isFinitelyAxiomatizableAmongProfinite_freeN2ByAbelianProP p⟩

end N2ByAbelianReverse

end Papers.arxiv_2505_04816
