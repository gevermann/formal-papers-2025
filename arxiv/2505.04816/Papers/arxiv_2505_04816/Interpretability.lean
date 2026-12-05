module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import Mathlib.Algebra.Star.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Papers.arxiv_2505_04816.CentreByMetabelian
public import Papers.arxiv_2505_04816.FirstOrderSentences
public import Papers.arxiv_2505_04816.PropositionProofs

/-!
# Appendix: First-Order Interpretability of $(R, \ast)$ in $F/Q$

This module formalizes Section 4 (`Appendix: Interpreting R`, lines 862–944) of Dan Segal's
*On some relatively free pro-$p$ groups* (`arXiv:2505.04816`), showing that the Iwasawa algebra
$R = \mathbb{Z}_p[[X]]$ equipped with its canonical involution $\ast$ is first-order
interpretable (with two parameters $x, y$) in the free 2-generator centre-by-metabelian
pro-$p$ group $F/Q = \mathrm{FreeCentreByMetabelianProP}\ p$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_04816.qQ`: canonical quotient map $F \to^\ast F/Q$.
* `Papers.arxiv_2505_04816.center_derived_freeCentreByMetabelianProP_eq`:
  $\mathrm{Z}(D/Q) = D_2/Q$ (reusing `center_freeCentreByMetabelianProP_eq` from
  `CentreByMetabelian`).
* `Papers.arxiv_2505_04816.interpCoordMap`, `interpCoordMap_surjective`, `interpCoordMap_mk`,
  `interpCoordMap_mul`: coordinate surjection $D/Q \twoheadrightarrow R$ identifying
  $D/D_2 \simeq R$ via $r \mapsto \widetilde{u} r$.
* `Papers.arxiv_2505_04816.interpDomainFormula`, `interpEqFormula`, `interpZeroFormula`,
  `interpOneFormula`, `interpAddFormula`, `interpNegFormula`, `interpSubgroupCFormula`,
  `interpSubgroupNFormula`, `interpStarFormula`, `interpTwistedMulFormula`, `interpMulFormula`
  and their semantic iff theorems.
* `Papers.arxiv_2505_04816.starLanguage`, `Papers.arxiv_2505_04816.ringWithStarLanguage`,
  `Papers.arxiv_2505_04816.starRingIwasawaAlgebraTwo`,
  `Papers.arxiv_2505_04816.iwasawaRingWithStarInterpretation`,
  `Papers.arxiv_2505_04816.iwasawaRingWithStar_isInterpretableIn_freeCentreByMetabelianProP`,
  `Papers.arxiv_2505_04816.iwasawaRingWithStar_interpretable_in_freeCentreByMetabelianProP`:
  parameterized interpretation of $(R, \ast)$ in $F/Q$ on `FirstOrder.Language.Interpretation`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Section 4 lines 862–944):
  - Lines 876–890: `interpCoordMap`, `interpDomainFormula`, `interpEqFormula`,
    `interpZeroFormula`, `interpOneFormula` (with $\mathrm{Z}(F/Q) = D_2/Q$ via
    `CentreByMetabelian.center_freeCentreByMetabelianProP_eq`).
  - Lines 892–896: `interpAddFormula`, `interpNegFormula`.
  - Lines 899–912: `interpSubgroupCFormula`, `interpSubgroupNFormula`, `interpStarFormula`.
  - Lines 915–944: `interpTwistedMulFormula`, `interpMulFormula`,
    `center_derived_freeCentreByMetabelianProP_eq`, and
    `iwasawaRingWithStar_interpretable_in_freeCentreByMetabelianProP`.

## Formalization Notes

None.
-/

public section

open FirstOrder FirstOrder.Language TauCeti Multiplicative Additive
open scoped MvPowerSeries.WithPiTopology commutatorElement

namespace Papers.arxiv_2505_04816

/-! ### 1. Centers and Coordinate Surjection on $F/Q$ -/

section CenterAndCoords

attribute [local instance] moduleQuotientD1D2 moduleQuotientD2D3

/-- Canonical quotient homomorphism `F →* F/Q` onto `FreeCentreByMetabelianProP p`. -/
noncomputable def qQ (p : ℕ) : freeProPTwo p →* FreeCentreByMetabelianProP p :=
  QuotientGroup.mk' (centerByMetabelianKernel p)

theorem qQ_def (p : ℕ) :
    qQ p = QuotientGroup.mk' (centerByMetabelianKernel p) := (rfl)

theorem qQ_apply (p : ℕ) (f : freeProPTwo p) :
    qQ p f = (f : FreeCentreByMetabelianProP p) := (rfl)

theorem qQ_surjective (p : ℕ) : Function.Surjective (qQ p) :=
  QuotientGroup.mk'_surjective (centerByMetabelianKernel p)

private lemma continuous_qQ (p : ℕ) : Continuous (qQ p) := by
  rw [qQ_def]
  exact QuotientGroup.continuous_mk

private lemma commElem_eq_one_iff {G : Type*} [Group G] (a b : G) :
    commElem a b = 1 ↔ a * b = b * a := by
  rw [commElem_def]
  constructor
  · intro h
    calc a * b = (b * a) * (a⁻¹ * b⁻¹ * a * b) := by group
      _ = b * a := by rw [h, mul_one]
  · intro h
    calc a⁻¹ * b⁻¹ * a * b = a⁻¹ * b⁻¹ * (a * b) := by group
      _ = a⁻¹ * b⁻¹ * (b * a) := by rw [h]
      _ = 1 := by group

private lemma mem_map_qQ_iff {p : ℕ} {H : Subgroup (freeProPTwo p)}
    (hQH : centerByMetabelianKernel p ≤ H) (f : freeProPTwo p) :
    qQ p f ∈ H.map (qQ p) ↔ f ∈ H := by
  constructor
  · rintro ⟨h, hh, hfh⟩
    have hker : h⁻¹ * f ∈ centerByMetabelianKernel p := by
      rw [← QuotientGroup.eq_one_iff]
      change qQ p (h⁻¹ * f) = 1
      rw [map_mul, map_inv, hfh, inv_mul_cancel]
    have hprod : f = h * (h⁻¹ * f) := by group
    rw [hprod]
    exact H.mul_mem hh (hQH hker)
  · intro hf
    exact ⟨f, hf, rfl⟩

private lemma commElem_mem_derived (p : ℕ) (a b : freeProPTwo p) :
    commElem a b ∈ derivedSubgroup p := by
  rw [derivedSubgroup_def]
  exact Subgroup.le_topologicalClosure _
    (commElem_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

private lemma center_freeCentreByMetabelianProP_eq_qQ (p : ℕ) [Fact p.Prime] :
    Subgroup.center (FreeCentreByMetabelianProP p) = (secondDerivedSubgroup p).map (qQ p) := by
  rw [qQ_def p]
  exact center_freeCentreByMetabelianProP_eq p

/-- Witness element `u ^ x * (u⁻¹) ^ (x⁻¹) ∈ N \ D₂`. -/
private noncomputable def commElem_conj_inv_x (p : ℕ) : freeProPTwo p :=
  (genX p)⁻¹ * commU p * (genX p) * ((genX p) * (commU p)⁻¹ * (genX p)⁻¹)

private lemma commElem_conj_inv_x_mem_derived (p : ℕ) :
    commElem_conj_inv_x p ∈ derivedSubgroup p := by
  have huD : commU p ∈ derivedSubgroup p := commElem_mem_derived p (genY p) (genX p)
  have h1 : (genX p)⁻¹ * commU p * (genX p) ∈ derivedSubgroup p := by
    simpa [mul_assoc] using (instNormal_derivedSubgroup p).conj_mem _ huD (genX p)⁻¹
  have h2 : (genX p) * (commU p)⁻¹ * (genX p)⁻¹ ∈ derivedSubgroup p := by
    simpa [mul_assoc] using
      (instNormal_derivedSubgroup p).conj_mem _ ((derivedSubgroup p).inv_mem huD) (genX p)
  exact (derivedSubgroup p).mul_mem h1 h2

private lemma commElem_conj_inv_x_coord (p : ℕ) [Fact p.Prime] :
    (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk
      ⟨commElem_conj_inv_x p, commElem_conj_inv_x_mem_derived p⟩ : QuotientD1D2 p)) =
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) -
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)⁻¹ := by
  have huD : commU p ∈ derivedSubgroup p := commElem_mem_derived p (genY p) (genX p)
  let u₁ : derivedSubgroup p := conjD1 p (genX p) ⟨commU p, huD⟩
  let u₂ : derivedSubgroup p := conjD1 p (genX p)⁻¹ ⟨(commU p)⁻¹, (derivedSubgroup p).inv_mem huD⟩
  have hsplit : (⟨commElem_conj_inv_x p, commElem_conj_inv_x_mem_derived p⟩ :
      derivedSubgroup p) = u₁ * u₂ := by
    have hcj₁ : (u₁ : freeProPTwo p) = (genX p)⁻¹ * commU p * (genX p) := rfl
    have hcj₂ : (u₂ : freeProPTwo p) = ((genX p)⁻¹)⁻¹ * (commU p)⁻¹ * (genX p)⁻¹ := rfl
    have hdef : commElem_conj_inv_x p =
        (genX p)⁻¹ * commU p * (genX p) * ((genX p) * (commU p)⁻¹ * (genX p)⁻¹) := rfl
    apply Subtype.ext
    dsimp only
    rw [hdef, Subgroup.coe_mul, hcj₁, hcj₂, inv_inv]
  have hu_mk : Additive.toMul (uBar p) = (QuotientGroup.mk ⟨commU p, huD⟩ : QuotientD1D2 p) := by
    rw [uBar_def, toMul_ofMul]
  have h1 : Additive.ofMul (QuotientGroup.mk u₁ : QuotientD1D2 p) = xBar p • uBar p := by
    apply Additive.toMul.injective
    rw [toMul_ofMul, Additive.toMul_smul, hu_mk, xBar_def, smul_quotientD1D2_mk]
  have h2 : Additive.ofMul (QuotientGroup.mk u₂ : QuotientD1D2 p) = -((xBar p)⁻¹ • uBar p) := by
    apply Additive.toMul.injective
    rw [toMul_neg, toMul_ofMul, Additive.toMul_smul, hu_mk]
    have hxinv : (xBar p)⁻¹ = (((genX p)⁻¹ : freeProPTwo p) : AbelianQuot p) := by
      rw [xBar_def, ← QuotientGroup.mk_inv]
    rw [hxinv, smul_quotientD1D2_mk, ← QuotientGroup.mk_inv]
    apply QuotientGroup.eq.mpr
    apply Subgroup.mem_subgroupOf.mpr
    change (u₂ : freeProPTwo p)⁻¹ *
        (conjD1 p (genX p)⁻¹ ⟨commU p, huD⟩ : freeProPTwo p)⁻¹ ∈ secondDerivedSubgroup p
    have hid : (u₂ : freeProPTwo p)⁻¹ *
        (conjD1 p (genX p)⁻¹ ⟨commU p, huD⟩ : freeProPTwo p)⁻¹ = 1 := by
      have hcj₁ : (conjD1 p (genX p)⁻¹ ⟨commU p, huD⟩ : freeProPTwo p) =
          ((genX p)⁻¹)⁻¹ * commU p * (genX p)⁻¹ := rfl
      have hcj₂ : (u₂ : freeProPTwo p) = ((genX p)⁻¹)⁻¹ * (commU p)⁻¹ * (genX p)⁻¹ := rfl
      rw [hcj₁, hcj₂]
      group
    rw [hid]
    exact (secondDerivedSubgroup p).one_mem
  have hmk : Additive.ofMul (QuotientGroup.mk
      ⟨commElem_conj_inv_x p, commElem_conj_inv_x_mem_derived p⟩ : QuotientD1D2 p) =
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) -
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)⁻¹) • uBar p := by
    rw [hsplit, QuotientGroup.mk_mul, ofMul_mul, sub_smul,
      moduleQuotientD1D2_of_smul, moduleQuotientD1D2_of_smul, sub_eq_add_neg, h1, h2]
  rw [hmk, ← freeCyclicActionEquiv_apply, (freeCyclicActionEquiv p).symm_apply_apply]

private lemma commElem_conj_inv_x_mem_subgroupN (p : ℕ) [Fact p.Prime] :
    commElem_conj_inv_x p ∈ subgroupN p := by
  rw [mem_subgroupN_iff p (commElem_conj_inv_x_mem_derived p), commElem_conj_inv_x_coord]
  rw [map_sub, starInv_of, starInv_of, inv_inv, neg_sub]

private lemma commElem_conj_inv_x_not_mem_secondDerived (p : ℕ) [Fact p.Prime] :
    commElem_conj_inv_x p ∉ secondDerivedSubgroup p := by
  intro hmem
  have hmk0 : Additive.ofMul (QuotientGroup.mk
      ⟨commElem_conj_inv_x p, commElem_conj_inv_x_mem_derived p⟩ : QuotientD1D2 p) = 0 := by
    change Additive.ofMul (QuotientGroup.mk _ : QuotientD1D2 p) =
      Additive.ofMul (1 : QuotientD1D2 p)
    congr 1
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hmem)
  have hr0 : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) -
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)⁻¹ = 0 := by
    rw [← commElem_conj_inv_x_coord p, hmk0, map_zero]
  have hsq : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) ^ 2 - 1 = 0 := by
    have hmul := congrArg (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) * ·) hr0
    rw [mul_sub, ← sq, ← map_mul, mul_inv_cancel, map_one, mul_zero] at hmul
    exact hmul
  let Φ := iwasawaTwoMvPowerSeriesEquiv p
  have hΦ := congrArg Φ hsq
  rw [map_sub, map_pow, map_one, map_zero, xBar_def, iwasawaTwoMvPowerSeriesEquiv_genX] at hΦ
  have hexpand : (1 + MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ^ 2 - 1 =
      MvPowerSeries.C (2 : ℤ_[p]) * MvPowerSeries.X 0 + MvPowerSeries.X 0 ^ 2 := by
    rw [map_ofNat]; ring
  rw [hexpand] at hΦ
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)) hΦ
  have hne : (Finsupp.single (0 : Fin 2) 2) ≠ Finsupp.single 0 1 := by
    intro heq
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
    simp at h0
  rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, zero_add,
    MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- Center of `D/Q`: `Z(D/Q) = D₂/Q` (`main.tex` line 942). -/
theorem center_derived_freeCentreByMetabelianProP_eq (p : ℕ) [Fact p.Prime]
    {d : freeProPTwo p} (hd : d ∈ derivedSubgroup p) :
    (∀ d' ∈ derivedSubgroup p, commElem (qQ p d) (qQ p d') = 1) ↔
      d ∈ secondDerivedSubgroup p := by
  constructor
  · intro hcomm
    have huD : commU p ∈ derivedSubgroup p := commElem_mem_derived p (genY p) (genX p)
    have hC : d ∈ subgroupC p := by
      rw [← centralizer_commU_mod_Q_iff_subgroupC p hd, ← QuotientGroup.eq_one_iff]
      change qQ p (commElem (commU p) d) = 1
      rw [map_commElem, ← commElem_inv_eq, hcomm (commU p) huD, inv_one]
    have hN : d ∈ subgroupN p := by
      rw [← centralizer_mod_Q_iff_subgroupN p (commElem_conj_inv_x_mem_subgroupN p)
        (commElem_conj_inv_x_not_mem_secondDerived p) hd, ← QuotientGroup.eq_one_iff]
      change qQ p (commElem (commElem_conj_inv_x p) d) = 1
      rw [map_commElem, ← commElem_inv_eq,
        hcomm (commElem_conj_inv_x p) (commElem_conj_inv_x_mem_derived p), inv_one]
    rw [← subgroupC_inf_subgroupN p]
    exact ⟨hC, hN⟩
  · intro hd2 d' _
    have hZ : qQ p d ∈ Subgroup.center (FreeCentreByMetabelianProP p) := by
      rw [center_freeCentreByMetabelianProP_eq_qQ]
      exact Subgroup.mem_map_of_mem (qQ p) hd2
    have hcomm := (Subgroup.mem_center_iff.mp hZ) (qQ p d')
    rw [commElem_eq_one_iff]
    exact hcomm.symm

/-- Surjective coordinate map `D/Q ↠ R` sending `v` to `r` with `r • ũ = v D₂`
(`main.tex` lines 884–889). -/
noncomputable def interpCoordMap (p : ℕ) [Fact p.Prime] :
    {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)} →
      IwasawaAlgebraTwo p := fun v ↦
  let d := Classical.choose v.2
  have hd : d ∈ derivedSubgroup p := (Classical.choose_spec v.2).1
  (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩ : QuotientD1D2 p))

theorem interpCoordMap_mk (p : ℕ) [Fact p.Prime] {d : freeProPTwo p}
    (hd : d ∈ derivedSubgroup p) :
    interpCoordMap p ⟨qQ p d, Subgroup.mem_map_of_mem (qQ p) hd⟩ =
      (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩)) := by
  dsimp only [interpCoordMap]
  set d₀ := Classical.choose
    (Subgroup.mem_map_of_mem (qQ p) hd : qQ p d ∈ (derivedSubgroup p).map (qQ p))
  have hd₀ : d₀ ∈ derivedSubgroup p :=
    (Classical.choose_spec (Subgroup.mem_map_of_mem (qQ p) hd :
      qQ p d ∈ (derivedSubgroup p).map (qQ p))).1
  have hqd₀ : qQ p d₀ = qQ p d :=
    (Classical.choose_spec (Subgroup.mem_map_of_mem (qQ p) hd :
      qQ p d ∈ (derivedSubgroup p).map (qQ p))).2
  congr 1; apply congrArg Additive.ofMul; apply QuotientGroup.eq.mpr
  apply Subgroup.mem_subgroupOf.mpr
  have hker : d₀⁻¹ * d ∈ centerByMetabelianKernel p :=
    QuotientGroup.eq.mp hqd₀
  exact centerByMetabelianKernel_le_secondDerivedSubgroup p hker

theorem interpCoordMap_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (interpCoordMap p) := by
  intro r
  obtain ⟨q, hq⟩ := Additive.ofMul.surjective (freeCyclicActionEquiv p r)
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨⟨qQ p d.1, Subgroup.mem_map_of_mem (qQ p) d.2⟩, ?_⟩
  rw [interpCoordMap_mk p d.2, hq, (freeCyclicActionEquiv p).symm_apply_apply]

theorem interpCoordMap_mul (p : ℕ) [Fact p.Prime]
    (v w : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    interpCoordMap p (v * w) = interpCoordMap p v + interpCoordMap p w := by
  obtain ⟨dv, hdv, hqv⟩ := v.2
  obtain ⟨dw, hdw, hqw⟩ := w.2
  have hv_eq : v = ⟨qQ p dv, Subgroup.mem_map_of_mem (qQ p) hdv⟩ := Subtype.ext hqv.symm
  have hw_eq : w = ⟨qQ p dw, Subgroup.mem_map_of_mem (qQ p) hdw⟩ := Subtype.ext hqw.symm
  have hvw_eq : v * w = ⟨qQ p (dv * dw),
      Subgroup.mem_map_of_mem (qQ p) ((derivedSubgroup p).mul_mem hdv hdw)⟩ := by
    ext; simp [hqv, hqw, map_mul]
  rw [hvw_eq, hv_eq, hw_eq, interpCoordMap_mk p hdv, interpCoordMap_mk p hdw,
    interpCoordMap_mk p ((derivedSubgroup p).mul_mem hdv hdw)]
  have hq_mul : (QuotientGroup.mk ⟨dv * dw, (derivedSubgroup p).mul_mem hdv hdw⟩ :
      QuotientD1D2 p) =
      QuotientGroup.mk ⟨dv, hdv⟩ * QuotientGroup.mk ⟨dw, hdw⟩ := rfl
  rw [hq_mul, ofMul_mul, map_add]

private lemma interpCoordMap_one (p : ℕ) [Fact p.Prime] :
    interpCoordMap p 1 = 0 := by
  have h1 : (1 : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) =
      ⟨qQ p 1, Subgroup.mem_map_of_mem (qQ p) (derivedSubgroup p).one_mem⟩ := by
    ext; simp
  rw [h1, interpCoordMap_mk p (derivedSubgroup p).one_mem]
  have hq1 : (QuotientGroup.mk ⟨1, (derivedSubgroup p).one_mem⟩ : QuotientD1D2 p) = 1 := rfl
  rw [hq1, ofMul_one, map_zero]

private lemma interpCoordMap_inv (p : ℕ) [Fact p.Prime]
    (v : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    interpCoordMap p v⁻¹ = -interpCoordMap p v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← interpCoordMap_mul, inv_mul_cancel, interpCoordMap_one]

private lemma interpCoordMap_eq_iff (p : ℕ) [Fact p.Prime]
    (v w : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    interpCoordMap p v = interpCoordMap p w ↔
      v.1⁻¹ * w.1 ∈ Subgroup.center (FreeCentreByMetabelianProP p) := by
  obtain ⟨dv, hdv, hqv⟩ := v.2
  obtain ⟨dw, hdw, hqw⟩ := w.2
  have hv_eq : v = ⟨qQ p dv, Subgroup.mem_map_of_mem (qQ p) hdv⟩ := Subtype.ext hqv.symm
  have hw_eq : w = ⟨qQ p dw, Subgroup.mem_map_of_mem (qQ p) hdw⟩ := Subtype.ext hqw.symm
  rw [center_freeCentreByMetabelianProP_eq_qQ, hv_eq, hw_eq,
    interpCoordMap_mk p hdv, interpCoordMap_mk p hdw]
  dsimp only
  rw [← map_inv, ← map_mul, mem_map_qQ_iff (centerByMetabelianKernel_le_secondDerivedSubgroup p)]
  constructor
  · intro heq
    have hq : (QuotientGroup.mk ⟨dv, hdv⟩ : QuotientD1D2 p) = QuotientGroup.mk ⟨dw, hdw⟩ :=
      Additive.ofMul.injective ((freeCyclicActionEquiv p).symm.injective heq)
    exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
  · intro hd2
    have hq : (QuotientGroup.mk ⟨dv, hdv⟩ : QuotientD1D2 p) = QuotientGroup.mk ⟨dw, hdw⟩ :=
      QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hd2)
    rw [hq]

private lemma conj_mem_derived (p : ℕ) (f : freeProPTwo p) {d : freeProPTwo p}
    (hd : d ∈ derivedSubgroup p) :
    f⁻¹ * d * f ∈ derivedSubgroup p := by
  simpa [mul_assoc] using (instNormal_derivedSubgroup p).conj_mem d hd f⁻¹

private lemma interpCoordMap_commU (p : ℕ) [Fact p.Prime]
    (huD : commU p ∈ derivedSubgroup p := commElem_mem_derived p (genY p) (genX p)) :
    interpCoordMap p ⟨qQ p (commU p), Subgroup.mem_map_of_mem (qQ p) huD⟩ = 1 := by
  rw [interpCoordMap_mk p huD]
  exact (freeCyclicActionEquiv p).injective (by simp [freeCyclicActionEquiv_apply, uBar_def])

private lemma interpCoordMap_conj (p : ℕ) [Fact p.Prime] (f : freeProPTwo p)
    {d : freeProPTwo p} (hd : d ∈ derivedSubgroup p)
    (hconj : f⁻¹ * d * f ∈ derivedSubgroup p := conj_mem_derived p f hd) :
    interpCoordMap p ⟨qQ p (f⁻¹ * d * f), Subgroup.mem_map_of_mem (qQ p) hconj⟩ =
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p) *
        interpCoordMap p ⟨qQ p d, Subgroup.mem_map_of_mem (qQ p) hd⟩ := by
  rw [interpCoordMap_mk p hconj, interpCoordMap_mk p hd]
  apply (freeCyclicActionEquiv p).injective
  rw [(freeCyclicActionEquiv p).apply_symm_apply, freeCyclicActionEquiv_apply, mul_smul,
    ← freeCyclicActionEquiv_apply, (freeCyclicActionEquiv p).apply_symm_apply,
    moduleQuotientD1D2_of_smul]
  apply Additive.toMul.injective
  rw [toMul_ofMul, Additive.toMul_smul, toMul_ofMul, smul_quotientD1D2_mk]; rfl

private lemma mem_Q_iff_augPi_kzTheta_eq_zero (p : ℕ) [Fact p.Prime]
    {m : freeProPTwo p} (hm : m ∈ secondDerivedSubgroup p) :
    m ∈ centerByMetabelianKernel p ↔
      augPi p (kzTheta p (Additive.ofMul (QuotientGroup.mk ⟨m, hm⟩))) = 0 := by
  let m0 : Additive (QuotientD2D3 p) := Additive.ofMul (QuotientGroup.mk ⟨m, hm⟩)
  constructor
  · intro hQ
    apply (augPi_kzTheta_eq_zero_iff p m0).mpr
    rw [centerByMetabelianKernel_eq_commutator] at hQ
    exact commutator_quotientD2D3_eq p m hQ
  · intro h0
    obtain ⟨c₁, c₂, hc⟩ := (augPi_kzTheta_eq_zero_iff p m0).mp h0
    obtain ⟨q₁, hq₁⟩ := Additive.ofMul.surjective c₁
    obtain ⟨z₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨q₂, hq₂⟩ := Additive.ofMul.surjective c₂
    obtain ⟨z₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have heq_mod : (QuotientGroup.mk ⟨m, hm⟩ : QuotientD2D3 p) =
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
    have hdiff : (commElem z₁.1 (genX p) * commElem z₂.1 (genY p))⁻¹ * m ∈
        thirdDerivedSubgroup p := by
      have h := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp heq_mod.symm)
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h
    have hprod : m = (commElem z₁.1 (genX p) * commElem z₂.1 (genY p)) *
        ((commElem z₁.1 (genX p) * commElem z₂.1 (genY p))⁻¹ * m) := by group
    rw [hprod]
    exact (centerByMetabelianKernel p).mul_mem
      ((centerByMetabelianKernel p).mul_mem
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₁.2 (Subgroup.mem_top _)))
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₂.2 (Subgroup.mem_top _))))
      (thirdDerivedSubgroup_le_centerByMetabelianKernel p hdiff)

private lemma commElem_eq_mod_Q_iff (p : ℕ) [Fact p.Prime] {d₁ d₂ d₃ d₄ : freeProPTwo p}
    (hd₁ : d₁ ∈ derivedSubgroup p) (hd₂ : d₂ ∈ derivedSubgroup p)
    (hd₃ : d₃ ∈ derivedSubgroup p) (hd₄ : d₄ ∈ derivedSubgroup p) :
    commElem (qQ p d₁) (qQ p d₂) = commElem (qQ p d₃) (qQ p d₄) ↔
      let r₁ := interpCoordMap p ⟨qQ p d₁, Subgroup.mem_map_of_mem (qQ p) hd₁⟩
      let r₂ := interpCoordMap p ⟨qQ p d₂, Subgroup.mem_map_of_mem (qQ p) hd₂⟩
      let r₃ := interpCoordMap p ⟨qQ p d₃, Subgroup.mem_map_of_mem (qQ p) hd₃⟩
      let r₄ := interpCoordMap p ⟨qQ p d₄, Subgroup.mem_map_of_mem (qQ p) hd₄⟩
      r₁ * starInv p r₂ - r₂ * starInv p r₁ = r₃ * starInv p r₄ - r₄ * starInv p r₃ := by
  let r₁ := interpCoordMap p ⟨qQ p d₁, Subgroup.mem_map_of_mem (qQ p) hd₁⟩
  let r₂ := interpCoordMap p ⟨qQ p d₂, Subgroup.mem_map_of_mem (qQ p) hd₂⟩
  let r₃ := interpCoordMap p ⟨qQ p d₃, Subgroup.mem_map_of_mem (qQ p) hd₃⟩
  let r₄ := interpCoordMap p ⟨qQ p d₄, Subgroup.mem_map_of_mem (qQ p) hd₄⟩
  have hr₁ : Additive.ofMul (QuotientGroup.mk ⟨d₁, hd₁⟩ : QuotientD1D2 p) =
      freeCyclicActionEquiv p r₁ := by
    dsimp only [r₁]; rw [interpCoordMap_mk p hd₁, (freeCyclicActionEquiv p).apply_symm_apply]
  have hr₂ : Additive.ofMul (QuotientGroup.mk ⟨d₂, hd₂⟩ : QuotientD1D2 p) =
      freeCyclicActionEquiv p r₂ := by
    dsimp only [r₂]; rw [interpCoordMap_mk p hd₂, (freeCyclicActionEquiv p).apply_symm_apply]
  have hr₃ : Additive.ofMul (QuotientGroup.mk ⟨d₃, hd₃⟩ : QuotientD1D2 p) =
      freeCyclicActionEquiv p r₃ := by
    dsimp only [r₃]; rw [interpCoordMap_mk p hd₃, (freeCyclicActionEquiv p).apply_symm_apply]
  have hr₄ : Additive.ofMul (QuotientGroup.mk ⟨d₄, hd₄⟩ : QuotientD1D2 p) =
      freeCyclicActionEquiv p r₄ := by
    dsimp only [r₄]; rw [interpCoordMap_mk p hd₄, (freeCyclicActionEquiv p).apply_symm_apply]
  have hc₁₂ : commElem d₁ d₂ ∈ secondDerivedSubgroup p :=
    Subgroup.le_topologicalClosure _ (commElem_mem_commutator hd₁ hd₂)
  have hc₃₄ : commElem d₃ d₄ ∈ secondDerivedSubgroup p :=
    Subgroup.le_topologicalClosure _ (commElem_mem_commutator hd₃ hd₄)
  have hdiff_D2 : (commElem d₁ d₂)⁻¹ * commElem d₃ d₄ ∈ secondDerivedSubgroup p :=
    (secondDerivedSubgroup p).mul_mem ((secondDerivedSubgroup p).inv_mem hc₁₂) hc₃₄
  have hq_iff : commElem (qQ p d₁) (qQ p d₂) = commElem (qQ p d₃) (qQ p d₄) ↔
      (commElem d₁ d₂)⁻¹ * commElem d₃ d₄ ∈ centerByMetabelianKernel p := by
    rw [← map_commElem, ← map_commElem]
    exact QuotientGroup.eq
  rw [hq_iff, mem_Q_iff_augPi_kzTheta_eq_zero p hdiff_D2]
  have hsplit : Additive.ofMul (QuotientGroup.mk
      ⟨(commElem d₁ d₂)⁻¹ * commElem d₃ d₄, hdiff_D2⟩ : QuotientD2D3 p) =
      -commBracket p r₁ r₂ + commBracket p r₃ r₄ := by
    rw [commBracket_eq_of_mk p hr₁ hr₂, commBracket_eq_of_mk p hr₃ hr₄]
    apply Additive.toMul.injective
    simp only [toMul_add, toMul_neg, toMul_ofMul]
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    rfl
  rw [hsplit, map_add, map_neg, map_add, map_neg, augPi_kzTheta_commBracket,
    augPi_kzTheta_commBracket, neg_add_eq_zero]

end CenterAndCoords

/-! ### 2. First-Order Defining Formulas and Semantic Equivalences -/

section InterpretabilityFormulas

attribute [local instance] TauCeti.Group.structureOfGroup

private def substInRel {β : Type*} {l : ℕ} (φ : Language.group.Formula (Fin 2 ⊕ Unit))
    (t : Language.group.Term ((Fin 2 ⊕ β) ⊕ Fin l)) :
    Language.group.BoundedFormula (Fin 2 ⊕ β) l :=
  substParamInBound (φ.relabel (Sum.map Sum.inl id)) t

private lemma realize_substInRel {G : Type*} [Group G] {β : Type*} {l : ℕ}
    (φ : Language.group.Formula (Fin 2 ⊕ Unit))
    (t : Language.group.Term ((Fin 2 ⊕ β) ⊕ Fin l))
    (x y : G) (vs : β → G) (xs : Fin l → G) :
    (let _ := TauCeti.Group.structureOfGroup G
     (substInRel φ t).Realize (Sum.elim ![x, y] vs) xs) ↔
    (let _ := TauCeti.Group.structureOfGroup G
     φ.Realize (Sum.elim ![x, y]
       (fun _ : Unit ↦ t.realize (Sum.elim (Sum.elim ![x, y] vs) xs)))) := by
  rw [substInRel, realize_substParamInBound, Formula.realize_relabel]
  have hcomp :
      Sum.elim (Sum.elim ![x, y] vs)
          (fun _ : Unit ↦ t.realize (Sum.elim (Sum.elim ![x, y] vs) xs)) ∘
        Sum.map Sum.inl id =
        Sum.elim ![x, y] (fun _ : Unit ↦ t.realize (Sum.elim (Sum.elim ![x, y] vs) xs)) := by
    funext s; rcases s with i | u <;> rfl
  rw [hcomp]

/-- Domain formula defining `D/Q = [F/Q, x][F/Q, y]` in `FreeCentreByMetabelianProP p`. -/
def interpDomainFormula : Language.group.Formula (Fin 2 ⊕ Unit) :=
  twoGenCommFormula

theorem interpDomainFormula_def :
    interpDomainFormula = twoGenCommFormula := (rfl)

theorem realize_interpDomainFormula_iff (p : ℕ) [Fact p.Prime]
    (w : FreeCentreByMetabelianProP p) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpDomainFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ w))) ↔
      w ∈ (derivedSubgroup p).map (qQ p) := by
  rw [interpDomainFormula, realize_twoGenCommFormula_iff, twoGenCommSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m₁, _, m₂, _, rfl⟩
    obtain ⟨n₁, rfl⟩ := qQ_surjective p m₁
    obtain ⟨n₂, rfl⟩ := qQ_surjective p m₂
    refine ⟨commElem n₁ (genX p) * commElem n₂ (genY p), ?_, by simp [map_commElem]⟩
    rw [derivedSubgroup_coe_eq_twoGenCommSet]
    exact ⟨n₁, trivial, n₂, trivial, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    rw [derivedSubgroup_coe_eq_twoGenCommSet] at hd
    obtain ⟨n₁, _, n₂, _, rfl⟩ := hd
    exact ⟨qQ p n₁, trivial, qQ p n₂, trivial, by simp [map_commElem]⟩

/-- Equality equivalence relation formula `v⁻¹ * w ∈ Z(F/Q)` (`main.tex` line 888). -/
def interpEqFormula : Language.group.Formula (Fin 2 ⊕ Fin 2) :=
  inCenterBound ((Term.var (Sum.inl (Sum.inr 0)))⁻¹ * Term.var (Sum.inl (Sum.inr 1)))

theorem realize_interpEqFormula_iff (p : ℕ) [Fact p.Prime]
    (v w : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpEqFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] ![v.1, w.1])) ↔
      interpCoordMap p v = interpCoordMap p w := by
  rw [interpEqFormula, Formula.Realize, realize_inCenterBound]
  simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (interpCoordMap_eq_iff p v w).symm

/-- Zero formula `v ∈ Z(F/Q)` defining `0 ∈ R`. -/
def interpZeroFormula : Language.group.Formula (Fin 2 ⊕ Unit) :=
  inCenterBound (Term.var (Sum.inl (Sum.inr ())))

theorem realize_interpZeroFormula_iff (p : ℕ) [Fact p.Prime]
    (v : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpZeroFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ v.1))) ↔
      interpCoordMap p v = 0 := by
  rw [interpZeroFormula, Formula.Realize, realize_inCenterBound]
  simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  have h1 : v.1 ∈ Subgroup.center (FreeCentreByMetabelianProP p) ↔
      v.1⁻¹ * (1 : FreeCentreByMetabelianProP p) ∈
        Subgroup.center (FreeCentreByMetabelianProP p) := by
    rw [mul_one, Subgroup.inv_mem_iff]
  rw [h1, ← interpCoordMap_one p]
  exact (interpCoordMap_eq_iff p v 1).symm

/-- Identity formula `v⁻¹ * [y, x] ∈ Z(F/Q)` defining `1 ∈ R`. -/
def interpOneFormula : Language.group.Formula (Fin 2 ⊕ Unit) :=
  inCenterBound ((Term.var (Sum.inl (Sum.inr ())))⁻¹ *
    gComm (Term.var (Sum.inl (Sum.inl 1))) (Term.var (Sum.inl (Sum.inl 0))))

theorem realize_interpOneFormula_iff (p : ℕ) [Fact p.Prime]
    (v : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpOneFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ v.1))) ↔
      interpCoordMap p v = 1 := by
  rw [interpOneFormula, Formula.Realize, realize_inCenterBound]
  simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv, realize_gComm,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  have huD : commU p ∈ derivedSubgroup p := commElem_mem_derived p (genY p) (genX p)
  have hcomm_eq : (qQ p (genY p))⁻¹ * (qQ p (genX p))⁻¹ * qQ p (genY p) * qQ p (genX p) =
      qQ p (commU p) := by
    rw [commU_def, map_commElem, commElem_def]
  rw [hcomm_eq, ← interpCoordMap_commU p huD]
  exact (interpCoordMap_eq_iff p v ⟨qQ p (commU p), Subgroup.mem_map_of_mem (qQ p) huD⟩).symm

/-- Addition graph formula `z⁻¹ * v * w ∈ Z(F/Q)` (`main.tex` line 895). -/
def interpAddFormula : Language.group.Formula (Fin 2 ⊕ Fin 3) :=
  inCenterBound ((Term.var (Sum.inl (Sum.inr 2)))⁻¹ *
    Term.var (Sum.inl (Sum.inr 0)) * Term.var (Sum.inl (Sum.inr 1)))

theorem realize_interpAddFormula_iff (p : ℕ) [Fact p.Prime]
    (v w z : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpAddFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] ![v.1, w.1, z.1])) ↔
      interpCoordMap p v + interpCoordMap p w = interpCoordMap p z := by
  rw [interpAddFormula, Formula.Realize, realize_inCenterBound]
  simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hinv : z.1⁻¹ * v.1 * w.1 ∈ Subgroup.center (FreeCentreByMetabelianProP p) ↔
      (v * w).1⁻¹ * z.1 ∈ Subgroup.center (FreeCentreByMetabelianProP p) := by
    rw [← Subgroup.inv_mem_iff]
    have heq : (z.1⁻¹ * v.1 * w.1)⁻¹ = (v * w).1⁻¹ * z.1 := by
      change (z.1⁻¹ * v.1 * w.1)⁻¹ = (v.1 * w.1)⁻¹ * z.1
      group
    rw [heq]
  rw [hinv, ← interpCoordMap_eq_iff p (v * w) z, interpCoordMap_mul]

/-- Negation graph formula `v * w ∈ Z(F/Q)` defining `-v = w` in `R`. -/
def interpNegFormula : Language.group.Formula (Fin 2 ⊕ Fin 2) :=
  inCenterBound (Term.var (Sum.inl (Sum.inr 0)) * Term.var (Sum.inl (Sum.inr 1)))

theorem realize_interpNegFormula_iff (p : ℕ) [Fact p.Prime]
    (v w : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpNegFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] ![v.1, w.1])) ↔
      -interpCoordMap p v = interpCoordMap p w := by
  rw [interpNegFormula, Formula.Realize, realize_inCenterBound]
  simp only [TauCeti.Group.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hinv : v.1 * w.1 ∈ Subgroup.center (FreeCentreByMetabelianProP p) ↔
      (v⁻¹).1⁻¹ * w.1 ∈ Subgroup.center (FreeCentreByMetabelianProP p) := by
    change v.1 * w.1 ∈ Subgroup.center (FreeCentreByMetabelianProP p) ↔
      (v.1⁻¹)⁻¹ * w.1 ∈ Subgroup.center (FreeCentreByMetabelianProP p)
    rw [inv_inv]
  rw [hinv, ← interpCoordMap_eq_iff p v⁻¹ w, interpCoordMap_inv]

/-- First-order formula defining `C/Q = C_{D/Q}(uQ)` (`main.tex` line 906). -/
def interpSubgroupCFormula : Language.group.Formula (Fin 2 ⊕ Unit) :=
  interpDomainFormula ⊓
    ((Term.var (Sum.inl (Sum.inr ())) *
        gComm (Term.var (Sum.inl (Sum.inl 1))) (Term.var (Sum.inl (Sum.inl 0)))) ='
      (gComm (Term.var (Sum.inl (Sum.inl 1))) (Term.var (Sum.inl (Sum.inl 0))) *
        Term.var (Sum.inl (Sum.inr ()))))

theorem realize_interpSubgroupCFormula_iff (p : ℕ) [Fact p.Prime]
    (w : FreeCentreByMetabelianProP p) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpSubgroupCFormula.Realize
       (Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ w))) ↔
      w ∈ (subgroupC p).map (qQ p) := by
  rw [interpSubgroupCFormula, Formula.Realize, BoundedFormula.realize_inf]
  have hdom : (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
      interpDomainFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ w))) ↔
      w ∈ (derivedSubgroup p).map (qQ p) :=
    realize_interpDomainFormula_iff p w
  dsimp only [Formula.Realize] at hdom
  rw [hdom]
  simp only [BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, realize_gComm,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcomm_eq : (qQ p (genY p))⁻¹ * (qQ p (genX p))⁻¹ * qQ p (genY p) * qQ p (genX p) =
      qQ p (commU p) := by
    rw [commU_def, map_commElem, commElem_def]
  rw [hcomm_eq]
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hwu⟩
    rw [mem_map_qQ_iff
      ((centerByMetabelianKernel_le_secondDerivedSubgroup p).trans
        (secondDerivedSubgroup_le_subgroupC p))]
    rw [← centralizer_commU_mod_Q_iff_subgroupC p hd, ← QuotientGroup.eq_one_iff]
    change qQ p (commElem (commU p) d) = 1
    rw [map_commElem, commElem_eq_one_iff]
    exact hwu.symm
  · intro hwC
    have hwD : w ∈ (derivedSubgroup p).map (qQ p) :=
      Subgroup.map_mono (subgroupC_le_derivedSubgroup p) hwC
    refine ⟨hwD, ?_⟩
    obtain ⟨d, hd, rfl⟩ := hwD
    have hdC : d ∈ subgroupC p := (mem_map_qQ_iff
      ((centerByMetabelianKernel_le_secondDerivedSubgroup p).trans
        (secondDerivedSubgroup_le_subgroupC p)) d).mp hwC
    have hQ : qQ p (commElem (commU p) d) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((centralizer_commU_mod_Q_iff_subgroupC p hd).mpr hdC)
    rw [map_commElem, commElem_eq_one_iff] at hQ
    exact hQ.symm

/-- First-order formula defining `N/Q = C_{D/Q}(u^x * (u⁻¹)^{x⁻¹})` (`main.tex` line 907). -/
def interpSubgroupNFormula : Language.group.Formula (Fin 2 ⊕ Unit) :=
  let uTerm : Language.group.Term ((Fin 2 ⊕ Unit) ⊕ Fin 0) :=
    gComm (Term.var (Sum.inl (Sum.inl 1))) (Term.var (Sum.inl (Sum.inl 0)))
  let uNegTerm : Language.group.Term ((Fin 2 ⊕ Unit) ⊕ Fin 0) :=
    gConj uTerm (Term.var (Sum.inl (Sum.inl 0))) *
      gConj uTerm⁻¹ (Term.var (Sum.inl (Sum.inl 0)))⁻¹
  interpDomainFormula ⊓
    ((Term.var (Sum.inl (Sum.inr ())) * uNegTerm) ='
      (uNegTerm * Term.var (Sum.inl (Sum.inr ()))))

theorem realize_interpSubgroupNFormula_iff (p : ℕ) [Fact p.Prime]
    (w : FreeCentreByMetabelianProP p) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpSubgroupNFormula.Realize
       (Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ w))) ↔
      w ∈ (subgroupN p).map (qQ p) := by
  rw [interpSubgroupNFormula, Formula.Realize, BoundedFormula.realize_inf]
  have hdom : (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
      interpDomainFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ w))) ↔
      w ∈ (derivedSubgroup p).map (qQ p) :=
    realize_interpDomainFormula_iff p w
  dsimp only [Formula.Realize] at hdom
  rw [hdom]
  simp only [BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, realize_gConj,
    TauCeti.Group.realize_inv, realize_gComm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, inv_inv]
  have huNeg_eq :
      (qQ p (genX p))⁻¹ *
          ((qQ p (genY p))⁻¹ * (qQ p (genX p))⁻¹ * qQ p (genY p) * qQ p (genX p)) *
          qQ p (genX p) *
        (qQ p (genX p) *
          ((qQ p (genY p))⁻¹ * (qQ p (genX p))⁻¹ * qQ p (genY p) * qQ p (genX p))⁻¹ *
          (qQ p (genX p))⁻¹) =
        qQ p (commElem_conj_inv_x p) := by
    simp only [commElem_conj_inv_x, commU_def, commElem_def, map_mul, map_inv]
  rw [huNeg_eq]
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hwu⟩
    rw [mem_map_qQ_iff
      ((centerByMetabelianKernel_le_secondDerivedSubgroup p).trans
        (secondDerivedSubgroup_le_subgroupN p))]
    rw [← centralizer_mod_Q_iff_subgroupN p (commElem_conj_inv_x_mem_subgroupN p)
      (commElem_conj_inv_x_not_mem_secondDerived p) hd, ← QuotientGroup.eq_one_iff]
    change qQ p (commElem (commElem_conj_inv_x p) d) = 1
    rw [map_commElem, commElem_eq_one_iff]
    exact hwu.symm
  · intro hwN
    have hwD : w ∈ (derivedSubgroup p).map (qQ p) :=
      Subgroup.map_mono (subgroupN_le_derivedSubgroup p) hwN
    refine ⟨hwD, ?_⟩
    obtain ⟨d, hd, rfl⟩ := hwD
    have hdN : d ∈ subgroupN p := (mem_map_qQ_iff
      ((centerByMetabelianKernel_le_secondDerivedSubgroup p).trans
        (secondDerivedSubgroup_le_subgroupN p)) d).mp hwN
    have hQ : qQ p (commElem (commElem_conj_inv_x p) d) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((centralizer_mod_Q_iff_subgroupN p
        (commElem_conj_inv_x_mem_subgroupN p)
        (commElem_conj_inv_x_not_mem_secondDerived p) hd).mpr hdN)
    rw [map_commElem, commElem_eq_one_iff] at hQ
    exact hQ.symm

/-- Graph formula for the involution `w = z*` (`(w * z ∈ C) ∧ (w * z⁻¹ ∈ N)`,
`main.tex` line 910). -/
def interpStarFormula : Language.group.Formula (Fin 2 ⊕ Fin 2) :=
  substInRel interpSubgroupCFormula
      (Term.var (Sum.inl (Sum.inr 0)) * Term.var (Sum.inl (Sum.inr 1))) ⊓
    substInRel interpSubgroupNFormula
      (Term.var (Sum.inl (Sum.inr 0)) * (Term.var (Sum.inl (Sum.inr 1)))⁻¹)

theorem realize_interpStarFormula_iff (p : ℕ) [Fact p.Prime]
    (w z : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpStarFormula.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] ![w.1, z.1])) ↔
      interpCoordMap p w = starInv p (interpCoordMap p z) := by
  rw [interpStarFormula, Formula.Realize, BoundedFormula.realize_inf,
    realize_substInRel, realize_substInRel]
  have hC := realize_interpSubgroupCFormula_iff p (w.1 * z.1)
  have hN := realize_interpSubgroupNFormula_iff p (w.1 * z.1⁻¹)
  simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hC, hN]
  obtain ⟨dw, hdw, hqw⟩ := w.2
  obtain ⟨dz, hdz, hqz⟩ := z.2
  have hw_eq : w = ⟨qQ p dw, Subgroup.mem_map_of_mem (qQ p) hdw⟩ := Subtype.ext hqw.symm
  have hz_eq : z = ⟨qQ p dz, Subgroup.mem_map_of_mem (qQ p) hdz⟩ := Subtype.ext hqz.symm
  rw [hw_eq, hz_eq, interpCoordMap_mk p hdw, interpCoordMap_mk p hdz]
  dsimp only
  have hmulC : qQ p dw * qQ p dz ∈ (subgroupC p).map (qQ p) ↔
      dw * dz ∈ subgroupC p := by
    rw [← map_mul, mem_map_qQ_iff
      ((centerByMetabelianKernel_le_secondDerivedSubgroup p).trans
        (secondDerivedSubgroup_le_subgroupC p))]
  have hmulN : qQ p dw * (qQ p dz)⁻¹ ∈ (subgroupN p).map (qQ p) ↔
      dw * dz⁻¹ ∈ subgroupN p := by
    rw [← map_inv, ← map_mul, mem_map_qQ_iff
      ((centerByMetabelianKernel_le_secondDerivedSubgroup p).trans
        (secondDerivedSubgroup_le_subgroupN p))]
  rw [hmulC, hmulN,
    mem_subgroupC_iff p ((derivedSubgroup p).mul_mem hdw hdz),
    mem_subgroupN_iff p ((derivedSubgroup p).mul_mem hdw ((derivedSubgroup p).inv_mem hdz))]
  let rw_coord := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨dw, hdw⟩))
  let rz_coord := (freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk ⟨dz, hdz⟩))
  have hplus : (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨dw * dz, (derivedSubgroup p).mul_mem hdw hdz⟩)) =
      rw_coord + rz_coord := by
    have hq : (QuotientGroup.mk ⟨dw * dz, (derivedSubgroup p).mul_mem hdw hdz⟩ :
        QuotientD1D2 p) =
        QuotientGroup.mk ⟨dw, hdw⟩ * QuotientGroup.mk ⟨dz, hdz⟩ := rfl
    rw [hq, ofMul_mul, map_add]
  have hminus : (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk
        ⟨dw * dz⁻¹, (derivedSubgroup p).mul_mem hdw ((derivedSubgroup p).inv_mem hdz)⟩)) =
      rw_coord - rz_coord := by
    have hq : (QuotientGroup.mk ⟨dw * dz⁻¹,
          (derivedSubgroup p).mul_mem hdw ((derivedSubgroup p).inv_mem hdz)⟩ : QuotientD1D2 p) =
        QuotientGroup.mk ⟨dw, hdw⟩ * (QuotientGroup.mk ⟨dz, hdz⟩)⁻¹ := rfl
    rw [hq, ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg]
  rw [hplus, hminus]
  change (starInv p (rw_coord + rz_coord) = rw_coord + rz_coord ∧
      starInv p (rw_coord - rz_coord) = -(rw_coord - rz_coord)) ↔
    rw_coord = starInv p rz_coord
  constructor
  · rintro ⟨h1, h2⟩
    rw [map_add] at h1
    rw [map_sub, neg_sub] at h2
    have hsub : (2 : ℤ_[p]) • (rw_coord - starInv p rz_coord) = 0 := by
      have hdiff := congrArg₂ (· - ·) h1 h2
      have halg : (starInv p rw_coord + starInv p rz_coord) -
            (starInv p rw_coord - starInv p rz_coord) =
          (2 : ℤ_[p]) • starInv p rz_coord := by
        rw [two_smul]; abel
      have hrhs : (rw_coord + rz_coord) - (rz_coord - rw_coord) =
          (2 : ℤ_[p]) • rw_coord := by
        rw [two_smul]; abel
      rw [halg, hrhs] at hdiff
      rw [smul_sub, hdiff, sub_self]
    have h0 : rw_coord - starInv p rz_coord = 0 :=
      (smul_eq_zero.mp hsub).resolve_left (by norm_num)
    exact sub_eq_zero.mp h0
  · intro h
    rw [h]
    refine ⟨?_, ?_⟩
    · rw [map_add, starInv_involutive, add_comm]
    · rw [map_sub, starInv_involutive, neg_sub]

/-- Twisted multiplication formula `∀ g, [v, w^g] = [z, u^g]` defining `v * w* = z`
(`main.tex` line 919). -/
def interpTwistedMulFormula : Language.group.Formula (Fin 2 ⊕ Fin 3) :=
  BoundedFormula.all
    (gComm (Term.var (Sum.inl (Sum.inr 0)))
        (gConj (Term.var (Sum.inl (Sum.inr 1))) (bVar 0)) ='
      gComm (Term.var (Sum.inl (Sum.inr 2)))
        (gConj (gComm (Term.var (Sum.inl (Sum.inl 1))) (Term.var (Sum.inl (Sum.inl 0))))
          (bVar 0)))

theorem realize_interpTwistedMulFormula_iff (p : ℕ) [Fact p.Prime]
    (v w z : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpTwistedMulFormula.Realize
       (Sum.elim ![qQ p (genX p), qQ p (genY p)] ![v.1, w.1, z.1])) ↔
      interpCoordMap p v * starInv p (interpCoordMap p w) = interpCoordMap p z := by
  rw [interpTwistedMulFormula, Formula.Realize, BoundedFormula.realize_all]
  simp only [BoundedFormula.realize_bdEqual, realize_gComm, realize_gConj,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hu_eq : (qQ p (genY p))⁻¹ * (qQ p (genX p))⁻¹ * qQ p (genY p) * qQ p (genX p) =
      qQ p (commU p) := by
    rw [commU_def, map_commElem, commElem_def]
  rw [hu_eq]
  change (∀ g : FreeCentreByMetabelianProP p,
      commElem v.1 (g⁻¹ * w.1 * g) = commElem z.1 (g⁻¹ * qQ p (commU p) * g)) ↔ _
  obtain ⟨dv, hdv, hqv⟩ := v.2
  obtain ⟨dw, hdw, hqw⟩ := w.2
  obtain ⟨dz, hdz, hqz⟩ := z.2
  have hv_eq : v = ⟨qQ p dv, Subgroup.mem_map_of_mem (qQ p) hdv⟩ := Subtype.ext hqv.symm
  have hw_eq : w = ⟨qQ p dw, Subgroup.mem_map_of_mem (qQ p) hdw⟩ := Subtype.ext hqw.symm
  have huD : commU p ∈ derivedSubgroup p := commElem_mem_derived p (genY p) (genX p)
  have hfwd : ∀ (z' : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}),
      interpCoordMap p v * starInv p (interpCoordMap p w) = interpCoordMap p z' →
      ∀ g : FreeCentreByMetabelianProP p,
        commElem v.1 (g⁻¹ * w.1 * g) = commElem z'.1 (g⁻¹ * qQ p (commU p) * g) := by
    rintro z' hrel g
    obtain ⟨f, rfl⟩ := qQ_surjective p g
    obtain ⟨dz', hdz', hqz'⟩ := z'.2
    have hz'_eq : z' = ⟨qQ p dz', Subgroup.mem_map_of_mem (qQ p) hdz'⟩ := Subtype.ext hqz'.symm
    have hw_conj : f⁻¹ * dw * f ∈ derivedSubgroup p := conj_mem_derived p f hdw
    have hu_conj : f⁻¹ * commU p * f ∈ derivedSubgroup p := conj_mem_derived p f huD
    rw [← hqv, ← hqw, ← hqz', ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      commElem_eq_mod_Q_iff p hdv hw_conj hdz' hu_conj]
    have hrv : interpCoordMap p ⟨qQ p dv, Subgroup.mem_map_of_mem (qQ p) hdv⟩ =
        interpCoordMap p v := by rw [← hv_eq]
    have hrw_conj : interpCoordMap p ⟨qQ p (f⁻¹ * dw * f), Subgroup.mem_map_of_mem (qQ p) hw_conj⟩ =
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p) *
          interpCoordMap p w := by
      rw [interpCoordMap_conj p f hdw hw_conj, ← hw_eq]
    have hrz' : interpCoordMap p ⟨qQ p dz', Subgroup.mem_map_of_mem (qQ p) hdz'⟩ =
        interpCoordMap p z' := by rw [← hz'_eq]
    have hru_conj : interpCoordMap p
        ⟨qQ p (f⁻¹ * commU p * f), Subgroup.mem_map_of_mem (qQ p) hu_conj⟩ =
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p) := by
      rw [interpCoordMap_conj p f huD hu_conj, interpCoordMap_commU p huD, mul_one]
    dsimp only
    rw [hrv, hrw_conj, hrz', hru_conj, ← hrel]
    rw [map_mul (starInv p), map_mul (starInv p), starInv_involutive]
    apply (iwasawaTwoMvPowerSeriesEquiv p).injective
    simp only [map_sub, map_mul]
    ring
  constructor
  · intro hall
    obtain ⟨z', hz'⟩ :=
      interpCoordMap_surjective p (interpCoordMap p v * starInv p (interpCoordMap p w))
    have hall' := hfwd z' hz'.symm
    have heq_comm : ∀ g : FreeCentreByMetabelianProP p,
        commElem (z'.1⁻¹ * z.1) (g⁻¹ * qQ p (commU p) * g) = 1 := by
      intro g
      have hzz' : commElem z'.1 (g⁻¹ * qQ p (commU p) * g) =
          commElem z.1 (g⁻¹ * qQ p (commU p) * g) :=
        (hall' g).symm.trans (hall g)
      have hz'_cent : commElem z'.1 (g⁻¹ * qQ p (commU p) * g) ∈
          Subgroup.center (FreeCentreByMetabelianProP p) := by
        rw [center_freeCentreByMetabelianProP_eq_qQ]
        obtain ⟨f, rfl⟩ := qQ_surjective p g
        have hu_conj : f⁻¹ * commU p * f ∈ derivedSubgroup p := conj_mem_derived p f huD
        obtain ⟨dz', hdz', hqz'⟩ := z'.2
        rw [← hqz', ← map_inv, ← map_mul, ← map_mul, ← map_commElem]
        exact Subgroup.mem_map_of_mem (qQ p)
          (Subgroup.le_topologicalClosure _ (commElem_mem_commutator hdz' hu_conj))
      have hcomm_z : (z'.1⁻¹ * z.1) * commElem z'.1 (g⁻¹ * qQ p (commU p) * g) =
          commElem z'.1 (g⁻¹ * qQ p (commU p) * g) * (z'.1⁻¹ * z.1) :=
        (Subgroup.mem_center_iff.mp hz'_cent) (z'.1⁻¹ * z.1)
      have hsplit : commElem (z'.1 * (z'.1⁻¹ * z.1)) (g⁻¹ * qQ p (commU p) * g) =
          (z'.1⁻¹ * z.1)⁻¹ * commElem z'.1 (g⁻¹ * qQ p (commU p) * g) * (z'.1⁻¹ * z.1) *
            commElem (z'.1⁻¹ * z.1) (g⁻¹ * qQ p (commU p) * g) := by
        simp only [commElem_def]; group
      have hmul_z : z'.1 * (z'.1⁻¹ * z.1) = z.1 := by group
      rw [hmul_z, mul_assoc ((z'.1⁻¹ * z.1)⁻¹), ← hcomm_z, ← mul_assoc,
        inv_mul_cancel, one_mul, hzz'] at hsplit
      exact mul_left_cancel (a := commElem z.1 (g⁻¹ * qQ p (commU p) * g))
        (by rw [mul_one]; exact hsplit.symm)
    obtain ⟨dc, hdc, hqdc⟩ := ((derivedSubgroup p).map (qQ p)).inv_mem z'.2 |> fun hinv ↦
      ((derivedSubgroup p).map (qQ p)).mul_mem hinv z.2
    have _ : IsClosed (centerByMetabelianKernel p : Set (freeProPTwo p)) :=
      isClosed_centerByMetabelianKernel p
    let _ : T2Space (FreeCentreByMetabelianProP p) := inferInstance
    let H : Subgroup (freeProPTwo p) :=
      { carrier := {h | commElem (qQ p dc) (qQ p h) = 1}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          have ha' : commElem (qQ p dc) (qQ p a) = 1 := ha
          have hb' : commElem (qQ p dc) (qQ p b) = 1 := hb
          change commElem (qQ p dc) (qQ p (a * b)) = 1
          rw [map_mul, commElem_mul_right, ha', hb', commElem_one_left, mul_one, mul_one]
        inv_mem' := fun {a} ha ↦ by
          have ha' : commElem (qQ p dc) (qQ p a) = 1 := ha
          change commElem (qQ p dc) (qQ p a⁻¹) = 1
          rw [map_inv, commElem_inv_right, ha', inv_one, commElem_one_left, mul_one] }
    have hH_closed : IsClosed (H : Set (freeProPTwo p)) := by
      have heq : (H : Set (freeProPTwo p)) =
          (fun h : freeProPTwo p ↦ commElem (qQ p dc) (qQ p h)) ⁻¹' {1} := by
        ext h; rfl
      rw [heq]
      refine isClosed_singleton.preimage ?_
      simp only [commElem_def]
      exact (((continuous_const.mul (continuous_qQ p).inv).mul continuous_const).mul
        (continuous_qQ p))
    have hnorm_le : Subgroup.normalClosure ({commU p} : Set (freeProPTwo p)) ≤ H := by
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro _ hx
      obtain ⟨_, rfl, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨f, rfl⟩ := isConj_iff.mp hconj
      change commElem (qQ p dc) (qQ p (f * commU p * f⁻¹)) = 1
      have hf_eq := heq_comm (qQ p f⁻¹)
      rw [map_inv, inv_inv, ← hqdc, ← map_inv, ← map_mul, ← map_mul] at hf_eq
      exact hf_eq
    have hD_le : derivedSubgroup p ≤ H := by
      rw [derivedSubgroup_eq_topologicalClosure_normalClosure_commU p]
      exact Subgroup.topologicalClosure_minimal _ hnorm_le hH_closed
    have hdc_D2 : dc ∈ secondDerivedSubgroup p :=
      (center_derived_freeCentreByMetabelianProP_eq p hdc).mp fun d' hd' ↦ hD_le hd'
    have hz'_eq_z : interpCoordMap p z' = interpCoordMap p z := by
      rw [interpCoordMap_eq_iff, center_freeCentreByMetabelianProP_eq_qQ, ← hqdc]
      exact Subgroup.mem_map_of_mem (qQ p) hdc_D2
    exact hz'.symm.trans hz'_eq_z
  · intro hrel
    exact hfwd z hrel

/-- Multiplication graph formula
`∃ w', w' ∈ D/Q ∧ interpStarFormula(w, w') ∧ interpTwistedMulFormula(v, w', z)`
(`main.tex` line 916). -/
def interpMulFormula : Language.group.Formula (Fin 2 ⊕ Fin 3) :=
  let starRel : (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 3) ⊕ Unit
    | .inl i => .inl (.inl i)
    | .inr 0 => .inl (.inr 1)
    | .inr 1 => .inr ()
  let twRel : (Fin 2 ⊕ Fin 3) → (Fin 2 ⊕ Fin 3) ⊕ Unit
    | .inl i => .inl (.inl i)
    | .inr 0 => .inl (.inr 0)
    | .inr 1 => .inr ()
    | .inr 2 => .inl (.inr 2)
  BoundedFormula.ex
    (substInRel interpDomainFormula (bVar 0) ⊓
      substParamInBound (interpStarFormula.relabel starRel) (bVar 0) ⊓
      substParamInBound (interpTwistedMulFormula.relabel twRel) (bVar 0))

theorem realize_interpMulFormula_iff (p : ℕ) [Fact p.Prime]
    (v w z : {v : FreeCentreByMetabelianProP p // v ∈ (derivedSubgroup p).map (qQ p)}) :
    (let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
     interpMulFormula.Realize
       (Sum.elim ![qQ p (genX p), qQ p (genY p)] ![v.1, w.1, z.1])) ↔
      interpCoordMap p v * interpCoordMap p w = interpCoordMap p z := by
  rw [interpMulFormula, Formula.Realize, BoundedFormula.realize_ex]
  have hbVar : (bVar (α := Fin 2 ⊕ Fin 3) (0 : Fin 1)) = Term.var (Sum.inr 0) := rfl
  have hstar_comp (w' : FreeCentreByMetabelianProP p) :
      Sum.elim (Sum.elim ![qQ p (genX p), qQ p (genY p)] ![v.1, w.1, z.1])
          (fun _ : Unit ↦ w') ∘
        (fun s : Fin 2 ⊕ Fin 2 ↦ match s with
          | .inl i => Sum.inl (Sum.inl i)
          | .inr 0 => Sum.inl (Sum.inr 1)
          | .inr 1 => Sum.inr ()) =
        Sum.elim ![qQ p (genX p), qQ p (genY p)] ![w.1, w'] := by
    funext s
    rcases s with i | j
    · rfl
    · fin_cases j <;> rfl
  have htw_comp (w' : FreeCentreByMetabelianProP p) :
      Sum.elim (Sum.elim ![qQ p (genX p), qQ p (genY p)] ![v.1, w.1, z.1])
          (fun _ : Unit ↦ w') ∘
        (fun s : Fin 2 ⊕ Fin 3 ↦ match s with
          | .inl i => Sum.inl (Sum.inl i)
          | .inr 0 => Sum.inl (Sum.inr 0)
          | .inr 1 => Sum.inr ()
          | .inr 2 => Sum.inl (Sum.inr 2)) =
        Sum.elim ![qQ p (genX p), qQ p (genY p)] ![v.1, w', z.1] := by
    funext s
    rcases s with i | j
    · rfl
    · fin_cases j <;> rfl
  constructor
  · rintro ⟨w', hw'⟩
    have hdom := realize_interpDomainFormula_iff p w'
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_substInRel,
      realize_substParamInBound, realize_substParamInBound, Formula.realize_relabel,
      Formula.realize_relabel] at hw'
    simp only [hbVar, Term.realize_var, Sum.elim_inr, Fin.snoc_zero] at hw'
    rw [hdom, hstar_comp w', htw_comp w'] at hw'
    rcases hw' with ⟨⟨hw'D, hstar⟩, htw⟩
    let w'sub : {x : FreeCentreByMetabelianProP p // x ∈ (derivedSubgroup p).map (qQ p)} :=
      ⟨w', hw'D⟩
    have hstar' := (realize_interpStarFormula_iff p w w'sub).mp hstar
    have htw' := (realize_interpTwistedMulFormula_iff p v w'sub z).mp htw
    rw [← hstar'] at htw'
    exact htw'
  · intro hmul
    obtain ⟨w'sub, hw'sub⟩ := interpCoordMap_surjective p (starInv p (interpCoordMap p w))
    refine ⟨w'sub.1, ?_⟩
    have hdom := realize_interpDomainFormula_iff p w'sub.1
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_substInRel,
      realize_substParamInBound, realize_substParamInBound, Formula.realize_relabel,
      Formula.realize_relabel]
    simp only [hbVar, Term.realize_var, Sum.elim_inr, Fin.snoc_zero]
    rw [hdom, hstar_comp w'sub.1, htw_comp w'sub.1]
    refine ⟨⟨w'sub.2, (realize_interpStarFormula_iff p w w'sub).mpr ?_⟩,
      (realize_interpTwistedMulFormula_iff p v w'sub z).mpr ?_⟩
    · rw [hw'sub, starInv_involutive]
    · rw [hw'sub, starInv_involutive]; exact hmul

end InterpretabilityFormulas

/-! ### 3. Language of Rings with Involution and Parameterized Interpretation of $(R, \ast)$ -/

section RingWithStarLanguage

/-- Unary function symbol for the involution `*` of a ring with involution. -/
inductive starFunc : ℕ → Type
  | star : starFunc 1
  deriving DecidableEq

/-- First-order language with a single unary involution symbol `*`. -/
@[expose] def starLanguage : Language.{0, 0} where
  Functions := starFunc
  Relations := fun _ ↦ Empty

/-- `starLanguage` has no relation symbols. -/
scoped instance instIsAlgebraic_starLanguage : starLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical first-order language of rings with involution: `Language.ring.sum starLanguage`. -/
@[expose] def ringWithStarLanguage : Language.{0, 0} :=
  Language.ring.sum starLanguage

/-- Interpret `starLanguage` using `[Star R]`. -/
@[instance_reducible]
def starLanguageStructureOfStar (R : Type*) [Star R] : starLanguage.Structure R where
  funMap {n} f := by
    cases f with
    | star => exact fun xs ↦ star (xs 0)
  RelMap r := nomatch r

/-- Interpret `ringWithStarLanguage` using `[Add R] [Mul R] [Neg R] [One R] [Zero R] [Star R]`. -/
@[instance_reducible]
def ringWithStarStructureOfStarRing (R : Type*) [Add R] [Mul R] [Neg R] [One R] [Zero R]
    [Star R] : ringWithStarLanguage.Structure R :=
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  let _ := starLanguageStructureOfStar R
  Language.sumStructure Language.ring starLanguage R

section RingWithStarSimp

variable {R : Type*} [Add R] [Mul R] [Neg R] [One R] [Zero R] [Star R]

attribute [local instance] ringWithStarStructureOfStarRing

/-- Addition symbol in `ringWithStarLanguage` acts as `+`. -/
@[simp] theorem ringWithStar_funMap_add (xs : Fin 2 → R) :
    Structure.funMap (L := ringWithStarLanguage) (Sum.inl FirstOrder.Ring.addFunc) xs =
      xs 0 + xs 1 := by rfl

/-- Multiplication symbol in `ringWithStarLanguage` acts as `*`. -/
@[simp] theorem ringWithStar_funMap_mul (xs : Fin 2 → R) :
    Structure.funMap (L := ringWithStarLanguage) (Sum.inl FirstOrder.Ring.mulFunc) xs =
      xs 0 * xs 1 := by rfl

/-- Negation symbol in `ringWithStarLanguage` acts as `-`. -/
@[simp] theorem ringWithStar_funMap_neg (xs : Fin 1 → R) :
    Structure.funMap (L := ringWithStarLanguage) (Sum.inl FirstOrder.Ring.negFunc) xs =
      -xs 0 := by rfl

/-- Zero constant symbol in `ringWithStarLanguage` acts as `0`. -/
@[simp] theorem ringWithStar_funMap_zero (xs : Fin 0 → R) :
    Structure.funMap (L := ringWithStarLanguage) (Sum.inl FirstOrder.Ring.zeroFunc) xs =
      (0 : R) := by rfl

/-- Unit constant symbol in `ringWithStarLanguage` acts as `1`. -/
@[simp] theorem ringWithStar_funMap_one (xs : Fin 0 → R) :
    Structure.funMap (L := ringWithStarLanguage) (Sum.inl FirstOrder.Ring.oneFunc) xs =
      (1 : R) := by rfl

/-- Involution symbol in `ringWithStarLanguage` acts as `star`. -/
@[simp] theorem ringWithStar_funMap_star (xs : Fin 1 → R) :
    Structure.funMap (L := ringWithStarLanguage) (Sum.inr starFunc.star) xs =
      star (xs 0) := by rfl

end RingWithStarSimp

/-- Canonical `StarRing` instance on `IwasawaAlgebraTwo p` given by `starInv p`. -/
@[instance_reducible]
noncomputable def starRingIwasawaAlgebraTwo (p : ℕ) [Fact p.Prime] :
    StarRing (IwasawaAlgebraTwo p) where
  star := starInv p
  star_involutive := starInv_involutive p
  star_mul r s := by
    rw [map_mul]
    exact (iwasawaTwoMvPowerSeriesEquiv p).injective (by rw [map_mul, map_mul, mul_comm])
  star_add r s := map_add (starInv p) r s

/-- Under `starRingIwasawaAlgebraTwo p`, `star r` equals `starInv p r`. -/
theorem starRingIwasawaAlgebraTwo_star (p : ℕ) [Fact p.Prime] (r : IwasawaAlgebraTwo p) :
    let _ := starRingIwasawaAlgebraTwo p
    star r = starInv p r := by rfl

end RingWithStarLanguage

section BundledInterpretation

attribute [local instance] TauCeti.Group.structureOfGroup
attribute [local instance] starRingIwasawaAlgebraTwo ringWithStarStructureOfStarRing

/-- Two-element parameter set `{xQ, yQ} ⊆ F/Q` used to interpret `(R, *)` in `F/Q`. -/
noncomputable def interpParams (p : ℕ) : Set (FreeCentreByMetabelianProP p) :=
  {qQ p (genX p), qQ p (genY p)}

private noncomputable def interpParamPair (p : ℕ) : Fin 2 → interpParams p
  | 0 => ⟨qQ p (genX p), Set.mem_insert _ _⟩
  | 1 => ⟨qQ p (genY p), Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩

private noncomputable def withPairParams (p : ℕ) {β : Type*}
    (φ : Language.group.Formula (Fin 2 ⊕ β)) :
    Language.group[[interpParams p]].Formula β :=
  BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.map (interpParamPair p) id))

private lemma realize_withPairParams (p : ℕ) {β : Type*}
    (φ : Language.group.Formula (Fin 2 ⊕ β)) (v : β → FreeCentreByMetabelianProP p) :
    (withPairParams p φ).Realize v ↔
      φ.Realize (Sum.elim ![qQ p (genX p), qQ p (genY p)] v) := by
  rw [withPairParams, Formula.Realize,
    ← BoundedFormula.realize_constantsVarsEquiv (L := Language.group)
      (α := interpParams p) (φ := BoundedFormula.constantsVarsEquiv.symm _),
    Equiv.apply_symm_apply]
  change (φ.relabel (Sum.map (interpParamPair p) id)).Realize
      (Sum.elim (fun a : interpParams p ↦
        (Language.group.con a : FreeCentreByMetabelianProP p)) v) ↔ _
  rw [Formula.realize_relabel]
  have hcomp : Sum.elim (fun a : interpParams p ↦
        (Language.group.con a : FreeCentreByMetabelianProP p)) v ∘
      Sum.map (interpParamPair p) id =
      Sum.elim ![qQ p (genX p), qQ p (genY p)] v := by
    funext s
    rcases s with i | b
    · fin_cases i <;> rfl
    · rfl
  rw [hcomp]

/-- Parameterized domain formula in `Language.group[[interpParams p]]` defining `D/Q ⊆ F/Q`. -/
noncomputable def iwasawaDomainFormula (p : ℕ) :
    Language.group[[interpParams p]].Formula (Fin 1) :=
  withPairParams p (interpDomainFormula.relabel (Sum.map id (fun _ ↦ (0 : Fin 1))))

/-- Realization of `iwasawaDomainFormula p` characterizes membership in `D/Q ⊆ F/Q`. -/
theorem realize_iwasawaDomainFormula_iff (p : ℕ) [Fact p.Prime]
    (x : Fin 1 → FreeCentreByMetabelianProP p) :
    (iwasawaDomainFormula p).Realize x ↔ x 0 ∈ (derivedSubgroup p).map (qQ p) := by
  rw [iwasawaDomainFormula, realize_withPairParams, Formula.realize_relabel]
  have hcomp : Sum.elim ![qQ p (genX p), qQ p (genY p)] x ∘
        Sum.map id (fun _ : Unit ↦ (0 : Fin 1)) =
      Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ x 0) := by
    funext s; rcases s with i | _ <;> rfl
  rw [hcomp]
  exact realize_interpDomainFormula_iff p (x 0)

/-- Coordinate surjection from the `iwasawaDomainFormula`-definable subset of `F/Q` onto `R`. -/
noncomputable def iwasawaCoord (p : ℕ) [Fact p.Prime] :
    {x : Fin 1 → FreeCentreByMetabelianProP p // (iwasawaDomainFormula p).Realize x} →
      IwasawaAlgebraTwo p := fun x ↦
  interpCoordMap p ⟨x.1 0, (realize_iwasawaDomainFormula_iff p x.1).mp x.2⟩

/-- `iwasawaCoord p` is surjective onto `IwasawaAlgebraTwo p`. -/
theorem iwasawaCoord_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (iwasawaCoord p) := by
  intro r
  obtain ⟨v, hv⟩ := interpCoordMap_surjective p r
  refine ⟨⟨fun _ ↦ v.1, (realize_iwasawaDomainFormula_iff p _).mpr v.2⟩, ?_⟩
  simpa only [iwasawaCoord] using hv

/-- Parameterized equivalence formula in `Language.group[[interpParams p]]` defining
`v⁻¹ * w ∈ Z(F/Q)`. -/
noncomputable def iwasawaEquivFormula (p : ℕ) :
    Language.group[[interpParams p]].Formula (Fin 1 ⊕ Fin 1) :=
  withPairParams p (interpEqFormula.relabel (Sum.map id ![Sum.inl 0, Sum.inr 0]))

/-- Realization of `iwasawaEquivFormula p` characterizes equality of `iwasawaCoord p` images. -/
theorem realize_iwasawaEquivFormula_iff (p : ℕ) [Fact p.Prime]
    (x y : {x : Fin 1 → FreeCentreByMetabelianProP p // (iwasawaDomainFormula p).Realize x}) :
    (iwasawaEquivFormula p).Realize (Sum.elim x.1 y.1) ↔
      iwasawaCoord p x = iwasawaCoord p y := by
  rw [iwasawaEquivFormula, realize_withPairParams, Formula.realize_relabel]
  have hcomp : Sum.elim ![qQ p (genX p), qQ p (genY p)] (Sum.elim x.1 y.1) ∘
        Sum.map id ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)] =
      Sum.elim ![qQ p (genX p), qQ p (genY p)] ![x.1 0, y.1 0] := by
    funext s
    rcases s with i | j
    · rfl
    · fin_cases j <;> rfl
  rw [hcomp]
  exact realize_interpEqFormula_iff p
    ⟨x.1 0, (realize_iwasawaDomainFormula_iff p x.1).mp x.2⟩
    ⟨y.1 0, (realize_iwasawaDomainFormula_iff p y.1).mp y.2⟩

/-- Atomic function-graph formulas translating `ringWithStarLanguage` into
`Language.group[[interpParams p]]`. -/
noncomputable def iwasawaRingFunFormula (p : ℕ) :
    ∀ {l : ℕ}, ringWithStarLanguage.Functions l →
      Language.group[[interpParams p]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | _, .inl .add => withPairParams p
      (interpAddFormula.relabel (Sum.map id ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inr 0]))
  | _, .inl .mul => withPairParams p
      (interpMulFormula.relabel (Sum.map id ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inr 0]))
  | _, .inl .neg => withPairParams p
      (interpNegFormula.relabel (Sum.map id ![Sum.inl (0, 0), Sum.inr 0]))
  | _, .inl .zero => withPairParams p
      (interpZeroFormula.relabel (Sum.map id (fun _ ↦ Sum.inr 0)))
  | _, .inl .one => withPairParams p
      (interpOneFormula.relabel (Sum.map id (fun _ ↦ Sum.inr 0)))
  | _, .inr .star => withPairParams p
      (interpStarFormula.relabel (Sum.map id ![Sum.inr 0, Sum.inl (0, 0)]))

/-- Realization of `iwasawaRingFunFormula p f` agrees with `Structure.funMap f` on
`(IwasawaAlgebraTwo p, starInv p)` via `iwasawaCoord p`. -/
theorem realize_iwasawaRingFunFormula_iff (p : ℕ) [Fact p.Prime] {l : ℕ}
    (f : ringWithStarLanguage.Functions l)
    (x : Fin l → {v : Fin 1 → FreeCentreByMetabelianProP p //
      (iwasawaDomainFormula p).Realize v})
    (y : {v : Fin 1 → FreeCentreByMetabelianProP p // (iwasawaDomainFormula p).Realize v}) :
    (iwasawaRingFunFormula p f).Realize
        (Sum.elim (fun q : Fin l × Fin 1 ↦ (x q.1).1 q.2) y.1) ↔
      Structure.funMap f (fun i ↦ iwasawaCoord p (x i)) = iwasawaCoord p y := by
  let domLift : {v : Fin 1 → FreeCentreByMetabelianProP p //
        (iwasawaDomainFormula p).Realize v} →
      {w : FreeCentreByMetabelianProP p // w ∈ (derivedSubgroup p).map (qQ p)} :=
    fun v ↦ ⟨v.1 0, (realize_iwasawaDomainFormula_iff p v.1).mp v.2⟩
  rcases f with f | f
  · cases f with
    | add =>
      rw [iwasawaRingFunFormula, realize_withPairParams, Formula.realize_relabel,
        ringWithStar_funMap_add]
      have hcomp : Sum.elim ![qQ p (genX p), qQ p (genY p)]
            (Sum.elim (fun q : Fin 2 × Fin 1 ↦ (x q.1).1 q.2) y.1) ∘
            Sum.map id ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inr 0] =
          Sum.elim ![qQ p (genX p), qQ p (genY p)] ![(x 0).1 0, (x 1).1 0, y.1 0] := by
        funext s; rcases s with i | j; · rfl
        fin_cases j <;> rfl
      rw [hcomp]
      exact realize_interpAddFormula_iff p (domLift (x 0)) (domLift (x 1)) (domLift y)
    | mul =>
      rw [iwasawaRingFunFormula, realize_withPairParams, Formula.realize_relabel,
        ringWithStar_funMap_mul]
      have hcomp : Sum.elim ![qQ p (genX p), qQ p (genY p)]
            (Sum.elim (fun q : Fin 2 × Fin 1 ↦ (x q.1).1 q.2) y.1) ∘
            Sum.map id ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inr 0] =
          Sum.elim ![qQ p (genX p), qQ p (genY p)] ![(x 0).1 0, (x 1).1 0, y.1 0] := by
        funext s; rcases s with i | j; · rfl
        fin_cases j <;> rfl
      rw [hcomp]
      exact realize_interpMulFormula_iff p (domLift (x 0)) (domLift (x 1)) (domLift y)
    | neg =>
      rw [iwasawaRingFunFormula, realize_withPairParams, Formula.realize_relabel,
        ringWithStar_funMap_neg]
      have hcomp : Sum.elim ![qQ p (genX p), qQ p (genY p)]
            (Sum.elim (fun q : Fin 1 × Fin 1 ↦ (x q.1).1 q.2) y.1) ∘
            Sum.map id ![Sum.inl (0, 0), Sum.inr 0] =
          Sum.elim ![qQ p (genX p), qQ p (genY p)] ![(x 0).1 0, y.1 0] := by
        funext s; rcases s with i | j; · rfl
        fin_cases j <;> rfl
      rw [hcomp]
      exact realize_interpNegFormula_iff p (domLift (x 0)) (domLift y)
    | zero =>
      rw [iwasawaRingFunFormula, realize_withPairParams, Formula.realize_relabel,
        ringWithStar_funMap_zero]
      have hcomp : Sum.elim ![qQ p (genX p), qQ p (genY p)]
            (Sum.elim (fun q : Fin 0 × Fin 1 ↦ (x q.1).1 q.2) y.1) ∘
            Sum.map id (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) =
          Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ y.1 0) := by
        funext s; rcases s with i | _ <;> rfl
      rw [hcomp, eq_comm]
      exact realize_interpZeroFormula_iff p (domLift y)
    | one =>
      rw [iwasawaRingFunFormula, realize_withPairParams, Formula.realize_relabel,
        ringWithStar_funMap_one]
      have hcomp : Sum.elim ![qQ p (genX p), qQ p (genY p)]
            (Sum.elim (fun q : Fin 0 × Fin 1 ↦ (x q.1).1 q.2) y.1) ∘
            Sum.map id (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) =
          Sum.elim ![qQ p (genX p), qQ p (genY p)] (fun _ ↦ y.1 0) := by
        funext s; rcases s with i | _ <;> rfl
      rw [hcomp, eq_comm]
      exact realize_interpOneFormula_iff p (domLift y)
  · cases f with
    | star =>
      rw [iwasawaRingFunFormula, realize_withPairParams, Formula.realize_relabel,
        ringWithStar_funMap_star, starRingIwasawaAlgebraTwo_star]
      have hcomp : Sum.elim ![qQ p (genX p), qQ p (genY p)]
            (Sum.elim (fun q : Fin 1 × Fin 1 ↦ (x q.1).1 q.2) y.1) ∘
            Sum.map id ![Sum.inr 0, Sum.inl (0, 0)] =
          Sum.elim ![qQ p (genX p), qQ p (genY p)] ![y.1 0, (x 0).1 0] := by
        funext s; rcases s with i | j; · rfl
        fin_cases j <;> rfl
      rw [hcomp, eq_comm]
      exact realize_interpStarFormula_iff p (domLift y) (domLift (x 0))

/-- Explicit $1$-dimensional first-order interpretation of `(IwasawaAlgebraTwo p, starInv p)` in
`FreeCentreByMetabelianProP p` over the two-element parameter set `interpParams p = {xQ, yQ}`
(`main.tex`, Appendix Section 4, lines 870–944). -/
noncomputable def iwasawaRingWithStarInterpretation (p : ℕ) [Fact p.Prime] :
    Interpretation ringWithStarLanguage (IwasawaAlgebraTwo p) Language.group
      (FreeCentreByMetabelianProP p) (interpParams p) :=
  Interpretation.ofAtomic 1 (iwasawaDomainFormula p) (iwasawaEquivFormula p) (iwasawaCoord p)
    (iwasawaCoord_surjective p) (realize_iwasawaEquivFormula_iff p)
    (iwasawaRingFunFormula p) (realize_iwasawaRingFunFormula_iff p)
    (fun {l} r ↦ by rcases r with r | r <;> exact Empty.elim r)
    (fun {l} r ↦ by rcases r with r | r <;> exact Empty.elim r)

/-- **Section 4 Appendix Proposition** (explicit parameters): `(R, *)` is interpretable in `F/Q`
over the two-element parameter set `interpParams p = {xQ, yQ}`. -/
theorem iwasawaRingWithStar_isInterpretableIn_freeCentreByMetabelianProP (p : ℕ) [Fact p.Prime] :
    IsInterpretableIn ringWithStarLanguage (IwasawaAlgebraTwo p) Language.group
      (FreeCentreByMetabelianProP p) (interpParams p) :=
  ⟨iwasawaRingWithStarInterpretation p⟩

/-- **Section 4 Appendix Proposition** (`main.tex` lines 870–873): the ring `R = ℤ_p[[X]]`
with its canonical involution `*` is interpretable (with parameters) in the group
`F/Q = FreeCentreByMetabelianProP p`. -/
theorem iwasawaRingWithStar_interpretable_in_freeCentreByMetabelianProP (p : ℕ) [Fact p.Prime] :
    Interpretable ringWithStarLanguage (IwasawaAlgebraTwo p) Language.group
      (FreeCentreByMetabelianProP p) :=
  ⟨interpParams p, ⟨iwasawaRingWithStarInterpretation p⟩⟩

end BundledInterpretation

end Papers.arxiv_2505_04816
