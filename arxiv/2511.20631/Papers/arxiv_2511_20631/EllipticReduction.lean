module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.LocalField.PadicBallMeasure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.AdicPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration
public import TauCeti.NumberTheory.LocalField.AdicCompletion
public import TauCeti.NumberTheory.LocalField.MaximalPrime

import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Bound
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.NumberTheory.LocalField.Henselian

/-!
# Elliptic Curve Reduction Subgroups and Formal-Group Congruences

Formalizes $E_1(K) \le E_0(K) \le E(K)$, the invariant differential, and formal-group filtration
congruences (`SerreNumber.tex`, Section 4.2, `arXiv:2511.20631`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_20631

open PaperLib
open Filter MeasureTheory Measure Set Topology ValuativeRel IsLocalRing
open scoped ENNReal NNReal Pointwise WithZero

/-! ### 1. Invariant Differential & Special-Fibre Reduction (`SerreNumber.tex:558-567`) -/

section NeronAndReduction

/-- Canonical invariant differential $\omega = dx / (2y + a_1 x + a_3)$ (`SerreNumber.tex:569`). -/
noncomputable abbrev ellipticInvariantDifferential := @WeierstrassCurve.Affine.invariantDifferential

/-- The invariant differential $\omega$ on any elliptic curve is nonzero. -/
theorem ellipticInvariantDifferential_ne_zero {F : Type*} [Field F]
    (E : WeierstrassCurve.Affine F) [E.IsElliptic] : ellipticInvariantDifferential E ≠ 0 :=
  WeierstrassCurve.Affine.invariantDifferential_ne_zero E

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K]

/-- The subgroup $E_0(K) \le E(K)$ of points with nonsingular reduction (`SerreNumber.tex:578`). -/
@[expose] noncomputable def ellipticNonsingularSubgroup (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    AddSubgroup E.toAffine.Point := E.toAffine.nonsingularReduction (ValuativeRel.valuation K)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Membership characterization of $E_0(K)$ via nonsingular reduction (`SerreNumber.tex:578`). -/
theorem mem_ellipticNonsingularSubgroup_iff (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {P : E.toAffine.Point} :
    P ∈ ellipticNonsingularSubgroup K E ↔
      ((WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring E).map
        (residue (ValuativeRel.valuation K).valuationSubring)).toProjective.NonsingularLift
        (WeierstrassCurve.Affine.Point.reduction (ValuativeRel.valuation K) P) :=
  WeierstrassCurve.Affine.mem_nonsingularReduction_iff (ValuativeRel.valuation K)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- When `E` has good reduction, $E_0(K) = E(K)$. -/
theorem ellipticNonsingularSubgroup_eq_top (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [(WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring E).IsElliptic] :
    ellipticNonsingularSubgroup K E = ⊤ :=
  WeierstrassCurve.Affine.nonsingularReduction_eq_top (ValuativeRel.valuation K)

/-- $E_0(K)$ has finite index in $E(K)$ (`SerreNumber.tex:592`; Silverman IV Corollary 9.2(d)). -/
instance finiteIndex_ellipticNonsingularSubgroup (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E] :
    (ellipticNonsingularSubgroup K E).FiniteIndex :=
  let _ : PerfectField (ResidueField (ValuativeRel.valuation K).valuationSubring) :=
    (inferInstance : PerfectField 𝓀[K])
  WeierstrassCurve.Affine.finiteIndex_nonsingularReduction (ValuativeRel.valuation K) E

/-- The reduction homomorphism $\rho : E_0(K) \to+ \overline{E}_{\mathrm{ns}}(k)$
(`SerreNumber.tex:564`). -/
@[expose] noncomputable def ellipticNonsingularReductionHom [DecidableEq 𝓀[K]]
    (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ellipticNonsingularSubgroup K E →+
      ((WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring E).map
        (residue (ValuativeRel.valuation K).valuationSubring)).toAffine.Point :=
  E.toAffine.nonsingularReductionHom (ValuativeRel.valuation K)

/-- Since $\mathcal{O}_K$ is Henselian, $\rho : E_0(K) \to+ \overline{E}_{\mathrm{ns}}(k)$ is
surjective. -/
theorem ellipticNonsingularReductionHom_surjective [DecidableEq 𝓀[K]] (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    Function.Surjective (ellipticNonsingularReductionHom K E) :=
  WeierstrassCurve.Affine.nonsingularReductionHom_surjective (ValuativeRel.valuation K)

/-- The kernel of reduction $E_1(K) \le E(K)$, consisting of $0$ and points with
`1 < valuation K P.xCoord`. -/
noncomputable def ellipticKernelOfReduction (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    AddSubgroup E.toAffine.Point :=
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]
  ((ellipticNonsingularReductionHom K E).ker.map (ellipticNonsingularSubgroup K E).subtype).copy
    {P : E.toAffine.Point | P = 0 ∨ 1 < ValuativeRel.valuation K P.xCoord} <| by
      ext P; change (P = 0 ∨ 1 < ValuativeRel.valuation K P.xCoord) ↔
        P ∈ (ellipticNonsingularReductionHom K E).ker.map (ellipticNonsingularSubgroup K E).subtype
      rw [AddSubgroup.mem_map]
      refine ⟨?_, fun ⟨Q, hQ, hQP⟩ ↦ hQP ▸
        (WeierstrassCurve.Affine.mem_ker_nonsingularReductionHom_iff _ Q).mp hQ⟩
      rintro (rfl | hP)
      · exact ⟨0, (ellipticNonsingularReductionHom K E).ker.zero_mem, rfl⟩
      · exact ⟨⟨P, WeierstrassCurve.Affine.mem_nonsingularReduction_of_one_lt _ hP⟩,
          (WeierstrassCurve.Affine.mem_ker_nonsingularReductionHom_iff _ _).mpr (Or.inr hP), rfl⟩

/-- Membership characterization of the kernel of reduction $E_1(K)$. -/
@[simp] theorem mem_ellipticKernelOfReduction_iff (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {P : E.toAffine.Point} :
    P ∈ ellipticKernelOfReduction K E ↔ P = 0 ∨ 1 < ValuativeRel.valuation K P.xCoord := Iff.rfl

/-- $E_1(K) \le E_0(K)$: every point in the kernel of reduction has nonsingular reduction. -/
theorem ellipticKernelOfReduction_le_nonsingularSubgroup (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ellipticKernelOfReduction K E ≤ ellipticNonsingularSubgroup K E := by
  rintro P (rfl | hP); exacts [(ellipticNonsingularSubgroup K E).zero_mem,
    WeierstrassCurve.Affine.mem_nonsingularReduction_of_one_lt (ValuativeRel.valuation K) hP]

/-- First Isomorphism Theorem for reduction:
$E_0(K) / E_1(K) \simeq+ \overline{E}_{\mathrm{ns}}(k)$. -/
noncomputable def ellipticNonsingularQuotientEquiv [DecidableEq 𝓀[K]] (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    (ellipticNonsingularSubgroup K E ⧸
        (ellipticKernelOfReduction K E).addSubgroupOf (ellipticNonsingularSubgroup K E)) ≃+
      ((WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring E).map
        (residue (ValuativeRel.valuation K).valuationSubring)).toAffine.Point := by
  have hker : (ellipticNonsingularReductionHom K E).ker =
      (ellipticKernelOfReduction K E).addSubgroupOf (ellipticNonsingularSubgroup K E) := by
    ext P; rw [AddSubgroup.mem_addSubgroupOf, mem_ellipticKernelOfReduction_iff]
    exact WeierstrassCurve.Affine.mem_ker_nonsingularReductionHom_iff (ValuativeRel.valuation K) P
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (ellipticNonsingularReductionHom K E)
      (ellipticNonsingularReductionHom_surjective K E))

/-- Relative index $[E_0(K) : E_1(K)] = \lvert \overline{E}_{\mathrm{ns}}(k) \rvert$. -/
theorem relIndex_ellipticKernelOfReduction (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    (ellipticKernelOfReduction K E).relIndex (ellipticNonsingularSubgroup K E) =
      Nat.card ((WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring E).map
        (residue (ValuativeRel.valuation K).valuationSubring)).toAffine.Point := by
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]
  exact Nat.card_congr (ellipticNonsingularQuotientEquiv K E).toEquiv

/-- The kernel of reduction $E_1(K)$ has finite index in $E(K)$ for any minimal elliptic curve. -/
instance finiteIndex_ellipticKernelOfReduction (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E] :
    (ellipticKernelOfReduction K E).FiniteIndex := by
  refine ⟨?_⟩
  rw [← AddSubgroup.relIndex_mul_index (ellipticKernelOfReduction_le_nonsingularSubgroup K E),
    relIndex_ellipticKernelOfReduction]
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  exact mul_ne_zero Nat.card_pos.ne' AddSubgroup.FiniteIndex.index_ne_zero

end NeronAndReduction

/-! ### 2. Adic Completion Comparison, Formal Group Parametrization, and Coset Congruences -/

section FormalGroupBridge

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Canonical ring isomorphism identifying `K` with its $\mathfrak{m}_K$-adic completion. -/
@[expose] noncomputable def completionRingEquiv : K ≃+* (TauCeti.maximalPrime K).adicCompletion K :=
  RingEquiv.ofBijective (algebraMap K _)
    (TauCeti.bijective_algebraMap_adicCompletion_maximalPrime K)

@[simp] theorem completionRingEquiv_apply (x : K) :
    completionRingEquiv K x = algebraMap K ((TauCeti.maximalPrime K).adicCompletion K) x := rfl

theorem valued_completionRingEquiv (x : K) :
    Valued.v (completionRingEquiv K x) = (TauCeti.maximalPrime K).valuation K x := by
  rw [completionRingEquiv_apply, IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self_apply]
  exact IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe K (TauCeti.maximalPrime K) x

theorem continuous_completionRingEquiv_symm : Continuous (completionRingEquiv K).symm := by
  let u := TauCeti.maximalPrime K
  apply continuous_of_continuousAt_zero (completionRingEquiv K).symm.toAddMonoidHom
  rw [ContinuousAt, map_zero]
  refine (IsValuativeTopology.hasBasis_nhds_zero (R := K)).tendsto_right_iff.mpr fun γ₁ _ ↦ ?_
  obtain ⟨z, hz⟩ := ValuativeRel.valuation_surjective (K := K) (γ₁ : ValueGroupWithZero K)
  have hz_ne : z ≠ 0 := fun h ↦ γ₁.ne_zero (by simpa [h] using hz.symm)
  have hrv : (Valued.v : Valuation (u.adicCompletion K) ℤᵐ⁰).restrict
      (completionRingEquiv K z) ≠ 0 := fun h ↦ by
    rw [Valuation.restrict_eq_zero_iff] at h
    exact (Valuation.ne_zero_iff _).mpr ((completionRingEquiv K).map_ne_zero_iff.mpr hz_ne) h
  filter_upwards [(Valued.hasBasis_nhds_zero (u.adicCompletion K) ℤᵐ⁰).mem_of_mem
    (i := Units.mk0 _ hrv) trivial] with y hy
  have hy' : Valued.v y < Valued.v (completionRingEquiv K z) := by
    change (Valued.v : Valuation (u.adicCompletion K) ℤᵐ⁰).restrict y <
      (Valued.v : Valuation (u.adicCompletion K) ℤᵐ⁰).restrict (completionRingEquiv K z) at hy
    rwa [Valuation.restrict_lt_iff] at hy
  rw [← (completionRingEquiv K).apply_symm_apply y, valued_completionRingEquiv,
    valued_completionRingEquiv] at hy'
  change ValuativeRel.valuation K ((completionRingEquiv K).symm y) < (γ₁ : ValueGroupWithZero K)
  rw [← hz]; exact (TauCeti.isEquiv_valuation_maximalPrime K).lt_iff_lt.mp hy'

theorem mem_adicCompletionIntegers_iff_mem_integer (x : K) :
    algebraMap K ((TauCeti.maximalPrime K).adicCompletion K) x ∈
        (TauCeti.maximalPrime K).adicCompletionIntegers K ↔ x ∈ (𝒪[K] : Set K) := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, ← completionRingEquiv_apply,
    valued_completionRingEquiv]; exact (TauCeti.isEquiv_valuation_maximalPrime K).le_one_iff_le_one

theorem normalizedValuationWithZero_eq_inv_maximalPrime (x : K) :
    TauCeti.normalizedValuationWithZero K x = ((TauCeti.maximalPrime K).valuation K x)⁻¹ := by
  have _ : ((TauCeti.maximalPrime K).valuation K).Compatible := ⟨fun a b ↦ by
    rw [Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation K)]
    exact (TauCeti.isEquiv_valuation_maximalPrime K).le_iff_le.symm⟩
  exact Valuation.normalizedValuationWithZero_eq_inv_of_surjective
    ((TauCeti.maximalPrime K).valuation K) ((TauCeti.maximalPrime K).valuation_surjective K) x

theorem mem_maximalIdeal_pow_adicCompletionIntegers_iff_mem_valuationBall
    (k : ℕ) (x : K) (hx : algebraMap K ((TauCeti.maximalPrime K).adicCompletion K) x ∈
      (TauCeti.maximalPrime K).adicCompletionIntegers K) :
    (⟨algebraMap K _ x, hx⟩ : (TauCeti.maximalPrime K).adicCompletionIntegers K) ∈
        IsLocalRing.maximalIdeal ((TauCeti.maximalPrime K).adicCompletionIntegers K) ^ k ↔
      x ∈ UnitaryDoubling.valBall K (k : ℤ) := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_maximalIdeal_pow_iff]
  change Valued.v (algebraMap K _ x) ≤ WithZero.exp (-(k : ℤ)) ↔ _
  rw [← completionRingEquiv_apply, valued_completionRingEquiv]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hmp : (TauCeti.maximalPrime K).valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
    rw [UnitaryDoubling.mem_valBall_iff, or_iff_right hx0,
      normalizedValuationWithZero_eq_inv_maximalPrime K x]
    nth_rw 1 [← inv_inv ((TauCeti.maximalPrime K).valuation K x)]; rw [WithZero.exp_neg]
    exact inv_le_inv₀ (inv_pos.mpr (zero_lt_iff.mpr hmp)) (zero_lt_iff.mpr WithZero.exp_ne_zero)

theorem mem_integer_of_mem_valuationBall_one {x : K}
    (hx : x ∈ UnitaryDoubling.valBall K 1) : x ∈ (𝒪[K] : Set K) :=
  UnitaryDoubling.valBall_zero (F := K) ▸ LocalField.valBall_antitone (by decide) hx

section FormalGroupCongruence

private theorem coeff_formalAdd_eq_zero_of_axis_zero {O : Type*} [CommRing O]
    (W : WeierstrassCurve O) {s₀ : Unit ⊕ Unit} {fam : Unit ⊕ Unit → MvPowerSeries Unit O}
    (hfam₀ : fam s₀ = MvPowerSeries.X ()) (hfam : ∀ s ≠ s₀, fam s = 0)
    (hsubst : MvPowerSeries.subst fam W.formalAdd = PowerSeries.X)
    {d : Unit ⊕ Unit →₀ ℕ} (hd : ∀ s ≠ s₀, d s = 0) : MvPowerSeries.coeff d
        (W.formalAdd - MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ())) = 0 := by
  have hS : MvPowerSeries.HasSubst fam := MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
    rcases eq_or_ne s s₀ with rfl | h <;> [rw [hfam₀, MvPowerSeries.constantCoeff_X];
      rw [hfam s h, map_zero]]
  let n : ℕ := d s₀
  have hd_eq : d = Finsupp.single s₀ n := Finsupp.ext fun u ↦ by
    rcases eq_or_ne u s₀ with rfl | hu <;> [simp [n]; simp [hd u hu, Ne.symm hu]]
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single () n)) hsubst
  rw [MvPowerSeries.coeff_subst hS, finsum_eq_single _ d (fun d' hd' ↦ ?_)] at h
  · rw [hd_eq, Finsupp.prod_single_index (by simp [hfam₀]), hfam₀, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), smul_eq_mul,
      mul_one, PowerSeries.X_apply, MvPowerSeries.coeff_X] at h
    simp only [map_sub, MvPowerSeries.coeff_X]; rw [hd_eq, h]
    rcases s₀ with ⟨⟩ | ⟨⟩ <;> by_cases hn : n = 1 <;> simp [hn, Finsupp.single_eq_single_iff]
  · rcases Classical.em (∃ s ≠ s₀, d' s ≠ 0) with ⟨s, hs, hds⟩ | hd'0
    · rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds)
        (by rw [hfam s hs, zero_pow hds]), map_zero, smul_zero]
    · push Not at hd'0; have hd'_eq : d' = Finsupp.single s₀ (d' s₀) := Finsupp.ext fun u ↦ by
        rcases eq_or_ne u s₀ with rfl | hu <;> [simp; simp [hd'0 u hu, Ne.symm hu]]
      have hne : d' s₀ ≠ n := fun h1 ↦ hd' (hd'_eq.trans (congrArg _ h1) |>.trans hd_eq.symm)
      have hns : Finsupp.single () (d' s₀) ≠ Finsupp.single () n :=
        fun h1 ↦ hne (by simpa using DFunLike.congr_fun h1 ())
      rw [hd'_eq]; simp [Finsupp.prod_single_index, hfam₀, MvPowerSeries.X_pow_eq,
        MvPowerSeries.coeff_monomial, hns.symm]

private theorem formalAddEval_sub_add_mem_succ {O : Type*} [CommRing O] [UniformSpace O]
    [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
    [IsLinearTopology O O] (W : WeierstrassCurve O) {I : Ideal O} (hI : IsAdic I)
    {k : ℕ} (hk : 1 ≤ k) {t₁ t₂ : O} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I ^ k) :
    W.formalAddEval t₁ t₂ - (t₁ + t₂) ∈ I ^ (k + 1) := by
  classical
  have h₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem ht₁
  have h₂ : PowerSeries.HasEval t₂ :=
    hI.isTopologicallyNilpotent_of_mem (Ideal.pow_le_self (by omega) ht₂)
  let a : Unit ⊕ Unit → O := Sum.elim (fun _ ↦ t₁) (fun _ ↦ t₂)
  have ha : MvPowerSeries.HasEval a :=
    MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by rintro (_ | _) <;> assumption
  let G := W.formalAdd - MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ())
  have hφ : Continuous (RingHom.id O) := by simpa using continuous_id
  have heval : MvPowerSeries.eval₂ (RingHom.id O) a G = W.formalAddEval t₁ t₂ - (t₁ + t₂) := by
    let ev := MvPowerSeries.eval₂Hom hφ ha
    have hev (f) : ev f = MvPowerSeries.eval₂ (RingHom.id O) a f :=
      congrFun (MvPowerSeries.coe_eval₂Hom hφ ha) f
    rw [← hev G, show ev G = ev W.formalAdd - ev (MvPowerSeries.X (.inl ())) -
      ev (MvPowerSeries.X (.inr ())) by simp only [G, map_sub], hev, hev, hev]
    simp [W.formalAddEval_def, a, MvPowerSeries.eval₂_X, sub_sub]
  rw [← heval, ← (MvPowerSeries.hasSum_eval₂ hφ ha G).tsum_eq]
  refine tsum_mem (hI.isClosed_pow (k + 1)) fun d ↦ ?_
  by_cases hinl : d (.inl ()) = 0
  · rw [coeff_formalAdd_eq_zero_of_axis_zero W (s₀ := .inr ()) rfl
      (fun s hs ↦ by rcases s with ⟨⟩ | ⟨⟩ <;> [rfl; exact absurd rfl hs])
      W.subst_unitL_formalAdd
      (fun s hs ↦ by rcases s with ⟨⟩ | ⟨⟩ <;> [exact hinl; exact absurd rfl hs]),
      map_zero, zero_mul]; exact zero_mem _
  by_cases hinr : d (.inr ()) = 0
  · rw [coeff_formalAdd_eq_zero_of_axis_zero W (s₀ := .inl ()) rfl
      (fun s hs ↦ by rcases s with ⟨⟩ | ⟨⟩ <;> [exact absurd rfl hs; rfl])
      W.subst_unitR_formalAdd
      (fun s hs ↦ by rcases s with ⟨⟩ | ⟨⟩ <;> [exact absurd rfl hs; exact hinr]),
      map_zero, zero_mul]; exact zero_mem _
  have hprod : d.prod (fun s e ↦ a s ^ e) = t₁ ^ d (.inl ()) * t₂ ^ d (.inr ()) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; simp [a]
  have hpow₂ : t₂ ^ d (.inr ()) ∈ I ^ k :=
    Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hinr))
      (by rw [pow_mul]; exact Ideal.pow_mem_pow ht₂ _)
  rw [hprod]; refine Ideal.mul_mem_left _ _ ?_; rw [add_comm, pow_add, pow_one]
  exact Ideal.mul_mem_mul (Ideal.pow_le_self hinl (Ideal.pow_mem_pow ht₁ _)) hpow₂

theorem sub_mem_filtration_iff_coe_sub_mem {O : Type*} [CommRing O] [UniformSpace O]
    [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
    [IsLinearTopology O O] (W : WeierstrassCurve O) {I : Ideal O} [Fact (IsAdic I)]
    {k : ℕ} (hk : 1 ≤ k) (P Q : WeierstrassCurve.FormalGroupPoint W I) :
    P - Q ∈ WeierstrassCurve.FormalGroupPoint.filtration W I k ↔ (P : O) - (Q : O) ∈ I ^ k := by
  have hI : IsAdic I := Fact.out; let R := P - Q
  have hP : (P : O) = W.formalAddEval (Q : O) (R : O) := by
    rw [← show Q + R = P by dsimp [R]; abel]; exact WeierstrassCurve.FormalGroupPoint.coe_add Q R
  constructor
  · intro hR; have hR' : (R : O) ∈ I ^ k := (WeierstrassCurve.FormalGroupPoint.mem_filtration).mp hR
    have hcong' : (P : O) - ((Q : O) + (R : O)) ∈ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
      (hP ▸ formalAddEval_sub_add_mem_succ W hI hk Q.property hR')
    rw [show (P : O) - (Q : O) = ((P : O) - ((Q : O) + (R : O))) + (R : O) by ring]
    exact Ideal.add_mem _ hcong' hR'
  · induction k, hk using Nat.le_induction with
    | base => intro _; simp
    | succ k hk ih =>
      intro hsub
      have hRk : (R : O) ∈ I ^ k := (WeierstrassCurve.FormalGroupPoint.mem_filtration).mp
        (ih (Ideal.pow_le_pow_right (Nat.le_succ k) hsub))
      have hcong := formalAddEval_sub_add_mem_succ W hI hk Q.property hRk; rw [← hP] at hcong
      rw [WeierstrassCurve.FormalGroupPoint.mem_filtration,
        show (R : O) = ((P : O) - (Q : O)) - ((P : O) - ((Q : O) + (R : O))) by ring]
      exact Ideal.sub_mem _ hsub hcong

end FormalGroupCongruence

end FormalGroupBridge


end Papers.arxiv_2511_20631
