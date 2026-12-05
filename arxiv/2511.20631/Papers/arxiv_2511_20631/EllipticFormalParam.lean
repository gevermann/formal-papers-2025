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


public import Papers.arxiv_2511_20631.EllipticReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Depth
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.KerReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.TopologicalAddGroup

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.Topology.Algebra.Projectivization

/-!
# Formal-Group Parametrization and Compact-Hausdorff Topology on Elliptic Curves

Equips `E.toAffine.Point` with its projective compact Hausdorff topology and formal-group
homeomorphism `UnitaryDoubling.valBall K 1 ≃ₜ ellipticKernelOfReduction K E` for `arXiv:2511.20631`.
-/


public section

namespace Papers.arxiv_2511_20631

open Filter MeasureTheory Measure Set Topology ValuativeRel IsLocalRing
open scoped ENNReal NNReal Pointwise WithZero

/-! ### 1. Compact-Hausdorff Topology and Formal-Group Parametrization -/

section EllipticPointTopology

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K]

/-- The algebraic-geometric topology on `E.toAffine.Point` induced from `E.toProjective.Point` via
`WeierstrassCurve.Projective.Point.toAffineAddEquiv`. -/
@[expose, instance_reducible] noncomputable def ellipticPointTopologicalSpace
    (E : WeierstrassCurve K) : TopologicalSpace E.toAffine.Point :=
  TopologicalSpace.induced
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv E.toProjective).symm inferInstance

/-- The canonical Borel measurable space on `E.toAffine.Point` induced by
`ellipticPointTopologicalSpace K E`. -/
@[expose, instance_reducible] noncomputable def ellipticPointMeasurableSpace
    (E : WeierstrassCurve K) : MeasurableSpace E.toAffine.Point :=
  @borel E.toAffine.Point (ellipticPointTopologicalSpace K E)

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem ellipticPoint_borelSpace (E : WeierstrassCurve K) :
    @BorelSpace E.toAffine.Point (ellipticPointTopologicalSpace K E)
      (ellipticPointMeasurableSpace K E) :=
  @BorelSpace.mk _ (ellipticPointTopologicalSpace K E) (ellipticPointMeasurableSpace K E) rfl

theorem ellipticPoint_t2Space (E : WeierstrassCurve K) :
    @T2Space E.toAffine.Point (ellipticPointTopologicalSpace K E) := by
  have _ : SeparatingDual K (Fin 3 → K) := ⟨fun {v} hv ↦ let ⟨i, hi⟩ := Function.ne_iff.mp hv
    ⟨ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) i, hi⟩⟩
  have _ : T2Space K := by
    let _ := TauCeti.normalizedNontriviallyNormedField K
    rw [← TauCeti.normalizedNormedField_topology_eq K]; infer_instance
  let _ := ellipticPointTopologicalSpace K E
  exact ((AddEquiv.injective _).isEmbedding_induced).t2Space

/-- Homeomorphism between `E.toAffine.Point` (with `ellipticPointTopologicalSpace K E`) and
`E.toProjective.Point`. -/
noncomputable def ellipticPointHomeomorphProjective (E : WeierstrassCurve K) :
    @Homeomorph E.toAffine.Point E.toProjective.Point
      (ellipticPointTopologicalSpace K E) inferInstance :=
  let _ := ellipticPointTopologicalSpace K E
  let e := (WeierstrassCurve.Projective.Point.toAffineAddEquiv E.toProjective).symm
  { toEquiv := e.toEquiv, continuous_toFun := continuous_induced_dom,
    continuous_invFun := (Topology.IsInducing.continuous_iff ⟨rfl⟩).mpr <| by
      convert continuous_id; funext P; exact e.apply_symm_apply P }

theorem ellipticPoint_isTopologicalAddGroup (E : WeierstrassCurve K) :
    @IsTopologicalAddGroup E.toAffine.Point (ellipticPointTopologicalSpace K E) _ := by
  let _ := ellipticPointTopologicalSpace K E; let h := ellipticPointHomeomorphProjective K E
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv E.toProjective
  have hadd : (fun PQ : E.toAffine.Point × E.toAffine.Point ↦ PQ.1 + PQ.2) =
      fun PQ ↦ h.symm (h PQ.1 + h PQ.2) := by
    ext ⟨P, Q⟩; change P + Q = e (e.symm P + e.symm Q)
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
  have hneg : (fun P : E.toAffine.Point ↦ -P) = fun P ↦ h.symm (-h P) := by
    ext P; change -P = e (-e.symm P); rw [map_neg, e.apply_symm_apply]
  exact
    { toContinuousAdd := ⟨by
        rw [hadd]
        exact h.symm.continuous.comp
          ((h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd))⟩
      toContinuousNeg := ⟨by rw [hneg]; exact h.symm.continuous.comp h.continuous.neg⟩ }

theorem measurable_ellipticPointTranslate (E : WeierstrassCurve K)
    (P : E.toAffine.Point) : @Measurable E.toAffine.Point E.toAffine.Point
      (ellipticPointMeasurableSpace K E) (ellipticPointMeasurableSpace K E) (fun Q ↦ P + Q) := by
  let _ := ellipticPointTopologicalSpace K E; let _ := ellipticPointMeasurableSpace K E
  let _ := ellipticPoint_borelSpace K E; let _ := ellipticPoint_isTopologicalAddGroup K E
  exact (continuous_const_add P).measurable

end EllipticPointTopology

section FormalGroupParametrization

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private noncomputable def completedIntegralCurve (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    WeierstrassCurve ((TauCeti.maximalPrime K).adicCompletionIntegers K) :=
  (E.integralModel (ValuativeRel.valuation K).valuationSubring).map (algebraMap _ _)

open IsDedekindDomain.HeightOneSpectrum in
private theorem completedIntegralCurve_baseChange (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    (completedIntegralCurve K E).baseChange ((TauCeti.maximalPrime K).adicCompletion K) =
      E.map (completionRingEquiv K).toRingHom := by
  rw [completedIntegralCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  have hring : (algebraMap ((TauCeti.maximalPrime K).adicCompletionIntegers K)
        ((TauCeti.maximalPrime K).adicCompletion K)).comp
      (algebraMap (ValuativeRel.valuation K).valuationSubring
        ((TauCeti.maximalPrime K).adicCompletionIntegers K)) =
      (completionRingEquiv K).toRingHom.comp (algebraMap
        (ValuativeRel.valuation K).valuationSubring K) :=
    RingHom.ext fun r ↦ (algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
      (R := (ValuativeRel.valuation K).valuationSubring) (K := K)
      (v := TauCeti.maximalPrime K) r).symm
  rw [hring, ← WeierstrassCurve.map_map]
  exact congrArg (WeierstrassCurve.map · (completionRingEquiv K).toRingHom)
    (WeierstrassCurve.baseChange_integralModel_eq (ValuativeRel.valuation K).valuationSubring E)

private instance instIsEllipticCompletedIntegralCurve (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ((completedIntegralCurve K E).baseChange
      ((TauCeti.maximalPrime K).adicCompletion K)).IsElliptic := by
  rw [completedIntegralCurve_baseChange, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
  exact E.isUnit_Δ.map _

private noncomputable def ballEquivFormalGroup (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    UnitaryDoubling.valBall K 1 ≃ WeierstrassCurve.FormalGroupPoint (completedIntegralCurve K E)
        (IsLocalRing.maximalIdeal ((TauCeti.maximalPrime K).adicCompletionIntegers K)) where
  toFun a :=
    have ha_int := (mem_adicCompletionIntegers_iff_mem_integer K a.1).mpr
      (mem_integer_of_mem_valuationBall_one K a.2)
    ⟨⟨algebraMap K _ a.1, ha_int⟩, by simpa only [pow_one] using
      (mem_maximalIdeal_pow_adicCompletionIntegers_iff_mem_valuationBall K 1 a.1 ha_int).mpr a.2⟩
  invFun P :=
    ⟨(completionRingEquiv K).symm (P.val : (TauCeti.maximalPrime K).adicCompletion K), by
      have hx : algebraMap K _ ((completionRingEquiv K).symm (P.val : _)) ∈
          (TauCeti.maximalPrime K).adicCompletionIntegers K := by
        rw [← completionRingEquiv_apply, RingEquiv.apply_symm_apply]; exact P.val.2
      have h1 : (⟨algebraMap K _ _, hx⟩ : (TauCeti.maximalPrime K).adicCompletionIntegers K) =
          P.val := Subtype.ext <| by dsimp only; exact (completionRingEquiv K).apply_symm_apply _
      simpa only [Nat.cast_one] using
        (mem_maximalIdeal_pow_adicCompletionIntegers_iff_mem_valuationBall K 1 _ hx).mp
          (by rw [pow_one, h1]; exact P.property)⟩
  left_inv a := Subtype.ext <| by dsimp only; exact (completionRingEquiv K).symm_apply_apply _
  right_inv P := by
    ext : 2; dsimp only; rw [← completionRingEquiv_apply, RingEquiv.apply_symm_apply]

@[simp] private theorem coe_val_ballEquivFormalGroup (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (a : UnitaryDoubling.valBall K 1) :
    ((ballEquivFormalGroup K E a).val : (TauCeti.maximalPrime K).adicCompletion K) =
      completionRingEquiv K a.1 := rfl

@[simp] private theorem ballEquivFormalGroup_zero (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ballEquivFormalGroup K E ⟨0, UnitaryDoubling.zero_mem_valBall 1⟩ = 0 := by ext; simp

private theorem ballEquivFormalGroup_val_ne_zero (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {t : UnitaryDoubling.valBall K 1} (ht0 : (t : K) ≠ 0) :
    (ballEquivFormalGroup K E t).val ≠ 0 := fun h ↦ ht0 <|
  (completionRingEquiv K).map_eq_zero_iff.mp (congrArg Subtype.val h)

private theorem eval₂_sub_mem_pow {O : Type*} [CommRing O] [UniformSpace O]
    [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
    [IsLinearTopology O O] (f : PowerSeries O) {I : Ideal O} (hI : IsAdic I) {k : ℕ}
    {t₁ t₂ : O} (ht₁ : PowerSeries.HasEval t₁) (ht₂ : PowerSeries.HasEval t₂)
    (hsub : t₁ - t₂ ∈ I ^ k) :
    PowerSeries.eval₂ (RingHom.id O) t₁ f - PowerSeries.eval₂ (RingHom.id O) t₂ f ∈ I ^ k := by
  have hφ : Continuous (RingHom.id O) := by simpa using continuous_id
  have hdiff : HasSum (fun n : ℕ ↦ PowerSeries.coeff n f * (t₁ ^ n - t₂ ^ n))
      (PowerSeries.eval₂ (RingHom.id O) t₁ f - PowerSeries.eval₂ (RingHom.id O) t₂ f) := by
    simpa only [RingHom.id_apply, ← mul_sub] using
      (PowerSeries.hasSum_eval₂ hφ ht₁ f).sub (PowerSeries.hasSum_eval₂ hφ ht₂ f)
  rw [← hdiff.tsum_eq]; refine tsum_mem (hI.isClosed_pow k) fun n ↦ ?_
  obtain ⟨_, hq⟩ := sub_dvd_pow_sub_pow t₁ t₂ n
  exact hq ▸ Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hsub)

private noncomputable def formalW_K (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (t : UnitaryDoubling.valBall K 1) : K :=
  (completionRingEquiv K).symm
    ((completedIntegralCurve K E).formalWEval (ballEquivFormalGroup K E t).val)

private theorem formalW_K_zero (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    formalW_K K E ⟨0, UnitaryDoubling.zero_mem_valBall 1⟩ = 0 := by
  simp [formalW_K, WeierstrassCurve.formalWEval_zero]

private theorem continuous_formalW_K (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    Continuous (formalW_K K E) := by
  let C := completedIntegralCurve K E; let u := TauCeti.maximalPrime K
  let O_u := u.adicCompletionIntegers K
  have hcont_O : Continuous (fun t : UnitaryDoubling.valBall K 1 ↦
      C.formalWEval (ballEquivFormalGroup K E t).val) := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [ContinuousAt, ← map_add_left_nhds_zero (C.formalWEval (ballEquivFormalGroup K E t₀).val),
      Filter.tendsto_iff_forall_eventually_mem]; intro U hU
    obtain ⟨k, hk⟩ := u.exists_maximalIdeal_pow_subset_of_mem_nhds (Filter.mem_map.mp hU)
    have hnhds : Subtype.val ⁻¹' ((t₀ : K) +ᵥ UnitaryDoubling.valBall K (k : ℤ)) ∈ 𝓝 t₀ :=
      (((UnitaryDoubling.isOpen_valBall (k : ℤ)).vadd (t₀ : K)).preimage
        continuous_subtype_val).mem_nhds ⟨0, UnitaryDoubling.zero_mem_valBall (k : ℤ), by simp⟩
    filter_upwards [hnhds] with t ⟨d, hd, htd⟩
    have hsubK : (t : K) - (t₀ : K) ∈ UnitaryDoubling.valBall K (k : ℤ) := by
      dsimp only at htd; rw [vadd_eq_add] at htd; exact (sub_eq_of_eq_add' htd.symm).symm ▸ hd
    have hsub_int : algebraMap K (u.adicCompletion K) ((t : K) - (t₀ : K)) ∈ O_u :=
      (mem_adicCompletionIntegers_iff_mem_integer K _).mpr (sub_mem
        (mem_integer_of_mem_valuationBall_one K t.2) (mem_integer_of_mem_valuationBall_one K t₀.2))
    have hdiff : (ballEquivFormalGroup K E t).val - (ballEquivFormalGroup K E t₀).val =
        ⟨algebraMap K (u.adicCompletion K) ((t : K) - (t₀ : K)), hsub_int⟩ := Subtype.ext <| by
      dsimp only [u]; change ((ballEquivFormalGroup K E t).val : u.adicCompletion K) -
        ((ballEquivFormalGroup K E t₀).val : u.adicCompletion K) = _
      simp [completionRingEquiv_apply]
    have hw_sub := eval₂_sub_mem_pow C.formalW (u.isAdic_maximalIdeal_adicCompletionIntegers
      (K := K)) (ballEquivFormalGroup K E t).hasEval (ballEquivFormalGroup K E t₀).hasEval
      (hdiff ▸ (mem_maximalIdeal_pow_adicCompletionIntegers_iff_mem_valuationBall K k _
        hsub_int).mpr hsubK)
    simpa [WeierstrassCurve.formalWEval_def, Set.mem_preimage, sub_eq_neg_add, add_comm] using
      hk hw_sub
  exact (continuous_completionRingEquiv_symm K).comp (continuous_subtype_val.comp hcont_O)

section WithDecidable

variable [DecidableEq K]

private noncomputable def affinePointAddEquivOfEq {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst h; exact AddEquiv.refl _

private theorem xCoord_affinePointAddEquivOfEq_symm {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (P : W₂.toAffine.Point) :
    ((affinePointAddEquivOfEq h).symm P).xCoord = P.xCoord := by subst h; rfl

private theorem affinePointAddEquivOfEq_symm_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) {x y : F} (hns : W₂.toAffine.Nonsingular x y) :
    (affinePointAddEquivOfEq h).symm (.some x y hns) = .some x y (h ▸ hns) := by subst h; rfl

private noncomputable def pointCompletionEquiv (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
    E.toAffine.Point ≃+ ((completedIntegralCurve K E).baseChange
      ((TauCeti.maximalPrime K).adicCompletion K)).toAffine.Point :=
  let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
  let f : K →+* (TauCeti.maximalPrime K).adicCompletion K := (completionRingEquiv K).toRingHom
  have hf : Function.Injective f := (completionRingEquiv K).injective
  let eMap : E.toAffine.Point ≃+ (E.map f).toAffine.Point :=
    { Equiv.ofBijective (WeierstrassCurve.Affine.Point.mapAlong f hf)
        ⟨WeierstrassCurve.Affine.Point.mapAlong_injective f hf,
          WeierstrassCurve.Affine.Point.mapAlong_surjective f hf (completionRingEquiv K).surjective⟩
      with map_add' := fun P Q ↦ WeierstrassCurve.Affine.Point.mapAlong_add f hf P Q }
  eMap.trans (affinePointAddEquivOfEq (completedIntegralCurve_baseChange K E)).symm

private theorem xCoord_pointCompletionEquiv (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (P : E.toAffine.Point) :
    (pointCompletionEquiv K E P).xCoord = completionRingEquiv K P.xCoord := by
  let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
  let f : K →+* (TauCeti.maximalPrime K).adicCompletion K := (completionRingEquiv K).toRingHom
  have hf : Function.Injective f := (completionRingEquiv K).injective
  change ((affinePointAddEquivOfEq (completedIntegralCurve_baseChange K E)).symm
    (WeierstrassCurve.Affine.Point.mapAlong f hf P)).xCoord = _
  rw [xCoord_affinePointAddEquivOfEq_symm, WeierstrassCurve.Affine.Point.xCoord_mapAlong]; rfl

private theorem mem_ellipticKernelOfReduction_iff_mem_kerReduction (E : WeierstrassCurve K)
    [E.IsElliptic] [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (P : E.toAffine.Point) :
    P ∈ ellipticKernelOfReduction K E ↔ pointCompletionEquiv K E P ∈
      (completedIntegralCurve K E).kerReduction (TauCeti.maximalPrime K) := by
  let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
  let C := completedIntegralCurve K E; let u := TauCeti.maximalPrime K
  have hker : pointCompletionEquiv K E P ∈ C.kerReduction u ↔
      pointCompletionEquiv K E P = 0 ∨ 1 < Valued.v (pointCompletionEquiv K E P).xCoord := by
    rw [← C.range_formalPointHomAdicCompletion_eq_kerReduction u, AddMonoidHom.mem_range]
    change pointCompletionEquiv K E P ∈ Set.range (C.formalPointHomAdicCompletion u) ↔ _
    rw [C.range_formalPointHomAdicCompletion u, Set.mem_ofPred_eq]
  rw [hker, mem_ellipticKernelOfReduction_iff,
    _root_.map_eq_zero_iff _ (pointCompletionEquiv K E).injective, xCoord_pointCompletionEquiv,
    valued_completionRingEquiv]
  exact or_congr_right (TauCeti.isEquiv_valuation_maximalPrime K).one_lt_iff_one_lt.symm

private noncomputable def kernelCompletionAddEquiv (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ellipticKernelOfReduction K E ≃+
      (completedIntegralCurve K E).kerReduction (TauCeti.maximalPrime K) :=
  let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
  { toFun := fun P ↦ ⟨pointCompletionEquiv K E P.1,
      (mem_ellipticKernelOfReduction_iff_mem_kerReduction K E P.1).mp P.2⟩
    invFun := fun Q ↦ ⟨(pointCompletionEquiv K E).symm Q.1,
      (mem_ellipticKernelOfReduction_iff_mem_kerReduction K E _).mpr (by simp [Q.2])⟩
    left_inv := fun P ↦ Subtype.ext ((pointCompletionEquiv K E).symm_apply_apply P.1)
    right_inv := fun Q ↦ Subtype.ext ((pointCompletionEquiv K E).apply_symm_apply Q.1)
    map_add' := fun P Q ↦ Subtype.ext (map_add (pointCompletionEquiv K E) P.1 Q.1) }

/-- The canonical formal-group parametrization $\varphi : \mathfrak{m}_K \xrightarrow{\sim}
E_1(K)$ identifying `UnitaryDoubling.valBall K 1` with `ellipticKernelOfReduction K E`
(`SerreNumber.tex`, Section 4.2). -/
noncomputable def formalGroupEquivKernelOfReduction (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    UnitaryDoubling.valBall K 1 ≃ ellipticKernelOfReduction K E :=
  (ballEquivFormalGroup K E).trans
    (((completedIntegralCurve K E).formalPointAddEquivKerReduction
      (TauCeti.maximalPrime K)).toEquiv.trans (kernelCompletionAddEquiv K E).symm.toEquiv)

@[simp] private theorem formalGroupEquivKernelOfReduction_zero (E : WeierstrassCurve K)
    [E.IsElliptic] [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    formalGroupEquivKernelOfReduction K E ⟨0, UnitaryDoubling.zero_mem_valBall 1⟩ = 0 := by
  change (kernelCompletionAddEquiv K E).symm
    ((completedIntegralCurve K E).formalPointAddEquivKerReduction (TauCeti.maximalPrime K)
      (ballEquivFormalGroup K E ⟨0, UnitaryDoubling.zero_mem_valBall 1⟩)) = 0
  rw [ballEquivFormalGroup_zero, map_zero, map_zero]

/-- The $k$-th formal-group filtration subgroup $E_k(K) \le E(K)$ ($k \ge 1$). -/
noncomputable def ellipticFiltration (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] (k : ℕ) :
    AddSubgroup E.toAffine.Point :=
  let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
  ((completedIntegralCurve K E).formalPointFiltration (TauCeti.maximalPrime K) k).comap
    (pointCompletionEquiv K E).toAddMonoidHom

@[simp] theorem ellipticFiltration_one (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ellipticFiltration K E 1 = ellipticKernelOfReduction K E := by
  let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
  ext P; rw [ellipticFiltration, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
    WeierstrassCurve.formalPointFiltration_one, mem_ellipticKernelOfReduction_iff_mem_kerReduction]

/-- Under `formalGroupEquivKernelOfReduction`, membership of the difference in $E_k(K)$ ($k \ge 1$)
corresponds to $x - a \in \mathfrak{m}_K^k = \mathrm{valBall}\ K\ k$. -/
theorem sub_mem_ellipticFiltration_iff (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {k : ℕ} (hk : 1 ≤ k) (a b : UnitaryDoubling.valBall K 1) :
    (formalGroupEquivKernelOfReduction K E a : E.toAffine.Point) -
        (formalGroupEquivKernelOfReduction K E b : E.toAffine.Point) ∈ ellipticFiltration K E k ↔
      (a : K) - (b : K) ∈ UnitaryDoubling.valBall K (k : ℤ) := by
  let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
  let C := completedIntegralCurve K E; let u := TauCeti.maximalPrime K
  let O_u := u.adicCompletionIntegers K; let m_u := IsLocalRing.maximalIdeal O_u
  have hmap (t : UnitaryDoubling.valBall K 1) :
      pointCompletionEquiv K E (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point) =
        C.formalPointHomAdicCompletion u (ballEquivFormalGroup K E t) := by
    change pointCompletionEquiv K E ((pointCompletionEquiv K E).symm
      (C.formalPointAddEquivKerReduction u (ballEquivFormalGroup K E t) :
        (C.baseChange (u.adicCompletion K)).toAffine.Point)) = _
    rw [(pointCompletionEquiv K E).apply_symm_apply]
    exact C.coe_formalPointAddEquivKerReduction_apply u (ballEquivFormalGroup K E t)
  rw [ellipticFiltration, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, map_sub,
    hmap a, hmap b, ← map_sub, WeierstrassCurve.mem_formalPointFiltration_iff]
  let d := ballEquivFormalGroup K E a - ballEquivFormalGroup K E b
  have hmem_filt : (∃ t : WeierstrassCurve.FormalGroupPoint C m_u, (t : O_u) ∈ m_u ^ k ∧
        C.formalPointHomAdicCompletion u t = C.formalPointHomAdicCompletion u d) ↔
      d ∈ WeierstrassCurve.FormalGroupPoint.filtration C m_u k :=
    ⟨fun ⟨_, htm, hteq⟩ ↦ WeierstrassCurve.FormalGroupPoint.mem_filtration.mpr
      (C.formalPointHomAdicCompletion_injective u hteq ▸ htm),
     fun hmem ↦ ⟨_, WeierstrassCurve.FormalGroupPoint.mem_filtration.mp hmem, rfl⟩⟩
  have hab_int : algebraMap K (u.adicCompletion K) ((a : K) - (b : K)) ∈ O_u :=
    (mem_adicCompletionIntegers_iff_mem_integer K _).mpr (sub_mem
      (mem_integer_of_mem_valuationBall_one K a.2) (mem_integer_of_mem_valuationBall_one K b.2))
  have hdiff : ((ballEquivFormalGroup K E a : O_u) - (ballEquivFormalGroup K E b : O_u)) =
      ⟨algebraMap K (u.adicCompletion K) ((a : K) - (b : K)), hab_int⟩ :=
    Subtype.ext (by dsimp only [u]; simp [completionRingEquiv_apply])
  rw [hmem_filt, sub_mem_filtration_iff_coe_sub_mem C hk, hdiff,
    mem_maximalIdeal_pow_adicCompletionIntegers_iff_mem_valuationBall K k _ hab_int]

private theorem coe_formalGroupEquivKernelOfReduction_of_ne_zero (E : WeierstrassCurve K)
    [E.IsElliptic] [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {t : UnitaryDoubling.valBall K 1} (ht0 : (t : K) ≠ 0) :
    ∃ hns : E.toAffine.Nonsingular ((t : K) / formalW_K K E t) (-1 / formalW_K K E t),
      (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point) =
        .some ((t : K) / formalW_K K E t) (-1 / formalW_K K E t) hns := by
  let _ : DecidableEq ((TauCeti.maximalPrime K).adicCompletion K) := Classical.decEq _
  let C := completedIntegralCurve K E; let u := TauCeti.maximalPrime K
  let P_fg := ballEquivFormalGroup K E t; have hP0 := ballEquivFormalGroup_val_ne_zero K E ht0
  have hfp : (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point) =
      (pointCompletionEquiv K E).symm (C.formalPoint (K := u.adicCompletion K)
        (u.isAdic_maximalIdeal_adicCompletionIntegers (K := K)) P_fg.property) := by
    change (pointCompletionEquiv K E).symm ((C.formalPointAddEquivKerReduction u P_fg :
      (C.baseChange (u.adicCompletion K)).toAffine.Point)) = _
    rw [C.coe_formalPointAddEquivKerReduction_apply u P_fg, C.formalPointHomAdicCompletion_apply]
  have hres_ne : (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point) ≠ 0 := by
    rw [hfp, ne_eq, AddEquiv.symm_apply_eq, map_zero, C.formalPoint_eq_zero_iff]; exact hP0
  obtain ⟨x, y, hns, heq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hres_ne
  have hmap_pt : pointCompletionEquiv K E (.some x y hns) = C.formalPoint
      (K := u.adicCompletion K) (u.isAdic_maximalIdeal_adicCompletionIntegers (K := K))
      P_fg.property := by rw [← heq, hfp, (pointCompletionEquiv K E).apply_symm_apply]
  have hw : completionRingEquiv K (formalW_K K E t) =
      algebraMap (u.adicCompletionIntegers K) (u.adicCompletion K) (C.formalWEval P_fg.val) :=
    (completionRingEquiv K).apply_symm_apply _
  have hx : x = (t : K) / formalW_K K E t := by
    have hx1 := congrArg WeierstrassCurve.Affine.Point.xCoord hmap_pt
    rw [xCoord_pointCompletionEquiv, WeierstrassCurve.Affine.Point.xCoord_some,
      C.xCoord_formalPoint _ P_fg.property hP0] at hx1
    exact (completionRingEquiv K).injective <| by dsimp only [u] at hw; rw [hx1, map_div₀, hw]; rfl
  have hy : y = -1 / formalW_K K E t := by
    have hy1 := congrArg WeierstrassCurve.Affine.Point.yCoord hmap_pt
    let f : K →+* u.adicCompletion K := (completionRingEquiv K).toRingHom
    have hf : Function.Injective f := (completionRingEquiv K).injective
    have hy_lhs : (pointCompletionEquiv K E (.some x y hns)).yCoord = completionRingEquiv K y := by
      change ((affinePointAddEquivOfEq (completedIntegralCurve_baseChange K E)).symm
        (WeierstrassCurve.Affine.Point.mapAlong f hf (.some x y hns))).yCoord = _
      rw [WeierstrassCurve.Affine.Point.mapAlong_some, affinePointAddEquivOfEq_symm_some,
        WeierstrassCurve.Affine.Point.yCoord_some]; rfl
    rw [hy_lhs, C.yCoord_formalPoint _ P_fg.property hP0] at hy1
    exact (completionRingEquiv K).injective <| by
      rw [hy1, map_div₀, map_neg, map_one, neg_div, one_div, hw]
  subst hx; subst hy; exact ⟨hns, heq⟩

theorem continuous_coe_formalGroupEquivKernelOfReduction (E : WeierstrassCurve K)
    [E.IsElliptic] [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    let _ := ellipticPointTopologicalSpace K E
    Continuous (fun t : UnitaryDoubling.valBall K 1 ↦
      (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point)) := by
  let _ := ellipticPointTopologicalSpace K E
  rw [continuous_induced_rng,
    WeierstrassCurve.Projective.Point.continuous_iff_continuous_toProjectivization_comp]
  let vec : UnitaryDoubling.valBall K 1 → Fin 3 → K := fun t ↦ ![(t : K), -1, formalW_K K E t]
  have hvec_cont : Continuous vec := continuous_pi fun i ↦ by fin_cases i <;>
    [exact continuous_subtype_val; exact continuous_const; exact continuous_formalW_K K E]
  have hvec_ne : ∀ t : UnitaryDoubling.valBall K 1, vec t ≠ 0 :=
    fun t h ↦ neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0) (congrFun h 1)
  have heq : (WeierstrassCurve.Projective.Point.toProjectivization ∘
      (WeierstrassCurve.Projective.Point.toAffineAddEquiv E.toProjective).symm ∘
      fun t : UnitaryDoubling.valBall K 1 ↦
        (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point)) =
      fun t ↦ Projectivization.mk K (vec t) (hvec_ne t) := by
    funext t; dsimp only [Function.comp_def]
    by_cases ht0 : (t : K) = 0
    · have ht_eq : t = ⟨0, UnitaryDoubling.zero_mem_valBall 1⟩ := Subtype.ext ht0
      rcases ht_eq with rfl
      rw [formalGroupEquivKernelOfReduction_zero, AddSubgroup.coe_zero, map_zero,
        WeierstrassCurve.Projective.Point.toProjectivization_zero]
      symm; rw [Projectivization.mk_eq_mk_iff']
      exact ⟨(-1 : Kˣ), by ext i; fin_cases i <;> simp [vec, formalW_K_zero]⟩
    · obtain ⟨hns, hpt⟩ := coe_formalGroupEquivKernelOfReduction_of_ne_zero K E ht0; rw [hpt]
      change WeierstrassCurve.Projective.Point.toProjectivization
        (WeierstrassCurve.Projective.Point.fromAffine
          (.some ((t : K) / formalW_K K E t) (-1 / formalW_K K E t) hns)) = _
      rw [WeierstrassCurve.Projective.Point.toProjectivization_fromAffine_some]
      have hw0 : formalW_K K E t ≠ 0 := fun hwz ↦
        (completedIntegralCurve K E).algebraMap_formalWEval_ne_zero
          (S := (TauCeti.maximalPrime K).adicCompletion K)
          ((TauCeti.maximalPrime K).isAdic_maximalIdeal_adicCompletionIntegers
            |>.isTopologicallyNilpotent_of_mem (ballEquivFormalGroup K E t).property)
          ((_root_.map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
            (ballEquivFormalGroup_val_ne_zero K E ht0))
          (by simpa [formalW_K] using congrArg (completionRingEquiv K) hwz)
      let u_w : Kˣ := (Units.mk0 (formalW_K K E t) hw0)⁻¹; rw [Projectivization.mk_eq_mk_iff']
      exact ⟨u_w, by ext i; fin_cases i <;> simp [vec, u_w, inv_mul_eq_div, neg_div, one_div, hw0]⟩
  rw [heq]; exact Projectivization.continuous_mk hvec_cont hvec_ne

/-- The formal-group parametrization $\varphi : \mathfrak{m}_K \simeq_t E_1(K)$ is a
homeomorphism between `UnitaryDoubling.valBall K 1` and `ellipticKernelOfReduction K E`. -/
noncomputable def formalGroupHomeomorphKernelOfReduction (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    @Homeomorph (UnitaryDoubling.valBall K 1) (ellipticKernelOfReduction K E)
      instTopologicalSpaceSubtype
      (@instTopologicalSpaceSubtype _ _ (ellipticPointTopologicalSpace K E)) :=
  let _ := ellipticPointTopologicalSpace K E
  let _ : T2Space E.toAffine.Point := ellipticPoint_t2Space K E
  let _ : CompactSpace (UnitaryDoubling.valBall K 1) :=
    isCompact_iff_compactSpace.mp (UnitaryDoubling.isCompact_valBall 1)
  Continuous.homeoOfEquivCompactToT2 (f := formalGroupEquivKernelOfReduction K E)
    ((continuous_coe_formalGroupEquivKernelOfReduction K E).subtype_mk _)

@[simp] theorem formalGroupHomeomorphKernelOfReduction_apply (E : WeierstrassCurve K)
    [E.IsElliptic] [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (t : UnitaryDoubling.valBall K 1) :
    formalGroupHomeomorphKernelOfReduction K E t = formalGroupEquivKernelOfReduction K E t := by
  unfold formalGroupHomeomorphKernelOfReduction; rfl

@[simp] theorem formalGroupHomeomorphKernelOfReduction_symm_apply (E : WeierstrassCurve K)
    [E.IsElliptic] [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (P : ellipticKernelOfReduction K E) :
    let _ := ellipticPointTopologicalSpace K E
    (formalGroupHomeomorphKernelOfReduction K E).symm P =
      (formalGroupEquivKernelOfReduction K E).symm P := by
  unfold formalGroupHomeomorphKernelOfReduction; rfl

theorem isCompact_ellipticKernelOfReduction (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    @IsCompact E.toAffine.Point (ellipticPointTopologicalSpace K E)
      (ellipticKernelOfReduction K E : Set E.toAffine.Point) := by
  let _ := ellipticPointTopologicalSpace K E; let φ := formalGroupEquivKernelOfReduction K E
  let _ : CompactSpace (UnitaryDoubling.valBall K 1) :=
    isCompact_iff_compactSpace.mp (UnitaryDoubling.isCompact_valBall 1)
  rw [show (ellipticKernelOfReduction K E : Set E.toAffine.Point) =
      Set.range (fun t : UnitaryDoubling.valBall K 1 ↦ (φ t : E.toAffine.Point)) from
    Set.ext fun P ↦ ⟨fun hP ↦ ⟨φ.symm ⟨P, hP⟩, congrArg Subtype.val (φ.apply_symm_apply _)⟩,
      fun ⟨t, ht⟩ ↦ ht ▸ (φ t).2⟩]
  exact isCompact_range (continuous_coe_formalGroupEquivKernelOfReduction K E)

theorem measurableSet_ellipticKernelOfReduction (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    @MeasurableSet E.toAffine.Point (ellipticPointMeasurableSpace K E)
      (ellipticKernelOfReduction K E : Set E.toAffine.Point) := by
  let _ := ellipticPointTopologicalSpace K E; let _ := ellipticPointMeasurableSpace K E
  let _ := ellipticPoint_borelSpace K E; let _ := ellipticPoint_t2Space K E
  exact (isCompact_ellipticKernelOfReduction K E).isClosed.measurableSet

theorem ellipticPoint_compactSpace (E : WeierstrassCurve K) [E.IsElliptic] :
    @CompactSpace E.toAffine.Point (ellipticPointTopologicalSpace K E) := by
  have hmin : ∀ (W : WeierstrassCurve K) [W.IsElliptic]
      [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring W]
      [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring W],
      @CompactSpace W.toAffine.Point (ellipticPointTopologicalSpace K W) := fun W _ _ _ ↦ by
    let _ := ellipticPointTopologicalSpace K W; let _ := ellipticPoint_isTopologicalAddGroup K W
    let rep : W.toAffine.Point ⧸ ellipticKernelOfReduction K W → W.toAffine.Point :=
      Function.surjInv QuotientAddGroup.mk_surjective
    have huniv : (Set.univ : Set W.toAffine.Point) =
        ⋃ q, (fun P ↦ rep q + P) '' (ellipticKernelOfReduction K W : Set _) := by
      ext P; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, true_iff]
      exact ⟨QuotientAddGroup.mk P, -rep (QuotientAddGroup.mk P) + P,
        QuotientAddGroup.eq.mp (Function.surjInv_eq QuotientAddGroup.mk_surjective _), by abel⟩
    exact isCompact_univ_iff.mp <| huniv ▸ isCompact_iUnion fun q ↦
      (isCompact_ellipticKernelOfReduction K W).image (continuous_const_add (rep q))
  obtain ⟨C, hC⟩ := E.exists_smul_eq_minimal (ValuativeRel.valuation K).valuationSubring
  have _ : WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring (C • E) :=
    hC ▸ inferInstance
  let _ := ellipticPointTopologicalSpace K (C • E)
  let _ := ellipticPointTopologicalSpace K E
  exact @Homeomorph.compactSpace _ _ (ellipticPointTopologicalSpace K (C • E))
    (ellipticPointTopologicalSpace K E) (hmin (C • E))
    ((ellipticPointHomeomorphProjective K (C • E)).trans
      ((WeierstrassCurve.Projective.Point.continuousAddEquivVariableChange
        E C).toHomeomorph.trans (ellipticPointHomeomorphProjective K E).symm))

end WithDecidable

end FormalGroupParametrization


end Papers.arxiv_2511_20631
