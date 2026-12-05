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


public import Papers.arxiv_2511_20631.EllipticFormalParam
public import TauCeti.MeasureTheory.Group.LocalFieldScaling
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic

/-!
# Invariant Differential Measures on Elliptic Curves over Local Fields

Formalizes the canonical invariant differential measure $\mu_E = |\omega|$ on an elliptic curve
$E(K)$ over a nonarchimedean local field $K$ (`SerreNumber.tex`, Section 4.2, lines 549–598,
`arXiv:2511.20631`), unconditionally under standard Lean axioms.
Néron model definitions, reduction subgroups, and formal-group parametrization live in
`EllipticNeron`, `EllipticReduction`, and `EllipticFormalParam`.

## Main declarations

* `ballMeasure`: normalized additive Haar measure restricted to `UnitaryDoubling.valBall K 1`.
* `ellipticKernelMeasure`: local formal-group Haar measure pushed forward to $E_1(K) \subseteq
  E(K)$, with $E_1(K)$-translation invariance.
* `ellipticCurveVolumeMeasure`, `ellipticCurveVolumeMeasure_translate`: invariant measure
  $\mu_E = |\omega|$ on $E(K)$ and full $E(K)$-translation invariance.
* `ellipticCurveVolumeMeasure_nonsingularSubgroup`, `measure_ellipticCurve_eq`: Weil's identity
  for $\mu_E(E_0(K))$ and Proposition 4.4 for $\mu_E(E(K))$.
* `exampleEllipticCurveQ3_measure_eq`: unconditional witness over $\mathbb{Q}_3$ verifying
  $\mu_E(E(\mathbb{Q}_3)) = 4 / 3$.
-/

public section

namespace Papers.arxiv_2511_20631

open PaperLib
open Filter MeasureTheory Measure Set Topology ValuativeRel IsLocalRing
open scoped ENNReal NNReal Pointwise WithZero

/-! ### 1. Canonical Invariant Measure $\mu_E = |\omega|$ and Proposition 4.4 -/

section EllipticCurveMeasure

section BallMeasure

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Normalized additive Haar measure restricted to `UnitaryDoubling.valBall K 1`. -/
noncomputable def ballMeasure : Measure (UnitaryDoubling.valBall K 1) :=
  (UnitaryDoubling.localFieldAddHaar K).comap Subtype.val

theorem ballMeasure_apply (s : Set (UnitaryDoubling.valBall K 1)) :
    ballMeasure K s = UnitaryDoubling.localFieldAddHaar K (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe (LocalField.measurableSet_valBall 1)).comap_apply
    (UnitaryDoubling.localFieldAddHaar K) s

theorem ballMeasure_univ : ballMeasure K Set.univ = (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := by
  rw [ballMeasure_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    UnitaryDoubling.localFieldAddHaar_valBall, ENNReal.zpow_neg, zpow_one]

private def valuationSubBallFamily : Set (Set (UnitaryDoubling.valBall K 1)) :=
  {s | ∃ (a : UnitaryDoubling.valBall K 1) (m : ℕ), 1 ≤ m ∧
    s = Subtype.val ⁻¹' ((a : K) +ᵥ UnitaryDoubling.valBall K (m : ℤ))}

omit [MeasurableSpace K] [BorelSpace K] in
private theorem isPiSystem_valuationSubBall : IsPiSystem (valuationSubBallFamily K) := by
  rintro s₁ ⟨a₁, m₁, hm₁, rfl⟩ s₂ ⟨a₂, m₂, hm₂, rfl⟩ ⟨t, ht₁, ht₂⟩
  have hsub {a b : K} {m n : ℕ} (hmn : m ≤ n)
      (ha : (t : K) - a ∈ UnitaryDoubling.valBall K (m : ℤ))
      (hb : (t : K) - b ∈ UnitaryDoubling.valBall K (n : ℤ)) :
      b +ᵥ UnitaryDoubling.valBall K (n : ℤ) ⊆ a +ᵥ UnitaryDoubling.valBall K (m : ℤ) := by
    rintro x ⟨d, hd, rfl⟩
    refine ⟨d - ((t : K) - b) + ((t : K) - a), UnitaryDoubling.add_mem_valBall
      (UnitaryDoubling.sub_mem_valBall (LocalField.valBall_antitone
        (Int.ofNat_le.mpr hmn) hd) (LocalField.valBall_antitone
        (Int.ofNat_le.mpr hmn) hb)) ha, by dsimp only; rw [vadd_eq_add, vadd_eq_add]; ring⟩
  have hmem {a : K} {m : ℕ} (ht : t ∈ Subtype.val ⁻¹' (a +ᵥ UnitaryDoubling.valBall K (m : ℤ))) :
      (t : K) - a ∈ UnitaryDoubling.valBall K (m : ℤ) := by
    obtain ⟨d, hd, hdt⟩ := ht; dsimp only at hdt; rw [vadd_eq_add] at hdt
    exact (sub_eq_of_eq_add' hdt.symm).symm ▸ hd
  rcases le_total m₁ m₂ with hle | hle
  · exact ⟨a₂, m₂, hm₂, Set.inter_eq_right.mpr (Set.preimage_mono (hsub hle (hmem ht₁) (hmem ht₂)))⟩
  · exact ⟨a₁, m₁, hm₁, Set.inter_eq_left.mpr (Set.preimage_mono (hsub hle (hmem ht₂) (hmem ht₁)))⟩

omit [MeasurableSpace K] [BorelSpace K] in
private theorem borel_valuationBall_eq_generateFrom :
    borel (UnitaryDoubling.valBall K 1) =
      MeasurableSpace.generateFrom (valuationSubBallFamily K) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine MeasurableSpace.generateFrom_le fun U (hUo : IsOpen U) ↦ ?_
    have hball : ∀ x : U, ∃ m : ℕ, 1 ≤ m ∧
        Subtype.val ⁻¹' ((x.1 : K) +ᵥ UnitaryDoubling.valBall K (m : ℤ)) ⊆ U := fun x ↦ by
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
      obtain ⟨n, hn⟩ := LocalField.exists_valBall_subset_of_mem_nhds_zero <|
        (continuous_const_add (x.1 : K)).continuousAt.preimage_mem_nhds
          (by simpa using hVo.mem_nhds x.2)
      refine ⟨max 1 n.toNat, le_max_left _ _, fun y ⟨d, hd, hdy⟩ ↦ ?_⟩
      have hdn := LocalField.valBall_antitone
        (le_trans (Int.self_le_toNat n) (Nat.cast_le.mpr (le_max_right 1 n.toNat))) hd
      have hyx : (y : K) = (x.1 : K) + d := by simpa [vadd_eq_add] using hdy.symm
      simpa [hyx] using hn hdn
    choose m hm1 hm_sub using hball
    let f (x : U) : Set (UnitaryDoubling.valBall K 1) :=
      Subtype.val ⁻¹' ((x.1 : K) +ᵥ UnitaryDoubling.valBall K (m x : ℤ))
    have hU : U = ⋃ x : U, f x := Set.Subset.antisymm (fun y hy ↦ Set.mem_iUnion.mpr
      ⟨⟨y, hy⟩, Set.mem_preimage.mpr ⟨0, UnitaryDoubling.zero_mem_valBall _, by simp⟩⟩)
      (Set.iUnion_subset hm_sub)
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable f fun x ↦
      ((UnitaryDoubling.isOpen_valBall (m x : ℤ)).vadd (x.1 : K)).preimage continuous_subtype_val
    rw [hU, ← hTU]; exact MeasurableSet.biUnion hTc fun x _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨x.1, m x, hm1 x, rfl⟩
  · rintro s ⟨a, m, _, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom
      (((UnitaryDoubling.isOpen_valBall (m : ℤ)).vadd (a : K)).preimage continuous_subtype_val)

private theorem ballMeasure_subBall (a : UnitaryDoubling.valBall K 1) {m : ℕ} (hm : 1 ≤ m) :
    ballMeasure K (Subtype.val ⁻¹' ((a : K) +ᵥ UnitaryDoubling.valBall K (m : ℤ))) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(m : ℤ)) := by
  have hsub : (a : K) +ᵥ UnitaryDoubling.valBall K (m : ℤ) ⊆ UnitaryDoubling.valBall K 1 :=
    fun x ⟨_, hd, h⟩ ↦ h ▸ UnitaryDoubling.add_mem_valBall a.2
      (LocalField.valBall_antitone (by exact_mod_cast hm) hd)
  rw [ballMeasure_apply, Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hsub hx⟩, rfl⟩,
    measure_vadd, UnitaryDoubling.localFieldAddHaar_valBall]

end BallMeasure

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K]

/-- The local formal-group Haar measure on $E_1(K) \subseteq E(K)$, pushed forward from
`(UnitaryDoubling.localFieldAddHaar K).restrict (UnitaryDoubling.valBall K 1)` along
`formalGroupEquivKernelOfReduction K E`. -/
noncomputable def ellipticKernelMeasure (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    @Measure E.toAffine.Point (ellipticPointMeasurableSpace K E) :=
  let _ := ellipticPointMeasurableSpace K E
  let _ : MeasurableSpace K := borel K; let _ : BorelSpace K := ⟨rfl⟩
  Measure.map (fun t : UnitaryDoubling.valBall K 1 ↦
    (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point)) (ballMeasure K)

theorem ellipticKernelMeasure_apply (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (s : Set E.toAffine.Point) :
    ellipticKernelMeasure K E s =
      (let _ : MeasurableSpace K := borel K; let _ : BorelSpace K := ⟨rfl⟩
       ballMeasure K (formalGroupEquivKernelOfReduction K E ⁻¹' (Subtype.val ⁻¹' s))) := by
  let _ := ellipticPointTopologicalSpace K E; let _ := ellipticPointMeasurableSpace K E
  let _ := ellipticPoint_borelSpace K E; let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩; rw [ellipticKernelMeasure]
  have hfun : (fun t : UnitaryDoubling.valBall K 1 ↦
      (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point)) =
      Subtype.val ∘ ⇑(formalGroupHomeomorphKernelOfReduction K E) :=
    funext fun t ↦ by simp
  rw [hfun]
  have heq := ((MeasurableEmbedding.subtype_coe (measurableSet_ellipticKernelOfReduction K E)).comp
    (formalGroupHomeomorphKernelOfReduction K E).measurableEmbedding).map_apply (ballMeasure K) s
  dsimp only
  refine heq.trans ?_
  congr 1
  ext t
  simp

theorem ellipticKernelMeasure_kernelOfReduction (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ellipticKernelMeasure K E (ellipticKernelOfReduction K E : Set E.toAffine.Point) =
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := by
  rw [ellipticKernelMeasure_apply]; dsimp only
  let _ : MeasurableSpace K := borel K; let _ : BorelSpace K := ⟨rfl⟩
  rw [show formalGroupEquivKernelOfReduction K E ⁻¹' (Subtype.val ⁻¹'
    (ellipticKernelOfReduction K E : Set E.toAffine.Point)) = Set.univ from Set.ext fun _ ↦ by simp]
  exact ballMeasure_univ K

theorem ellipticKernelMeasure_eq_zero_of_disjoint (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {s : Set E.toAffine.Point}
    (hs : Disjoint s (ellipticKernelOfReduction K E : Set E.toAffine.Point)) :
    ellipticKernelMeasure K E s = 0 := by
  rw [ellipticKernelMeasure_apply]; dsimp only
  rw [show Subtype.val ⁻¹' s = (∅ : Set (ellipticKernelOfReduction K E)) from
    Set.ext fun ⟨_, hP⟩ ↦ ⟨fun h ↦ hs.le_bot ⟨h, hP⟩, False.elim⟩]; simp

/-- Translation invariance of `ellipticKernelMeasure K E` under $E_1(K)$, proved via formal-group
filtration cosets and $\pi$-$\lambda$ uniqueness. -/
theorem ellipticKernelMeasure_translate_of_mem (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {Q : E.toAffine.Point} (hQ : Q ∈ ellipticKernelOfReduction K E) :
    let _ := ellipticPointMeasurableSpace K E
    (ellipticKernelMeasure K E).map (fun P ↦ Q + P) = ellipticKernelMeasure K E := by
  dsimp only; let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPointMeasurableSpace K E; let _ := ellipticPoint_borelSpace K E
  let _ := ellipticPoint_isTopologicalAddGroup K E; let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩; let φ := formalGroupEquivKernelOfReduction K E
  let TQ : UnitaryDoubling.valBall K 1 → UnitaryDoubling.valBall K 1 :=
    fun t ↦ φ.symm (⟨Q, hQ⟩ + φ t)
  have hTQ_cont : Continuous TQ := by
    refine ((formalGroupHomeomorphKernelOfReduction K E).symm.continuous.comp
      ((((continuous_const_add Q).comp
        (continuous_coe_formalGroupEquivKernelOfReduction K E))).subtype_mk
          fun t ↦ (ellipticKernelOfReduction K E).add_mem hQ (φ t).2)).congr fun t ↦ ?_
    simp only [Function.comp_apply, formalGroupHomeomorphKernelOfReduction_symm_apply]
    exact congrArg φ.symm (Subtype.ext rfl)
  have hcomp : (fun P ↦ Q + P) ∘ (fun t : UnitaryDoubling.valBall K 1 ↦ (φ t : E.toAffine.Point)) =
      (fun t : UnitaryDoubling.valBall K 1 ↦ (φ t : E.toAffine.Point)) ∘ TQ :=
    funext fun t ↦ by simp only [Function.comp_def, TQ, Equiv.apply_symm_apply]; rfl
  rw [ellipticKernelMeasure, Measure.map_map (measurable_ellipticPointTranslate K E Q)
    (continuous_coe_formalGroupEquivKernelOfReduction K E).measurable, hcomp,
    ← Measure.map_map (continuous_coe_formalGroupEquivKernelOfReduction K E).measurable
      hTQ_cont.measurable]; congr 1
  refine Measure.ext_of_generateFrom_of_iUnion (valuationSubBallFamily K) (fun _ ↦ Set.univ)
    (BorelSpace.measurable_eq.trans (borel_valuationBall_eq_generateFrom K))
    (isPiSystem_valuationSubBall K) (Set.iUnion_const _)
    (fun _ ↦ ⟨⟨0, UnitaryDoubling.zero_mem_valBall 1⟩, 1, le_rfl, by ext x; simp⟩) (fun _ ↦ by
      rw [Measure.map_apply hTQ_cont.measurable .univ, Set.preimage_univ, ballMeasure_univ]
      exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) ?_
  rintro s ⟨a, m, hm, rfl⟩
  have hs_m : MeasurableSet (Subtype.val ⁻¹' ((a : K) +ᵥ UnitaryDoubling.valBall K (m : ℤ)) :
      Set (UnitaryDoubling.valBall K 1)) := ((UnitaryDoubling.isOpen_valBall
    (m : ℤ)).vadd (a : K)).measurableSet.preimage continuous_subtype_val.measurable
  let a' : UnitaryDoubling.valBall K 1 := φ.symm (φ a - ⟨Q, hQ⟩)
  have hpre : TQ ⁻¹' (Subtype.val ⁻¹' ((a : K) +ᵥ UnitaryDoubling.valBall K (m : ℤ))) =
      Subtype.val ⁻¹' ((a' : K) +ᵥ UnitaryDoubling.valBall K (m : ℤ)) := by
    ext t; simp only [Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
    have hmem_iff (c x : UnitaryDoubling.valBall K 1) :
        (∃ d ∈ UnitaryDoubling.valBall K (m : ℤ), (c : K) + d = (x : K)) ↔
          (x : K) - (c : K) ∈ UnitaryDoubling.valBall K (m : ℤ) :=
      ⟨fun ⟨_, hd, hdx⟩ ↦ (sub_eq_of_eq_add' hdx.symm).symm ▸ hd,
        fun hsub ↦ ⟨(x : K) - (c : K), hsub, add_sub_cancel _ _⟩⟩
    rw [hmem_iff a (TQ t), hmem_iff a' t, ← sub_mem_ellipticFiltration_iff K E hm t a',
      ← sub_mem_ellipticFiltration_iff K E hm (TQ t) a]
    have h1 : (φ (TQ t) : E.toAffine.Point) = Q + (φ t : E.toAffine.Point) :=
      congrArg Subtype.val (φ.apply_symm_apply _)
    have h2 : (φ a' : E.toAffine.Point) = (φ a : E.toAffine.Point) - Q :=
      congrArg Subtype.val (φ.apply_symm_apply _)
    rw [h1, h2, show Q + (φ t : E.toAffine.Point) - (φ a : E.toAffine.Point) =
      (φ t : E.toAffine.Point) - ((φ a : E.toAffine.Point) - Q) by abel]
  rw [Measure.map_apply hTQ_cont.measurable hs_m, hpre, ballMeasure_subBall K a' hm,
    ballMeasure_subBall K a hm]

/-- Canonical measure $\mu_E = |\omega|$ on $E(K)$ (`SerreNumber.tex:569-598`), summing
translates of `ellipticKernelMeasure K E` over $E(K) / E_1(K)$. -/
@[expose] noncomputable def ellipticCurveVolumeMeasure (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    @Measure E.toAffine.Point (ellipticPointMeasurableSpace K E) :=
  let _ := ellipticPointMeasurableSpace K E
  let rep : E.toAffine.Point ⧸ ellipticKernelOfReduction K E → E.toAffine.Point :=
    Function.surjInv QuotientAddGroup.mk_surjective
  Measure.sum fun q ↦ (ellipticKernelMeasure K E).map (fun R ↦ rep q + R)

/-- Definitional formula for `ellipticCurveVolumeMeasure`. -/
theorem ellipticCurveVolumeMeasure_def (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ellipticCurveVolumeMeasure K E = let _ := ellipticPointMeasurableSpace K E
    Measure.sum fun q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E ↦
      (ellipticKernelMeasure K E).map
        (fun R ↦ Function.surjInv QuotientAddGroup.mk_surjective q + R) := rfl

private theorem ellipticKernelMeasure_map_eq_of_mk_eq (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {P₁ P₂ : E.toAffine.Point}
    (h : (QuotientAddGroup.mk P₁ : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) =
      QuotientAddGroup.mk P₂) :
    let _ := ellipticPointMeasurableSpace K E
    (ellipticKernelMeasure K E).map (fun R ↦ P₁ + R) =
      (ellipticKernelMeasure K E).map (fun R ↦ P₂ + R) := by
  dsimp only; let _ := ellipticPointMeasurableSpace K E
  rw [show (fun R ↦ P₁ + R) = (fun R ↦ P₂ + R) ∘ (fun R ↦ (-P₂ + P₁) + R) from
      funext fun R ↦ by dsimp only [Function.comp_def]; abel,
    ← Measure.map_map (measurable_ellipticPointTranslate K E P₂)
      (measurable_ellipticPointTranslate K E (-P₂ + P₁)),
    ellipticKernelMeasure_translate_of_mem K E (QuotientAddGroup.eq.mp h.symm)]

/-- Full translation invariance of $\mu_E$: for every $P \in E(K)$, $(P + \cdot)_* \mu_E = \mu_E$
(`SerreNumber.tex`, line 571). -/
theorem ellipticCurveVolumeMeasure_translate (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (P : E.toAffine.Point) :
    let _ := ellipticPointMeasurableSpace K E
    (ellipticCurveVolumeMeasure K E).map (fun Q ↦ P + Q) = ellipticCurveVolumeMeasure K E := by
  dsimp only; let _ := ellipticPointMeasurableSpace K E
  let rep : E.toAffine.Point ⧸ ellipticKernelOfReduction K E → E.toAffine.Point :=
    Function.surjInv QuotientAddGroup.mk_surjective
  rw [ellipticCurveVolumeMeasure, Measure.map_sum
    (measurable_ellipticPointTranslate K E P).aemeasurable]
  let σ := Equiv.addLeft (QuotientAddGroup.mk P :
    E.toAffine.Point ⧸ ellipticKernelOfReduction K E)
  refine Measure.ext fun s hs ↦ ?_; rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  have hterm (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) :
      ((ellipticKernelMeasure K E).map (fun R ↦ rep q + R)).map (fun Q ↦ P + Q) =
        (ellipticKernelMeasure K E).map (fun R ↦ rep (σ q) + R) := by
    rw [Measure.map_map (measurable_ellipticPointTranslate K E P) (measurable_ellipticPointTranslate
      K E (rep q)), show (fun Q ↦ P + Q) ∘ (fun R ↦ rep q + R) = fun R ↦ (P + rep q) + R from
      funext fun R ↦ by dsimp only [Function.comp_def]; abel]
    apply ellipticKernelMeasure_map_eq_of_mk_eq K E
    change QuotientAddGroup.mk (P + rep q) = QuotientAddGroup.mk (rep (QuotientAddGroup.mk P + q))
    rw [QuotientAddGroup.mk_add, Function.surjInv_eq QuotientAddGroup.mk_surjective,
      Function.surjInv_eq QuotientAddGroup.mk_surjective]
  dsimp only [rep] at hterm
  exact (tsum_congr fun q ↦ congrArg (fun μ : Measure E.toAffine.Point ↦ μ s) (hterm q)).trans
    (σ.tsum_eq fun q ↦ ((ellipticKernelMeasure K E).map
      (fun R ↦ Function.surjInv QuotientAddGroup.mk_surjective q + R)) s)

private theorem ellipticCurveVolumeMeasure_kernelOfReduction (E : WeierstrassCurve K)
    [E.IsElliptic] [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    ellipticCurveVolumeMeasure K E (ellipticKernelOfReduction K E : Set E.toAffine.Point) =
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := by
  let _ := ellipticPointMeasurableSpace K E
  let rep : E.toAffine.Point ⧸ ellipticKernelOfReduction K E → E.toAffine.Point :=
    Function.surjInv QuotientAddGroup.mk_surjective
  rw [ellipticCurveVolumeMeasure, Measure.sum_apply _ (measurableSet_ellipticKernelOfReduction K E),
    tsum_eq_single (0 : E.toAffine.Point ⧸ ellipticKernelOfReduction K E)]
  · rw [ellipticKernelMeasure_map_eq_of_mk_eq K E ((Function.surjInv_eq
      QuotientAddGroup.mk_surjective 0).trans (QuotientAddGroup.mk_zero _).symm)]
    simp only [zero_add]; change (Measure.map id (ellipticKernelMeasure K E)) _ = _
    rw [Measure.map_id]; exact ellipticKernelMeasure_kernelOfReduction K E
  · intro q hq; rw [Measure.map_apply (measurable_ellipticPointTranslate K E (rep q))
      (measurableSet_ellipticKernelOfReduction K E)]
    refine ellipticKernelMeasure_eq_zero_of_disjoint K E
      (Set.disjoint_left.mpr fun R hR hRK ↦ hq ?_)
    have hmem : -(rep q) + 0 ∈ ellipticKernelOfReduction K E := by
      rw [add_zero]
      have hsub := (ellipticKernelOfReduction K E).neg_mem
        ((ellipticKernelOfReduction K E).sub_mem hR hRK)
      rwa [show -((rep q + R) - R) = -(rep q) by abel] at hsub
    exact (Function.surjInv_eq QuotientAddGroup.mk_surjective q).symm.trans
      (QuotientAddGroup.eq.mpr hmem)

private theorem ellipticCurveVolumeMeasure_subgroup_eq (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {H₁ H₂ : AddSubgroup E.toAffine.Point} (hle : H₁ ≤ H₂)
    (hm₁ : @MeasurableSet E.toAffine.Point (ellipticPointMeasurableSpace K E) (H₁ : Set _))
    (hfin : Finite (H₂ ⧸ H₁.addSubgroupOf H₂)) :
    let _ := ellipticPointMeasurableSpace K E
    MeasurableSet (H₂ : Set E.toAffine.Point) ∧
      ellipticCurveVolumeMeasure K E (H₂ : Set E.toAffine.Point) =
        (Nat.card (H₂ ⧸ H₁.addSubgroupOf H₂) : ℝ≥0∞) *
          ellipticCurveVolumeMeasure K E (H₁ : Set E.toAffine.Point) := by
  let _ := ellipticPointMeasurableSpace K E; let M := H₁.addSubgroupOf H₂
  let _ : Fintype (H₂ ⧸ M) := Fintype.ofFinite _
  let rep₀ : H₂ ⧸ M → H₂ := Function.surjInv QuotientAddGroup.mk_surjective
  let piece (q : H₂ ⧸ M) : Set E.toAffine.Point :=
    (fun P ↦ -(rep₀ q : E.toAffine.Point) + P) ⁻¹' (H₁ : Set E.toAffine.Point)
  have hunion : (H₂ : Set E.toAffine.Point) = ⋃ q, piece q := by
    ext P; simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_preimage, piece]
    refine ⟨fun hP ↦ ⟨QuotientAddGroup.mk ⟨P, hP⟩, (@QuotientAddGroup.eq _ _ M _ _).mp
      (Function.surjInv_eq QuotientAddGroup.mk_surjective _)⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    rw [← add_neg_cancel_left (rep₀ q : E.toAffine.Point) P]; exact H₂.add_mem (rep₀ q).2 (hle hq)
  have hdisj : Pairwise (Function.onFun Disjoint piece) := fun q₁ q₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; rintro P h1 h2; apply hne
    have hdiff : -(rep₀ q₂) + rep₀ q₁ ∈ M := by
      change ((-(rep₀ q₂) + rep₀ q₁ : H₂) : E.toAffine.Point) ∈ H₁
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, show -(rep₀ q₂ : E.toAffine.Point) +
        (rep₀ q₁ : E.toAffine.Point) = (-(rep₀ q₂ : E.toAffine.Point) + P) -
          (-(rep₀ q₁ : E.toAffine.Point) + P) by abel]; exact H₁.sub_mem h2 h1
    exact (Function.surjInv_eq QuotientAddGroup.mk_surjective q₁).symm.trans
      (((@QuotientAddGroup.eq _ _ M _ _).mpr hdiff).symm.trans
        (Function.surjInv_eq QuotientAddGroup.mk_surjective q₂))
  have hm (q : H₂ ⧸ M) : MeasurableSet (piece q) :=
    (measurable_ellipticPointTranslate K E (-(rep₀ q : E.toAffine.Point))) hm₁
  have hpiece (q : H₂ ⧸ M) : ellipticCurveVolumeMeasure K E (piece q) =
      ellipticCurveVolumeMeasure K E (H₁ : Set E.toAffine.Point) := by
    have htr := congrArg (fun μ : Measure E.toAffine.Point ↦ μ (H₁ : Set E.toAffine.Point))
      (ellipticCurveVolumeMeasure_translate K E (-(rep₀ q : E.toAffine.Point)))
    rwa [Measure.map_apply (measurable_ellipticPointTranslate K E _) hm₁] at htr
  refine ⟨hunion ▸ MeasurableSet.iUnion hm, ?_⟩
  rw [hunion, measure_iUnion hdisj hm]; simp_rw [hpiece]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]

/-- **Weil's identity** (`SerreNumber.tex:595`): the volume of $E_0(K)$ under $\mu_E = |\omega|$
equals $\lvert \overline{E}_{\mathrm{ns}}(k) \rvert / q$. -/
theorem ellipticCurveVolumeMeasure_nonsingularSubgroup (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    (ellipticCurveVolumeMeasure K E).real (ellipticNonsingularSubgroup K E : Set E.toAffine.Point) =
      (Nat.card ((WeierstrassCurve.integralModel
          (ValuativeRel.valuation K).valuationSubring E).map
        (residue (ValuativeRel.valuation K).valuationSubring)).toAffine.Point : ℝ) /
        (Nat.card 𝓀[K] : ℝ) := by
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]; let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have hvol := (ellipticCurveVolumeMeasure_subgroup_eq K E
    (ellipticKernelOfReduction_le_nonsingularSubgroup K E) (measurableSet_ellipticKernelOfReduction
      K E) (Finite.of_equiv _ (ellipticNonsingularQuotientEquiv K E).toEquiv.symm)).2
  rw [measureReal_def, hvol, ellipticCurveVolumeMeasure_kernelOfReduction K E,
    show Nat.card (ellipticNonsingularSubgroup K E ⧸
      (ellipticKernelOfReduction K E).addSubgroupOf (ellipticNonsingularSubgroup K E)) =
      Nat.card ((WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring E).map
        (residue (ValuativeRel.valuation K).valuationSubring)).toAffine.Point from
      relIndex_ellipticKernelOfReduction K E,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv]

/-- **Proposition 4.4** (`SerreNumber.tex:586-596`):
For any minimal elliptic curve $E / K$ over a nonarchimedean local field $K$,
$\mu_E(E(K)) = [E(K) : E_0(K)] \cdot \lvert \overline{E}_{\mathrm{ns}}(k) \rvert / q$. -/
theorem measure_ellipticCurve_eq (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E] :
    (ellipticCurveVolumeMeasure K E).real Set.univ =
      ((ellipticNonsingularSubgroup K E).index : ℝ) *
        ((Nat.card ((WeierstrassCurve.integralModel
            (ValuativeRel.valuation K).valuationSubring E).map
          (residue (ValuativeRel.valuation K).valuationSubring)).toAffine.Point : ℝ) /
          (Nat.card 𝓀[K] : ℝ)) := by
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]; let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have hm0 := (ellipticCurveVolumeMeasure_subgroup_eq K E
    (ellipticKernelOfReduction_le_nonsingularSubgroup K E) (measurableSet_ellipticKernelOfReduction
      K E) (Finite.of_equiv _ (ellipticNonsingularQuotientEquiv K E).toEquiv.symm)).1
  have hidx : Nat.card ((⊤ : AddSubgroup E.toAffine.Point) ⧸
      (ellipticNonsingularSubgroup K E).addSubgroupOf ⊤) =
      (ellipticNonsingularSubgroup K E).index := AddSubgroup.relIndex_top_right _
  have hvol := (ellipticCurveVolumeMeasure_subgroup_eq K E
    (le_top : ellipticNonsingularSubgroup K E ≤ ⊤) hm0
    (Nat.finite_of_card_ne_zero (hidx ▸ AddSubgroup.FiniteIndex.index_ne_zero))).2
  rw [measureReal_def, ← AddSubgroup.coe_top (G := E.toAffine.Point), hvol, hidx,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def,
    ellipticCurveVolumeMeasure_nonsingularSubgroup K E]

end EllipticCurveMeasure

/-! ### 2. Unconditional Witness over $\mathbb{Q}_3$ -/

section Q3Witness

/-- Minimal integral elliptic curve $E : y^2 = x^3 + x$ over $\mathbb{Q}_3$ ($\Delta = -64$). -/
@[expose] noncomputable def exampleEllipticCurveQ3 : WeierstrassCurve ℚ_[3] := ⟨0, 0, 0, 1, 0⟩

private noncomputable def exampleEllipticCurveQ3Int :
    WeierstrassCurve (ValuativeRel.valuation ℚ_[3]).valuationSubring := ⟨0, 0, 0, 1, 0⟩

private theorem exampleEllipticCurveQ3_eq_baseChange :
    exampleEllipticCurveQ3 = exampleEllipticCurveQ3Int.baseChange ℚ_[3] := by
  ext <;> simp [exampleEllipticCurveQ3, exampleEllipticCurveQ3Int]

private theorem exampleEllipticCurveQ3Int_isUnit_Δ : IsUnit exampleEllipticCurveQ3Int.Δ := by
  have hΔ : exampleEllipticCurveQ3Int.Δ = (-64 : ℤ) := by
    simp [exampleEllipticCurveQ3Int, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  obtain ⟨u, hu⟩ := Padic.isUnit_intCast_integerRing (p := 3) (m := -64) (by norm_num)
  let uinv : 𝒪[ℚ_[3]] := (u⁻¹ : (𝒪[ℚ_[3]])ˣ)
  rw [hΔ]; refine ⟨⟨⟨(u : ℚ_[3]), (u : 𝒪[ℚ_[3]]).2⟩, ⟨(uinv : ℚ_[3]), uinv.2⟩,
    Subtype.ext (congrArg Subtype.val u.mul_inv), Subtype.ext (congrArg Subtype.val u.inv_mul)⟩,
    Subtype.ext (by simpa using congrArg Subtype.val hu)⟩

theorem exampleEllipticCurveQ3_isElliptic : exampleEllipticCurveQ3.IsElliptic := by
  rw [exampleEllipticCurveQ3_eq_baseChange, WeierstrassCurve.isElliptic_iff]
  change IsUnit (exampleEllipticCurveQ3Int.map (algebraMap _ ℚ_[3])).Δ
  rw [WeierstrassCurve.map_Δ]; exact exampleEllipticCurveQ3Int_isUnit_Δ.map _

theorem exampleEllipticCurveQ3_isIntegral :
    WeierstrassCurve.IsIntegral (ValuativeRel.valuation ℚ_[3]).valuationSubring
      exampleEllipticCurveQ3 := ⟨exampleEllipticCurveQ3Int, exampleEllipticCurveQ3_eq_baseChange⟩

/-- Unconditional concrete witness verifying Proposition 4.4 on $E : y^2 = x^3 + x$ over
$\mathbb{Q}_3$: $[E(\mathbb{Q}_3) : E_0(\mathbb{Q}_3)] = 1$,
$\lvert \overline{E}(\mathbb{F}_3) \rvert = 4$, and $\mu_E(E(\mathbb{Q}_3)) = 4 / 3$. -/
theorem exampleEllipticCurveQ3_measure_eq :
    let _ : DecidableEq ℚ_[3] := Classical.decEq _
    let _ : exampleEllipticCurveQ3.IsElliptic := exampleEllipticCurveQ3_isElliptic
    let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation ℚ_[3]).valuationSubring
        exampleEllipticCurveQ3 := exampleEllipticCurveQ3_isIntegral
    (ellipticCurveVolumeMeasure ℚ_[3] exampleEllipticCurveQ3).real Set.univ = (4 : ℝ) / 3 := by
  dsimp only; let _ : DecidableEq ℚ_[3] := Classical.decEq _
  let _ : exampleEllipticCurveQ3.IsElliptic := exampleEllipticCurveQ3_isElliptic
  let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation ℚ_[3]).valuationSubring
      exampleEllipticCurveQ3 := exampleEllipticCurveQ3_isIntegral
  let R := (ValuativeRel.valuation ℚ_[3]).valuationSubring
  have _ : WeierstrassCurve.IsMinimal R exampleEllipticCurveQ3 :=
    exampleEllipticCurveQ3_eq_baseChange ▸
      WeierstrassCurve.isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ R exampleEllipticCurveQ3Int
        (Or.inl exampleEllipticCurveQ3Int_isUnit_Δ)
  have hIntEq :=
    WeierstrassCurve.integralModel_eq_of_baseChange_eq exampleEllipticCurveQ3_eq_baseChange.symm
  have _ : (WeierstrassCurve.integralModel R exampleEllipticCurveQ3).IsElliptic := by
    rw [hIntEq, WeierstrassCurve.isElliptic_iff]; exact exampleEllipticCurveQ3Int_isUnit_Δ
  have hidx : (ellipticNonsingularSubgroup ℚ_[3] exampleEllipticCurveQ3).index = 1 := by
    rw [ellipticNonsingularSubgroup_eq_top]; simp
  let E_red := (WeierstrassCurve.integralModel R exampleEllipticCurveQ3).map (residue R)
  have hcard_k : Nat.card 𝓀[ℚ_[3]] = 3 := Padic.natCard_residueField (p := 3)
  let _ : DecidableEq 𝓀[ℚ_[3]] := Classical.decEq _; let _ : Fintype 𝓀[ℚ_[3]] := Fintype.ofFinite _
  have hfk : Fintype.card 𝓀[ℚ_[3]] = 3 := Nat.card_eq_fintype_card.symm.trans hcard_k
  have hchar : (3 : 𝓀[ℚ_[3]]) = 0 := by
    simpa [nsmul_eq_mul, hfk] using (@card_nsmul_eq_zero 𝓀[ℚ_[3]] _ _ 1)
  have h2eq : (2 : 𝓀[ℚ_[3]]) = -1 := eq_neg_of_add_eq_zero_left (by norm_num; exact hchar)
  have h1eq_neg2 : (1 : 𝓀[ℚ_[3]]) = -2 := by rw [h2eq, neg_neg]
  have h2ne0 : (2 : 𝓀[ℚ_[3]]) ≠ 0 := by rw [h2eq]; exact neg_ne_zero.mpr one_ne_zero
  have h1ne_neg1 : (1 : 𝓀[ℚ_[3]]) ≠ -1 := fun h ↦
    h2ne0 <| by rw [← one_add_one_eq_two]; nth_rw 2 [h]; exact add_neg_cancel 1
  have hcases : ∀ x : 𝓀[ℚ_[3]], x = 0 ∨ x = 1 ∨ x = -1 := fun x ↦ by
    have hdisj : ({0, 1, -1} : Finset 𝓀[ℚ_[3]]).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        first | (simp; done) | simpa using h1ne_neg1
    have hmem : x ∈ ({0, 1, -1} : Finset 𝓀[ℚ_[3]]) := by
      rw [Finset.eq_univ_of_card _ (hdisj.trans hfk.symm)]; exact Finset.mem_univ x
    simpa using hmem
  have hEred_eq : E_red = ⟨0, 0, 0, 1, 0⟩ := by
    dsimp only [E_red]; rw [hIntEq]; ext <;> simp [exampleEllipticCurveQ3Int]
  have hns0 : E_red.toAffine.Nonsingular 0 0 := by
    rw [hEred_eq, WeierstrassCurve.Affine.nonsingular_iff]
    exact ⟨by simp [WeierstrassCurve.Affine.equation_iff], Or.inl (by simp)⟩
  have hns1 : E_red.toAffine.Nonsingular (-1) 1 := by
    rw [hEred_eq, WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    refine ⟨?_, Or.inr <| by simpa using h1ne_neg1⟩
    simp only [zero_mul, add_zero, one_mul, one_pow]; exact h1eq_neg2.trans (by ring)
  have hns2 : E_red.toAffine.Nonsingular (-1) (-1) := by
    rw [hEred_eq, WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    refine ⟨?_, Or.inr <| by simpa using h1ne_neg1.symm⟩
    simp only [zero_mul, add_zero, one_mul, neg_sq, one_pow]; exact h1eq_neg2.trans (by ring)
  let S : Finset E_red.toAffine.Point :=
    {0, .some 0 0 hns0, .some (-1) 1 hns1, .some (-1) (-1) hns2}
  have hS_univ : ∀ P : E_red.toAffine.Point, P ∈ S := by
    rintro (_ | ⟨x, y, hns⟩)
    · change (0 : E_red.toAffine.Point) ∈ S; simp [S]
    · have heq := hns.left; rw [hEred_eq, WeierstrassCurve.Affine.equation_iff] at heq
      simp only [zero_mul, add_zero, one_mul] at heq; rcases hcases x with rfl | rfl | rfl
      · rcases hcases y with rfl | rfl | rfl <;> [simp [S]; simp at heq; simp at heq]
      · have hy2 : y ^ 2 = -1 := by simpa [one_add_one_eq_two, h2eq] using heq
        rcases hcases y with rfl | rfl | rfl <;> simp [h1ne_neg1] at hy2
      · have hy2 : y ^ 2 = 1 := by
          rw [show (-1 : 𝓀[ℚ_[3]]) ^ 3 + -1 = -2 by ring, ← h1eq_neg2] at heq; exact heq
        rcases hcases y with rfl | rfl | rfl <;> [simp at hy2; simp [S]; simp [S]]
  let _ : Fintype E_red.toAffine.Point := ⟨S, hS_univ⟩
  have hcard_Ered : Nat.card E_red.toAffine.Point = 4 := by
    rw [Nat.card_eq_fintype_card]; change S.card = 4
    refine Finset.card_eq_four.mpr ⟨0, .some 0 0 hns0, .some (-1) 1 hns1, .some (-1) (-1) hns2,
      by simp, by simp, by simp, by simp, by simp, by simp [h1ne_neg1], rfl⟩
  rw [measure_ellipticCurve_eq ℚ_[3] exampleEllipticCurveQ3, hidx, hcard_Ered, hcard_k]; norm_num

end Q3Witness

end Papers.arxiv_2511_20631
