module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09168.Defs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Papers.arxiv_2503_09168.ButtazzoLSC
import Papers.arxiv_2503_09168.Semicontinuity
import Papers.arxiv_2503_09168.SobolevPaths
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.Instances.ENNReal

/-!
# Section 3 (Part 2b, Weak Selector): Weak-$L^q$ Graph Selector and Lower Bound

This module develops the closed-graph selector and weak-to-narrow running-cost lower bound on
bounded weak-$L^q(I; \mathbb{R}^d)$ balls used to prove Theorem 3.6 (Existence of minimizers) of
Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda,
*"Optimal control for multiagent systems with simultaneous aggregation"* (`arXiv:2503.09168`).

## Main declarations

- `Papers.arxiv_2503_09168.ae_Ioo_restrict_Icc`: open-interior full measure on `[a, b]`.
- `Papers.arxiv_2503_09168.continuous_uncurry_extendCurve`: joint continuity of
  `(u, t) ↦ extendCurve a b hab u t`.
- `Papers.arxiv_2503_09168.runningCost_subseq_liminf_le`: lower-bound extraction on a
  subsequence of lifted solutions with uniformly $L^q$-bounded velocities.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Bornology
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PathProba (a b : ℝ) (d : ℕ) := ProbabilityMeasure (PathSpace a b d)
private noncomputable abbrev LpIcc (a b : ℝ) (d : ℕ) (q : ℝ≥0∞) :=
  Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b))

/-- Almost every point in `[a, b]` lies in `(a, b)`. -/
theorem ae_Ioo_restrict_Icc {a b : ℝ} :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b), t ∈ Set.Ioo a b := by
  filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
    self_mem_ae_restrict measurableSet_Icc] with t ht hmem using ht.mpr hmem

/-- Joint continuity of `(u, t) ↦ extendCurve a b hab u t`. -/
theorem continuous_uncurry_extendCurve {a b : ℝ} (hab : a ≤ b) {d : ℕ} :
    Continuous (Function.uncurry (extendCurve a b hab (d := d))) := by
  have heq : Function.uncurry (extendCurve a b hab (d := d)) =
      fun p : PathSpace a b d × ℝ ↦ p.1 (Set.projIcc a b hab p.2) := by
    funext ⟨u, t⟩; exact extendCurve_def a b hab u t
  rw [heq]; exact continuous_eval.comp (continuous_fst.prodMk
    ((continuous_projIcc : Continuous (Set.projIcc a b hab)).comp continuous_snd))

private theorem ennreal_mul_le_liminf_mul {a b : ℝ≥0∞} {u v : ℕ → ℝ≥0∞}
    (ha : a ≤ liminf u atTop) (hb : b ≤ liminf v atTop) :
    a * b ≤ liminf (fun n ↦ u n * v n) atTop := by
  have h_eq : ∀ x : ℝ≥0∞, x = ⨆ (x' : ℝ≥0∞) (_ : x' < x), x' := fun x ↦
    le_antisymm (le_of_forall_lt_imp_le_of_dense fun x' hx' ↦ le_iSup₂_of_le x' hx' le_rfl)
      (iSup₂_le fun _ hx' ↦ hx'.le)
  rw [h_eq a, h_eq b]; simp_rw [ENNReal.iSup_mul, ENNReal.mul_iSup]
  refine iSup₂_le fun a' ha' ↦ iSup₂_le fun b' hb' ↦ le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_lt_liminf (ha'.trans_le ha) (by isBoundedDefault),
    eventually_lt_of_lt_liminf (hb'.trans_le hb) (by isBoundedDefault)] with n hun hvn
    using mul_le_mul' hun.le hvn.le

private theorem le_liminf_of_lowerSemicontinuousOn_Icc {ψ : ℝ → ℝ≥0∞}
    (hψ : LowerSemicontinuousOn ψ (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {s_seq : ℕ → ℝ} (hs_seq : ∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1)
    (h_lim : Tendsto s_seq atTop (𝓝 s)) : ψ s ≤ liminf (fun n ↦ ψ (s_seq n)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have h_within : Tendsto s_seq atTop (𝓝[Set.Icc 0 1] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s_seq h_lim
      (Filter.Eventually.of_forall hs_seq)
  filter_upwards [h_within.eventually (hψ s hs c hc)] with n hn using hn.le

/-! ## Weak-$L^q$ Ball Metrization and Borel Sum Infrastructure -/

private theorem measurableSet_borel_sum_image {A X Y : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace A] [BorelSpace A]
    (f : A → X ⊕ Y) (hf_inj : Function.Injective f) (hf_open : IsOpenMap f)
    (h_range : IsOpen (Set.range f)) {t : Set A} (ht : MeasurableSet t) :
    MeasurableSet[borel (X ⊕ Y)] (f '' t) := by
  have ht_b : MeasurableSet[borel A] t := BorelSpace.measurable_eq (α := A) ▸ ht
  let m : MeasurableSpace A :=
    { MeasurableSet' := fun s ↦ MeasurableSet[borel (X ⊕ Y)] (f '' s)
      measurableSet_empty := by simp
      measurableSet_compl := fun s hs ↦ by
        have h_eq : f '' sᶜ = Set.range f ∩ (f '' s)ᶜ := by
          ext z; constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, fun ⟨b, hb, hab⟩ ↦ ha (hf_inj hab ▸ hb)⟩
          · rintro ⟨⟨a, rfl⟩, hns⟩; exact ⟨a, fun ha ↦ hns ⟨a, ha, rfl⟩, rfl⟩
        rw [h_eq]; exact (MeasurableSpace.measurableSet_generateFrom h_range).inter hs.compl
      measurableSet_iUnion := fun g hg ↦ by rw [Set.image_iUnion]; exact MeasurableSet.iUnion hg }
  have hle : borel A ≤ m := MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) ↦
    MeasurableSpace.measurableSet_generateFrom (hf_open U hU)
  exact hle t ht_b

private theorem sum_borelSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] :
    BorelSpace (X ⊕ Y) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs
    have h_eq : s = (Sum.inl '' (Sum.inl ⁻¹' s)) ∪ (Sum.inr '' (Sum.inr ⁻¹' s)) := by
      ext z; rcases z with x | y <;> simp
    rw [h_eq]
    exact (measurableSet_borel_sum_image Sum.inl Sum.inl_injective isOpenMap_inl
      (isOpen_sum_iff.mpr ⟨by simp, by simp⟩) (measurableSet_sum_iff.mp hs).1).union
      (measurableSet_borel_sum_image Sum.inr Sum.inr_injective isOpenMap_inr
        (isOpen_sum_iff.mpr ⟨by simp, by simp⟩) (measurableSet_sum_iff.mp hs).2)
  · refine MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) ↦ ?_
    rw [isOpen_sum_iff] at hU
    exact measurableSet_sum_iff.mpr ⟨hU.1.measurableSet, hU.2.measurableSet⟩

private noncomputable def weakBallSet (T : ℝ) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (R : ℝ) :
    Set (WeakSpace ℝ (LpIcc 0 T d q)) :=
  toWeakSpace ℝ (LpIcc 0 T d q) '' Metric.closedBall 0 R

private structure WeakBall (T : ℝ) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (R : ℝ) where
  val : LpIcc 0 T d q
  mem : ‖val‖ ≤ R

private theorem WeakBall.ext {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : ℝ}
    {x y : WeakBall T d q R} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable def weakBallToWeak {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : ℝ}
    (y : WeakBall T d q R) : weakBallSet T d q R :=
  ⟨toWeakSpace ℝ (LpIcc 0 T d q) y.val, y.val,
    by simpa [Metric.mem_closedBall, dist_zero_right] using y.mem, rfl⟩

private theorem weakBallToWeak_injective {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : ℝ} :
    Function.Injective (weakBallToWeak (T := T) (d := d) (q := q) (R := R)) := fun _ _ h ↦
  WeakBall.ext ((toWeakSpace ℝ _).injective (congrArg Subtype.val h))

private theorem isCompact_weakBallSet {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq_gt : 1 < q) (hq_top : q ≠ ⊤) (R : ℝ) : IsCompact (weakBallSet T d q R) :=
  TauCeti.isCompact_toWeakSpace_closedBall
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) hq_gt hq_top) 0 R

private theorem metrizableSpace_weakBallSet {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq_gt : 1 < q) (hq_top : q ≠ ⊤) (R : ℝ) :
    TopologicalSpace.MetrizableSpace (weakBallSet T d q R) := by
  let _ : Fact (q ≠ ⊤) := ⟨hq_top⟩
  let _ : ProperSpace (Euc d) := FiniteDimensional.proper ℝ (Euc d)
  let _ : TopologicalSpace.SeparableSpace (LpIcc 0 T d q) := inferInstance
  exact TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact
    (TopologicalSpace.IsSeparable.of_separableSpace _) (isCompact_weakBallSet hq_gt hq_top R)

@[instance_reducible]
private noncomputable instance instMetricSpaceWeakBall {T : ℝ} {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] [hq_gt : Fact (1 < q)] [hq_top : Fact (q ≠ ⊤)] {R : ℝ} :
    MetricSpace (WeakBall T d q R) :=
  let _ := metrizableSpace_weakBallSet (T := T) (d := d) hq_gt.out hq_top.out R
  MetricSpace.induced weakBallToWeak weakBallToWeak_injective
    (TopologicalSpace.metrizableSpaceMetric (weakBallSet T d q R))

private theorem isInducing_weakBallToWeak {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [hq_gt : Fact (1 < q)] [hq_top : Fact (q ≠ ⊤)] {R : ℝ} :
    IsInducing (weakBallToWeak (T := T) (d := d) (q := q) (R := R)) := by
  let _ := metrizableSpace_weakBallSet (T := T) (d := d) hq_gt.out hq_top.out R
  exact ⟨rfl⟩

private theorem continuous_toWeakSpace_weakBall {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [Fact (1 < q)] [Fact (q ≠ ⊤)] (R : ℝ) :
    Continuous (fun y : WeakBall T d q R ↦ toWeakSpace ℝ (LpIcc 0 T d q) y.val) :=
  continuous_subtype_val.comp (isInducing_weakBallToWeak (T := T) (d := d) (q := q)).continuous

private theorem compactSpace_weakBall {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [hq_gt : Fact (1 < q)] [hq_top : Fact (q ≠ ⊤)] (R : ℝ) : CompactSpace (WeakBall T d q R) := by
  let _ : CompactSpace (weakBallSet T d q R) :=
    isCompact_iff_compactSpace.mp (isCompact_weakBallSet hq_gt.out hq_top.out R)
  let inv : weakBallSet T d q R → WeakBall T d q R := fun w ↦
    ⟨(toWeakSpace ℝ (LpIcc 0 T d q)).symm w.1, by
      rcases w.2 with ⟨v, hv, hvw⟩
      rw [← hvw, LinearEquiv.symm_apply_apply]
      simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩
  have h_eq : weakBallToWeak (T := T) (d := d) (q := q) (R := R) ∘ inv = id := by
    funext w; exact Subtype.ext ((toWeakSpace ℝ _).apply_symm_apply w.1)
  have hcont : Continuous inv :=
    (isInducing_weakBallToWeak (T := T) (d := d) (q := q) (R := R)).continuous_iff.mpr
      (by rw [h_eq]; exact continuous_id)
  have h_range : Set.range inv = Set.univ := by
    ext y; simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨weakBallToWeak y, WeakBall.ext ((toWeakSpace ℝ _).symm_apply_apply y.val)⟩
  exact ⟨h_range ▸ isCompact_range hcont⟩

private noncomputable instance instMeasurableSpaceWeakBall {T : ℝ} {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 < q)] [Fact (q ≠ ⊤)] {R : ℝ} :
    MeasurableSpace (WeakBall T d q R) := borel _

private instance instBorelSpaceWeakBall {T : ℝ} {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 < q)] [Fact (q ≠ ⊤)] {R : ℝ} :
    BorelSpace (WeakBall T d q R) := ⟨rfl⟩

private noncomputable def weakBallFun {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (k : Fin d × ℚ × ℚ) : StrongDual ℝ (LpIcc 0 T d q) :=
  let μ_I : Measure ℝ := volume.restrict (Set.Icc 0 T)
  (EuclideanSpace.proj k.1).comp
    (Set.setIntegralLp (𝕜 := ℝ) (Set.Ioc (k.2.1 : ℝ) (k.2.2 : ℝ)) (measure_lt_top μ_I _))

private theorem weakBallFun_apply {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (k : Fin d × ℚ × ℚ) (v : LpIcc 0 T d q) :
    weakBallFun k v =
      (∫ t in Set.Ioc (k.2.1 : ℝ) (k.2.2 : ℝ), v t ∂volume.restrict (Set.Icc 0 T)) k.1 := by
  change (EuclideanSpace.proj k.1)
    (Set.setIntegralLp (𝕜 := ℝ) (Set.Ioc (k.2.1 : ℝ) (k.2.2 : ℝ)) _ v) = _
  rw [Set.setIntegralLp_apply]; rfl

/-! ## Closed Graph Selector and Weak-to-Narrow Running-Cost Lower Bound -/

private noncomputable def weakGraph (T : ℝ) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (R : ℝ) :
    Set (PathSpace 0 T d × WeakBall T d q R) :=
  {p | ∀ r₁ r₂ : ℚ, ∀ hr₁ : (r₁ : ℝ) ∈ Set.Icc 0 T, ∀ hr₂ : (r₂ : ℝ) ∈ Set.Icc 0 T, r₁ ≤ r₂ →
    p.1 ⟨r₂, hr₂⟩ - p.1 ⟨r₁, hr₁⟩ =
      ∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), p.2.val t ∂volume.restrict (Set.Icc 0 T)}

private theorem isClosed_weakGraph {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [Fact (1 < q)] [Fact (q ≠ ⊤)] (R : ℝ) : IsClosed (weakGraph T d q R) := by
  have h_toWeak := continuous_toWeakSpace_weakBall (T := T) (d := d) (q := q) R
  simp only [weakGraph, Set.ofPred_forall]
  refine isClosed_iInter fun r₁ ↦ isClosed_iInter fun r₂ ↦ isClosed_iInter fun hr₁ ↦
    isClosed_iInter fun hr₂ ↦ isClosed_iInter fun _ ↦ ?_
  have h_lhs : Continuous (fun p : PathSpace 0 T d × WeakBall T d q R ↦
      p.1 ⟨r₂, hr₂⟩ - p.1 ⟨r₁, hr₁⟩) := by
    simp only [← evalMap_apply (a := 0) (b := T) (d := d)]
    exact ((continuous_evalMap 0 T d ⟨r₂, hr₂⟩).comp continuous_fst).sub
      ((continuous_evalMap 0 T d ⟨r₁, hr₁⟩).comp continuous_fst)
  have h_rhs : Continuous (fun p : PathSpace 0 T d × WeakBall T d q R ↦
      ∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), p.2.val t ∂volume.restrict (Set.Icc 0 T)) := by
    have h_coord : Continuous (fun y : WeakBall T d q R ↦ fun i : Fin d ↦
        (∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), y.val t ∂volume.restrict (Set.Icc 0 T)) i) := by
      refine continuous_pi fun i ↦ ?_
      have h_eq : (fun y : WeakBall T d q R ↦
          (∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), y.val t ∂volume.restrict (Set.Icc 0 T)) i) =
          fun y ↦ (weakBallFun (i, r₁, r₂)) ((toWeakSpace ℝ _).symm (toWeakSpace ℝ _ y.val)) :=
        funext fun y ↦ (weakBallFun_apply (i, r₁, r₂) y.val).symm
      rw [h_eq]
      exact (WeakBilin.eval_continuous (topDualPairing ℝ _).flip (weakBallFun (i, r₁, r₂))).comp
        h_toWeak
    have h_euc : Continuous (fun y : WeakBall T d q R ↦
        ∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), y.val t ∂volume.restrict (Set.Icc 0 T)) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h_coord
    exact h_euc.comp continuous_snd
  exact isClosed_eq h_lhs h_rhs

private theorem weakGraph_unique {T : ℝ} (hT : 0 < T) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : ℝ}
    {u : PathSpace 0 T d} {y₁ y₂ : WeakBall T d q R}
    (h₁ : (u, y₁) ∈ weakGraph T d q R) (h₂ : (u, y₂) ∈ weakGraph T d q R) : y₁ = y₂ := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hint : ∀ r₁ r₂ : ℚ, ∀ hr₁ : (r₁ : ℝ) ∈ Set.Icc 0 T, ∀ hr₂ : (r₂ : ℝ) ∈ Set.Icc 0 T,
      r₁ ≤ r₂ → (0 : PathSpace 0 T d) ⟨r₂, hr₂⟩ - (0 : PathSpace 0 T d) ⟨r₁, hr₁⟩ =
        ∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), (y₁.val - y₂.val) t ∂μ_I := by
    intro r₁ r₂ hr₁ hr₂ hr₁₂
    have h_int_sub : ∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), (y₁.val - y₂.val) t ∂μ_I =
        (∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), y₁.val t ∂μ_I) -
        (∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), y₂.val t ∂μ_I) := by
      rw [← integral_sub ((Lp.memLp y₁.val).integrable Fact.out).integrableOn
        ((Lp.memLp y₂.val).integrable Fact.out).integrableOn]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [Lp.coeFn_sub y₁.val y₂.val] with t ht _
      rw [ht, Pi.sub_apply]
    simp only [ContinuousMap.coe_zero, Pi.zero_apply, sub_zero]
    rw [h_int_sub, ← h₁ r₁ r₂ hr₁ hr₂ hr₁₂, ← h₂ r₁ r₂ hr₁ hr₂ hr₁₂, sub_self]
  have hae := (sobolevPathSpace_of_forall_rat_integral_eq hT (0 : PathSpace 0 T d)
    (y₁.val - y₂.val) hint).2
  have hae_zero : ((y₁.val - y₂.val : LpIcc 0 T d q) : ℝ → Euc d) =ᵐ[μ_I] 0 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht hmem
    have h0 : derivEval 0 T hT.le ⟨t, hmem⟩ (0 : PathSpace 0 T d) = 0 :=
      derivEval_eq_of_hasDerivWithinAt hT ⟨t, hmem⟩ 0 (by
        have hext : extendCurve 0 T hT.le (0 : PathSpace 0 T d) = fun _ ↦ 0 := by
          funext s; exact extendCurve_def 0 T hT.le 0 s
        rw [hext]; exact hasDerivWithinAt_const _ _ _)
    rw [ht hmem, h0, Pi.zero_apply]
  exact WeakBall.ext (sub_eq_zero.mp (Lp.ext (hae_zero.trans (Lp.coeFn_zero (Euc d) q _).symm)))

private noncomputable def projWeakGraph (T : ℝ) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (R : ℝ) :
    Set (PathSpace 0 T d) :=
  {u | ∃ y, (u, y) ∈ weakGraph T d q R}

private theorem isClosed_projWeakGraph {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [Fact (1 < q)] [Fact (q ≠ ⊤)] (R : ℝ) : IsClosed (projWeakGraph T d q R) := by
  let _ := compactSpace_weakBall (T := T) (d := d) (q := q) R
  have heq : projWeakGraph T d q R = Prod.fst '' weakGraph T d q R := by ext; simp [projWeakGraph]
  rw [heq]; exact isClosedMap_fst_of_compactSpace _ (isClosed_weakGraph R)

private noncomputable def weakGraphSelector (T : ℝ) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (R : ℝ)
    (u : projWeakGraph T d q R) : WeakBall T d q R :=
  Classical.choose u.2

private theorem weakGraphSelector_mem {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : ℝ}
    (u : projWeakGraph T d q R) : (u.1, weakGraphSelector T d q R u) ∈ weakGraph T d q R :=
  Classical.choose_spec u.2

private theorem continuous_weakGraphSelector {T : ℝ} [hT : Fact (0 < T)] {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 < q)] [Fact (q ≠ ⊤)] (R : ℝ) :
    Continuous (weakGraphSelector T d q R) := by
  let _ := compactSpace_weakBall (T := T) (d := d) (q := q) R
  rw [continuous_iff_isClosed]; intro C hC
  have h_pre : (weakGraphSelector T d q R) ⁻¹' C =
      Subtype.val ⁻¹' (Prod.fst '' (weakGraph T d q R ∩ (Set.univ ×ˢ C))) := by
    ext ⟨u, hu⟩; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, true_and, Prod.exists, exists_and_right, exists_eq_right]
    refine ⟨fun h ↦ ⟨weakGraphSelector T d q R ⟨u, hu⟩, weakGraphSelector_mem ⟨u, hu⟩, h⟩, ?_⟩
    rintro ⟨y, hyG, hyC⟩
    rwa [weakGraph_unique hT.out (weakGraphSelector_mem ⟨u, hu⟩) hyG]
  rw [h_pre]
  exact ((isClosedMap_fst_of_compactSpace _
    ((isClosed_weakGraph R).inter (isClosed_univ.prod hC))).preimage continuous_subtype_val)

private noncomputable def weakLift (T : ℝ) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (R : ℝ)
    (u : PathSpace 0 T d) : Unit ⊕ (PathSpace 0 T d × WeakBall T d q R) := by
  classical
  exact if hu : u ∈ projWeakGraph T d q R then
    Sum.inr (u, weakGraphSelector T d q R ⟨u, hu⟩) else Sum.inl ()

private theorem weakLift_of_mem {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : ℝ}
    {u : PathSpace 0 T d} (hu : u ∈ projWeakGraph T d q R) :
    weakLift T d q R u = Sum.inr (u, weakGraphSelector T d q R ⟨u, hu⟩) := by
  classical exact dite_eq_left hu

private theorem weakLift_of_notMem {T : ℝ} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : ℝ}
    {u : PathSpace 0 T d} (hu : u ∉ projWeakGraph T d q R) :
    weakLift T d q R u = Sum.inl () := by
  classical exact dite_eq_right hu

private theorem measurable_weakLift {T : ℝ} [Fact (0 < T)] {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [Fact (1 < q)] [Fact (q ≠ ⊤)] (R : ℝ) : Measurable (weakLift T d q R) := by
  let P := projWeakGraph T d q R
  have hP_meas : MeasurableSet P := (isClosed_projWeakGraph R).measurableSet
  let _ : BorelSpace (Unit ⊕ (PathSpace 0 T d × WeakBall T d q R)) := sum_borelSpace
  refine measurable_of_isOpen fun U hU ↦ ?_
  have h_split : weakLift T d q R ⁻¹' U =
      (weakLift T d q R ⁻¹' U ∩ P) ∪ (weakLift T d q R ⁻¹' U ∩ Pᶜ) := by
    ext u; by_cases hu : u ∈ P <;> simp
  rw [h_split]; refine MeasurableSet.union ?_ ?_
  · let g : P → Unit ⊕ (PathSpace 0 T d × WeakBall T d q R) :=
      fun p ↦ Sum.inr (p.1, weakGraphSelector T d q R p)
    have hg_cont : Continuous g :=
      continuous_inr.comp (continuous_subtype_val.prodMk (continuous_weakGraphSelector R))
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hU.preimage hg_cont)
    have h_eq : weakLift T d q R ⁻¹' U ∩ P = P ∩ V := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun ⟨huU, huP⟩ ↦ ⟨huP, ?_⟩, fun ⟨huP, huV⟩ ↦ ⟨?_, huP⟩⟩
      · have : (⟨u, huP⟩ : P) ∈ Subtype.val ⁻¹' V := by
          rw [hV_eq]; simpa only [Set.mem_preimage, g, ← weakLift_of_mem huP] using huU
        exact this
      · have : (⟨u, huP⟩ : P) ∈ g ⁻¹' U := by rw [← hV_eq]; exact huV
        simpa only [Set.mem_preimage, g, ← weakLift_of_mem huP] using this
    rw [h_eq]; exact hP_meas.inter hV_open.measurableSet
  · by_cases h0 : Sum.inl () ∈ U
    · have h_eq : weakLift T d q R ⁻¹' U ∩ Pᶜ = Pᶜ := by
        ext u; by_cases hu : u ∈ P
        · simp [hu]
        · have hw : weakLift T d q R u = Sum.inl () := weakLift_of_notMem hu
          simp [Set.mem_inter_iff, Set.mem_preimage, hu, hw, h0]
      rw [h_eq]; exact hP_meas.compl
    · have h_eq : weakLift T d q R ⁻¹' U ∩ Pᶜ = ∅ := by
        ext u; by_cases hu : u ∈ P
        · simp [hu]
        · have hw : weakLift T d q R u = Sum.inl () := weakLift_of_notMem hu
          simp [Set.mem_inter_iff, Set.mem_preimage, hu, hw, h0]
      rw [h_eq]; exact MeasurableSet.empty

private theorem mem_projWeakGraph_of_ac_bound {T : ℝ} (hT : 0 < T) {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) {R : ℝ} (hR : 0 < R) {u : PathSpace 0 T d}
    (hAC : AbsolutelyContinuousOnInterval (extendCurve 0 T hT.le u) 0 T)
    (hbound : (∫⁻ t in Set.Icc 0 T, if ht : t ∈ Set.Icc 0 T then
      ENNReal.ofReal (‖derivEval 0 T hT.le ⟨t, ht⟩ u‖ ^ q.toReal) else 0) ≤
      ENNReal.ofReal (R ^ q.toReal)) :
    u ∈ projWeakGraph T d q R := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let g : ℝ → Euc d := fun t ↦ if ht : t ∈ Set.Icc 0 T then derivEval 0 T hT.le ⟨t, ht⟩ u else 0
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hg_ae_deriv : g =ᵐ[μ_I] deriv (extendCurve 0 T hT.le u) := by
    filter_upwards [ae_Ioo_restrict_Icc] with t ht_oo
    have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht_oo
    simp only [g, ht_cc, ↓reduceDIte, derivEval_def,
      derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)]
  have hg_meas : AEStronglyMeasurable g μ_I :=
    (measurable_deriv (extendCurve 0 T hT.le u)).aestronglyMeasurable.congr hg_ae_deriv.symm
  have h_eLp_le : eLpNorm g q μ_I ≤ ENNReal.ofReal R := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg_meas]
    have h_int_eq : (∫⁻ t, ‖g t‖ₑ ^ q.toReal ∂μ_I) =
        ∫⁻ t in Set.Icc 0 T, (if ht : t ∈ Set.Icc 0 T then
          ENNReal.ofReal (‖derivEval 0 T hT.le ⟨t, ht⟩ u‖ ^ q.toReal) else 0) := by
      refine lintegral_congr fun t ↦ ?_
      split_ifs with ht
      · simp only [g, ht, ↓reduceDIte, ← ofReal_norm]
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      · simp only [g, ht, ↓reduceDIte, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
    rw [h_int_eq, one_div]
    calc (∫⁻ t in Set.Icc 0 T, (if ht : t ∈ Set.Icc 0 T then
          ENNReal.ofReal (‖derivEval 0 T hT.le ⟨t, ht⟩ u‖ ^ q.toReal) else 0)) ^ q.toReal⁻¹
        ≤ (ENNReal.ofReal (R ^ q.toReal)) ^ q.toReal⁻¹ :=
          ENNReal.rpow_le_rpow hbound (inv_nonneg.mpr hq_pos.le)
      _ = ENNReal.ofReal R := by
          have hpow := ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR.le q.toReal)
            (inv_nonneg.mpr hq_pos.le)
          rw [hpow, Real.rpow_rpow_inv hR.le hq_pos.ne']
  have hg_mem : MemLp g q μ_I := h_eLp_le.trans_lt ENNReal.ofReal_lt_top
  let v : LpIcc 0 T d q := hg_mem.toLp g
  have hv_norm : ‖v‖ ≤ R := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg_mem.coeFn_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hR.le h_eLp_le
  refine ⟨⟨v, hv_norm⟩, fun r₁ r₂ hr₁ hr₂ hr₁₂ ↦ ?_⟩
  have hsub : Set.uIcc (r₁ : ℝ) (r₂ : ℝ) ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le (Rat.cast_le.mpr hr₁₂)]
    exact Set.Icc_subset_Icc hr₁.1 hr₂.2
  have hFTC := (hAC.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  change ∫ t in (r₁ : ℝ)..(r₂ : ℝ), deriv (extendCurve 0 T hT.le u) t =
    extendCurve 0 T hT.le u (r₂ : ℝ) - extendCurve 0 T hT.le u (r₁ : ℝ) at hFTC
  rw [extendCurve_of_mem 0 T hT.le u hr₂, extendCurve_of_mem 0 T hT.le u hr₁] at hFTC
  rw [← hFTC, intervalIntegral.integral_of_le (Rat.cast_le.mpr hr₁₂)]
  have h_sub_Icc : Set.Ioc (r₁ : ℝ) (r₂ : ℝ) ⊆ Set.Icc 0 T :=
    fun t ht ↦ ⟨hr₁.1.trans ht.1.le, ht.2.trans hr₂.2⟩
  rw [Measure.restrict_restrict_of_subset h_sub_Icc]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset h_sub_Icc
    (hg_ae_deriv.symm.trans hg_mem.coeFn_toLp.symm))

/-- Weak-$L^q$ selector lower-bound extraction on subsequences of lifted solutions with
uniformly $L^q$-bounded velocities. -/
theorem runningCost_subseq_liminf_le {T : ℝ} [hT : Fact (0 < T)] {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_gt : 1 < q) (hq_top : q ≠ ⊤)
    (F : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (ψ : ℝ → ℝ≥0∞) (hψ : IsAdmissibleWeight ψ)
    (L : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hL : IsAdmissibleRunningCost 0 T d L)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    {η_sub : ℕ → ProbabilityMeasure (PathSpace 0 T d)}
    {η_opt : ProbabilityMeasure (PathSpace 0 T d)}
    (hη_lim : Tendsto η_sub atTop (𝓝 η_opt))
    (h_sol : ∀ n, η_sub n ∈ liftedSolutions 0 T hT.out.le F μ)
    {C₀ : ℝ}
    (h_bd : ∀ n, ∫⁻ γ : PathSpace 0 T d, (∫⁻ t in Set.Icc 0 T, if ht : t ∈ Set.Icc 0 T then
      ENNReal.ofReal (‖derivEval 0 T hT.out.le ⟨t, ht⟩ γ‖ ^ q.toReal) else 0)
      ∂(η_sub n : Measure (PathSpace 0 T d)) ≤ ENNReal.ofReal C₀)
    {R : ℝ} (hR : 0 < R) :
    ∃ (ν : Measure (PathSpace 0 T d)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ν ≤ (η_opt : Measure (PathSpace 0 T d)) ∧
      1 - ENNReal.ofReal C₀ / ENNReal.ofReal (R ^ q.toReal) ≤ ν Set.univ ∧
      ∫⁻ u : PathSpace 0 T d, (∫⁻ t in Set.Icc 0 T, if ht : t ∈ Set.Icc 0 T then
        ψ (multiplicity 0 T ⟨t, ht⟩ (u ⟨t, ht⟩) η_opt) *
          L ⟨t, ht⟩ (u ⟨t, ht⟩) (derivEval 0 T hT.out.le ⟨t, ht⟩ u)
            (evalPushforward 0 T ⟨t, ht⟩ η_opt) else 0) ∂ν ≤
      liminf (fun k ↦ runningCost 0 T hT.out.le ψ L (η_sub (φ k))) atTop := by
  let _ : Fact (1 < q) := ⟨hq_gt⟩
  let _ : Fact (q ≠ ⊤) := ⟨hq_top⟩
  let _ := compactSpace_weakBall (T := T) (d := d) (q := q) R
  let Z := Unit ⊕ (PathSpace 0 T d × WeakBall T d q R)
  let _ : MetricSpace Z := Metric.metricSpaceSum
  let _ : BorelSpace Z := sum_borelSpace
  let Pi_seq : ℕ → ProbabilityMeasure Z := fun n ↦ (η_sub n).map (weakLift T d q R)
  have hη_cpt : IsCompact (closure (Set.range η_sub)) :=
    hη_lim.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert η_opt _) hη_lim.isCompact_insert_range.isClosed)
  have hη_tight : IsTightMeasureSet {((ν : PathProba 0 T d) : Measure (PathSpace 0 T d)) |
      ν ∈ Set.range η_sub} := isTightMeasureSet_of_isCompact_closure hη_cpt
  have hPi_tight : IsTightMeasureSet {((ν : ProbabilityMeasure Z) : Measure Z) |
      ν ∈ Set.range Pi_seq} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
    obtain ⟨K, hK_cpt, hK_le⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hη_tight ε hε
    let K_Z : Set Z := insert (Sum.inl ()) (Sum.inr '' (K ×ˢ (Set.univ : Set (WeakBall T d q R))))
    have hKZ_cpt : IsCompact K_Z :=
      isCompact_singleton.union ((hK_cpt.prod isCompact_univ).image continuous_inr)
    refine ⟨K_Z, hKZ_cpt, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_weakLift R) hKZ_cpt.isClosed.measurableSet.compl]
    have h_sub : weakLift T d q R ⁻¹' K_Zᶜ ⊆ Kᶜ := fun u hu huK ↦ hu (by
      by_cases hP : u ∈ projWeakGraph T d q R
      · exact Or.inr ⟨(u, weakGraphSelector T d q R ⟨u, hP⟩), ⟨huK, Set.mem_univ _⟩,
          (weakLift_of_mem hP).symm⟩
      · exact Or.inl (weakLift_of_notMem hP))
    exact (measure_mono h_sub).trans (hK_le _ ⟨η_sub n, Set.mem_range_self n, rfl⟩)
  obtain ⟨Pi_lim, _, φ, hφ_mono, hPi_lim⟩ :=
    (isCompact_closure_of_isTightMeasureSet hPi_tight).isSeqCompact
      fun n ↦ subset_closure (Set.mem_range_self n)
  let F_Z : Set Z := (Sum.inl '' Set.univ) ∪ (Sum.inr '' weakGraph T d q R)
  have hFZ_closed : IsClosed F_Z := by
    rw [← isOpen_compl_iff, isOpen_sum_iff]; constructor
    · convert isOpen_empty; ext _; simp [F_Z]
    · convert (isClosed_weakGraph (T := T) (d := d) (q := q) R).isOpen_compl; ext p; simp [F_Z]
  have hPi_F : (Pi_lim : Measure Z) F_Z = 1 := by
    have h_limsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPi_lim hFZ_closed
    have h_one : (fun k ↦ ((Pi_seq ∘ φ) k : Measure Z) F_Z) = fun _ ↦ 1 := funext fun k ↦ by
      rw [Function.comp_apply, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (measurable_weakLift R) hFZ_closed.measurableSet]
      have h_univ : weakLift T d q R ⁻¹' F_Z = Set.univ := by
        ext u; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        by_cases hu : u ∈ projWeakGraph T d q R
        · exact Or.inr ⟨(u, weakGraphSelector T d q R ⟨u, hu⟩),
            weakGraphSelector_mem ⟨u, hu⟩, (weakLift_of_mem hu).symm⟩
        · exact Or.inl ⟨(), Set.mem_univ _, (weakLift_of_notMem hu).symm⟩
      rw [h_univ, measure_univ]
    rw [h_one, Filter.limsup_const] at h_limsup
    exact le_antisymm prob_le_one h_limsup
  have hae_F : ∀ᵐ z ∂(Pi_lim : Measure Z), z ∈ F_Z := by
    rw [ae_iff]; change (Pi_lim : Measure Z) F_Zᶜ = 0
    rw [measure_compl hFZ_closed.measurableSet (measure_ne_top _ _), hPi_F, measure_univ, tsub_self]
  let π : Z → PathSpace 0 T d := Sum.elim (fun _ ↦ 0) Prod.fst
  have hπ_cont : Continuous π := Continuous.sumElim continuous_const continuous_fst
  let ν : Measure (PathSpace 0 T d) := ((Pi_lim : Measure Z).restrict (Set.range Sum.inr)).map π
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.map_apply hπ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact (measure_mono (Set.subset_univ _)).trans_lt (by simp)⟩
  have hη_φ : Tendsto (fun k ↦ η_sub (φ k)) atTop (𝓝 η_opt) := hη_lim.comp hφ_mono.tendsto_atTop
  have hν_le : ν ≤ (η_opt : Measure (PathSpace 0 T d)) := by
    have h_int_le : ∀ g : BoundedContinuousFunction (PathSpace 0 T d) ℝ≥0,
        ∫⁻ u, (g u : ℝ≥0∞) ∂ν ≤ ∫⁻ u, (g u : ℝ≥0∞) ∂(η_opt : Measure (PathSpace 0 T d)) :=
      fun g ↦ by
        let g_fun : Z → ℝ≥0 := Sum.elim (fun _ ↦ 0) (fun p ↦ g p.1)
        obtain ⟨C, hC⟩ := g.map_bounded'
        let M_g : ℝ := (g 0 : ℝ) + C
        have hg_bd : ∀ z₁ z₂ : Z, dist (g_fun z₁) (g_fun z₂) ≤ M_g := fun z₁ z₂ ↦ by
          have hg_le : ∀ z, (g_fun z : ℝ) ≤ M_g := fun z ↦ by
            rcases z with _ | ⟨u, _⟩
            · have h0 := hC 0 0; rw [dist_self] at h0
              dsimp [g_fun, M_g]; linarith [(g 0).coe_nonneg]
            · have hu : |(g u : ℝ) - (g 0 : ℝ)| ≤ C := by simpa [NNReal.dist_eq] using hC u 0
              dsimp [g_fun, M_g]; linarith [(abs_sub_le_iff.mp hu).1]
          rw [NNReal.dist_eq, abs_le]; constructor <;>
            linarith [hg_le z₁, (g_fun z₁).coe_nonneg, (g_fun z₂).coe_nonneg, hg_le z₂]
        let g_Z : BoundedContinuousFunction Z ℝ≥0 :=
          ⟨⟨g_fun, Continuous.sumElim continuous_const (g.continuous.comp continuous_fst)⟩, M_g,
            hg_bd⟩
        have hg_meas : Measurable (fun u ↦ (g u : ℝ≥0∞)) :=
          ENNReal.continuous_coe.measurable.comp g.continuous.measurable
        have hgZ_meas : Measurable (fun z ↦ (g_Z z : ℝ≥0∞)) :=
          ENNReal.continuous_coe.measurable.comp g_Z.continuous.measurable
        have h_eq_ν : ∫⁻ u, (g u : ℝ≥0∞) ∂ν = ∫⁻ z, (g_Z z : ℝ≥0∞) ∂(Pi_lim : Measure Z) := by
          rw [lintegral_map hg_meas hπ_cont.measurable,
            ← lintegral_indicator (isOpen_sum_iff.mpr ⟨by simp, by simp⟩).measurableSet]
          exact lintegral_congr fun z ↦ by rcases z with _ | ⟨u, y⟩ <;> simp [g_Z, g_fun, π]
        have h_pw : ∀ k, ∫⁻ z, (g_Z z : ℝ≥0∞) ∂(Pi_seq (φ k) : Measure Z) ≤
            ∫⁻ u, (g u : ℝ≥0∞) ∂(η_sub (φ k) : Measure (PathSpace 0 T d)) := fun k ↦ by
          rw [ProbabilityMeasure.toMeasure_map, lintegral_map hgZ_meas (measurable_weakLift R)]
          refine lintegral_mono fun u ↦ ?_
          by_cases hu : u ∈ projWeakGraph T d q R
          · simp [g_Z, g_fun, weakLift_of_mem hu]
          · simp [g_Z, g_fun, weakLift_of_notMem hu]
        rw [h_eq_ν]
        exact le_of_tendsto_of_tendsto'
          ((ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hPi_lim) g_Z)
          ((ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hη_φ) g) h_pw
    have h_closed_le : ∀ C : Set (PathSpace 0 T d), IsClosed C →
        ν C ≤ (η_opt : Measure (PathSpace 0 T d)) C := fun C hC ↦
      ge_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq hC _)
        (Filter.Eventually.of_forall fun k ↦
          (HasOuterApproxClosed.measure_le_lintegral hC ν k).trans (h_int_le (hC.apprSeq k)))
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν s)]
    exact iSup₂_le fun C hCs ↦ iSup_le fun hC ↦ (h_closed_le C hC).trans (measure_mono hCs)
  have h_mass : 1 - ENNReal.ofReal C₀ / ENNReal.ofReal (R ^ q.toReal) ≤ ν Set.univ := by
    have h_closed_inr : IsClosed (Set.range (Sum.inr : PathSpace 0 T d × WeakBall T d q R → Z)) :=
      isClosed_sum_iff.mpr ⟨by simp, by simp⟩
    rw [Measure.map_apply hπ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    have h_limsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPi_lim h_closed_inr
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
    have h_pre_inr : weakLift T d q R ⁻¹' Set.range Sum.inr = projWeakGraph T d q R := by
      ext u; by_cases hu : u ∈ projWeakGraph T d q R
      · simp [hu, weakLift_of_mem hu]
      · simp [hu, weakLift_of_notMem hu]
    have h_each : ∀ n : ℕ, 1 - ENNReal.ofReal C₀ / ENNReal.ofReal (R ^ q.toReal) ≤
        (Pi_seq n : Measure Z) (Set.range Sum.inr) := fun n ↦ by
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (measurable_weakLift R) h_closed_inr.measurableSet, h_pre_inr]
      let D : PathSpace 0 T d → ℝ≥0∞ := fun γ ↦
        ∫⁻ t in Set.Icc 0 T, (if ht : t ∈ Set.Icc 0 T then
          ENNReal.ofReal (‖derivEval 0 T hT.out.le ⟨t, ht⟩ γ‖ ^ q.toReal) else 0)
      have hD_meas : Measurable D := by
        have hD_eq : D = fun γ ↦ ∫⁻ t in Set.Icc 0 T, (if t ∈ Set.Ioo 0 T then
            ENNReal.ofReal (‖deriv (extendCurve 0 T hT.out.le γ) t‖ ^ q.toReal) else 0) := by
          funext γ; refine lintegral_congr_ae ?_
          filter_upwards [ae_Ioo_restrict_Icc, self_mem_ae_restrict measurableSet_Icc]
            with t ht_oo ht_cc
          simp only [ht_oo, ht_cc, ↓reduceIte, ↓reduceDIte, derivEval_def,
            derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)]
        rw [hD_eq]
        exact (Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
          (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp
            (measurable_deriv_with_param (continuous_uncurry_extendCurve hT.out.le))).pow_const
              q.toReal)) measurable_const).lintegral_prod_right'
      have h_markov : ENNReal.ofReal (R ^ q.toReal) *
          (η_sub n : Measure (PathSpace 0 T d)) {γ | ENNReal.ofReal (R ^ q.toReal) ≤ D γ} ≤
          ENNReal.ofReal C₀ := (mul_meas_ge_le_lintegral₀ hD_meas.aemeasurable _).trans (h_bd n)
      have h_ae_ac : ∀ᵐ γ ∂(η_sub n : Measure (PathSpace 0 T d)),
          AbsolutelyContinuousOnInterval (extendCurve 0 T hT.out.le γ) 0 T := by
        filter_upwards [liftedSolutions_subset_ae (h_sol n)
          (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions (h_sol n))] with γ hγ
        rw [mem_trajectorySolutions_iff] at hγ; exact hγ.1
      have h_sub_ae : (projWeakGraph T d q R)ᶜ ≤ᵐ[(η_sub n : Measure (PathSpace 0 T d))]
          {γ | ENNReal.ofReal (R ^ q.toReal) ≤ D γ} := by
        filter_upwards [h_ae_ac] with γ hAC hγ_not
        by_contra! hlt
        exact hγ_not (mem_projWeakGraph_of_ac_bound hT.out hq_top hR hAC hlt.le)
      have h_compl_le : (η_sub n : Measure (PathSpace 0 T d)) (projWeakGraph T d q R)ᶜ ≤
          ENNReal.ofReal C₀ / ENNReal.ofReal (R ^ q.toReal) := by
        refine (measure_mono_ae h_sub_ae).trans ?_
        have hR_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (R ^ q.toReal) :=
          ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)
        rwa [ENNReal.le_div_iff_mul_le (Or.inl hR_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
          mul_comm]
      have h_meas_P : (η_sub n : Measure (PathSpace 0 T d)) (projWeakGraph T d q R) +
          (η_sub n : Measure (PathSpace 0 T d)) (projWeakGraph T d q R)ᶜ = 1 := by
        rw [measure_add_measure_compl
          (isClosed_projWeakGraph (T := T) (d := d) (q := q) R).measurableSet, measure_univ]
      rw [tsub_le_iff_right]; exact h_meas_P.symm.trans_le (add_le_add le_rfl h_compl_le)
    exact (Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun k ↦ h_each (φ k)) (by isBoundedDefault)).trans h_limsup
  let proj01 : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  have hproj01_eq : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → (proj01 s : ℝ) = s := fun hs ↦
    congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hs)
  let f_but : Set.Icc 0 T → PathProba 0 T d → Euc d → Euc d → ℝ → ℝ≥0∞ :=
    fun t ν x z s ↦ ψ (proj01 s) * L t x z (evalPushforward 0 T t ν)
  have hψ_proj_meas : Measurable (fun r : ℝ ↦ ψ (proj01 r)) :=
    LowerSemicontinuous.measurable fun r c hc ↦
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_subtype_val.comp continuous_projIcc).tendsto r)
        (Filter.Eventually.of_forall fun x ↦ (proj01 x).2)).eventually
        (hψ.lsc_on (proj01 r) (proj01 r).2 c hc)
  let H_Z : Z × PathProba 0 T d → ℝ≥0∞ := fun p ↦ match p.1 with
    | Sum.inl _ => 0
    | Sum.inr (u, y) => buttazzoFunctional 0 T f_but u y.val p.2
  have hH_lsc : IsSeqLowerSemicontinuous H_Z := by
    rw [isSeqLowerSemicontinuous_iff]; rintro ⟨z, ν⟩ p_seq hp
    rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at hp
    rcases z with ⟨⟩ | ⟨u, y⟩
    · simp only [H_Z]; exact zero_le
    · have h_open_inr :
          IsOpen (Set.range (Sum.inr : PathSpace 0 T d × WeakBall T d q R → Z)) := by
        rw [isOpen_sum_iff]
        exact ⟨by simp, by rw [Set.preimage_range]; exact isOpen_univ⟩
      have h_ev_inr : ∀ᶠ k in atTop,
          (p_seq k).1 ∈ Set.range (Sum.inr : PathSpace 0 T d × WeakBall T d q R → Z) :=
        hp.1.eventually (h_open_inr.mem_nhds ⟨(u, y), rfl⟩)
      let extract : Z → PathSpace 0 T d × WeakBall T d q R := Sum.elim (fun _ ↦ (u, y)) id
      have h_ext_lim : Tendsto (fun k ↦ extract (p_seq k).1) atTop (𝓝 (u, y)) :=
        ((Continuous.sumElim continuous_const continuous_id).tendsto (Sum.inr (u, y))).comp hp.1
      rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at h_ext_lim
      have hv_wk : Tendsto (fun k ↦ toWeakSpace ℝ (LpIcc 0 T d q) (extract (p_seq k).1).2.val)
          atTop (𝓝 (toWeakSpace ℝ (LpIcc 0 T d q) y.val)) :=
        ((continuous_toWeakSpace_weakBall (T := T) (d := d) (q := q) R).tendsto y).comp
          h_ext_lim.2
      have h_but := thm_butlsc_i 0 T hT.out.le f_but
        (fun ν' ↦ (hψ_proj_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).mul
          (hL.measurable.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
              ((continuous_evalPushforward_time 0 T ν').measurable_probabilityMeasure.comp
                measurable_fst))))))
        (by
          filter_upwards [hL.ae_seq_lsc] with t ht_lsc ht yz ν' s hs yz_seq ν_seq s_seq hs_seq
            hyz hν' hs_lim
          dsimp only [f_but]; rw [hproj01_eq hs]
          simp_rw [show ∀ n, (proj01 (s_seq n) : ℝ) = s_seq n from fun n ↦ hproj01_eq (hs_seq n)]
          have h_et : Tendsto (fun n ↦ evalPushforward 0 T ⟨t, ht⟩ (ν_seq n)) atTop
              (𝓝 (evalPushforward 0 T ⟨t, ht⟩ ν')) := by
            simpa only [Function.comp_def, evalPushforward_def] using
              (ProbabilityMeasure.continuous_map (continuous_evalMap 0 T d ⟨t, ht⟩)).tendsto ν'
                |>.comp hν'
          exact ennreal_mul_le_liminf_mul
            (le_liminf_of_lowerSemicontinuousOn_Icc hψ.lsc_on hs hs_seq hs_lim)
            (isSeqLowerSemicontinuous_iff.mp (ht_lsc ht)
              (((continuous_fst.tendsto yz).comp hyz).prodMk_nhds
                (((continuous_snd.tendsto yz).comp hyz).prodMk_nhds h_et))))
        (Filter.Eventually.of_forall fun t _ ν' x s _ ↦ by
          rw [isConvexENNReal_iff]; intro z₁ z₂ c₁ c₂ hc₁ hc₂ hc; dsimp only [f_but]
          refine (mul_le_mul' le_rfl (isConvexENNReal_iff.mp (hL.convex_velocity _ x _)
            z₁ z₂ c₁ c₂ hc₁ hc₂ hc)).trans_eq (by ring))
        (Filter.Eventually.of_forall fun t _ x z' ν' s₁ hs₁ s₂ hs₂ hle ↦ by
          dsimp only [f_but]; rw [hproj01_eq hs₁, hproj01_eq hs₂]
          exact mul_le_mul' (hψ.antitone_on hs₁ hs₂ hle) le_rfl)
        h_ext_lim.1 hv_wk hp.2
      refine h_but.trans_eq (Filter.liminf_congr ?_)
      filter_upwards [h_ev_inr] with k ⟨⟨u', y'⟩, h_eq⟩; dsimp only [H_Z]; rw [← h_eq]; rfl
  have h_cor := cor_lscabs H_Z hH_lsc (fun k ↦ Pi_seq (φ k)) Pi_lim (fun k ↦ η_sub (φ k)) η_opt
    (hPi_lim.prodMk_nhds hη_φ)
  have h_lhs_eq : ∫⁻ u, (∫⁻ t in Set.Icc 0 T, if ht : t ∈ Set.Icc 0 T then
      ψ (multiplicity 0 T ⟨t, ht⟩ (u ⟨t, ht⟩) η_opt) *
        L ⟨t, ht⟩ (u ⟨t, ht⟩) (derivEval 0 T hT.out.le ⟨t, ht⟩ u)
          (evalPushforward 0 T ⟨t, ht⟩ η_opt) else 0) ∂ν =
      ∫⁻ z, H_Z (z, η_opt) ∂(Pi_lim : Measure Z) := by
    rw [lintegral_map (measurable_runningCost_integrand 0 T hT.out.le ψ hψ L hL η_opt)
      hπ_cont.measurable,
      ← lintegral_indicator (isOpen_sum_iff.mpr ⟨by simp, by simp⟩).measurableSet]
    refine lintegral_congr_ae ?_; filter_upwards [hae_F] with z hzF
    rcases z with _ | ⟨u, y⟩
    · simp [H_Z]
    · have huy : (u, y) ∈ weakGraph T d q R := by
        rcases hzF with ⟨_, _, h⟩ | ⟨_, hp, h⟩
        · cases h
        · rcases Sum.inr.inj h; exact hp
      simp only [Set.indicator_of_mem (Set.mem_range_self (u, y)), π, Sum.elim_inr, H_Z,
        buttazzoFunctional_def]
      refine lintegral_congr_ae ?_
      filter_upwards [(sobolevPathSpace_of_forall_rat_integral_eq hT.out u y.val huy).2]
        with t ht
      split_ifs with hmem
      · dsimp only [f_but]; rw [ht hmem, hproj01_eq (multiplicity_mem_Icc 0 T ⟨t, hmem⟩ _ η_opt)]
      · rfl
  have h_rhs_le : liminf (fun k ↦ ∫⁻ z, H_Z (z, η_sub (φ k)) ∂(Pi_seq (φ k) : Measure Z)) atTop ≤
      liminf (fun k ↦ runningCost 0 T hT.out.le ψ L (η_sub (φ k))) atTop := by
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun k ↦ ?_)
    have hH_lsc_k : IsSeqLowerSemicontinuous (fun z ↦ H_Z (z, η_sub (φ k))) :=
      isSeqLowerSemicontinuous_iff.mpr fun z z_seq hz ↦ isSeqLowerSemicontinuous_iff.mp hH_lsc
        (hz.prodMk_nhds tendsto_const_nhds)
    have hH_meas_k : Measurable (fun z ↦ H_Z (z, η_sub (φ k))) :=
      hH_lsc_k.lowerSemicontinuous.measurable
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hH_meas_k (measurable_weakLift R),
      runningCost_def]
    refine lintegral_mono fun u ↦ ?_
    by_cases hu : u ∈ projWeakGraph T d q R
    · simp only [weakLift_of_mem hu, H_Z, buttazzoFunctional_def]
      refine (lintegral_congr_ae ?_).le
      filter_upwards [(sobolevPathSpace_of_forall_rat_integral_eq hT.out u
        (weakGraphSelector T d q R ⟨u, hu⟩).val (weakGraphSelector_mem ⟨u, hu⟩)).2] with t ht
      split_ifs with hmem
      · dsimp only [f_but]
        rw [ht hmem, hproj01_eq (multiplicity_mem_Icc 0 T ⟨t, hmem⟩ _ (η_sub (φ k)))]
      · rfl
    · simp only [weakLift_of_notMem hu, H_Z]; exact zero_le
  exact ⟨ν, φ, hφ_mono, hν_le, h_mass, (h_lhs_eq ▸ h_cor).trans h_rhs_le⟩

end Papers.arxiv_2503_09168

end
