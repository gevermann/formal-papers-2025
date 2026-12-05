module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.Defs
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Goursat Kernel Construction via Neumann Series

Construction and basic estimates of the Goursat kernel $w(x, t)$ and its characteristic-coordinate
representation $v(\xi, \eta) = w((\eta-\xi)/2, (\eta+\xi)/2)$ for a locally summable potential
$q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$:
* Characteristic domains `charTri R`, `charSector`, `spacetimeTri T`, `spacetimeSector`.
* Potential $L^1$ cumulative bound `potentialBound q η = (1/2) ∫_0^{η/2} ‖q(s)‖ ds`.
* Integral operator `vStepOp q` and Neumann iterates `vIterOp q k` with pointwise factorial
  decay `‖vIterOp q k ξ η‖ ≤ S(η)^{k+1} ξ^k / k!`.
* Convergent Goursat kernel `vOp q = vZeroOp q + vtOp q`, uniqueness of continuous solutions to
  `u = vZeroOp q + vStepOp q u`, continuity on `charSector`, bound `‖vOp q ξ η‖ ≤ S(η) exp(ξ S(η))`,
  and physical-coordinate kernels `wZeroOp q`, `wtOp q`, `wOp q`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3, equations
  `\eqref{w1}`--`\eqref{v int eq}` and Neumann series estimate (lines 238--288).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval Nat Topology

/-! ### 1. Operator Space, Characteristic Regions, and Cumulative Potential Bound -/

/-- Bounded linear endomorphisms on $\mathbb{C}^n$, carrying the natural Banach algebra and
operator norm topology for matrix-valued kernels. -/
abbrev OpMat (n : ℕ) := Vec n →L[ℂ] Vec n

/-- Characteristic triangle `{(ξ, η) | 0 ≤ ξ ≤ η ≤ R}`. -/
def charTri (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ R}

/-- Unbounded characteristic sector `{(ξ, η) | 0 ≤ ξ ≤ η}`. -/
def charSector : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2}

/-- Space-time triangle `{(x, t) | 0 ≤ x ≤ t ≤ T}`. -/
def spacetimeTri (T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}

/-- Unbounded space-time sector `{(x, t) | 0 ≤ x ≤ t}`. -/
def spacetimeSector : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2}

theorem charTri_subset_charSector (R : ℝ) : charTri R ⊆ charSector :=
  fun _ h ↦ ⟨h.1, h.2.1⟩

theorem measurableSet_charTri (R : ℝ) : MeasurableSet (charTri R) := by
  have h : charTri R =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ R} := by
    ext p; simp [charTri, and_assoc]
  rw [h]
  exact ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd)).inter
    (measurableSet_le measurable_snd measurable_const)

theorem isCompact_charTri (R : ℝ) : IsCompact (charTri R) := by
  have hsub : charTri R ⊆ Icc 0 R ×ˢ Icc 0 R := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩
  have hcl : IsClosed (charTri R) := by
    have heq : charTri R =
        {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ R} := by
      ext p; simp [charTri, and_assoc]
    rw [heq]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_snd)).inter
      (isClosed_le continuous_snd continuous_const)
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

theorem isCompact_spacetimeTri (T : ℝ) : IsCompact (spacetimeTri T) :=
  isCompact_charTri T

theorem spacetimeTri_mapsTo_charTri (T : ℝ) :
    MapsTo (fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2 + p.1)) (spacetimeTri T) (charTri (2 * T)) := by
  rintro ⟨x, t⟩ ⟨hx, hxt, htT⟩
  exact ⟨by linarith, by linarith, by linarith⟩

theorem spacetimeSector_mapsTo_charSector :
    MapsTo (fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2 + p.1)) spacetimeSector charSector := by
  rintro ⟨x, t⟩ ⟨hx, hxt⟩
  exact ⟨by linarith, by linarith⟩

/-- Cumulative potential bound $S(\eta) = \frac{1}{2} \int_0^{\eta/2} \|q(s)\|\,ds$. -/
def potentialBound {n : ℕ} (q : ℝ → Mat n) (η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(η / 2), ‖qCLM q s‖

theorem potentialBound_def {n : ℕ} (q : ℝ → Mat n) (η : ℝ) :
    potentialBound q η = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(η / 2), ‖qCLM q s‖ := rfl

@[simp]
theorem potentialBound_zero {n : ℕ} (q : ℝ → Mat n) : potentialBound q 0 = 0 := by
  simp [potentialBound]

theorem potentialBound_nonneg {n : ℕ} (q : ℝ → Mat n) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ potentialBound q η := by
  unfold potentialBound
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)

theorem potentialBound_mono {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {η₁ η₂ : ℝ} (h1 : 0 ≤ η₁) (h12 : η₁ ≤ η₂) :
    potentialBound q η₁ ≤ potentialBound q η₂ := by
  unfold potentialBound
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : IntervalIntegrable (fun s ↦ ‖qCLM q s‖) volume 0 (η₂ / 2) :=
    (hq.intervalIntegrable (by positivity) (by linarith)).norm
  have hsub1 : uIcc 0 (η₁ / 2) ⊆ uIcc 0 (η₂ / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : uIcc (η₁ / 2) (η₂ / 2) ⊆ uIcc 0 (η₂ / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2)
  have hnn : 0 ≤ ∫ s in (η₁ / 2)..(η₂ / 2), ‖qCLM q s‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  linarith

theorem continuousOn_potentialBound {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    ContinuousOn (potentialBound q) (Ici 0) := by
  intro η hη
  rw [ContinuousWithinAt]
  have hint : IntervalIntegrable (fun s ↦ ‖qCLM q s‖) volume 0 ((η + 1) / 2) :=
    (hq.intervalIntegrable (by positivity) (by linarith [show (0 : ℝ) ≤ η from hη])).norm
  have hcont : ContinuousOn (fun y : ℝ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(y / 2), ‖qCLM q s‖)
      (Icc 0 (η + 1)) := by
    refine continuousOn_const.mul ?_
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (b₁ := (0 : ℝ)) (b₂ := (η + 1) / 2) hint left_mem_uIcc
    refine ContinuousOn.comp hp (continuousOn_id.div_const 2) fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith [show (0 : ℝ) ≤ η from hη])]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub : Icc (0 : ℝ) (η + 1) ∈ 𝓝[Ici 0] η := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (η + 1), isOpen_Iio, by simp, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, le_of_lt hy1⟩⟩
  exact hcont.continuousWithinAt ⟨hη, by linarith⟩ |>.mono_of_mem_nhdsWithin hsub

/-! ### 2. Product Integrability Helpers on Characteristic Triangles -/

lemma integrable_comp_shear_half {F : Type*} [NormedAddCommGroup F]
    {f : ℝ × ℝ → F} (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1, (p.2 - p.1) / 2)) volume := by
  have hf' : Integrable f (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hmap : Measure.map ((1 / 2 : ℝ) • · : ℝ → ℝ) volume =
      ENNReal.ofReal |(1 / 2 : ℝ)|⁻¹ • (volume : Measure ℝ) := by
    rw [Measure.map_addHaar_smul volume (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    simp
  have hmp_mul : MeasurePreserving ((1 / 2 : ℝ) • · : ℝ → ℝ) volume
      (ENNReal.ofReal |(1 / 2 : ℝ)|⁻¹ • (volume : Measure ℝ)) :=
    ⟨measurable_const_smul _, hmap⟩
  have hmp_prod2 : MeasurePreserving (Prod.map id ((1 / 2 : ℝ) • · : ℝ → ℝ))
      ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod (ENNReal.ofReal |(1 / 2 : ℝ)|⁻¹ • volume)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod hmp_mul
  have hmp1 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.1 + p.2))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_neg_add volume volume
  have hf_smul : Integrable f (volume.prod (ENNReal.ofReal |(1 / 2 : ℝ)|⁻¹ • volume)) := by
    rw [Measure.prod_smul_right]
    exact hf'.smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable (fun p : ℝ × ℝ ↦ f (p.1, (1 / 2 : ℝ) • (-p.1 + p.2))) (volume.prod volume) :=
    (hmp_prod2.comp hmp1).integrable_comp_of_integrable hf_smul
  rw [Measure.volume_eq_prod]
  refine h1.congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq, smul_eq_mul]
  congr 2
  ring

lemma integrableOn_qCLM_shear {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (R : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM q ((p.2 - p.1) / 2)) (charTri R) volume := by
  rcases le_or_gt R 0 with hR | hR
  · have hsub : charTri R ⊆ {p : ℝ × ℝ | p.1 = p.2} := fun p ⟨_, h2, h3⟩ ↦ by
      change p.1 = p.2; linarith
    have hms : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hdiag : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hms]
      refine lintegral_eq_zero_iff' (by measurability) |>.mpr (Eventually.of_forall fun x ↦ ?_)
      have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      change volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
      rw [heq, Real.volume_singleton]
    refine IntegrableOn.mono_set ?_ hsub
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hdiag]
    exact integrable_zero_measure
  · let qCut : ℝ → OpMat n := (Icc 0 R).indicator (qCLM q)
    have hqCut : Integrable qCut volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (hq R hR.le)
    let boxF : ℝ × ℝ → OpMat n :=
      fun z ↦ (Icc 0 R).indicator (fun _ ↦ (1 : ℝ)) z.1 • qCut z.2
    have hboxF : Integrable boxF volume := by
      rw [Measure.volume_eq_prod]
      have h1 : Integrable (fun y : ℝ ↦ (Icc 0 R).indicator (fun _ ↦ (1 : ℝ)) y) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp))
      exact h1.smul_prod hqCut
    have hcomp : Integrable (fun p : ℝ × ℝ ↦ boxF (p.1, (p.2 - p.1) / 2)) volume :=
      integrable_comp_shear_half hboxF
    refine (hcomp.integrableOn (s := charTri R)).congr_fun (fun p hp ↦ ?_)
      (measurableSet_charTri R)
    have hp1 : p.1 ∈ Icc 0 R := ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have hp2 : (p.2 - p.1) / 2 ∈ Icc 0 R := ⟨by linarith [hp.2.1], by linarith [hp.1, hp.2.2]⟩
    change (Icc 0 R).indicator (fun _ ↦ (1 : ℝ)) p.1 • qCut ((p.2 - p.1) / 2) =
      qCLM q ((p.2 - p.1) / 2)
    rw [indicator_of_mem hp1, one_smul]
    exact indicator_of_mem hp2 (f := qCLM q)

lemma continuous_comp_opMat_left {n : ℕ} :
    Continuous (fun p : OpMat n × OpMat n ↦ p.1.comp p.2) :=
  (ContinuousLinearMap.compL ℂ (Vec n) (Vec n) (Vec n)).continuous₂

lemma integrableOn_qCLM_shear_comp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R : ℝ} {u : ℝ → ℝ → OpMat n}
    (hu : ContinuousOn (Function.uncurry u) (charTri R)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2))
      (charTri R) volume := by
  obtain ⟨M, hM⟩ := (isCompact_charTri R).exists_bound_of_continuousOn hu
  have hqInt : IntegrableOn (fun p : ℝ × ℝ ↦ qCLM q ((p.2 - p.1) / 2)) (charTri R) volume :=
    integrableOn_qCLM_shear hq R
  have hu_meas : AEStronglyMeasurable (Function.uncurry u) (volume.restrict (charTri R)) :=
    hu.aestronglyMeasurable (measurableSet_charTri R)
  have hprod_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2))
      (volume.restrict (charTri R)) :=
    continuous_comp_opMat_left.comp_aestronglyMeasurable (hqInt.aestronglyMeasurable.prodMk hu_meas)
  refine (hqInt.norm.mul_const M).mono' hprod_meas ?_
  filter_upwards [ae_restrict_mem (measurableSet_charTri R)] with p hp
  calc ‖(qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2)‖
      ≤ ‖qCLM q ((p.2 - p.1) / 2)‖ * ‖u p.1 p.2‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖qCLM q ((p.2 - p.1) / 2)‖ * M :=
        mul_le_mul_of_nonneg_left (hM p hp) (norm_nonneg _)

/-! ### 3. Zero-Order Kernel, Volterra Operator $V$, and Neumann Iterates -/

/-- Explicit leading Goursat kernel term
$v_0(\xi, \eta) = -\frac{1}{2} \int_{\xi/2}^{\eta/2} q(s)\,ds$. -/
def vZeroOp {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (-(1 / 2 : ℂ)) • ∫ s in (ξ / 2)..(η / 2), qCLM q s

theorem vZeroOp_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vZeroOp q ξ η = (-(1 / 2 : ℂ)) • ∫ s in (ξ / 2)..(η / 2), qCLM q s := rfl

@[simp]
theorem vZeroOp_diag {n : ℕ} (q : ℝ → Mat n) (ξ : ℝ) : vZeroOp q ξ ξ = 0 := by
  simp [vZeroOp]

theorem vZeroOp_zero_left {n : ℕ} (q : ℝ → Mat n) (η : ℝ) :
    vZeroOp q 0 η = (-(1 / 2 : ℂ)) • ∫ s in (0 : ℝ)..(η / 2), qCLM q s := by
  simp [vZeroOp]

theorem norm_vZeroOp_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    ‖vZeroOp q ξ η‖ ≤ potentialBound q η := by
  unfold vZeroOp potentialBound
  have hc_norm : ‖(-(1 / 2 : ℂ))‖ = (1 / 2 : ℝ) := by norm_num
  rw [norm_smul, hc_norm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle1 : ‖∫ s in (ξ / 2)..(η / 2), qCLM q s‖ ≤ ∫ s in (ξ / 2)..(η / 2), ‖qCLM q s‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hint : IntervalIntegrable (fun s ↦ ‖qCLM q s‖) volume 0 (η / 2) :=
    (hq.intervalIntegrable (by positivity) (by linarith)).norm
  have hsub1 : uIcc 0 (ξ / 2) ⊆ uIcc 0 (η / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : uIcc (ξ / 2) (η / 2) ⊆ uIcc 0 (η / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2)
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..(ξ / 2), ‖qCLM q s‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  linarith

theorem continuousOn_vZeroOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (R : ℝ) : ContinuousOn (Function.uncurry (vZeroOp q)) (charTri R) := by
  rcases lt_or_ge R 0 with hR | hR
  · have hempty : charTri R = ∅ := by
      ext p; simp only [charTri, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩; linarith
    rw [hempty]
    exact continuousOn_empty _
  · have hint : IntervalIntegrable (qCLM q) volume 0 (R / 2) :=
      hq.intervalIntegrable le_rfl (by linarith)
    have hP : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, qCLM q s) (Icc 0 (R / 2)) := by
      have hp := intervalIntegral.continuousOn_primitive_interval'
        (b₁ := (0 : ℝ)) (b₂ := R / 2) hint left_mem_uIcc
      rwa [uIcc_of_le (by linarith)] at hp
    have hP2 : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(x / 2), qCLM q s) (Icc 0 R) :=
      hP.comp (continuousOn_id.div_const 2) fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have heq : EqOn (Function.uncurry (vZeroOp q))
        (fun p : ℝ × ℝ ↦ (-(1 / 2 : ℂ)) •
          ((∫ s in (0 : ℝ)..(p.2 / 2), qCLM q s) -
            (∫ s in (0 : ℝ)..(p.1 / 2), qCLM q s)))
        (charTri R) := by
      rintro ⟨ξ, η⟩ ⟨h1, h2, h3⟩
      dsimp only [Function.uncurry, vZeroOp]
      have hp1 : ξ / 2 ∈ uIcc 0 (R / 2) := by
        rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith, by linarith⟩
      have hp2 : η / 2 ∈ uIcc 0 (R / 2) := by
        rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith, by linarith⟩
      have hsub := intervalIntegral.integral_interval_sub_left
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hp2))
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hp1))
      rw [hsub]
    refine ContinuousOn.congr ?_ heq
    refine ContinuousOn.const_smul ?_ (-(1 / 2 : ℂ))
    refine (hP2.comp continuousOn_snd fun ⟨ξ, η⟩ ⟨h1, h2, h3⟩ ↦ ⟨h1.trans h2, h3⟩).sub
      (hP2.comp continuousOn_fst fun ⟨ξ, η⟩ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.trans h3⟩)

/-- Goursat Volterra integral operator
$(V u)(\xi, \eta) = -\frac{1}{4} \int_0^\xi \int_\xi^\eta q\left(\frac{\eta_1-\xi_1}{2}\right)
u(\xi_1, \eta_1)\,d\eta_1\,d\xi_1$. -/
def vStepOp {n : ℕ} (q : ℝ → Mat n) (u : ℝ → ℝ → OpMat n) (ξ η : ℝ) : OpMat n :=
  (-(1 / 4 : ℂ)) • ∫ ξ₁ in (0 : ℝ)..ξ, ∫ η₁ in ξ..η,
    (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)

theorem vStepOp_def {n : ℕ} (q : ℝ → Mat n) (u : ℝ → ℝ → OpMat n) (ξ η : ℝ) :
    vStepOp q u ξ η =
      (-(1 / 4 : ℂ)) • ∫ ξ₁ in (0 : ℝ)..ξ, ∫ η₁ in ξ..η,
        (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁) := rfl

@[simp]
theorem vStepOp_diag {n : ℕ} (q : ℝ → Mat n) (u : ℝ → ℝ → OpMat n) (ξ : ℝ) :
    vStepOp q u ξ ξ = 0 := by
  simp [vStepOp]

@[simp]
theorem vStepOp_zero_left {n : ℕ} (q : ℝ → Mat n) (u : ℝ → ℝ → OpMat n) (η : ℝ) :
    vStepOp q u 0 η = 0 := by
  simp [vStepOp]

private lemma integrableOn_box_subset_charTri {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R ξ η : ℝ} (_hξ : 0 ≤ ξ) (_hξη : ξ ≤ η) (hη : η ≤ R)
    {u : ℝ → ℝ → OpMat n} (hu : ContinuousOn (Function.uncurry u) (charTri R)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2))
      (Ioc 0 ξ ×ˢ Ioc ξ η) volume := by
  refine (integrableOn_qCLM_shear_comp hq hu).mono_set ?_
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  exact ⟨hx1.le, hx2.trans hy1.le, hy2.trans hη⟩

theorem vStepOp_eq_setIntegral {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (hη : η ≤ R)
    {u : ℝ → ℝ → OpMat n} (hu : ContinuousOn (Function.uncurry u) (charTri R)) :
    vStepOp q u ξ η = (-(1 / 4 : ℂ)) • ∫ p in charTri R,
      (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
        (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2)) p := by
  unfold vStepOp
  congr 1
  have hbox : IntegrableOn (fun p : ℝ × ℝ ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2))
      (Ioc 0 ξ ×ˢ Ioc ξ η) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrableOn_box_subset_charTri hq hξ hξη hη hu
  rw [intervalIntegral.integral_of_le hξ]
  have hinner : EqOn (fun ξ₁ ↦ ∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁))
      (fun ξ₁ ↦ ∫ η₁ in Ioc ξ η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)) (Ioc 0 ξ) :=
    fun ξ₁ _ ↦ intervalIntegral.integral_of_le hξη
  rw [setIntegral_congr_fun measurableSet_Ioc hinner]
  rw [← setIntegral_prod _ hbox]
  rw [← Measure.volume_eq_prod]
  have hind : ∫ p in charTri R,
      (Ioc 0 ξ ×ˢ Ioc ξ η).indicator (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2)) p =
      ∫ p in Ioc 0 ξ ×ˢ Ioc ξ η, (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2) := by
    rw [← MeasureTheory.integral_indicator (measurableSet_charTri R),
      ← MeasureTheory.integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    congr 1
    funext p
    by_cases hp : p ∈ Ioc 0 ξ ×ˢ Ioc ξ η
    · have hpT : p ∈ charTri R := ⟨hp.1.1.le, hp.1.2.trans hp.2.1.le, hp.2.2.trans hη⟩
      rw [indicator_of_mem hpT]
    · by_cases hpT : p ∈ charTri R
      · rw [indicator_of_mem hpT, indicator_of_notMem hp]
      · rw [indicator_of_notMem hpT, indicator_of_notMem hp]
  exact hind.symm

theorem continuousOn_vStepOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R : ℝ} {u : ℝ → ℝ → OpMat n} (hu : ContinuousOn (Function.uncurry u) (charTri R)) :
    ContinuousOn (Function.uncurry (vStepOp q u)) (charTri R) := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, Function.uncurry_apply_pair,
    vStepOp_eq_setIntegral hq hp₀.1 hp₀.2.1 hp₀.2.2 hu]
  let g : ℝ × ℝ → OpMat n := fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2)
  have hg : IntegrableOn g (charTri R) volume := integrableOn_qCLM_shear_comp hq hu
  let F : ℝ × ℝ → ℝ × ℝ → OpMat n := fun q₀ p ↦ (Ioc 0 q₀.1 ×ˢ Ioc q₀.1 q₀.2).indicator g p
  have hF_meas : ∀ᶠ q₀ in 𝓝[charTri R] p₀,
      AEStronglyMeasurable (F q₀) (volume.restrict (charTri R)) :=
    Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hbound : ∀ᶠ q₀ in 𝓝[charTri R] p₀, ∀ᵐ p ∂volume.restrict (charTri R),
      ‖F q₀ p‖ ≤ ‖g p‖ :=
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self _ _
  have hlim : ∀ᵐ p ∂volume.restrict (charTri R),
      Tendsto (fun q₀ ↦ F q₀ p) (𝓝[charTri R] p₀) (𝓝 (F p₀ p)) := by
    have hfst_null : ∀ c : ℝ, (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = c} = 0 := by
      intro c
      have heq : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ univ := by ext p; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hsnd_null : ∀ c : ℝ, (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = c} = 0 := by
      intro c
      have heq : {p : ℝ × ℝ | p.2 = c} = univ ×ˢ ({c} : Set ℝ) := by ext p; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hae_not : ∀ᵐ p ∂volume.restrict (charTri R),
        p.1 ≠ p₀.1 ∧ p.2 ≠ p₀.1 ∧ p.2 ≠ p₀.2 := by
      refine ae_restrict_of_ae ?_
      have hn1 : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p₀.1 := ae_iff.mpr (by simpa using hfst_null p₀.1)
      have hn2 : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ p₀.1 := ae_iff.mpr (by simpa using hsnd_null p₀.1)
      have hn3 : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ p₀.2 := ae_iff.mpr (by simpa using hsnd_null p₀.2)
      exact hn1.and (hn2.and hn3)
    filter_upwards [hae_not] with p ⟨hne1, hne2, hne3⟩
    have hpt_tend : ∀ᶠ q₀ in 𝓝[charTri R] p₀,
        (p ∈ Ioc 0 q₀.1 ×ˢ Ioc q₀.1 q₀.2) ↔ (p ∈ Ioc 0 p₀.1 ×ˢ Ioc p₀.1 p₀.2) := by
      have h1 : ∀ᶠ q₀ : ℝ × ℝ in 𝓝 p₀, (p.1 ≤ q₀.1) ↔ (p.1 ≤ p₀.1) := by
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hlt] with q₀ hq₀
          simp [hq₀.le, hlt.le]
        · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hgt] with q₀ hq₀
          simp [not_le.mpr hq₀, not_le.mpr hgt]
      have h2 : ∀ᶠ q₀ : ℝ × ℝ in 𝓝 p₀, (q₀.1 < p.2) ↔ (p₀.1 < p.2) := by
        rcases lt_or_gt_of_ne hne2.symm with hlt | hgt
        · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with q₀ hq₀
          simp [hq₀, hlt]
        · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hgt] with q₀ hq₀
          simp [not_lt.mpr hq₀.le, not_lt.mpr hgt.le]
      have h3 : ∀ᶠ q₀ : ℝ × ℝ in 𝓝 p₀, (p.2 ≤ q₀.2) ↔ (p.2 ≤ p₀.2) := by
        rcases lt_or_gt_of_ne hne3 with hlt | hgt
        · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hlt] with q₀ hq₀
          simp [hq₀.le, hlt.le]
        · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hgt] with q₀ hq₀
          simp [not_le.mpr hq₀, not_le.mpr hgt]
      filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and h3))] with q₀ ⟨e1, e2, e3⟩
      simp only [mem_prod, mem_Ioc, e1, e2, e3]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpt_tend] with q₀ hq₀
    by_cases hp : p ∈ Ioc 0 p₀.1 ×ˢ Ioc p₀.1 p₀.2
    · have hq' : p ∈ Ioc 0 q₀.1 ×ˢ Ioc q₀.1 q₀.2 := hq₀.mpr hp
      simp [F, indicator_of_mem hp, indicator_of_mem hq']
    · have hq' : p ∉ Ioc 0 q₀.1 ×ˢ Ioc q₀.1 q₀.2 := fun h ↦ hp (hq₀.mp h)
      simp [F, indicator_of_notMem hp, indicator_of_notMem hq']
  have htend : Tendsto (fun q₀ ↦ ∫ p in charTri R, F q₀ p) (𝓝[charTri R] p₀)
      (𝓝 (∫ p in charTri R, F p₀ p)) :=
    tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖g p‖) hF_meas hbound hg.norm hlim
  have htend_smul := (tendsto_const_nhds (x := (-(1 / 4 : ℂ)))).smul htend
  refine htend_smul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q₀ hq₀
  exact (vStepOp_eq_setIntegral hq hq₀.1 hq₀.2.1 hq₀.2.2 hu).symm

theorem vStepOp_add {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (hη : η ≤ R)
    {u v : ℝ → ℝ → OpMat n} (hu : ContinuousOn (Function.uncurry u) (charTri R))
    (hv : ContinuousOn (Function.uncurry v) (charTri R)) :
    vStepOp q (fun x y ↦ u x y + v x y) ξ η = vStepOp q u ξ η + vStepOp q v ξ η := by
  have huv : ContinuousOn (Function.uncurry (fun x y ↦ u x y + v x y)) (charTri R) := hu.add hv
  rw [vStepOp_eq_setIntegral hq hξ hξη hη huv,
    vStepOp_eq_setIntegral hq hξ hξη hη hu, vStepOp_eq_setIntegral hq hξ hξη hη hv]
  have hgu : IntegrableOn (fun p : ℝ × ℝ ↦ (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
      (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2)) p) (charTri R) volume :=
    (integrableOn_qCLM_shear_comp hq hu).indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  have hgv : IntegrableOn (fun p : ℝ × ℝ ↦ (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
      (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (v p.1 p.2)) p) (charTri R) volume :=
    (integrableOn_qCLM_shear_comp hq hv).indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  have hsplit : EqOn
      (fun p : ℝ × ℝ ↦ (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
        (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2 + v p.1 p.2)) p)
      (fun p : ℝ × ℝ ↦
        (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
          (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2)) p +
        (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
          (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (v p.1 p.2)) p)
      (charTri R) := fun p _ ↦ by
    by_cases hp : p ∈ Ioc 0 ξ ×ˢ Ioc ξ η <;>
      simp [indicator, hp, ContinuousLinearMap.comp_add]
  rw [setIntegral_congr_fun (measurableSet_charTri R) hsplit, integral_add hgu hgv, smul_add]

theorem vStepOp_norm_bound {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R : ℝ} {u : ℝ → ℝ → OpMat n} (hu : ContinuousOn (Function.uncurry u) (charTri R))
    (k : ℕ) (hbound : ∀ ξ η, (ξ, η) ∈ charTri R →
      ‖u ξ η‖ ≤ potentialBound q η ^ (k + 1) * ξ ^ k / (k ! : ℝ))
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (hη : η ≤ R) :
    ‖vStepOp q u ξ η‖ ≤ potentialBound q η ^ (k + 2) * ξ ^ (k + 1) / ((k + 1)! : ℝ) := by
  unfold vStepOp
  have hc_norm : ‖(-(1 / 4 : ℂ))‖ = (1 / 4 : ℝ) := by norm_num
  rw [norm_smul, hc_norm]
  have hint_outer : IntervalIntegrable
      (fun ξ₁ ↦ ∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)) volume 0 ξ := by
    have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2))
        (Ioc 0 ξ ×ˢ Ioc ξ η) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact integrableOn_box_subset_charTri hq hξ hξη hη hu
    have hint1 : Integrable (fun p : ℝ × ℝ ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2))
        ((volume.restrict (Ioc 0 ξ)).prod (volume.restrict (Ioc ξ η))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hle := (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ).mpr hint1.integral_prod_left
    refine hle.congr fun ξ₁ _ ↦ ?_
    exact (intervalIntegral.integral_of_le hξη).symm
  have hnorm1 : (1 / 4 : ℝ) * ‖∫ ξ₁ in (0 : ℝ)..ξ,
        ∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
      (1 / 4 : ℝ) * ∫ ξ₁ in (0 : ℝ)..ξ,
        ‖∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ :=
    mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hξ) (by positivity)
  have hS_nn : 0 ≤ potentialBound q η := potentialBound_nonneg q (hξ.trans hξη)
  let C : ℝ := potentialBound q η ^ (k + 1) / (k ! : ℝ)
  have hC_nn : 0 ≤ C := div_nonneg (pow_nonneg hS_nn _) (Nat.cast_nonneg _)
  have hinner_pt : ∀ ξ₁ ∈ Icc 0 ξ,
      ‖∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
        4 * potentialBound q η * C * ξ₁ ^ k := by
    intro ξ₁ hξ₁
    have hq_line : IntervalIntegrable (fun η₁ ↦ ‖qCLM q ((η₁ - ξ₁) / 2)‖) volume ξ η := by
      have hsub := hq.intervalIntegrable (a := (ξ - ξ₁) / 2) (b := (η - ξ₁) / 2)
        (by linarith [hξ₁.2]) (by linarith [hξ₁.2, hξη])
      have hmul := (hsub.norm.comp_mul_left (c := (1 / 2 : ℝ)) (by norm_num)).comp_sub_right ξ₁
      have heq1 : (ξ - ξ₁) / 2 / (1 / 2) + ξ₁ = ξ := by ring
      have heq2 : (η - ξ₁) / 2 / (1 / 2) + ξ₁ = η := by ring
      have hfn : (fun η₁ : ℝ ↦ ‖qCLM q (1 / 2 * (η₁ - ξ₁))‖) =
          fun η₁ ↦ ‖qCLM q ((η₁ - ξ₁) / 2)‖ := by ext η₁; ring_nf
      rw [heq1, heq2, hfn] at hmul
      exact hmul
    obtain ⟨M, hM⟩ := (isCompact_charTri R).exists_bound_of_continuousOn hu
    have hu_cont : ContinuousOn (u ξ₁) (Icc ξ η) :=
      hu.comp (continuousOn_const.prodMk continuousOn_id) fun η₁ hη₁ ↦
        ⟨hξ₁.1, hξ₁.2.trans hη₁.1, hη₁.2.trans hη⟩
    have hq_meas : AEStronglyMeasurable (fun η₁ ↦ qCLM q ((η₁ - ξ₁) / 2))
        (volume.restrict (Ioc ξ η)) := by
      have hsub := hq.intervalIntegrable (a := (ξ - ξ₁) / 2) (b := (η - ξ₁) / 2)
        (by linarith [hξ₁.2]) (by linarith [hξ₁.2, hξη])
      have hq' := (hsub.comp_mul_left (c := (1 / 2 : ℝ)) (by norm_num)).comp_sub_right ξ₁
      have heq1 : (ξ - ξ₁) / 2 / (1 / 2) + ξ₁ = ξ := by ring
      have heq2 : (η - ξ₁) / 2 / (1 / 2) + ξ₁ = η := by ring
      have hfn : (fun η₁ : ℝ ↦ qCLM q (1 / 2 * (η₁ - ξ₁))) =
          fun η₁ ↦ qCLM q ((η₁ - ξ₁) / 2) := by ext η₁; ring_nf
      rw [heq1, heq2, hfn] at hq'
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hξη).mp hq' |>.1
    have hu_meas : AEStronglyMeasurable (u ξ₁) (volume.restrict (Ioc ξ η)) :=
      (hu_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hpm : AEStronglyMeasurable
        (fun η₁ ↦ (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)) (volume.restrict (Ioc ξ η)) :=
      continuous_comp_opMat_left.comp_aestronglyMeasurable (hq_meas.prodMk hu_meas)
    have hint_lhs : IntervalIntegrable (fun η₁ ↦ ‖(qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖)
        volume ξ η := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hξη]
      have hdom : IntegrableOn (fun η₁ ↦ ‖qCLM q ((η₁ - ξ₁) / 2)‖ * M) (Ioc ξ η) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hξη).mp (hq_line.mul_const M)
      refine hdom.mono' hpm.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η₁ hη₁
      have hη₁' : η₁ ∈ Icc ξ η := Ioc_subset_Icc_self hη₁
      rw [norm_norm]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM (ξ₁, η₁) ⟨hξ₁.1, hξ₁.2.trans hη₁'.1, hη₁'.2.trans hη⟩)
          (norm_nonneg _))
    have h1 : ‖∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
        ∫ η₁ in ξ..η, ‖(qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hξη
    have h2 : ∫ η₁ in ξ..η, ‖(qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
        ∫ η₁ in ξ..η, ‖qCLM q ((η₁ - ξ₁) / 2)‖ * (C * ξ₁ ^ k) := by
      refine intervalIntegral.integral_mono_on hξη hint_lhs (hq_line.mul_const _) fun η₁ hη₁ ↦ ?_
      have hmem : (ξ₁, η₁) ∈ charTri R := ⟨hξ₁.1, hξ₁.2.trans hη₁.1, hη₁.2.trans hη⟩
      have hb1 := hbound ξ₁ η₁ hmem
      have hb2 : potentialBound q η₁ ^ (k + 1) * ξ₁ ^ k / (k ! : ℝ) ≤ C * ξ₁ ^ k := by
        have hSm := pow_le_pow_left₀ (potentialBound_nonneg q (hξ₁.1.trans hmem.2.1))
          (potentialBound_mono hq (hξ₁.1.trans hmem.2.1) hη₁.2) (k + 1)
        have hxn : 0 ≤ ξ₁ ^ k := pow_nonneg hξ₁.1 k
        calc potentialBound q η₁ ^ (k + 1) * ξ₁ ^ k / (k ! : ℝ)
            ≤ potentialBound q η ^ (k + 1) * ξ₁ ^ k / (k ! : ℝ) := by gcongr
          _ = C * ξ₁ ^ k := by simp only [C]; ring
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hb1.trans hb2) (norm_nonneg _))
    have h3 : ∫ η₁ in ξ..η, ‖qCLM q ((η₁ - ξ₁) / 2)‖ ≤ 4 * potentialBound q η := by
      have hsub := intervalIntegral.integral_comp_div_sub (f := fun s ↦ ‖qCLM q s‖)
        (a := ξ) (b := η) two_ne_zero (ξ₁ / 2)
      have heq_fn : (fun η₁ : ℝ ↦ ‖qCLM q ((η₁ - ξ₁) / 2)‖) =
          fun η₁ ↦ ‖qCLM q (η₁ / 2 - ξ₁ / 2)‖ := by
        ext η₁; ring_nf
      have hpos : ∫ s in (ξ / 2 - ξ₁ / 2)..(η / 2 - ξ₁ / 2), ‖qCLM q s‖ ≤
          ∫ s in (0 : ℝ)..(η / 2), ‖qCLM q s‖ := by
        have hint_full : IntervalIntegrable (fun s ↦ ‖qCLM q s‖) volume 0 (η / 2) :=
          (hq.intervalIntegrable le_rfl (by linarith)).norm
        have hle1 : ∫ s in (ξ / 2 - ξ₁ / 2)..(η / 2 - ξ₁ / 2), ‖qCLM q s‖ =
            ∫ s in Ioc (ξ / 2 - ξ₁ / 2) (η / 2 - ξ₁ / 2), ‖qCLM q s‖ :=
          intervalIntegral.integral_of_le (by linarith)
        have hle2 : ∫ s in (0 : ℝ)..(η / 2), ‖qCLM q s‖ =
            ∫ s in Ioc (0 : ℝ) (η / 2), ‖qCLM q s‖ :=
          intervalIntegral.integral_of_le (by linarith)
        rw [hle1, hle2]
        refine setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_full)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc (by linarith [hξ₁.2]) (by linarith [hξ₁.1])))
      rw [heq_fn, hsub, smul_eq_mul]
      unfold potentialBound
      linarith
    rw [intervalIntegral.integral_mul_const] at h2
    have h4 : (∫ η₁ in ξ..η, ‖qCLM q ((η₁ - ξ₁) / 2)‖) * (C * ξ₁ ^ k) ≤
        4 * potentialBound q η * C * ξ₁ ^ k := by
      have hcn : 0 ≤ C * ξ₁ ^ k := mul_nonneg hC_nn (pow_nonneg hξ₁.1 k)
      linarith [mul_le_mul_of_nonneg_right h3 hcn]
    exact h1.trans (h2.trans h4)
  have houter_le : (1 / 4 : ℝ) * ∫ ξ₁ in (0 : ℝ)..ξ,
        ‖∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
      (1 / 4 : ℝ) * ∫ ξ₁ in (0 : ℝ)..ξ, 4 * potentialBound q η * C * ξ₁ ^ k := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_on hξ hint_outer.norm
      (((continuous_const.mul (continuous_pow k)).intervalIntegrable _ _)) fun ξ₁ hξ₁ ↦
        hinner_pt ξ₁ hξ₁
  have hpow : (1 / 4 : ℝ) * ∫ ξ₁ in (0 : ℝ)..ξ, 4 * potentialBound q η * C * ξ₁ ^ k =
      potentialBound q η ^ (k + 2) * ξ ^ (k + 1) / ((k + 1)! : ℝ) := by
    rw [intervalIntegral.integral_const_mul, _root_.integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero]
    simp only [C, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
    ring
  exact hnorm1.trans (houter_le.trans_eq hpow)

/-! ### 4. Neumann Series, Exact Integral Equation, and Space-Time Kernels $w, \tilde w, w_0$ -/

/-- Recursive Neumann iterates $V^k v_0$ of the Goursat Volterra equation. -/
def vIterOp {n : ℕ} (q : ℝ → Mat n) : ℕ → ℝ → ℝ → OpMat n
  | 0 => vZeroOp q
  | k + 1 => vStepOp q (vIterOp q k)

theorem continuousOn_vIterOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (R : ℝ) : ∀ k : ℕ, ContinuousOn (Function.uncurry (vIterOp q k)) (charTri R)
  | 0 => continuousOn_vZeroOp hq R
  | k + 1 => continuousOn_vStepOp hq (continuousOn_vIterOp hq R k)

theorem norm_vIterOp_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    ∀ (k : ℕ) {ξ η : ℝ}, 0 ≤ ξ → ξ ≤ η →
      ‖vIterOp q k ξ η‖ ≤ potentialBound q η ^ (k + 1) * ξ ^ k / (k ! : ℝ)
  | 0, _, _, hξ, hξη => by
    simpa only [vIterOp, zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one] using norm_vZeroOp_le hq hξ hξη
  | k + 1, ξ, η, hξ, hξη =>
    vStepOp_norm_bound hq (continuousOn_vIterOp hq η k) k
      (fun ξ₁ η₁ hmem ↦ norm_vIterOp_le hq k hmem.1 hmem.2.1) hξ hξη le_rfl

/-- Exact characteristic-coordinate kernel $v(\xi, \eta) = \sum_{k=0}^\infty V^k v_0$. -/
def vOp {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  ∑' k : ℕ, vIterOp q k ξ η

theorem vOp_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vOp q ξ η = ∑' k : ℕ, vIterOp q k ξ η := rfl

/-- Regular remainder $\tilde v(\xi, \eta) = (V v)(\xi, \eta)$ in characteristic coordinates. -/
def vtOp {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  vStepOp q (vOp q) ξ η

theorem vtOp_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vtOp q ξ η = vStepOp q (vOp q) ξ η := rfl

private lemma summable_exp_majorant (S R : ℝ) (_hS : 0 ≤ S) (_hR : 0 ≤ R) :
    HasSum (fun k : ℕ ↦ S ^ (k + 1) * R ^ k / (k ! : ℝ)) (S * Real.exp (R * S)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (R * S)).mul_left S
  rw [← Real.exp_eq_exp_ℝ] at h
  refine h.congr_fun fun k ↦ ?_
  rw [mul_pow, pow_succ', mul_div_assoc', mul_assoc]
  ring

theorem norm_vIterOp_le_majorant {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R : ℝ} (k : ℕ) {p : ℝ × ℝ} (hp : p ∈ charTri R) :
    ‖vIterOp q k p.1 p.2‖ ≤ potentialBound q R ^ (k + 1) * R ^ k / (k ! : ℝ) := by
  have hR : 0 ≤ R := hp.1.trans (hp.2.1.trans hp.2.2)
  have h1 := norm_vIterOp_le hq k hp.1 hp.2.1
  have hS := pow_le_pow_left₀ (potentialBound_nonneg q (hp.1.trans hp.2.1))
    (potentialBound_mono hq (hp.1.trans hp.2.1) hp.2.2) (k + 1)
  have hX := pow_le_pow_left₀ hp.1 (hp.2.1.trans hp.2.2) k
  have hpn : 0 ≤ p.1 ^ k := pow_nonneg hp.1 k
  have hSn : 0 ≤ potentialBound q R ^ (k + 1) := pow_nonneg (potentialBound_nonneg q hR) (k + 1)
  calc ‖vIterOp q k p.1 p.2‖
      ≤ potentialBound q p.2 ^ (k + 1) * p.1 ^ k / (k ! : ℝ) := h1
    _ ≤ potentialBound q R ^ (k + 1) * R ^ k / (k ! : ℝ) := by gcongr

theorem tendstoUniformlyOn_vIterOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (R : ℝ) :
    TendstoUniformlyOn (fun (s : Finset ℕ) (p : ℝ × ℝ) ↦ ∑ k ∈ s, vIterOp q k p.1 p.2)
      (Function.uncurry (vOp q)) atTop (charTri R) := by
  rcases lt_or_ge R 0 with hR | hR
  · have hempty : charTri R = ∅ := by
      ext p; simp only [charTri, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩; linarith
    rw [hempty]
    exact tendstoUniformlyOn_empty
  · exact tendstoUniformlyOn_tsum
      (summable_exp_majorant _ R (potentialBound_nonneg q hR) hR).summable
      (fun k p hp ↦ norm_vIterOp_le_majorant hq k hp)

theorem continuousOn_vOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (R : ℝ) :
    ContinuousOn (Function.uncurry (vOp q)) (charTri R) := by
  refine (tendstoUniformlyOn_vIterOp hq R).continuousOn ?_
  have hfreq : ∀ s : Finset ℕ, ContinuousOn (fun p : ℝ × ℝ ↦ ∑ k ∈ s, vIterOp q k p.1 p.2)
      (charTri R) := by
    intro s
    have heq : (fun p : ℝ × ℝ ↦ ∑ k ∈ s, vIterOp q k p.1 p.2) =
        ∑ k ∈ s, fun p : ℝ × ℝ ↦ vIterOp q k p.1 p.2 := by
      funext p
      exact (Finset.sum_apply p s fun k p ↦ vIterOp q k p.1 p.2).symm
    change ContinuousOn (fun p : ℝ × ℝ ↦ ∑ k ∈ s, vIterOp q k p.1 p.2) (charTri R)
    rw [heq]
    exact Finset.sum_induction (fun k (p : ℝ × ℝ) ↦ vIterOp q k p.1 p.2)
      (fun g : ℝ × ℝ → OpMat n ↦ ContinuousOn g (charTri R))
      (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) continuousOn_const fun k _ ↦ continuousOn_vIterOp hq R k
  exact (Eventually.of_forall hfreq).frequently

theorem continuousOn_vtOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (R : ℝ) :
    ContinuousOn (Function.uncurry (vtOp q)) (charTri R) :=
  continuousOn_vStepOp hq (continuousOn_vOp hq R)

theorem norm_vOp_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    ‖vOp q ξ η‖ ≤ potentialBound q η * Real.exp (ξ * potentialBound q η) := by
  have hmaj := summable_exp_majorant (potentialBound q η) ξ
    (potentialBound_nonneg q (hξ.trans hξη)) hξ
  have hs : Summable fun k : ℕ ↦ ‖vIterOp q k ξ η‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_vIterOp_le hq k hξ hξη) hmaj.summable
  calc ‖vOp q ξ η‖
      = ‖∑' k : ℕ, vIterOp q k ξ η‖ := rfl
    _ ≤ ∑' k : ℕ, ‖vIterOp q k ξ η‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, potentialBound q η ^ (k + 1) * ξ ^ k / (k ! : ℝ) :=
        hs.tsum_le_tsum (fun k ↦ norm_vIterOp_le hq k hξ hξη) hmaj.summable
    _ = potentialBound q η * Real.exp (ξ * potentialBound q η) := hmaj.tsum_eq

theorem vOp_eq_vZeroOp_add_vtOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    vOp q ξ η = vZeroOp q ξ η + vtOp q ξ η := by
  let R := η
  have hmaj := (summable_exp_majorant (potentialBound q R) R
    (potentialBound_nonneg q (hξ.trans hξη)) (hξ.trans hξη)).summable
  have hs_pt : ∀ p ∈ charTri R, Summable fun k : ℕ ↦ vIterOp q k p.1 p.2 := fun p hp ↦
    Summable.of_norm_bounded hmaj (fun k ↦ norm_vIterOp_le_majorant hq k hp)
  have hsum : vOp q ξ η = vZeroOp q ξ η + ∑' k : ℕ, vIterOp q (k + 1) ξ η :=
    (hs_pt (ξ, η) ⟨hξ, hξη, le_rfl⟩).tsum_eq_zero_add
  rw [hsum]
  congr 1
  unfold vtOp
  rw [vStepOp_eq_setIntegral hq hξ hξη le_rfl (continuousOn_vOp hq R)]
  have hstep_eq : ∀ k : ℕ, vIterOp q (k + 1) ξ η = (-(1 / 4 : ℂ)) • ∫ p in charTri R,
      (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
        (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vIterOp q k p.1 p.2)) p := fun k ↦
    vStepOp_eq_setIntegral hq hξ hξη le_rfl (continuousOn_vIterOp hq R k)
  simp_rw [hstep_eq]
  have hF_int : ∀ k : ℕ, Integrable (fun p : ℝ × ℝ ↦ (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
      (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vIterOp q k p.1 p.2)) p)
      (volume.restrict (charTri R)) := fun k ↦
    (integrableOn_qCLM_shear_comp hq (continuousOn_vIterOp hq R k)).indicator
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hq_norm : IntegrableOn (fun p : ℝ × ℝ ↦ ‖qCLM q ((p.2 - p.1) / 2)‖)
      (charTri R) volume :=
    (integrableOn_qCLM_shear hq R).norm
  have hnorm_sum : Summable fun k : ℕ ↦ ∫ p in charTri R,
      ‖(Ioc 0 ξ ×ˢ Ioc ξ η).indicator
        (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vIterOp q k p.1 p.2)) p‖ := by
    let M : ℝ := ∫ p in charTri R, ‖qCLM q ((p.2 - p.1) / 2)‖
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg (measurableSet_charTri R)
      fun _ _ ↦ norm_nonneg _) (fun k ↦ ?_) (hmaj.mul_left M)
    have hmul : M * (potentialBound q R ^ (k + 1) * R ^ k / (k ! : ℝ)) =
        ∫ p in charTri R, ‖qCLM q ((p.2 - p.1) / 2)‖ *
          (potentialBound q R ^ (k + 1) * R ^ k / (k ! : ℝ)) :=
      (MeasureTheory.integral_mul_const _ _).symm
    rw [hmul]
    refine setIntegral_mono_on (hF_int k).norm (hq_norm.mul_const _)
      (measurableSet_charTri R) fun p hp ↦ ?_
    calc ‖(Ioc 0 ξ ×ˢ Ioc ξ η).indicator
          (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vIterOp q k p.1 p.2)) p‖
        ≤ ‖(qCLM q ((p.2 - p.1) / 2)).comp (vIterOp q k p.1 p.2)‖ :=
          norm_indicator_le_norm_self _ _
      _ ≤ ‖qCLM q ((p.2 - p.1) / 2)‖ * ‖vIterOp q k p.1 p.2‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖qCLM q ((p.2 - p.1) / 2)‖ * (potentialBound q R ^ (k + 1) * R ^ k / (k ! : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_vIterOp_le_majorant hq k hp) (norm_nonneg _)
  have htsum_int := integral_tsum_of_summable_integral_norm hF_int hnorm_sum
  have hsmul_tsum : ∑' k : ℕ, (-(1 / 4 : ℂ)) • ∫ p in charTri R,
      (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
        (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vIterOp q k p.1 p.2)) p =
      (-(1 / 4 : ℂ)) • ∑' k : ℕ, ∫ p in charTri R,
        (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
          (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vIterOp q k p.1 p.2)) p := by
    have hsum_int : Summable fun k : ℕ ↦ ∫ p in charTri R,
        (Ioc 0 ξ ×ˢ Ioc ξ η).indicator
          (fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vIterOp q k p.1 p.2)) p :=
      Summable.of_norm_bounded hnorm_sum (fun k ↦ norm_integral_le_integral_norm _)
    exact hsum_int.tsum_const_smul (-(1 / 4 : ℂ))
  rw [hsmul_tsum, htsum_int]
  congr 1
  refine setIntegral_congr_fun (measurableSet_charTri R) fun p hp ↦ ?_
  by_cases hmem : p ∈ Ioc 0 ξ ×ˢ Ioc ξ η
  · simp only [indicator_of_mem hmem]
    let compCLM : OpMat n →L[ℂ] OpMat n :=
      ContinuousLinearMap.compL ℂ (Vec n) (Vec n) (Vec n) (qCLM q ((p.2 - p.1) / 2))
    exact (compCLM.map_tsum (hs_pt p hp)).symm
  · simp [indicator_of_notMem hmem]

theorem vStepOp_smul {n : ℕ} (q : ℝ → Mat n) (c : ℂ) (u : ℝ → ℝ → OpMat n) (ξ η : ℝ) :
    vStepOp q (fun x y ↦ c • u x y) ξ η = c • vStepOp q u ξ η := by
  unfold vStepOp
  have hinner : ∀ ξ₁ : ℝ,
      ∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (c • u ξ₁ η₁) =
        c • ∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁) := fun ξ₁ ↦ by
    simp only [ContinuousLinearMap.comp_smul, intervalIntegral.integral_smul]
  simp_rw [hinner, intervalIntegral.integral_smul, smul_comm (-(1 / 4 : ℂ)) c]

theorem vStepOp_sub {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (hη : η ≤ R)
    {u v : ℝ → ℝ → OpMat n} (hu : ContinuousOn (Function.uncurry u) (charTri R))
    (hv : ContinuousOn (Function.uncurry v) (charTri R)) :
    vStepOp q (fun x y ↦ u x y - v x y) ξ η = vStepOp q u ξ η - vStepOp q v ξ η := by
  have heq : (fun x y ↦ u x y - v x y) = fun x y ↦ u x y + (-1 : ℂ) • v x y := by
    funext x y; simp [sub_eq_add_neg]
  have hv' : ContinuousOn (Function.uncurry (fun x y ↦ (-1 : ℂ) • v x y)) (charTri R) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ (-1 : ℂ) • v p.1 p.2) (charTri R)
    exact hv.const_smul (-1 : ℂ)
  rw [heq, vStepOp_add hq hξ hξη hη hu hv', vStepOp_smul]
  simp [sub_eq_add_neg]

private lemma vStepOp_norm_le_const {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R M : ℝ} (hM_nn : 0 ≤ M) {u : ℝ → ℝ → OpMat n}
    (hu : ContinuousOn (Function.uncurry u) (charTri R))
    (hbound : ∀ ξ η, (ξ, η) ∈ charTri R → ‖u ξ η‖ ≤ M)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (hη : η ≤ R) :
    ‖vStepOp q u ξ η‖ ≤ M * potentialBound q η * ξ := by
  unfold vStepOp
  have hc_norm : ‖(-(1 / 4 : ℂ))‖ = (1 / 4 : ℝ) := by norm_num
  rw [norm_smul, hc_norm]
  have hint_outer : IntervalIntegrable
      (fun ξ₁ ↦ ∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)) volume 0 ξ := by
    have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2))
        (Ioc 0 ξ ×ˢ Ioc ξ η) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact integrableOn_box_subset_charTri hq hξ hξη hη hu
    have hint1 : Integrable (fun p : ℝ × ℝ ↦ (qCLM q ((p.2 - p.1) / 2)).comp (u p.1 p.2))
        ((volume.restrict (Ioc 0 ξ)).prod (volume.restrict (Ioc ξ η))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hle := (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ).mpr hint1.integral_prod_left
    refine hle.congr fun ξ₁ _ ↦ (intervalIntegral.integral_of_le hξη).symm
  have hnorm1 : (1 / 4 : ℝ) * ‖∫ ξ₁ in (0 : ℝ)..ξ,
        ∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
      (1 / 4 : ℝ) * ∫ ξ₁ in (0 : ℝ)..ξ,
        ‖∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ :=
    mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hξ) (by positivity)
  have hinner_pt : ∀ ξ₁ ∈ Icc 0 ξ,
      ‖∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
        4 * potentialBound q η * M := by
    intro ξ₁ hξ₁
    have hq_line : IntervalIntegrable (fun η₁ ↦ ‖qCLM q ((η₁ - ξ₁) / 2)‖) volume ξ η := by
      have hsub := hq.intervalIntegrable (a := (ξ - ξ₁) / 2) (b := (η - ξ₁) / 2)
        (by linarith [hξ₁.2]) (by linarith [hξ₁.2, hξη])
      have hmul := (hsub.norm.comp_mul_left (c := (1 / 2 : ℝ)) (by norm_num)).comp_sub_right ξ₁
      have heq1 : (ξ - ξ₁) / 2 / (1 / 2) + ξ₁ = ξ := by ring
      have heq2 : (η - ξ₁) / 2 / (1 / 2) + ξ₁ = η := by ring
      have hfn : (fun η₁ : ℝ ↦ ‖qCLM q (1 / 2 * (η₁ - ξ₁))‖) =
          fun η₁ ↦ ‖qCLM q ((η₁ - ξ₁) / 2)‖ := by ext η₁; ring_nf
      rw [heq1, heq2, hfn] at hmul
      exact hmul
    have hu_cont : ContinuousOn (u ξ₁) (Icc ξ η) :=
      hu.comp (continuousOn_const.prodMk continuousOn_id) fun η₁ hη₁ ↦
        ⟨hξ₁.1, hξ₁.2.trans hη₁.1, hη₁.2.trans hη⟩
    have hq_meas : AEStronglyMeasurable (fun η₁ ↦ qCLM q ((η₁ - ξ₁) / 2))
        (volume.restrict (Ioc ξ η)) := by
      have hsub := hq.intervalIntegrable (a := (ξ - ξ₁) / 2) (b := (η - ξ₁) / 2)
        (by linarith [hξ₁.2]) (by linarith [hξ₁.2, hξη])
      have hq' := (hsub.comp_mul_left (c := (1 / 2 : ℝ)) (by norm_num)).comp_sub_right ξ₁
      have heq1 : (ξ - ξ₁) / 2 / (1 / 2) + ξ₁ = ξ := by ring
      have heq2 : (η - ξ₁) / 2 / (1 / 2) + ξ₁ = η := by ring
      have hfn : (fun η₁ : ℝ ↦ qCLM q (1 / 2 * (η₁ - ξ₁))) =
          fun η₁ ↦ qCLM q ((η₁ - ξ₁) / 2) := by ext η₁; ring_nf
      rw [heq1, heq2, hfn] at hq'
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hξη).mp hq' |>.1
    have hu_meas : AEStronglyMeasurable (u ξ₁) (volume.restrict (Ioc ξ η)) :=
      (hu_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hpm : AEStronglyMeasurable
        (fun η₁ ↦ (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)) (volume.restrict (Ioc ξ η)) :=
      continuous_comp_opMat_left.comp_aestronglyMeasurable (hq_meas.prodMk hu_meas)
    have hint_lhs : IntervalIntegrable (fun η₁ ↦ ‖(qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖)
        volume ξ η := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hξη]
      have hdom : IntegrableOn (fun η₁ ↦ ‖qCLM q ((η₁ - ξ₁) / 2)‖ * M) (Ioc ξ η) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hξη).mp (hq_line.mul_const M)
      refine hdom.mono' hpm.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η₁ hη₁
      have hη₁' : η₁ ∈ Icc ξ η := Ioc_subset_Icc_self hη₁
      rw [norm_norm]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left
          (hbound ξ₁ η₁ ⟨hξ₁.1, hξ₁.2.trans hη₁'.1, hη₁'.2.trans hη⟩) (norm_nonneg _))
    have h1 : ‖∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
        ∫ η₁ in ξ..η, ‖(qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hξη
    have h2 : ∫ η₁ in ξ..η, ‖(qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
        ∫ η₁ in ξ..η, ‖qCLM q ((η₁ - ξ₁) / 2)‖ * M := by
      refine intervalIntegral.integral_mono_on hξη hint_lhs (hq_line.mul_const _) fun η₁ hη₁ ↦ ?_
      have hmem : (ξ₁, η₁) ∈ charTri R := ⟨hξ₁.1, hξ₁.2.trans hη₁.1, hη₁.2.trans hη⟩
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hbound ξ₁ η₁ hmem) (norm_nonneg _))
    have h3 : ∫ η₁ in ξ..η, ‖qCLM q ((η₁ - ξ₁) / 2)‖ ≤ 4 * potentialBound q η := by
      have hsub := intervalIntegral.integral_comp_div_sub (f := fun s ↦ ‖qCLM q s‖)
        (a := ξ) (b := η) two_ne_zero (ξ₁ / 2)
      have heq_fn : (fun η₁ : ℝ ↦ ‖qCLM q ((η₁ - ξ₁) / 2)‖) =
          fun η₁ ↦ ‖qCLM q (η₁ / 2 - ξ₁ / 2)‖ := by ext η₁; ring_nf
      have hpos : ∫ s in (ξ / 2 - ξ₁ / 2)..(η / 2 - ξ₁ / 2), ‖qCLM q s‖ ≤
          ∫ s in (0 : ℝ)..(η / 2), ‖qCLM q s‖ := by
        have hint_full : IntervalIntegrable (fun s ↦ ‖qCLM q s‖) volume 0 (η / 2) :=
          (hq.intervalIntegrable le_rfl (by linarith)).norm
        have hle1 : ∫ s in (ξ / 2 - ξ₁ / 2)..(η / 2 - ξ₁ / 2), ‖qCLM q s‖ =
            ∫ s in Ioc (ξ / 2 - ξ₁ / 2) (η / 2 - ξ₁ / 2), ‖qCLM q s‖ :=
          intervalIntegral.integral_of_le (by linarith)
        have hle2 : ∫ s in (0 : ℝ)..(η / 2), ‖qCLM q s‖ =
            ∫ s in Ioc (0 : ℝ) (η / 2), ‖qCLM q s‖ :=
          intervalIntegral.integral_of_le (by linarith)
        rw [hle1, hle2]
        refine setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_full)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc (by linarith [hξ₁.2]) (by linarith [hξ₁.1])))
      rw [heq_fn, hsub, smul_eq_mul]
      unfold potentialBound
      linarith
    rw [intervalIntegral.integral_mul_const] at h2
    have h4 : (∫ η₁ in ξ..η, ‖qCLM q ((η₁ - ξ₁) / 2)‖) * M ≤ 4 * potentialBound q η * M := by
      linarith [mul_le_mul_of_nonneg_right h3 hM_nn]
    exact h1.trans (h2.trans h4)
  have houter_le : (1 / 4 : ℝ) * ∫ ξ₁ in (0 : ℝ)..ξ,
        ‖∫ η₁ in ξ..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (u ξ₁ η₁)‖ ≤
      (1 / 4 : ℝ) * ∫ ξ₁ in (0 : ℝ)..ξ, 4 * potentialBound q η * M := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_on hξ hint_outer.norm
      intervalIntegrable_const fun ξ₁ hξ₁ ↦ hinner_pt ξ₁ hξ₁
  have hconst : (1 / 4 : ℝ) * ∫ ξ₁ in (0 : ℝ)..ξ, 4 * potentialBound q η * M =
      M * potentialBound q η * ξ := by
    simp [intervalIntegral.integral_const]; ring
  exact hnorm1.trans (houter_le.trans_eq hconst)

/-- Uniqueness of continuous fixed points of the homogeneous Goursat Volterra operator $V$. -/
theorem eq_zero_of_eq_vStepOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R : ℝ} {d : ℝ → ℝ → OpMat n} (hd : ContinuousOn (Function.uncurry d) (charTri R))
    (hfix : ∀ ξ η, (ξ, η) ∈ charTri R → d ξ η = vStepOp q d ξ η) :
    ∀ ξ η, (ξ, η) ∈ charTri R → d ξ η = 0 := by
  rcases lt_or_ge R 0 with hR | hR
  · intro ξ η hmem; exfalso; linarith [hmem.1, hmem.2.1, hmem.2.2]
  · obtain ⟨M₀, hM₀⟩ := (isCompact_charTri R).exists_bound_of_continuousOn hd
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM : ∀ ξ η, (ξ, η) ∈ charTri R → ‖d ξ η‖ ≤ M := fun ξ η hmem ↦
      (hM₀ (ξ, η) hmem).trans (le_max_left _ _)
    have hstep1 : ∀ ξ η, (ξ, η) ∈ charTri R → ‖d ξ η‖ ≤ M * potentialBound q η * ξ := by
      intro ξ η hmem
      rw [hfix ξ η hmem]
      exact vStepOp_norm_le_const hq hM_nn hd hM hmem.1 hmem.2.1 hmem.2.2
    rcases eq_or_lt_of_le (mul_nonneg hM_nn hR) with hMR | hMR
    · intro ξ η hmem
      have hle : ‖d ξ η‖ ≤ 0 := by
        calc ‖d ξ η‖ ≤ M * potentialBound q η * ξ := hstep1 ξ η hmem
          _ ≤ M * potentialBound q η * R := by
              gcongr
              · exact mul_nonneg hM_nn (potentialBound_nonneg q (hmem.1.trans hmem.2.1))
              · exact hmem.2.1.trans hmem.2.2
          _ = (M * R) * potentialBound q η := by ring
          _ = 0 := by rw [← hMR, zero_mul]
      exact norm_le_zero_iff.mp hle
    · let C : ℝ := M * R
      let c : ℂ := ((C⁻¹ : ℝ) : ℂ)
      let u : ℝ → ℝ → OpMat n := fun ξ η ↦ c • d ξ η
      have hu_cont : ContinuousOn (Function.uncurry u) (charTri R) := by
        change ContinuousOn (fun p : ℝ × ℝ ↦ c • d p.1 p.2) (charTri R)
        exact hd.const_smul c
      have hu_fix : ∀ ξ η, (ξ, η) ∈ charTri R → u ξ η = vStepOp q u ξ η := by
        intro ξ η hmem
        simp only [u, vStepOp_smul]
        congr 1
        exact hfix ξ η hmem
      have hc_norm : ‖c‖ = C⁻¹ := by
        dsimp only [c]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMR)]
      have hu_iter : ∀ k : ℕ, ∀ ξ η, (ξ, η) ∈ charTri R →
          ‖u ξ η‖ ≤ potentialBound q η ^ (k + 1) * ξ ^ k / (k ! : ℝ) := by
        intro k
        induction k with
        | zero =>
          intro ξ η hmem
          simp only [zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
            div_one, u, norm_smul, hc_norm]
          have h1 : ‖d ξ η‖ ≤ C * potentialBound q η := by
            calc ‖d ξ η‖ ≤ M * potentialBound q η * ξ := hstep1 ξ η hmem
              _ ≤ M * potentialBound q η * R := by
                  gcongr
                  · exact mul_nonneg hM_nn (potentialBound_nonneg q (hmem.1.trans hmem.2.1))
                  · exact hmem.2.1.trans hmem.2.2
              _ = C * potentialBound q η := by simp only [C]; ring
          calc C⁻¹ * ‖d ξ η‖ ≤ C⁻¹ * (C * potentialBound q η) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hMR.le)
            _ = potentialBound q η := by
                have hCne' : C ≠ 0 := hMR.ne'
                field_simp
        | succ k ih =>
          intro ξ η hmem
          rw [hu_fix ξ η hmem]
          exact vStepOp_norm_bound hq hu_cont k ih hmem.1 hmem.2.1 hmem.2.2
      have hmaj := (summable_exp_majorant (potentialBound q R) R
        (potentialBound_nonneg q hR) hR).summable.tendsto_atTop_zero
      intro ξ η hmem
      have hu_le : ∀ k : ℕ, ‖u ξ η‖ ≤ potentialBound q R ^ (k + 1) * R ^ k / (k ! : ℝ) := by
        intro k
        have hk := hu_iter k ξ η hmem
        have hS := pow_le_pow_left₀ (potentialBound_nonneg q (hmem.1.trans hmem.2.1))
          (potentialBound_mono hq (hmem.1.trans hmem.2.1) hmem.2.2) (k + 1)
        have hX := pow_le_pow_left₀ hmem.1 (hmem.2.1.trans hmem.2.2) k
        have hpn : 0 ≤ ξ ^ k := pow_nonneg hmem.1 k
        have hSn : 0 ≤ potentialBound q R ^ (k + 1) :=
          pow_nonneg (potentialBound_nonneg q hR) (k + 1)
        exact hk.trans (by gcongr)
      have hu_zero : ‖u ξ η‖ ≤ 0 := ge_of_tendsto hmaj (Eventually.of_forall hu_le)
      have hu0 : u ξ η = 0 := norm_le_zero_iff.mp hu_zero
      have hCne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hMR.ne')
      exact (smul_eq_zero.mp hu0).resolve_left hCne

/-- Uniqueness of continuous solutions to the Goursat Volterra equation $u = v_0 + V u$ on
`charTri R`. -/
theorem eq_of_eq_vZeroOp_add_vStepOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R : ℝ} {u₁ u₂ : ℝ → ℝ → OpMat n}
    (hu₁ : ContinuousOn (Function.uncurry u₁) (charTri R))
    (hu₂ : ContinuousOn (Function.uncurry u₂) (charTri R))
    (heq₁ : ∀ ξ η, (ξ, η) ∈ charTri R → u₁ ξ η = vZeroOp q ξ η + vStepOp q u₁ ξ η)
    (heq₂ : ∀ ξ η, (ξ, η) ∈ charTri R → u₂ ξ η = vZeroOp q ξ η + vStepOp q u₂ ξ η) :
    ∀ ξ η, (ξ, η) ∈ charTri R → u₁ ξ η = u₂ ξ η := by
  let d : ℝ → ℝ → OpMat n := fun ξ η ↦ u₁ ξ η - u₂ ξ η
  have hd : ContinuousOn (Function.uncurry d) (charTri R) := hu₁.sub hu₂
  have hfix : ∀ ξ η, (ξ, η) ∈ charTri R → d ξ η = vStepOp q d ξ η := by
    intro ξ η hmem
    change u₁ ξ η - u₂ ξ η = vStepOp q (fun x y ↦ u₁ x y - u₂ x y) ξ η
    rw [vStepOp_sub hq hmem.1 hmem.2.1 hmem.2.2 hu₁ hu₂, heq₁ ξ η hmem, heq₂ ξ η hmem]
    abel
  intro ξ η hmem
  exact sub_eq_zero.mp (eq_zero_of_eq_vStepOp hq hd hfix ξ η hmem)

/-- Any continuous solution of $u = v_0 + V u$ on `charTri R` equals the Neumann series
`vOp q`. -/
theorem eq_vOp_of_eq_vZeroOp_add_vStepOp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {R : ℝ} {u : ℝ → ℝ → OpMat n}
    (hu : ContinuousOn (Function.uncurry u) (charTri R))
    (heq : ∀ ξ η, (ξ, η) ∈ charTri R → u ξ η = vZeroOp q ξ η + vStepOp q u ξ η) :
    ∀ ξ η, (ξ, η) ∈ charTri R → u ξ η = vOp q ξ η :=
  eq_of_eq_vZeroOp_add_vStepOp hq hu (continuousOn_vOp hq R) heq
    fun _ _ hmem ↦ vOp_eq_vZeroOp_add_vtOp hq hmem.1 hmem.2.1

/-- Global uniqueness on `charSector`: any continuous solution of $u = v_0 + V u$ on
`charSector` equals `vOp q`. -/
theorem eq_vOp_of_eq_vZeroOp_add_vStepOp_charSector {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {u : ℝ → ℝ → OpMat n}
    (hu : ContinuousOn (Function.uncurry u) charSector)
    (heq : ∀ ξ η, (ξ, η) ∈ charSector → u ξ η = vZeroOp q ξ η + vStepOp q u ξ η) :
    ∀ ξ η, (ξ, η) ∈ charSector → u ξ η = vOp q ξ η := by
  intro ξ η hmem
  exact eq_vOp_of_eq_vZeroOp_add_vStepOp hq (hu.mono (charTri_subset_charSector η))
    (fun ξ' η' hmem' ↦ heq ξ' η' (charTri_subset_charSector η hmem'))
    ξ η ⟨hmem.1, hmem.2, le_rfl⟩

@[simp]
theorem vtOp_diag {n : ℕ} (q : ℝ → Mat n) (ξ : ℝ) : vtOp q ξ ξ = 0 :=
  vStepOp_diag q (vOp q) ξ

@[simp]
theorem vtOp_zero_left {n : ℕ} (q : ℝ → Mat n) (η : ℝ) : vtOp q 0 η = 0 :=
  vStepOp_zero_left q (vOp q) η

@[simp]
theorem vOp_diag {n : ℕ} (q : ℝ → Mat n) (ξ : ℝ) : vOp q ξ ξ = 0 := by
  have hterm : ∀ k : ℕ, vIterOp q k ξ ξ = 0 := fun k ↦ by
    cases k with
    | zero => exact vZeroOp_diag q ξ
    | succ k => exact vStepOp_diag q (vIterOp q k) ξ
  simp [vOp, hterm]

theorem vOp_zero_left {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {η : ℝ} (hη : 0 ≤ η) : vOp q 0 η = vZeroOp q 0 η := by
  rw [vOp_eq_vZeroOp_add_vtOp hq le_rfl hη, vtOp_zero_left, add_zero]

/-- Physical-coordinate leading kernel
$w_0(x, t) = -\frac{1}{2} \int_{(t-x)/2}^{(t+x)/2} q(s)\,ds$. -/
def wZeroOp {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  vZeroOp q (t - x) (t + x)

theorem wZeroOp_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wZeroOp q x t = vZeroOp q (t - x) (t + x) := rfl

/-- Physical-coordinate regular remainder kernel $\tilde w(x, t) = \tilde v(t - x, t + x)$. -/
def wtOp {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  vtOp q (t - x) (t + x)

theorem wtOp_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wtOp q x t = vtOp q (t - x) (t + x) := rfl

/-- Physical-coordinate Goursat kernel $w(x, t) = v(t - x, t + x)$. -/
def wOp {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  vOp q (t - x) (t + x)

theorem wOp_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wOp q x t = vOp q (t - x) (t + x) := rfl

theorem wOp_eq_wZeroOp_add_wtOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    wOp q x t = wZeroOp q x t + wtOp q x t :=
  vOp_eq_vZeroOp_add_vtOp hq (by linarith) (by linarith)

private lemma continuous_spacetimeToChar :
    Continuous (fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2 + p.1)) :=
  (continuous_snd.sub continuous_fst).prodMk (continuous_snd.add continuous_fst)

theorem continuousOn_wZeroOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (T : ℝ) :
    ContinuousOn (Function.uncurry (wZeroOp q)) (spacetimeTri T) :=
  ContinuousOn.comp (f := fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2 + p.1))
    (g := Function.uncurry (vZeroOp q))
    (continuousOn_vZeroOp hq (2 * T)) continuous_spacetimeToChar.continuousOn
    (spacetimeTri_mapsTo_charTri T)

theorem continuousOn_wtOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (T : ℝ) :
    ContinuousOn (Function.uncurry (wtOp q)) (spacetimeTri T) :=
  ContinuousOn.comp (f := fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2 + p.1))
    (g := Function.uncurry (vtOp q))
    (continuousOn_vtOp hq (2 * T)) continuous_spacetimeToChar.continuousOn
    (spacetimeTri_mapsTo_charTri T)

theorem continuousOn_wOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (T : ℝ) :
    ContinuousOn (Function.uncurry (wOp q)) (spacetimeTri T) :=
  ContinuousOn.comp (f := fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2 + p.1))
    (g := Function.uncurry (vOp q))
    (continuousOn_vOp hq (2 * T)) continuous_spacetimeToChar.continuousOn
    (spacetimeTri_mapsTo_charTri T)

@[simp]
theorem wtOp_zero_left {n : ℕ} (q : ℝ → Mat n) (t : ℝ) : wtOp q 0 t = 0 := by
  simp [wtOp]

@[simp]
theorem wOp_zero_left {n : ℕ} (q : ℝ → Mat n) (t : ℝ) : wOp q 0 t = 0 := by
  simpa only [wOp, sub_zero, add_zero] using vOp_diag q t

@[simp]
theorem wtOp_diag {n : ℕ} (q : ℝ → Mat n) (x : ℝ) : wtOp q x x = 0 := by
  simp [wtOp]

theorem wOp_diag {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x : ℝ} (hx : 0 ≤ x) :
    wOp q x x = (-(1 / 2 : ℂ)) • ∫ s in (0 : ℝ)..x, qCLM q s := by
  unfold wOp
  rw [sub_self]
  have heq : x + x = 2 * x := by ring
  rw [heq, vOp_zero_left hq (by linarith), vZeroOp_zero_left]
  simp [mul_div_cancel_left₀ x two_ne_zero]

theorem norm_wOp_le {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    ‖wOp q x t‖ ≤ potentialBound q (t + x) * Real.exp ((t - x) * potentialBound q (t + x)) :=
  norm_vOp_le hq (by linarith) (by linarith)

end Papers.arxiv_2503_09397


