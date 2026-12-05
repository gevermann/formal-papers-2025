module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Haslebacher, Jonas Lill, Patrick
   Schnider, Simon Weber, "Query-Efficient Fixpoints of $\ell_p$-Contractions",
   arXiv:2503.16089, https://arxiv.org/abs/2503.16089, DOI:
   https://doi.org/10.46298/theoretics.26.17. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2503_16089.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2503_16089.HalfspaceGeometry
import Papers.arxiv_2503_16089.HalfspaceMeasure
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# $\ell_p$-Centerpoint Theorems for Mass Distributions and Finite Point Sets

Continuous and discrete $\ell_p$-centerpoint theorems ($p \in [1, \infty]$) following
*Query-Efficient Fixpoints of $\ell_p$-Contractions* (Haslebacher, Lill, Schnider, Weber,
TheoretiCS 2026). Bounding-box containment, $\ell_1$ dyadic rounding, and tightness of $1 / (d + 1)$
live in `Papers.arxiv_2503_16089.CenterpointTightness`.

## Main declarations

* `Papers.arxiv_2503_16089.IsMassCenterpoint`,
  `Papers.arxiv_2503_16089.isMassCenterpoint_def`,
  `Papers.arxiv_2503_16089.isMassCenterpoint_iff`,
  `Papers.arxiv_2503_16089.preimage_limitHalfspace_affine`,
  `Papers.arxiv_2503_16089.isMassDistribution_map_affine`,
  `Papers.arxiv_2503_16089.isMassCenterpoint_map_affine`,
  `Papers.arxiv_2503_16089.IsDiscreteCenterpoint`,
  `Papers.arxiv_2503_16089.isDiscreteCenterpoint_def`,
  `Papers.arxiv_2503_16089.isDiscreteCenterpoint_iff`,
  `Papers.arxiv_2503_16089.isDiscreteCenterpoint_iff_mul_le`,
  `Papers.arxiv_2503_16089.isDiscreteCenterpoint_image_affine`.
* `Papers.arxiv_2503_16089.centerpointPushFun`,
  `Papers.arxiv_2503_16089.centerpointPushFun_def`,
  `Papers.arxiv_2503_16089.continuous_centerpointPushFun`,
  `Papers.arxiv_2503_16089.exists_mem_limitHalfspace_neg_of_zero_mem_convexHull`,
  `Papers.arxiv_2503_16089.pullingDirections`,
  `Papers.arxiv_2503_16089.pullingDirections_def`,
  `Papers.arxiv_2503_16089.zero_notMem_convexHull_pullingDirections`,
  `Papers.arxiv_2503_16089.toSphere_measure_pos_of_nonempty_isOpen`,
  `Papers.arxiv_2503_16089.exists_fixedPoint_of_compactConvex`,
  `Papers.arxiv_2503_16089.exists_mem_closedBall_isMassCenterpoint_of_unitCube`,
  `Papers.arxiv_2503_16089.exists_isMassCenterpoint`,
  `Papers.arxiv_2503_16089.exists_isMassCenterpoint_two`,
  `Papers.arxiv_2503_16089.lpNorm_le_card_mul_norm`,
  `Papers.arxiv_2503_16089.exists_mem_closedBall_isDiscreteCenterpoint_of_subset_unitCube`,
  `Papers.arxiv_2503_16089.exists_isDiscreteCenterpoint`.

## Source correspondence

`paper.tex` (`arXiv:2503.16089`), Sec. 3.3 & App. B:
`theorem:classical_centerpoint`, `theorem:p-centerpoint`, Brouwer's fixpoint theorem (lines
353–355), `lemma:continuity_of_f`, `lemma:convex_combinations`, `corollary:convexhull`,
`theorem:discrete_p-centerpoint`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2503_16089

/-! ### 1. Centerpoint Predicates and Affine Equivariance -/

section CenterpointPredicates

/-- A point `c` is an $\ell_p$-centerpoint of `μ` if every limit $\ell_p$-halfspace through `c`
in direction `v ∈ Metric.sphere 0 1` has `μ.real` mass at least `1 / (d + 1) * μ.real Set.univ`.
-/
@[expose] def IsMassCenterpoint (p : ℝ≥0∞) {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    (1 / ((d : ℝ) + 1)) * μ.real Set.univ ≤ μ.real (limitHalfspace p c v)
lemma isMassCenterpoint_def (p : ℝ≥0∞) {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) :
    IsMassCenterpoint p μ c = (∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 / ((d : ℝ) + 1)) * μ.real Set.univ ≤ μ.real (limitHalfspace p c v)) := by rfl
lemma isMassCenterpoint_iff {p : ℝ≥0∞} {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} :
    IsMassCenterpoint p μ c ↔ ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 / ((d : ℝ) + 1)) * μ.real Set.univ ≤ μ.real (limitHalfspace p c v) := by rfl

/-- A point `c` is a discrete $\ell_p$-centerpoint of `P` if every limit $\ell_p$-halfspace
through `c` in direction `v ∈ Metric.sphere 0 1` contains at least `P.card / (d + 1)` points. -/
@[expose] def IsDiscreteCenterpoint (p : ℝ≥0∞) {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (P.card : ℝ) / ((d : ℝ) + 1) ≤
    ((@Finset.filter _ (· ∈ limitHalfspace p c v) (Classical.decPred _) P).card : ℝ)
lemma isDiscreteCenterpoint_def (p : ℝ≥0∞) {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) :
    IsDiscreteCenterpoint p P c = (∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (P.card : ℝ) / ((d : ℝ) + 1) ≤
        ((@Finset.filter _ (· ∈ limitHalfspace p c v) (Classical.decPred _) P).card : ℝ)) := by rfl
lemma isDiscreteCenterpoint_iff {p : ℝ≥0∞} {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} :
    IsDiscreteCenterpoint p P c ↔ ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (P.card : ℝ) / ((d : ℝ) + 1) ≤
        ((@Finset.filter _ (· ∈ limitHalfspace p c v) (Classical.decPred _) P).card : ℝ) := by rfl

/-- Natural-number multiplication form of `IsDiscreteCenterpoint`. -/
theorem isDiscreteCenterpoint_iff_mul_le {p : ℝ≥0∞} {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} :
    IsDiscreteCenterpoint p P c ↔ ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      P.card ≤ (d + 1) *
        (@Finset.filter _ (· ∈ limitHalfspace p c v) (Classical.decPred _) P).card := by
  rw [isDiscreteCenterpoint_iff]; refine forall₂_congr fun v _ ↦ ?_
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1), mul_comm]; norm_cast

/-- Preimage of a limit $\ell_p$-halfspace under positive homothetic scaling and translation. -/
lemma preimage_limitHalfspace_affine {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (a c v : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ a + r • x) ⁻¹' limitHalfspace p (a + r • c) v =
      limitHalfspace p c v := by
  ext z; simp only [Set.mem_preimage, mem_limitHalfspace_iff]
  have h1 : a + r • c - (a + r • z) = r • (c - z) := by rw [add_sub_add_left_eq_sub, ← smul_sub]
  have h2 : ∀ eps : ℝ, a + r • c - eps • v - (a + r • z) = r • (c - (eps / r) • v - z) :=
    fun eps ↦ by apply PiLp.ext; intro i; simp only [PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; field_simp [hr.ne']; ring
  refine ⟨fun h eps heps ↦ ?_, fun h eps heps ↦ ?_⟩
  · have hle := h (eps * r) (mul_pos heps hr)
    rw [h1, h2, mul_div_cancel_right₀ _ hr.ne', lpNorm_smul hp, lpNorm_smul hp, abs_of_pos hr]
      at hle
    exact le_of_mul_le_mul_left hle hr
  · rw [h1, h2, lpNorm_smul hp, lpNorm_smul hp, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (h (eps / r) (div_pos heps hr)) hr.le

/-- Positive scaling and translation preserves `IsMassDistribution`. -/
lemma isMassDistribution_map_affine {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsMassDistribution (μ.map (fun x ↦ a + r • x)) := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ a + r • x
  have hφ : Measurable φ := (by dsimp only [φ]; fun_prop : Continuous φ).measurable
  rw [isMassDistribution_iff]; refine ⟨Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_, ?_⟩
  · rw [Measure.map_apply hφ hs]; refine hμ.absolutelyContinuous ?_
    have hpre : φ ⁻¹' s = (r • ·) ⁻¹' ((fun y : EuclideanSpace ℝ (Fin d) ↦ y + a) ⁻¹' s) := by
      ext x; simp [φ, add_comm]
    rw [hpre, Measure.addHaar_preimage_smul volume hr.ne', measure_preimage_add_right, hvol,
      mul_zero]
  · rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ]
    exact hμ.isFiniteMeasure.measure_univ_lt_top

/-- Positive scaling and translation `x ↦ a + r • x` (`0 < r`) preserves `IsMassCenterpoint`
for all `1 ≤ p`. -/
theorem isMassCenterpoint_map_affine {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (a c : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (hc : IsMassCenterpoint p μ c) :
    IsMassCenterpoint p (μ.map (fun x ↦ a + r • x)) (a + r • c) := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ a + r • x
  have hφ : Measurable φ := (by dsimp only [φ]; fun_prop : Continuous φ).measurable
  rw [isMassCenterpoint_iff] at hc ⊢; intro v hv
  rw [Measure.real, Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, Measure.real,
    Measure.map_apply hφ (measurableSet_limitHalfspace hp _ _),
    preimage_limitHalfspace_affine hp a c v hr]
  exact hc v hv

private lemma isMassCenterpoint_of_map_affine {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (a c' : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (hc' : IsMassCenterpoint p (μ.map (fun x ↦ a + r • x)) c') :
    IsMassCenterpoint p μ (r⁻¹ • (c' - a)) := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ a + r • x
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (-r⁻¹ • a) + r⁻¹ • y
  have hcomp : ψ ∘ φ = id := by
    ext x i; simp only [Function.comp_apply, ψ, φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      id_eq]; field_simp [hr.ne']; ring
  have hc : ψ c' = r⁻¹ • (c' - a) := by
    ext i; simp only [ψ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [← (by rw [Measure.map_map (by dsimp only [ψ]; fun_prop : Continuous ψ).measurable
      (by dsimp only [φ]; fun_prop : Continuous φ).measurable, hcomp, Measure.map_id] :
      (μ.map φ).map ψ = μ), ← hc]
  exact isMassCenterpoint_map_affine hp (-r⁻¹ • a) c' (inv_pos.mpr hr) hc'

/-- Positive scaling and translation `x ↦ a + r • x` (`0 < r`) preserves `IsDiscreteCenterpoint`
for all `1 ≤ p`. -/
theorem isDiscreteCenterpoint_image_affine {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} (a c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hc : IsDiscreteCenterpoint p P c) :
    IsDiscreteCenterpoint p (P.image (fun x ↦ a + r • x)) (a + r • c) := by
  classical
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ a + r • x
  have hinj : Function.Injective φ := fun _ _ hxy ↦
    smul_right_injective _ hr.ne' (add_left_cancel hxy)
  rw [isDiscreteCenterpoint_iff] at hc ⊢; intro v hv
  have hfilt : @Finset.filter _ (· ∈ limitHalfspace p (a + r • c) v) (Classical.decPred _)
      (P.image φ) =
      (@Finset.filter _ (· ∈ limitHalfspace p c v) (Classical.decPred _) P).image φ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]; constructor
    · rintro ⟨⟨x, hxP, rfl⟩, hy⟩
      exact ⟨x, ⟨hxP, (preimage_limitHalfspace_affine hp a c v hr).subset hy⟩, rfl⟩
    · rintro ⟨x, ⟨hxP, hx⟩, rfl⟩
      exact ⟨⟨x, hxP, rfl⟩, by rwa [← preimage_limitHalfspace_affine hp a c v hr] at hx⟩
  rw [Finset.card_image_of_injective P hinj, hfilt, Finset.card_image_of_injective _ hinj]
  exact hc v hv

private lemma isDiscreteCenterpoint_of_image_affine {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} (a c' : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) (hc' : IsDiscreteCenterpoint p (P.image (fun x ↦ a + r • x)) c') :
    IsDiscreteCenterpoint p P (r⁻¹ • (c' - a)) := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ a + r • x
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (-r⁻¹ • a) + r⁻¹ • y
  have hψφ : ∀ z, ψ (φ z) = z := fun z ↦ by
    ext i; simp only [ψ, φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hr.ne']; ring
  have hcomp : (P.image φ).image ψ = P := by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ h ▸ (hψφ z).symm ▸ hz, fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, hψφ x⟩⟩
  have hc : ψ c' = r⁻¹ • (c' - a) := by
    ext i; simp only [ψ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [← hcomp, ← hc]; exact isDiscreteCenterpoint_image_affine hp (-r⁻¹ • a) c' (inv_pos.mpr hr) hc'

end CenterpointPredicates

/-! ### 2. Push-Field Continuity and Pulling-Direction Convex Hull -/

section PushFieldAndConvexHull

/-- The Brouwer push vector field `centerpointPushFun p μ x` pushing `x` simultaneously toward
every unit direction `v` whose opposite limit $\ell_p$-halfspace `limitHalfspace p x (-v)` holds
strictly less than `1 / (d + 1)` of `μ.real Set.univ`. -/
def centerpointPushFun (p : ℝ≥0∞) {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ - μ.real (limitHalfspace p x (-v.1))) 0 •
      (v.1 : EuclideanSpace ℝ (Fin d))
    ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))))
lemma centerpointPushFun_def (p : ℝ≥0∞) {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    centerpointPushFun p μ x =
      x + ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ - μ.real (limitHalfspace p x (-v.1))) 0 •
          (v.1 : EuclideanSpace ℝ (Fin d))
        ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by rfl

private lemma integrable_centerpointIntegrand {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ - μ.real (limitHalfspace p x (-v.1))) 0 •
          (v.1 : EuclideanSpace ℝ (Fin d)))
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hm : Measurable fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ - μ.real (limitHalfspace p x (-v.1))) 0 •
        (v.1 : EuclideanSpace ℝ (Fin d)) :=
    ((measurable_const.sub (measurable_of_Iio fun t ↦
      (isOpen_setOf_measureReal_limitHalfspace_neg_lt hμ hp x t).measurableSet)).max
        measurable_const).smul continuous_subtype_val.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable ((1 / ((d : ℝ) + 1)) * μ.real Set.univ)
    (Eventually.of_forall fun v ↦ ?_)
  have hnn : 0 ≤ max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ -
      μ.real (limitHalfspace p x (-v.1))) 0 := le_max_right _ _
  have hle : max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ -
      μ.real (limitHalfspace p x (-v.1))) 0 ≤ (1 / ((d : ℝ) + 1)) * μ.real Set.univ :=
    max_le (by linarith [measureReal_nonneg (μ := μ) (s := limitHalfspace p x (-v.1))])
      (mul_nonneg (by positivity) measureReal_nonneg)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, mem_sphere_zero_iff_norm.mp v.2, mul_one]

/-- Continuity of `centerpointPushFun p μ` for every mass distribution `μ` and `1 ≤ p`
(without needing bounded support of `μ`). -/
theorem continuous_centerpointPushFun {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ) :
    Continuous (centerpointPushFun p μ) := by
  refine continuous_iff_seqContinuous.mpr fun x_seq x hx ↦ ?_
  let σ := Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let C : ℝ := (1 / ((d : ℝ) + 1)) * μ.real Set.univ
  have hbound : ∀ n : ℕ, ∀ᵐ v ∂σ, ‖max (C - μ.real (limitHalfspace p (x_seq n) (-v.1))) 0 •
      (v.1 : EuclideanSpace ℝ (Fin d))‖ ≤ C := fun n ↦ Eventually.of_forall fun v ↦ by
    have hnn : 0 ≤ max (C - μ.real (limitHalfspace p (x_seq n) (-v.1))) 0 := le_max_right _ _
    have hle : max (C - μ.real (limitHalfspace p (x_seq n) (-v.1))) 0 ≤ C :=
      max_le (by linarith [measureReal_nonneg (μ := μ) (s := limitHalfspace p (x_seq n) (-v.1))])
        (mul_nonneg (by positivity) measureReal_nonneg)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, mem_sphere_zero_iff_norm.mp v.2, mul_one]
  have hlim : ∀ᵐ v ∂σ, Tendsto (fun n ↦ max (C - μ.real (limitHalfspace p (x_seq n) (-v.1))) 0 •
      (v.1 : EuclideanSpace ℝ (Fin d))) atTop
      (𝓝 (max (C - μ.real (limitHalfspace p x (-v.1))) 0 • (v.1 : EuclideanSpace ℝ (Fin d)))) :=
    Eventually.of_forall fun v ↦ ((tendsto_const_nhds.sub ((continuous_measureReal_limitHalfspace
      hμ hp (-v.1)).continuousAt.tendsto.comp hx)).max tendsto_const_nhds).smul tendsto_const_nhds
  have hint := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (integrable_centerpointIntegrand hp hμ (x_seq n)).aestronglyMeasurable)
    (integrable_const C) hbound hlim
  change Tendsto (fun n ↦ centerpointPushFun p μ (x_seq n)) atTop (𝓝 (centerpointPushFun p μ x))
  simp_rw [centerpointPushFun_def]; exact hx.add hint

/-- If `0` lies in the convex hull of unit vectors `v : Fin k → EuclideanSpace ℝ (Fin d)`, then
for all `1 ≤ p` and every `z : EuclideanSpace ℝ (Fin d)` there is some `j` with
`z ∈ limitHalfspace p 0 (-v j)`. -/
theorem exists_mem_limitHalfspace_neg_of_zero_mem_convexHull {p : ℝ≥0∞} (hp : 1 ≤ p)
    {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d))
    (hv : ∀ j : Fin k, v j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v))
    (z : EuclideanSpace ℝ (Fin d)) : ∃ j : Fin k, z ∈ limitHalfspace p 0 (-v j) := by
  by_contra hno; push Not at hno
  have hv_ne : ∀ j : Fin k, -v j ≠ 0 := fun j h ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp (hv j); rw [neg_eq_zero.mp h, norm_zero] at h1
    norm_num at h1
  have hd : 0 < d := by
    by_contra hd0; obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hem
      simp [Set.range_eq_empty] at h0
    exact hv_ne hne.choose (Subsingleton.elim _ 0)
  have ht : ∀ j : Fin k, ∃ t : ℝ, 0 < t ∧ t • v j ∈ lpOpenBall p z (lpNorm p (0 - z)) := fun j ↦ by
    have hinter :=
      (mem_limitHalfspace_iff_openRayFrom_inter_interior_eq_empty hp (hv_ne j)).not.mp (hno j)
    rw [interior_lpClosedBall hp hd z (lpNorm p (0 - z))] at hinter
    obtain ⟨_, hy_ray, hy_ball⟩ := Set.nonempty_iff_ne_empty.mpr hinter
    obtain ⟨t, ht_pos, rfl⟩ := mem_openRayFrom_iff.mp hy_ray
    exact ⟨t, ht_pos, by simpa only [zero_add, neg_neg] using hy_ball⟩
  choose t ht_pos ht_mem using ht
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at h0
  obtain ⟨s, w, hw_nonneg, hw_sum, hw_comb⟩ := h0; have hw_lin : ∑ j ∈ s, w j • v j = 0 := by
    simpa [Finset.affineCombination_eq_linear_combination _ v w hw_sum] using hw_comb
  let α : Fin k → ℝ := fun j ↦ w j / t j
  have hα_nn : ∀ j ∈ s, 0 ≤ α j := fun j hj ↦ div_nonneg (hw_nonneg j hj) (ht_pos j).le
  have hS_pos : 0 < ∑ j ∈ s, α j := by
    obtain ⟨j₀, hj₀, hwj₀⟩ : ∃ j₀ ∈ s, 0 < w j₀ := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_eq_zero fun j hj ↦ le_antisymm (hnone j hj) (hw_nonneg j hj)]
    exact lt_of_lt_of_le (div_pos hwj₀ (ht_pos j₀)) (Finset.single_le_sum hα_nn hj₀)
  let S : ℝ := ∑ j ∈ s, α j
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ lpOpenBall p z (lpNorm p (0 - z)) := by
    have hcomb_eq : ∑ j ∈ s, (α j / S) • (t j • v j) = 0 := by
      have hterm : ∀ j ∈ s, (α j / S) • (t j • v j) = S⁻¹ • (w j • v j) := fun j _ ↦ by
        rw [smul_smul, smul_smul]; congr 1; dsimp only [α]; field_simp [(ht_pos j).ne', hS_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, hw_lin, smul_zero]
    have hcomb_mem : ∑ j ∈ s, (α j / S) • (t j • v j) ∈ lpOpenBall p z (lpNorm p (0 - z)) :=
      (convex_lpOpenBall hp z _).sum_mem (fun j hj ↦ div_nonneg (hα_nn j hj) hS_pos.le)
        (by rw [← Finset.sum_div]; exact div_self hS_pos.ne') fun j _ ↦ ht_mem j
    rwa [hcomb_eq] at hcomb_mem
  exact lt_irrefl _ (mem_lpOpenBall_iff.mp h0_mem)

/-- The set of unit directions `v ∈ Metric.sphere 0 1` whose opposite limit $\ell_p$-halfspace
`limitHalfspace p x (-v)` contains strictly less than a `1 / (d + 1)` fraction of `μ.real Set.univ`.
-/
def pullingDirections (p : ℝ≥0∞) {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    0 < max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ - μ.real (limitHalfspace p x (-v))) 0}
lemma pullingDirections_def (p : ℝ≥0∞) {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    pullingDirections p μ x = {v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      0 < max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ - μ.real (limitHalfspace p x (-v))) 0} := by
  rfl
lemma mem_pullingDirections_iff {p : ℝ≥0∞} {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ pullingDirections p μ x ↔ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      μ.real (limitHalfspace p x (-v)) < (1 / ((d : ℝ) + 1)) * μ.real Set.univ := by
  rw [pullingDirections_def, Set.mem_ofPred_eq, lt_max_iff]; simp [sub_pos]

/-- For every mass distribution `μ`, `1 ≤ p`, and `x`, the origin `0` never belongs to
`convexHull ℝ (pullingDirections p μ x)`. -/
theorem zero_notMem_convexHull_pullingDirections {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (pullingDirections p μ x) := by
  intro h0; have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨ι, _, z, w, hz_sub, hz_ind, hw_pos, hw_sum, hz_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0
  have hne : Nonempty ι := by by_contra hem; rw [not_nonempty_iff] at hem; simp at hw_sum
  let k : ℕ := Fintype.card ι
  have hk_le : k ≤ d + 1 := hz_ind.card_le_finrank_succ.trans
    (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin) 1)
  let e := (Fintype.equivFin ι).symm; let v : Fin k → EuclideanSpace ℝ (Fin d) := z ∘ e
  have h0_range : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v) := by
    rw [← (Equiv.sum_comp e (fun i ↦ w i • z i)).trans hz_comb]
    exact (convex_convexHull ℝ (Set.range v)).sum_mem (fun j _ ↦ (hw_pos (e j)).le)
      ((Equiv.sum_comp e w).trans hw_sum) fun j _ ↦
        subset_convexHull ℝ (Set.range v) (Set.mem_range_self j)
  have hcover : Set.univ = ⋃ j : Fin k, limitHalfspace p x (-v j) := by
    refine (Set.eq_univ_iff_forall.mpr fun y ↦ ?_).symm
    obtain ⟨j, hj⟩ := exists_mem_limitHalfspace_neg_of_zero_mem_convexHull hp v
      (fun j ↦ (mem_pullingDirections_iff.mp (hz_sub (Set.mem_range_self (e j)))).1)
      h0_range (y - x)
    exact Set.mem_iUnion.mpr ⟨j, (mem_limitHalfspace_iff_sub_zero p).mpr hj⟩
  have hmeas_le : μ.real Set.univ ≤ ∑ j : Fin k, μ.real (limitHalfspace p x (-v j)) := by
    have hμ_le : μ Set.univ ≤ ∑ j : Fin k, μ (limitHalfspace p x (-v j)) := by
      rw [hcover]; exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
    exact (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top μ _).ne
      hμ_le).trans_eq (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _)
  have hsum_lt : ∑ j : Fin k, μ.real (limitHalfspace p x (-v j)) <
      ∑ _j : Fin k, (1 / ((d : ℝ) + 1)) * μ.real Set.univ :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩ fun j _ ↦
      (mem_pullingDirections_iff.mp (hz_sub (Set.mem_range_self (e j)))).2
  have hrhs : (∑ _j : Fin k, (1 / ((d : ℝ) + 1)) * μ.real Set.univ) ≤ μ.real Set.univ := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left measureReal_nonneg
      ((div_le_one (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mpr (by exact_mod_cast hk_le))
  linarith

end PushFieldAndConvexHull

/-! ### 3. Continuous $\ell_p$-Centerpoint Theorems -/

section MassCenterpointExistence

/-- In positive dimension `0 < d`, every nonempty open subset `U` of the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` has strictly positive `Measure.toSphere volume`
measure. -/
theorem toSphere_measure_pos_of_nonempty_isOpen {d : ℕ} (hd : 0 < d)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))) U := by
  have hdim : (0 : ℝ≥0∞) < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact Nat.cast_pos.mpr hd
  obtain ⟨v, hv⟩ := hne
  have hcone_pos : 0 < MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' U)) :=
    (isOpen_Ioo.smul_sphere one_ne_zero (by simp) hU).measure_pos MeasureTheory.volume
      ⟨(1 / 2 : ℝ) • v.1, 1 / 2, ⟨by norm_num, by norm_num⟩, v.1, ⟨v, hv, rfl⟩, rfl⟩
  rw [Measure.toSphere_apply' MeasureTheory.volume hU.measurableSet]
  exact ENNReal.mul_pos hdim.ne' hcone_pos.ne'

private lemma pullingDirections_affineSpan_eq_top {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) : affineSpan ℝ (Subtype.val '' U) = ⊤ := by
  by_contra hnot; obtain ⟨v₀, hv₀⟩ := hne
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ (Subtype.val '' U)).direction
  have hW_orth : Wᗮ ≠ ⊥ := fun hbot ↦ hnot (eq_top_iff.mpr fun x _ ↦ by
    have hW : W = ⊤ := Submodule.eq_top_of_finrank_eq
      (by have hs := W.finrank_add_finrank_orthogonal; rwa [hbot, finrank_bot, add_zero] at hs)
    simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction
      (hW ▸ Submodule.mem_top : x - v₀.1 ∈ W) (subset_affineSpan ℝ _ ⟨v₀, hv₀, rfl⟩))
  obtain ⟨u₀, hu₀_orth, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth
  let u : EuclideanSpace ℝ (Fin d) := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hu₀_ne
  have hconst : ∀ y ∈ Subtype.val '' U, ⟪u, y⟫_ℝ = ⟪u, v₀.1⟫_ℝ := fun y hy ↦ by
    have h0 : ⟪u, y - v₀.1⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal
        (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy)
          (subset_affineSpan ℝ _ ⟨v₀, hv₀, rfl⟩)) (Submodule.smul_mem Wᗮ _ hu₀_orth)
    rw [inner_sub_right] at h0; linarith
  have hw_ex : ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ ⟪w, v₀.1⟫_ℝ = 0 ∧
      (⟪u, v₀.1⟫_ℝ = 0 → w = u) := by
    by_cases huv : ⟪u, v₀.1⟫_ℝ = 0
    · exact ⟨u, hu_norm, huv, fun _ ↦ rfl⟩
    · have hv₀_ne : v₀.1 ≠ 0 := fun h0 ↦ by
        have h1 := mem_sphere_zero_iff_norm.mp v₀.2; simp [h0] at h1
      have horth : (ℝ ∙ v₀.1)ᗮ ≠ ⊥ := fun hbot ↦ by
        have hs := (ℝ ∙ v₀.1).finrank_add_finrank_orthogonal
        rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin,
          finrank_span_singleton hv₀_ne] at hs; omega
      obtain ⟨w₀, hw₀_orth, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
      refine ⟨‖w₀‖⁻¹ • w₀, norm_smul_inv_norm hw₀_ne, ?_, fun h ↦ absurd h huv⟩
      have h0 := Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_span_singleton_self v₀.1) hw₀_orth
      rw [real_inner_comm] at h0; rw [real_inner_smul_left, h0, mul_zero]
  obtain ⟨w, hw_norm, hw_orth, hw_eq_u⟩ := hw_ex
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 / Real.sqrt (1 + t ^ 2)) • (v₀.1 + t • w)
  have hγ_sph : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm]; have hsq : ‖v₀.1 + t • w‖ ^ 2 = 1 + t ^ 2 := by
      rw [real_inner_comm] at hw_orth; rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp v₀.2,
        one_pow, real_inner_smul_right, hw_orth, mul_zero, mul_zero, add_zero, norm_smul,
        Real.norm_eq_abs, hw_norm, mul_one, sq_abs]
    dsimp only [γ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← Real.sqrt_sq (norm_nonneg _), hsq,
      one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by positivity))]
  have hγ_cont : Continuous fun t : ℝ ↦
      (⟨γ t, hγ_sph t⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := Continuous.subtype_mk
    ((continuous_const.div (Real.continuous_sqrt.comp
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2))
      (fun t ↦ (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)).ne')).smul
      (continuous_const.add (continuous_id.smul continuous_const))) hγ_sph
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds
    ((Subtype.ext (by simp [γ]) : (⟨γ 0, hγ_sph 0⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = v₀) ▸ hU.mem_nhds hv₀))
  let t : ℝ := r / 2; have ht_pos : 0 < t := half_pos hr_pos
  have heq_pos := hconst (γ t) ⟨⟨γ t, hγ_sph t⟩, hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hr_pos),
    rfl⟩
  have heq_neg := hconst (γ (-t)) ⟨⟨γ (-t), hγ_sph (-t)⟩, hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
    exact half_lt_self hr_pos), rfl⟩
  by_cases huv : ⟪u, v₀.1⟫_ℝ = 0
  · have hval : ⟪u, γ t⟫_ℝ = t / Real.sqrt (1 + t ^ 2) := by
      dsimp only [γ]; rw [real_inner_smul_right, inner_add_right, huv, zero_add,
        real_inner_smul_right, hw_eq_u huv, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
        one_div_mul_eq_div]
    rw [hval, huv] at heq_pos
    linarith [div_pos ht_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2))]
  · have hsum : ⟪u, γ t⟫_ℝ + ⟪u, γ (-t)⟫_ℝ = 2 * ⟪u, v₀.1⟫_ℝ / Real.sqrt (1 + t ^ 2) := by
      dsimp only [γ]; rw [show (-t) ^ 2 = t ^ 2 by ring]
      simp only [real_inner_smul_right, inner_add_right]; ring
    rw [heq_pos, heq_neg] at hsum; have hsqrt_gt : 1 < Real.sqrt (1 + t ^ 2) := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_pos ht_pos])
    have hdiv := (eq_div_iff (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1 + t ^ 2))).mp hsum
    have hsq1 : Real.sqrt (1 + t ^ 2) = 1 :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero huv) (by linarith)
    linarith

private lemma exists_pullingDirection_contra {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (hd : 0 < d)
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    {c n : EuclideanSpace ℝ (Fin d)} (h_le : ∀ v ∈ pullingDirections p μ c, ⟪n, v⟫_ℝ ≤ 0)
    (h_lt : ∃ v₀ ∈ pullingDirections p μ c, ⟪n, v₀⟫_ℝ < 0)
    (h_push : 0 ≤ ⟪n, centerpointPushFun p μ c - c⟫_ℝ) : False := by
  let σ := Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun v ↦
    max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ - μ.real (limitHalfspace p c (-v.1))) 0
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun v ↦ w v * ⟪n, v.1⟫_ℝ
  have hint_vec := integrable_centerpointIntegrand hp hμ c; let L := innerSL ℝ n
  have hL_push : ⟪n, centerpointPushFun p μ c - c⟫_ℝ = ∫ v, φ v ∂σ := by
    rw [show centerpointPushFun p μ c - c = ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          w v • (v.1 : EuclideanSpace ℝ (Fin d)) ∂σ by
        rw [centerpointPushFun_def, add_sub_cancel_left],
      show ⟪n, ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        w v • (v.1 : EuclideanSpace ℝ (Fin d)) ∂σ⟫_ℝ = L (∫ v : _, _ ∂σ) from rfl,
      ← L.integral_comp_comm hint_vec]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by
      change ⟪n, w v • v.1⟫_ℝ = w v * ⟪n, v.1⟫_ℝ; rw [real_inner_smul_right])
  have hφ_nonpos : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, φ v ≤ 0 := fun v ↦ by
    by_cases hv : v.1 ∈ pullingDirections p μ c
    · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (h_le v.1 hv)
    · have hw0 : w v = 0 := by
        dsimp only [w]; rw [max_eq_right]; by_contra hp'; push Not at hp'
        exact hv (mem_pullingDirections_iff.mpr ⟨v.2, by linarith⟩)
      simp [φ, hw0]
  have hφ_int : Integrable φ σ := (L.integrable_comp hint_vec).congr
    (Eventually.of_forall fun v ↦ by change ⟪n, w v • v.1⟫_ℝ = φ v; rw [real_inner_smul_right])
  have hint_nonpos : ∫ v, φ v ∂σ ≤ 0 := integral_nonpos hφ_nonpos
  have hae0 : (fun v ↦ -φ v) =ᵐ[σ] 0 := (integral_eq_zero_iff_of_nonneg
    (fun v ↦ neg_nonneg.mpr (hφ_nonpos v)) hφ_int.neg).mp (by rw [integral_neg]; linarith)
  obtain ⟨v₀, hv₀, hv₀_lt⟩ := h_lt
  have hU_pos : 0 < σ ({v | μ.real (limitHalfspace p c (-v.1)) <
      (1 / ((d : ℝ) + 1)) * μ.real Set.univ} ∩ {v | ⟪n, v.1⟫_ℝ < 0}) :=
    toSphere_measure_pos_of_nonempty_isOpen hd ((isOpen_setOf_measureReal_limitHalfspace_neg_lt
      hμ hp c _).inter (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const))
      ⟨⟨v₀, (mem_pullingDirections_iff.mp hv₀).1⟩, (mem_pullingDirections_iff.mp hv₀).2, hv₀_lt⟩
  exact hU_pos.ne' (measure_mono_null (fun v ⟨hv₁, hv₂⟩ ↦
    (neg_pos.mpr (mul_neg_of_pos_of_neg (lt_max_of_lt_left (sub_pos.mpr hv₁)) hv₂)).ne')
    (ae_iff.mp hae0))

private lemma pullingDirections_contra_fin_one {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1))} (hμ : IsMassDistribution μ)
    {c v₀ : EuclideanSpace ℝ (Fin 1)} (hv₀ : v₀ ∈ pullingDirections p μ c)
    (h_push : 0 ≤ ⟪-v₀, centerpointPushFun p μ c - c⟫_ℝ) : False := by
  have hv₀_sph := (mem_pullingDirections_iff.mp hv₀).1
  have honly : ∀ v ∈ pullingDirections p μ c, v = v₀ := fun v hv ↦ by
    have h1 : v.ofLp 0 = 1 ∨ v.ofLp 0 = -1 := by
      simpa [EuclideanSpace.norm_eq] using
        mem_sphere_zero_iff_norm.mp (mem_pullingDirections_iff.mp hv).1
    have h2 : v₀.ofLp 0 = 1 ∨ v₀.ofLp 0 = -1 := by
      simpa [EuclideanSpace.norm_eq] using mem_sphere_zero_iff_norm.mp hv₀_sph
    have hnot : v = -v₀ → False := fun hn ↦ zero_notMem_convexHull_pullingDirections hp hμ c (by
      rw [show (0 : EuclideanSpace ℝ (Fin 1)) = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v₀ by
        rw [hn]; module]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hv) (subset_convexHull ℝ _ hv₀)
        (by norm_num) (by norm_num) (by norm_num))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact PiLp.ext fun i ↦ by simp [Fin.eq_zero i, h1, h2]
    · exact False.elim (hnot (PiLp.ext fun i ↦ by simp [Fin.eq_zero i, h1, h2]))
    · exact False.elim (hnot (PiLp.ext fun i ↦ by simp [Fin.eq_zero i, h1, h2]))
    · exact PiLp.ext fun i ↦ by simp [Fin.eq_zero i, h1, h2]
  exact exists_pullingDirection_contra hp one_pos hμ (n := -v₀)
    (fun v hv ↦ by rw [honly v hv, inner_neg_left, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp hv₀_sph]; norm_num) ⟨v₀, hv₀, by rw [inner_neg_left,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv₀_sph]; norm_num⟩ h_push

private lemma exists_normal_separating_pullingDirections {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (hd : 2 ≤ d) {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsMassDistribution μ) {c : EuclideanSpace ℝ (Fin d)}
    (hVc_ne : (pullingDirections p μ c).Nonempty)
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_conv : Convex ℝ T) (h0_T : 0 ∈ T)
    (hdisj : Disjoint (interior (convexHull ℝ (pullingDirections p μ c))) T) :
    ∃ n : EuclideanSpace ℝ (Fin d), (∀ v ∈ pullingDirections p μ c, ⟪n, v⟫_ℝ ≤ 0) ∧
      (∃ v₀ ∈ pullingDirections p μ c, ⟪n, v₀⟫_ℝ < 0) ∧
      (∀ w : EuclideanSpace ℝ (Fin d), (∀ t : ℝ, 0 ≤ t → t • w ∈ T) → 0 ≤ ⟪n, w⟫_ℝ) := by
  let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {v | μ.real (limitHalfspace p c (-v.1)) < (1 / ((d : ℝ) + 1)) * μ.real Set.univ}
  obtain ⟨v₁, hv₁⟩ := hVc_ne
  have hU_eq : Subtype.val '' U = pullingDirections p μ c := by
    ext v
    simp only [Set.mem_image, U, Set.mem_ofPred_eq, Subtype.exists, mem_pullingDirections_iff]
    exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ h3 ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨v, h1, h2, rfl⟩⟩
  have hint_ne : (interior (convexHull ℝ (pullingDirections p μ c))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr (by
      rw [← hU_eq]; exact pullingDirections_affineSpan_eq_top hd
        (isOpen_setOf_measureReal_limitHalfspace_neg_lt hμ hp c _)
        ⟨⟨v₁, (mem_pullingDirections_iff.mp hv₁).1⟩, (mem_pullingDirections_iff.mp hv₁).2⟩)
  obtain ⟨f, u, hf_lt, hf_ge⟩ := geometric_hahn_banach_open
    (convex_convexHull ℝ _).interior isOpen_interior hT_conv hdisj
  let n : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  have hfn : ∀ y, f y = ⟪n, y⟫_ℝ := fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
  have hu0 : u ≤ 0 := by simpa [hfn] using hf_ge 0 h0_T
  refine ⟨n, fun v hv ↦ ?_, ?_, fun w hw_ray ↦ ?_⟩
  · have hv_clos : v ∈ closure (interior (convexHull ℝ (pullingDirections p μ c))) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint_ne]
      exact subset_closure (subset_convexHull ℝ _ hv)
    exact le_trans (closure_minimal (fun y hy ↦ show ⟪n, y⟫_ℝ ≤ u from (hfn y) ▸ (hf_lt y hy).le)
      (isClosed_le (continuous_const.inner continuous_id) continuous_const) hv_clos) hu0
  · by_contra hnone; push Not at hnone
    have hnonneg : ∀ y ∈ convexHull ℝ (pullingDirections p μ c), 0 ≤ ⟪n, y⟫_ℝ := convexHull_min
      (fun v hv ↦ hnone v hv) ((convex_Ici (0 : ℝ)).linear_preimage (innerSL ℝ n).toLinearMap)
    obtain ⟨y₀, hy₀⟩ := hint_ne
    linarith [(hfn y₀ ▸ hf_lt y₀ hy₀).trans_le hu0, hnonneg y₀ (interior_subset hy₀)]
  · by_contra hneg; push Not at hneg; let t : ℝ := (|u| + 1) / (-⟪n, w⟫_ℝ)
    have hmem := hf_ge (t • w) (hw_ray t (div_pos (by positivity) (neg_pos.mpr hneg)).le)
    rw [hfn, real_inner_smul_right,
      show t * ⟪n, w⟫_ℝ = -(|u| + 1) by dsimp only [t]; field_simp [hneg.ne]] at hmem
    linarith [neg_le_abs u]

private lemma pullingDirections_empty_iff_isMassCenterpoint {p : ℝ≥0∞} {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} :
    pullingDirections p μ c = ∅ ↔ IsMassCenterpoint p μ c := by
  rw [Set.eq_empty_iff_forall_notMem, isMassCenterpoint_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hnot := h (-v); rw [mem_pullingDirections_iff, not_and, not_lt, neg_neg] at hnot
    exact hnot (by simpa [mem_sphere_zero_iff_norm] using mem_sphere_zero_iff_norm.mp hv)
  · rw [mem_pullingDirections_iff] at hv
    linarith [h (-v) (by simpa [mem_sphere_zero_iff_norm] using mem_sphere_zero_iff_norm.mp hv.1)]

private lemma pullingDirections_contra_of_ray {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (hd : 0 < d)
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ)
    {c v₁ w : EuclideanSpace ℝ (Fin d)} (hv₁ : v₁ ∈ pullingDirections p μ c)
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_conv : Convex ℝ T) (h0_T : 0 ∈ T)
    (hw_ray : ∀ t : ℝ, 0 ≤ t → t • w ∈ T)
    (hdisj : 2 ≤ d → Disjoint (interior (convexHull ℝ (pullingDirections p μ c))) T)
    (hpush₁ : d = 1 → 0 ≤ ⟪-v₁, centerpointPushFun p μ c - c⟫_ℝ)
    (hpush₂ : 2 ≤ d → ∀ n, 0 ≤ ⟪n, w⟫_ℝ → 0 ≤ ⟪n, centerpointPushFun p μ c - c⟫_ℝ) :
    False := by
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · subst hd1; exact pullingDirections_contra_fin_one hp hμ hv₁ (hpush₁ rfl)
  · obtain ⟨n, hle, hlt, hnw⟩ := exists_normal_separating_pullingDirections hp hd2 hμ ⟨v₁, hv₁⟩
      hT_conv h0_T (hdisj hd2)
    exact exists_pullingDirection_contra hp hd hμ hle hlt (hpush₂ hd2 n (hnw w hw_ray))

/-- Brouwer's fixpoint theorem on a nonempty compact convex subset `C ⊆ ℝ^d` (`paper.tex`,
Section 3.3, lines 353–355), recalled from `TauCeti.brouwerFixedPoint_compactConvex_continuousOn`.
-/
theorem exists_fixedPoint_of_compactConvex {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (hconv : Convex ℝ C) (hne : C.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f C) (hfC : MapsTo f C C) :
    ∃ x ∈ C, f x = x :=
  TauCeti.brouwerFixedPoint_compactConvex_continuousOn hC hconv hne hf hfC

/-- If `μ` is a mass distribution supported in `unitCube d` and `1 ≤ p`, then `μ` admits an
$\ell_p$-centerpoint inside `Metric.closedBall 0 (1 + 2 * d)`. -/
theorem exists_mem_closedBall_isMassCenterpoint_of_unitCube {p : ℝ≥0∞} (hp : 1 ≤ p)
    {d : ℕ} {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsMassDistribution μ) (hsupp : μ (unitCube d)ᶜ = 0) :
    ∃ c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + 2 * (d : ℝ)),
      IsMassCenterpoint p μ c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, Metric.mem_closedBall_self (by norm_num), fun v hv ↦ ?_⟩
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv; norm_num at hv
  let R : ℝ := 1 + 2 * (d : ℝ); have hR_pos : 0 < R := by positivity
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := centerpointPushFun p μ
  let F_C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    (max 1 (‖F x‖ / R))⁻¹ • F x
  have hF_C_cont : Continuous F_C := by
    have hF_cont : Continuous F := continuous_centerpointPushFun hp hμ
    exact Continuous.smul (f := fun x ↦ (max 1 (‖F x‖ / R))⁻¹)
      ((continuous_const.max (hF_cont.norm.div_const R)).inv₀
        (fun x ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')) hF_cont
  have hF_C_maps : MapsTo F_C (Metric.closedBall 0 R) (Metric.closedBall 0 R) := fun x _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    let m : ℝ := max 1 (‖F x‖ / R); have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    change ‖m⁻¹ • F x‖ ≤ R; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hR_pos).mp (le_max_right _ _))
      (inv_nonneg.mpr hm.le)).trans_eq (inv_mul_cancel_left₀ hm.ne' R)
  obtain ⟨c, hcC, hc_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_closedBall 0 R) (convex_closedBall 0 R)
    (Metric.nonempty_closedBall.mpr hR_pos.le) hF_C_cont.continuousOn hF_C_maps
  refine ⟨c, hcC, ?_⟩; by_contra hc_not
  have hVc_ne : (pullingDirections p μ c).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hem ↦
    hc_not (pullingDirections_empty_iff_isMassCenterpoint.mp hem)
  rcases eq_or_ne (F c) (F_C c) with hcase1 | hcase2
  · have hFc_eq : F c = c := hcase1.trans hc_fix
    exact pullingDirections_contra_of_ray hp hd hμ hVc_ne.some_mem (convex_singleton 0)
      (Set.mem_singleton 0) (fun t _ ↦ by rw [smul_zero]; exact Set.mem_singleton 0)
      (fun _ ↦ Set.disjoint_singleton_right.mpr fun h0 ↦
        zero_notMem_convexHull_pullingDirections hp hμ c (interior_subset h0))
      (fun _ ↦ by rw [show centerpointPushFun p μ c = F c from rfl, hFc_eq, sub_self,
        inner_zero_right]) (fun _ _ _ ↦ by
        rw [show centerpointPushFun p μ c = F c from rfl, hFc_eq, sub_self, inner_zero_right])
  · have hFR_gt : 1 < ‖F c‖ / R := by
      by_contra hle; exact hcase2 (by dsimp only [F_C]; rw [le_antisymm
        (max_le le_rfl (not_lt.mp hle)) (le_max_left _ _), inv_one, one_smul])
    have hFc_smul : F c = (‖F c‖ / R) • c := by
      have hc_eq : (‖F c‖ / R)⁻¹ • F c = c :=
        (congrArg (· • F c) (congrArg Inv.inv (max_eq_right hFR_gt.le))).symm.trans hc_fix
      calc F c = (‖F c‖ / R) • ((‖F c‖ / R)⁻¹ • F c) := by
            rw [smul_smul, mul_inv_cancel₀ (zero_lt_one.trans hFR_gt).ne', one_smul]
        _ = (‖F c‖ / R) • c := by rw [hc_eq]
    have hc_norm : ‖c‖ = R := by
      have heq := congrArg norm hFc_smul
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hFR_gt)] at heq
      have hFc_pos : 0 < ‖F c‖ := hR_pos.trans ((one_lt_div hR_pos).mp hFR_gt)
      exact mul_left_cancel₀ hFc_pos.ne' (by
        have hmul : R * ‖F c‖ = ‖F c‖ * ‖c‖ := by
          calc R * ‖F c‖ = R * (‖F c‖ / R * ‖c‖) := by rw [← heq]
            _ = ‖F c‖ * ‖c‖ := by field_simp [hR_pos.ne']
        linarith)
    have hc_pos : 0 < ‖c‖ := hc_norm ▸ hR_pos; let u₀ : EuclideanSpace ℝ (Fin d) := -(‖c‖⁻¹ • c)
    have hu₀_sph : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [u₀]; rw [norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_pos.ne']
    have hμ_pos : 0 < μ.real Set.univ := by
      by_contra hle; have h0 : μ.real Set.univ = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      have hFc_eq : F c = c := by
        dsimp only [F]; rw [centerpointPushFun_def]
        have hint0 : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            max ((1 / ((d : ℝ) + 1)) * μ.real Set.univ - μ.real (limitHalfspace p c (-v.1))) 0 •
              (v.1 : EuclideanSpace ℝ (Fin d)) = 0 := fun v ↦ by
          have hle0 : (1 / ((d : ℝ) + 1)) * μ.real Set.univ -
              μ.real (limitHalfspace p c (-v.1)) ≤ 0 := by
            rw [h0, mul_zero, zero_sub]; exact neg_nonpos.mpr measureReal_nonneg
          rw [max_eq_right hle0, zero_smul]
        simpa [one_div] using congrArg (c + ·) (integral_eq_zero_of_ae (Eventually.of_forall hint0))
      exact hcase2 (hFc_eq.trans hc_fix.symm)
    have hu₀_mem : u₀ ∈ pullingDirections p μ c := by
      rw [mem_pullingDirections_iff]; refine ⟨hu₀_sph, ?_⟩
      have hhalf : limitHalfspace p c (-u₀) = limitHalfspace p c c := by
        dsimp only [u₀]; rw [neg_neg]; exact limitHalfspace_smul_pos p c c (inv_pos.mpr hc_pos)
      have hsub : limitHalfspace p c c ⊆ (unitCube d)ᶜ := fun z hz hzc ↦
        notMem_limitHalfspace_of_mem_unitCube_of_two_mul_lt_norm hp
          (by rw [hc_norm]; dsimp only [R]; linarith) hzc hz
      rw [hhalf, Measure.real, measure_mono_null hsub hsupp, ENNReal.toReal_zero]; positivity
    have hpush_eps : F c - c = (‖F c‖ / R - 1) • c := by
      conv_lhs => rw [hFc_smul]
      rw [sub_smul, one_smul]
    have heps_pos : 0 < ‖F c‖ / R - 1 := sub_pos.mpr hFR_gt
    let ray : Set (EuclideanSpace ℝ (Fin d)) := {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • c}
    have hray_conv : Convex ℝ ray := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb _
      exact ⟨a * t₁ + b * t₂, add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂), by module⟩
    refine pullingDirections_contra_of_ray hp hd hμ hu₀_mem hray_conv ⟨0, le_rfl, by simp⟩
      (fun t ht ↦ ⟨t, ht, rfl⟩) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ n hnc ↦ ?_)
    · rw [Set.disjoint_left]; rintro y hy_int ⟨t, ht_nn, rfl⟩
      have hy_hull : t • c ∈ convexHull ℝ (pullingDirections p μ c) := interior_subset hy_int
      rcases ht_nn.eq_or_lt with rfl | ht_pos
      · rw [zero_smul] at hy_hull; exact zero_notMem_convexHull_pullingDirections hp hμ c hy_hull
      · let a : ℝ := (t * ‖c‖) / (1 + t * ‖c‖); let b : ℝ := 1 / (1 + t * ‖c‖)
        have hden : 0 < 1 + t * ‖c‖ := by positivity
        have hcomb0 : a • u₀ + b • (t • c) = 0 := by
          dsimp only [a, b, u₀]; rw [smul_neg, smul_smul, smul_smul, neg_add_eq_zero,
            show ((t * ‖c‖) / (1 + t * ‖c‖)) * ‖c‖⁻¹ = (1 / (1 + t * ‖c‖)) * t by
              field_simp [hden.ne', hc_pos.ne']]
        exact zero_notMem_convexHull_pullingDirections hp hμ c (by
          rw [← hcomb0]; exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hu₀_mem) hy_hull
            (div_nonneg (mul_nonneg ht_pos.le hc_pos.le) hden.le) (div_nonneg zero_le_one hden.le)
            (by dsimp only [a, b]; field_simp [hden.ne']; ring))
    · rw [show centerpointPushFun p μ c = F c from rfl, hpush_eps, real_inner_smul_right]
      refine mul_nonneg heps_pos.le ?_
      dsimp only [u₀]; rw [neg_neg, real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity
    · rw [show centerpointPushFun p μ c = F c from rfl, hpush_eps, real_inner_smul_right]
      exact mul_nonneg heps_pos.le hnc

private lemma affine_closedBall_subset_unitCube {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)) + (1 / (2 * R)) • x) ⁻¹' unitCube d := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Set.mem_preimage, mem_unitCube_iff]; intro i
  have hxi : |x.ofLp i| ≤ R := (abs_ofLp_le_lpNorm one_le_two x i).trans
    (by simpa [lpNorm_two_eq_norm] using hx)
  have hdiv : |x.ofLp i / (2 * R)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * R), div_le_iff₀ (by positivity)]
    linarith [abs_le.mp hxi]
  rw [show (WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)) + (1 / (2 * R)) • x).ofLp i =
    1 / 2 + x.ofLp i / (2 * R) by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring]
  exact ⟨by linarith [(abs_le.mp hdiv).1], by linarith [(abs_le.mp hdiv).2]⟩

/-- Every mass distribution `μ` with bounded support admits an $\ell_p$-centerpoint for all
`1 ≤ p`. -/
theorem exists_isMassCenterpoint {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsMassDistribution μ) (hbdd : ∃ s, Bornology.IsBounded s ∧ μ sᶜ = 0) :
    ∃ c : EuclideanSpace ℝ (Fin d), IsMassCenterpoint p μ c := by
  obtain ⟨s, hs_bdd, hs_null⟩ := hbdd
  obtain ⟨R₀, hs_sub⟩ := hs_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max 1 R₀; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let r : ℝ := 1 / (2 * R); have hr_pos : 0 < r := by positivity
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ a₀ + r • x
  have hν_supp : (μ.map φ) (unitCube d)ᶜ = 0 := by
    rw [Measure.map_apply (by dsimp only [φ]; fun_prop : Continuous φ).measurable
      (measurableSet_unitCube d).compl]
    exact measure_mono_null (fun x hx ↦ show x ∈ sᶜ from fun hxs ↦ hx
      (affine_closedBall_subset_unitCube hR_pos
        (Metric.closedBall_subset_closedBall (le_max_right _ _) (hs_sub hxs)))) hs_null
  obtain ⟨c', _, hc'⟩ := exists_mem_closedBall_isMassCenterpoint_of_unitCube hp
    (isMassDistribution_map_affine hμ a₀ hr_pos) hν_supp
  exact ⟨r⁻¹ • (c' - a₀), isMassCenterpoint_of_map_affine hp a₀ c' hr_pos hc'⟩

/-- Every mass distribution `μ` with bounded support admits a classical Euclidean
($\ell_2$)-centerpoint. -/
theorem exists_isMassCenterpoint_two {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsMassDistribution μ) (hbdd : ∃ s, Bornology.IsBounded s ∧ μ sᶜ = 0) :
    ∃ c : EuclideanSpace ℝ (Fin d), IsMassCenterpoint 2 μ c :=
  exists_isMassCenterpoint one_le_two hμ hbdd

end MassCenterpointExistence

/-! ### 4. Discrete $\ell_p$-Centerpoint Theorem -/

section DiscreteCenterpointExistence

/-- Comparison between `lpNorm p` and the Euclidean norm `‖·‖` on `ℝ^d`. -/
lemma lpNorm_le_card_mul_norm {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : lpNorm p x ≤ (d : ℝ) * ‖x‖ :=
  (lpNorm_le_card_mul_lpNorm_top hp x).trans (mul_le_mul_of_nonneg_left
    ((lpNorm_top_le_iff (norm_nonneg x) x).mpr fun i ↦ by
      simpa [lpNorm_two_eq_norm] using abs_ofLp_le_lpNorm one_le_two x i) (Nat.cast_nonneg d))

private lemma ball_shift_subset_unitCube {d : ℕ} {a₀ z : EuclideanSpace ℝ (Fin d)}
    (ha₀ : ∀ i, a₀.ofLp i = 1 / 2) (hz : z ∈ unitCube d) {δ r : ℝ}
    (hδ1 : δ ≤ 1) (hr : r ≤ δ / 2) :
    Metric.ball ((1 - δ) • z + δ • a₀) r ⊆ unitCube d := by
  intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy; rw [mem_unitCube_iff]; intro i
  have hzi := mem_unitCube_iff.mp hz i
  have hdiff : |y.ofLp i - ((1 - δ) • z + δ • a₀).ofLp i| < r :=
    ((abs_ofLp_le_lpNorm one_le_two (y - ((1 - δ) • z + δ • a₀)) i).trans
      (by simp [lpNorm_two_eq_norm])).trans_lt hy
  have hcoord : ((1 - δ) • z + δ • a₀).ofLp i = (1 - δ) * z.ofLp i + δ * (1 / 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha₀]
  have h1 : δ / 2 ≤ ((1 - δ) • z + δ • a₀).ofLp i := by rw [hcoord]; nlinarith [hzi.1]
  have h2 : ((1 - δ) • z + δ • a₀).ofLp i ≤ 1 - δ / 2 := by rw [hcoord]; nlinarith [hzi.2]
  exact ⟨by linarith [(abs_lt.mp hdiff).1], by linarith [(abs_lt.mp hdiff).2]⟩

private lemma balls_shift_pairwiseDisjoint {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (a₀ : EuclideanSpace ℝ (Fin d)) (δ r minDist : ℝ) (hδ : δ < 1 / 2)
    (hmin : ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ → minDist ≤ dist z₁ z₂) (hr : r ≤ minDist / 8)
    (hpos : 0 < minDist) :
    (P : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun z ↦ Metric.ball ((1 - δ) • z + δ • a₀) r) := by
  intro z₁ hz₁ z₂ hz₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
  rw [Metric.mem_ball] at hy₁ hy₂
  have hsub : ((1 - δ) • z₁ + δ • a₀) - ((1 - δ) • z₂ + δ • a₀) = (1 - δ) • (z₁ - z₂) := by
    module
  have h1mδ : 1 / 2 < 1 - δ := by linarith
  have hdist : minDist / 2 < dist ((1 - δ) • z₁ + δ • a₀) ((1 - δ) • z₂ + δ • a₀) := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm]
    calc minDist / 2 = (1 / 2) * minDist := by ring
      _ < (1 - δ) * minDist := mul_lt_mul_of_pos_right h1mδ hpos
      _ ≤ (1 - δ) * dist z₁ z₂ := mul_le_mul_of_nonneg_left (hmin z₁ hz₁ z₂ hz₂ hne) (by linarith)
  rw [dist_comm y ((1 - δ) • z₁ + δ • a₀)] at hy₁
  linarith [dist_triangle ((1 - δ) • z₁ + δ • a₀) y ((1 - δ) • z₂ + δ • a₀)]

private lemma ball_shift_disjoint_limitHalfspace_of_notMem {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {a₀ cStar v z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ unitCube d) (ha₀ : ∀ i, a₀.ofLp i = 1 / 2)
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (fun m ↦ c (φ m)) atTop (𝓝 cStar))
    {δ rad : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hrad_pos : ∀ n, 0 < rad n)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hrad_le : ∀ n, rad n ≤ δ n / 2)
    (hnot : z ∉ limitHalfspace p cStar v) :
    ∃ N : ℕ, ∀ m ≥ N,
      Disjoint (Metric.ball ((1 - δ (φ m)) • z + δ (φ m) • a₀) (rad (φ m)))
        (limitHalfspace p (c (φ m)) v) := by
  obtain ⟨eps, heps, hlt⟩ : ∃ eps : ℝ, 0 < eps ∧
      lpNorm p (cStar - eps • v - z) < lpNorm p (cStar - z) := by
    by_contra hno; push Not at hno; exact hnot (mem_limitHalfspace_iff.mpr hno)
  let gap : ℝ := lpNorm p (cStar - z) - lpNorm p (cStar - eps • v - z)
  have hgap_pos : 0 < gap := sub_pos.mpr hlt; have hdist_za : ‖a₀ - z‖ ≤ Real.sqrt d := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ ?_).trans
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]))
    have hzi := mem_unitCube_iff.mp hz i
    rw [show (a₀ - z) i = 1 / 2 - z.ofLp i by simp [PiLp.sub_apply, ha₀ i]]
    nlinarith [hzi.1, hzi.2]
  have htend_c : Tendsto (fun m ↦ lpNorm p (c (φ m) - cStar)) atTop (𝓝 0) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ lpNorm p (y - cStar)) :=
      (continuous_lpNorm hp).comp (continuous_id.sub continuous_const)
    change Tendsto ((fun y : EuclideanSpace ℝ (Fin d) ↦ lpNorm p (y - cStar)) ∘
      fun m ↦ c (φ m)) atTop (𝓝 0)
    simpa [sub_self, lpNorm_zero] using hcont.continuousAt.tendsto.comp hφ_lim
  have htend_δ : Tendsto (fun m ↦ δ (φ m)) atTop (𝓝 0) := hδ_tend.comp hφ_mono.tendsto_atTop
  have htend_bd : Tendsto (fun m ↦ (d : ℝ) * (rad (φ m) + δ (φ m) * Real.sqrt d)) atTop (𝓝 0) := by
    have hrad : Tendsto (fun m ↦ rad (φ m)) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using htend_δ.div_const 2) (fun m ↦ (hrad_pos (φ m)).le)
      (fun m ↦ hrad_le (φ m))
    simpa using (tendsto_const_nhds (x := (d : ℝ))).mul (hrad.add (htend_δ.mul tendsto_const_nhds))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((htend_c.eventually (Iic_mem_nhds
    (by positivity : 0 < gap / 5))).and (htend_bd.eventually (Iic_mem_nhds
    (by positivity : 0 < gap / 5))))
  refine ⟨N, fun m hm ↦ Set.disjoint_left.mpr fun z' hz'_ball hz'_half ↦ ?_⟩
  obtain ⟨hc_le, hz_le⟩ := hN m hm; rw [Metric.mem_ball, dist_eq_norm] at hz'_ball
  have hz'_norm : ‖z' - z‖ < rad (φ m) + δ (φ m) * Real.sqrt d := by
    have hsd : ((1 - δ (φ m)) • z + δ (φ m) • a₀) - z = δ (φ m) • (a₀ - z) := by module
    calc ‖z' - z‖ ≤ ‖z' - ((1 - δ (φ m)) • z + δ (φ m) • a₀)‖ +
          ‖((1 - δ (φ m)) • z + δ (φ m) • a₀) - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < rad (φ m) + δ (φ m) * ‖a₀ - z‖ := by
          rw [hsd, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ_pos (φ m))]; gcongr
      _ ≤ rad (φ m) + δ (φ m) * Real.sqrt d := by gcongr; exact (hδ_pos (φ m)).le
  have hlp_z : lpNorm p (z' - z) ≤ gap / 5 := (lpNorm_le_card_mul_norm hp (z' - z)).trans
    ((mul_le_mul_of_nonneg_left hz'_norm.le (Nat.cast_nonneg d)).trans hz_le)
  have hdiff_bd : lpNorm p ((cStar - c (φ m)) + (z' - z)) ≤ 2 * gap / 5 :=
    (lpNorm_add_le hp _ _).trans (by rw [lpNorm_sub_comm]; linarith)
  have h1 : lpNorm p (cStar - z) - lpNorm p (c (φ m) - z') ≤ 2 * gap / 5 :=
    (le_abs_self _).trans ((abs_lpNorm_sub_lpNorm_le hp _ _).trans (by
      rw [show (cStar - z) - (c (φ m) - z') = (cStar - c (φ m)) + (z' - z) by abel]
      exact hdiff_bd))
  have h2 : lpNorm p (c (φ m) - eps • v - z') - lpNorm p (cStar - eps • v - z) ≤ 2 * gap / 5 :=
    (le_abs_self _).trans ((abs_lpNorm_sub_lpNorm_le hp _ _).trans (by
      rw [← lpNorm_neg, show -((c (φ m) - eps • v - z') - (cStar - eps • v - z)) =
        (cStar - c (φ m)) + (z' - z) by abel]; exact hdiff_bd))
  have hhalf := mem_limitHalfspace_iff.mp hz'_half eps heps; dsimp only [gap] at h1 h2; linarith

/-- Every finite point set `P` contained in `unitCube d` admits a discrete $\ell_p$-centerpoint
inside `Metric.closedBall 0 (1 + 2 * d)` for all `1 ≤ p` (including `p = ⊤`). -/
theorem exists_mem_closedBall_isDiscreteCenterpoint_of_subset_unitCube {p : ℝ≥0∞} (hp : 1 ≤ p)
    {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d) :
    ∃ c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + 2 * (d : ℝ)),
      IsDiscreteCenterpoint p P c := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, Metric.mem_closedBall_self (by norm_num), fun v hv ↦ ?_⟩
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv; norm_num at hv
  rcases le_or_gt P.card 1 with hcard1 | hcard2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨0, Metric.mem_closedBall_self (by positivity), fun _ _ ↦ by simp⟩
    · obtain ⟨z₀, rfl⟩ := Finset.card_eq_one.mp h1
      have hnorm : ‖z₀‖ ≤ (d : ℝ) := by
        simpa [lpNorm_two_eq_norm, sub_zero] using lpNorm_sub_le_of_mem_unitCube one_le_two
          (hP (Finset.mem_coe.mpr (Finset.mem_singleton_self z₀))) (zero_mem_unitCube d)
      refine ⟨z₀, by rw [Metric.mem_closedBall, dist_zero_right]; linarith, fun v _ ↦ ?_⟩
      have hfilt : @Finset.filter _ (· ∈ limitHalfspace p z₀ v) (Classical.decPred _) {z₀} = {z₀} :=
        Finset.filter_true_of_mem fun z hz ↦
          (Finset.mem_singleton.mp hz) ▸ self_mem_limitHalfspace p z₀ v
      rw [hfilt]; simp only [Finset.card_singleton, Nat.cast_one, one_div]
      exact inv_le_one_of_one_le₀ (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard2
    obtain ⟨q₀, hq₀, hq₀_min⟩ := P.offDiag.exists_min_image (fun q ↦ dist q.1 q.2)
      ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
    let minDist : ℝ := dist q₀.1 q₀.2
    have hmin_pos : 0 < minDist := dist_pos.mpr (Finset.mem_offDiag.mp hq₀).2.2
    let a₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let δ : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 2))
    let rad : ℕ → ℝ := fun n ↦ min (δ n / 2) (minDist / 8)
    have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
    have hδ_lt : ∀ n, δ n < 1 / 2 := fun n ↦ by
      dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity]
    have hrad_pos : ∀ n, 0 < rad n := fun n ↦ lt_min (half_pos (hδ_pos n)) (by positivity)
    let shift : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun n z ↦ (1 - δ n) • z + δ n • a₀
    have hballs_disj : ∀ n, (P : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
        (fun z ↦ Metric.ball (shift n z) (rad n)) := fun n ↦
      balls_shift_pairwiseDisjoint P a₀ (δ n) (rad n) minDist (hδ_lt n)
        (fun z₁ hz₁ z₂ hz₂ hne ↦ hq₀_min (z₁, z₂) (Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hne⟩))
        (min_le_right _ _) hmin_pos
    let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ ⋃ z ∈ P, Metric.ball (shift n z) (rad n)
    have hS_sub : ∀ n, S n ⊆ unitCube d := fun n w hw ↦ by
      simp only [S, Set.mem_iUnion, exists_prop] at hw; obtain ⟨z, hzP, hyB⟩ := hw
      exact ball_shift_subset_unitCube (fun _ ↦ rfl) (hP (Finset.mem_coe.mpr hzP))
        (by linarith [hδ_lt n]) (min_le_left _ _) hyB
    let μ : ℕ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
      fun n ↦ MeasureTheory.volume.restrict (S n)
    have hc_seq : ∀ n, ∃ c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 + 2 * (d : ℝ)),
        IsMassCenterpoint p (μ n) c := fun n ↦
      exists_mem_closedBall_isMassCenterpoint_of_unitCube hp
        (isMassDistribution_volume_restrict_of_lt_top ((measure_mono (hS_sub n)).trans_lt
          (by rw [volume_unitCube]; exact ENNReal.one_lt_top)))
        (by have hem : (unitCube d)ᶜ ∩ S n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
              hw.1 (hS_sub n hw.2)
            dsimp only [μ]; rw [Measure.restrict_apply (measurableSet_unitCube d).compl, hem,
              measure_empty])
    choose c hc_ball hc_center using hc_seq
    obtain ⟨cStar, hcStar_ball, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin d)) (1 + 2 * (d : ℝ))).tendsto_subseq hc_ball
    refine ⟨cStar, hcStar_ball, fun v hv ↦ ?_⟩
    have hδ_tend : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos)
    have hev_all : ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ P, z ∉ limitHalfspace p cStar v →
        Disjoint (Metric.ball (shift (φ m) z) (rad (φ m))) (limitHalfspace p (c (φ m)) v) := by
      let Pout := P.filter (· ∉ limitHalfspace p cStar v)
      have hchoice : ∀ z : Pout, ∃ N : ℕ, ∀ m ≥ N, Disjoint
          (Metric.ball (shift (φ m) z.1) (rad (φ m))) (limitHalfspace p (c (φ m)) v) := fun z ↦
        ball_shift_disjoint_limitHalfspace_of_notMem hp
          (hP (Finset.mem_coe.mpr (Finset.mem_filter.mp z.2).1)) (fun _ ↦ rfl) hφ_mono hφ_lim
          hδ_pos hrad_pos hδ_tend (fun _ ↦ min_le_left _ _) (Finset.mem_filter.mp z.2).2
      choose N hN using hchoice; exact ⟨Finset.univ.sup (fun z : Pout ↦ N z),
        fun m hm z hz hz_not ↦ hN ⟨z, Finset.mem_filter.mpr ⟨hz, hz_not⟩⟩ m
          (le_trans (Finset.le_sup (Finset.mem_univ _)) hm)⟩
    obtain ⟨N, hN⟩ := hev_all; let m := φ N
    let Bvol : ℝ≥0∞ := MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (rad m))
    have hS_meas : ∀ T : Finset (EuclideanSpace ℝ (Fin d)), T ⊆ P →
        MeasureTheory.volume (⋃ z ∈ T, Metric.ball (shift m z) (rad m)) =
          (T.card : ℝ≥0∞) * Bvol := fun T hTP ↦ by
      rw [measure_biUnion_finset (fun z₁ hz₁ z₂ hz₂ hne ↦ hballs_disj m (hTP hz₁) (hTP hz₂) hne)
        (fun _ _ ↦ measurableSet_ball)]
      simp [fun z ↦ Measure.addHaar_ball_center volume (shift m z) (rad m), Bvol]
    let Pin := @Finset.filter _ (· ∈ limitHalfspace p cStar v) (Classical.decPred _) P
    have hsub_in : S m ∩ limitHalfspace p (c m) v ⊆
        ⋃ z ∈ Pin, Metric.ball (shift m z) (rad m) := fun w ⟨hwS, hwH⟩ ↦ by
      simp only [S, Set.mem_iUnion, exists_prop] at hwS; obtain ⟨z, hzP, hyB⟩ := hwS
      refine Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hzP, ?_⟩, hyB⟩⟩
      by_contra hz_not; exact Set.disjoint_left.mp (hN N le_rfl z hzP hz_not) hyB hwH
    have hμ_univ : (μ m).real Set.univ = (P.card : ℝ) * Bvol.toReal := by
      dsimp only [μ]; rw [Measure.real, Measure.restrict_apply_univ,
        show S m = ⋃ z ∈ P, Metric.ball (shift m z) (rad m) from rfl,
        hS_meas P Subset.rfl, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hμ_half_le : (μ m).real (limitHalfspace p (c m) v) ≤ (Pin.card : ℝ) * Bvol.toReal := by
      have hmeas_le : μ m (limitHalfspace p (c m) v) ≤ (Pin.card : ℝ≥0∞) * Bvol := by
        dsimp only [μ]; rw [Measure.restrict_apply (measurableSet_limitHalfspace hp _ _),
          Set.inter_comm]
        exact (measure_mono hsub_in).trans_eq (hS_meas Pin (Finset.filter_subset _ P))
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        measure_ball_lt_top.ne) hmeas_le).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast])
    have hc_m := isMassCenterpoint_iff.mp (hc_center m) v hv; rw [hμ_univ] at hc_m
    have hBvol_pos : 0 < Bvol.toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (hrad_pos m)).ne' measure_ball_lt_top.ne
    exact le_of_mul_le_mul_right ((by ring : (P.card : ℝ) / ((d : ℝ) + 1) * Bvol.toReal =
      1 / ((d : ℝ) + 1) * ((P.card : ℝ) * Bvol.toReal)) ▸ hc_m.trans hμ_half_le) hBvol_pos

/-- Every finite point set `P : Finset (EuclideanSpace ℝ (Fin d))` admits a discrete
$\ell_p$-centerpoint for all `1 ≤ p` (including `p = ⊤`). -/
theorem exists_isDiscreteCenterpoint {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c : EuclideanSpace ℝ (Fin d), IsDiscreteCenterpoint p P c := by
  let R : ℝ := 1 + ∑ z ∈ P, ‖z‖
  have hR_pos : 0 < R := by linarith [Finset.sum_nonneg (s := P) fun z _ ↦ norm_nonneg z]
  let a₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let r : ℝ := 1 / (2 * R); have hr_pos : 0 < r := by positivity
  have hP_sub : ((P.image (fun x ↦ a₀ + r • x) : Finset (EuclideanSpace ℝ (Fin d))) : Set _) ⊆
      unitCube d := by
    intro y hy; simp only [Finset.mem_coe, Finset.mem_image] at hy; obtain ⟨z, hzP, rfl⟩ := hy
    exact affine_closedBall_subset_unitCube hR_pos (by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle := Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hzP; dsimp only [R]; linarith)
  obtain ⟨c', _, hc'⟩ := exists_mem_closedBall_isDiscreteCenterpoint_of_subset_unitCube hp hP_sub
  exact ⟨r⁻¹ • (c' - a₀), isDiscreteCenterpoint_of_image_affine hp a₀ c' hr_pos hc'⟩

end DiscreteCenterpointExistence

end Papers.arxiv_2503_16089
