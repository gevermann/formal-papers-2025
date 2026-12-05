module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.RaimiPartition
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2512_08676.CirclePolar
public import Papers.arxiv_2512_08676.CylinderMeasure

import PaperLib.MeasureTheory.Group.CircleRaimi
import Papers.arxiv_2512_08676.CircleBundle
import Papers.arxiv_2512_08676.CircleDisintegration
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Raimi's Theorem on Cylindrical Surfaces $\mathcal{C}_{R,\Omega}$

This module builds on `Papers.arxiv_2512_08676.CylinderMeasure` to formalize the equivariant
trivialization, product disintegration, and Raimi partition theorem for cylindrical surfaces
\[
  \mathcal{C}_{R,\Omega} = \{(x_1, x_2, x'', x_n) \in \mathbb{R}^2 \times \mathbb{R}^{n-2} :
    x_1^2 + x_2^2 = R^2,\ (x'', x_n) \in \Omega\}
\]
($n \ge 3$, $R > 0$, $\Omega \subset \mathbb{R}^{n-2}$ bounded Borel of positive Lebesgue measure)
equipped with their normalized $(n - 1)$-dimensional Euclidean Hausdorff surface measure
$\mu_{R,\Omega}$ and the planar circle rotation action `cylinderRotation`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_08676.cylinderTrivialization`,
  `Papers.arxiv_2512_08676.coe_cylinderTrivialization`,
  `Papers.arxiv_2512_08676.coe_cylinderTrivialization_add`: equivariant bimeasurable
  trivialization $\Phi : C \times \Omega \simeqₜ \mathcal{C}_{R,\Omega} \setminus \varnothing$.
- `Papers.arxiv_2512_08676.cylinderProjection`,
  `Papers.arxiv_2512_08676.measurable_cylinderProjection`,
  `Papers.arxiv_2512_08676.cylinderBaseMeasure`,
  `Papers.arxiv_2512_08676.cylinderBaseMeasure_def`,
  `Papers.arxiv_2512_08676.integral_cylinder_eq_disintegration`: projection onto $\Omega$,
  pushforward base measure $\nu$, and product disintegration of $\mu_{R,\Omega}$.
- `Papers.arxiv_2512_08676.cylinder_raimi`: existence of Raimi `r`-partitions (`1 ≤ r`) on
  $\mathcal{C}_{R,\Omega}$ under planar circle rotations, together
  with the $\mathbb{R}^3$ cylinder witness
  `Papers.arxiv_2512_08676.cylinder_fin_three_raimi_two`.
- `Papers.arxiv_2512_08676.not_pos_euclideanHausdorffMeasure_cylindricalSurface_singleton`:
  counterexample on the nonempty bounded Borel singleton
  $\Omega = \{0\} \subset \mathbb{R}^{n-2}$, where
  $\mu_{\mathrm{HE}}^{n-1}(\mathcal{C}_{R,\{0\}}) = 0$, no rescaling of $(n - 1)$-dimensional
  Hausdorff measure normalizes $\mathcal{C}_{R,\{0\}}$ to a probability measure, and
  `cylinderSurfaceMeasure hn R {0}` is the zero measure.

## Source correspondence

- `\label{thm:cylinder-Raimi}`, `\label{eq:cyl-disintegration}`
  (`Raimi_s_theorem__1_.tex`, Sections 1 and 5): cylindrical
  surfaces $\mathcal{C}_{R,\Omega}$, equivariant trivialization over $\Omega$, product
  disintegration, and existence of Raimi partitions.

## Formalization Notes

- **Statement discrepancy 2 (positive base measure in `\label{thm:cylinder-Raimi}`)**: the paper
  assumes only that $\Omega \subset \mathbb{R}^{n-2}$ is a bounded Borel set, without requiring
  $\mathrm{vol}_{n-2}(\Omega) > 0$. Even for nonempty bounded Borel sets such as the singleton
  $\Omega = \{0\} \subset \mathbb{R}^{n-2}$, the surface $\mathcal{C}_{R,\{0\}}$ is a
  $1$-dimensional circle of radius $R$ in $\mathbb{R}^n$ ($n \ge 3$), whose $(n - 1)$-dimensional
  Hausdorff measure vanishes
  (`Papers.arxiv_2512_08676.not_pos_euclideanHausdorffMeasure_cylindricalSurface_singleton`).
  Consequently, no normalized $(n - 1)$-dimensional surface probability measure exists on
  $\mathcal{C}_{R,\{0\}}$, and `Papers.arxiv_2512_08676.cylinder_raimi` adds the hypothesis
  `0 < volume Ω`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08676

open MeasureTheory Metric Set PaperLib.MeasureTheory
open scoped ENNReal NNReal Real

/-! ### Trivialization, Product Disintegration, and Cylinder Raimi Theorem -/

section CylinderRaimi

private def cylinderTrivTo {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) (p : AddCircle (1 : ℝ) × Ω) :
    {x : cylindricalSurface hn R Ω // x ∉ (∅ : Set (cylindricalSurface hn R Ω))} :=
  let z := cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) (p.1, ⟨R, hR⟩, p.2)
  have hz_mem : (z : EuclideanSpace ℝ (Fin n)) ∈ cylindricalSurface hn R Ω := by
    rw [mem_cylindricalSurface_iff, norm_planeFirstTwo_cylindricalPolarHomeomorph,
      planeTail_cylindricalPolarHomeomorph]
    exact ⟨rfl, p.2.2⟩
  ⟨⟨z, hz_mem⟩, Set.notMem_empty _⟩

private def cylinderTrivInv {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2))))
    (u : {x : cylindricalSurface hn R Ω // x ∉ (∅ : Set (cylindricalSurface hn R Ω))}) :
    AddCircle (1 : ℝ) × Ω :=
  have hu := (mem_cylindricalSurface_iff hn).mp u.1.2
  have hft_ne :
      planeFirstTwo (Nat.le_of_succ_le hn) (u.1 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro hzero
    have hR0 : R = 0 := by
      simpa [hzero] using hu.1.symm
    exact hR.ne' hR0
  let q := (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm ⟨u.1, hft_ne⟩
  have hq_tail : q.2.2 ∈ Ω := by
    have heq :
        q.2.2 = planeTail (Nat.le_of_succ_le hn) (u.1 : EuclideanSpace ℝ (Fin n)) :=
      cylindricalPolarHomeomorph_symm_snd_snd (Nat.le_of_succ_le hn) ⟨u.1, hft_ne⟩
    rw [heq]
    exact hu.2
  (q.1, ⟨q.2.2, hq_tail⟩)

/-- Canonical equivariant homeomorphism
$\Phi : C \times \Omega \simeqₜ \mathcal{C}_{R,\Omega} \setminus \varnothing$. -/
def cylinderTrivialization {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) :
    AddCircle (1 : ℝ) × Ω ≃ₜ
      {x : cylindricalSurface hn R Ω // x ∉ (∅ : Set (cylindricalSurface hn R Ω))} where
  toFun := cylinderTrivTo hn hR Ω
  invFun := cylinderTrivInv hn hR Ω
  left_inv p := by
    rcases p with ⟨θ, ⟨y, hy⟩⟩
    dsimp only [cylinderTrivInv, cylinderTrivTo]
    set z := cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) (θ, ⟨R, hR⟩, y)
    have hz_eq :
        (⟨(z : EuclideanSpace ℝ (Fin n)), z.2⟩ :
            {x : EuclideanSpace ℝ (Fin n) //
              planeFirstTwo (Nat.le_of_succ_le hn) x ≠ 0}) = z :=
      Subtype.ext rfl
    have hid :=
      (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm_apply_apply
        (θ, ⟨R, hR⟩, y)
    apply Prod.ext
    · exact (congrArg (fun u ↦ ((cylindricalPolarHomeomorph
        (Nat.le_of_succ_le hn)).symm u).1) hz_eq).trans (congrArg Prod.fst hid)
    · apply Subtype.ext
      exact (congrArg (fun u ↦ ((cylindricalPolarHomeomorph
        (Nat.le_of_succ_le hn)).symm u).2.2) hz_eq).trans (congrArg (fun q ↦ q.2.2) hid)
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [cylinderTrivTo, cylinderTrivInv]
    have hu := (mem_cylindricalSurface_iff hn).mp u.1.2
    have hft_ne :
        planeFirstTwo (Nat.le_of_succ_le hn) (u.1 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      intro hzero
      have hR0 : R = 0 := by
        simpa [hzero] using hu.1.symm
      exact hR.ne' hR0
    set q := (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm ⟨u.1, hft_ne⟩
    have hqx :
        (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) q :
          EuclideanSpace ℝ (Fin n)) = (u.1 : EuclideanSpace ℝ (Fin n)) :=
      congrArg Subtype.val
        ((cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).apply_symm_apply ⟨u.1, hft_ne⟩)
    have hρ : (q.2.1 : ℝ) = R := by
      simpa [q] using hu.1
    have hq_eq : (q.1, (⟨R, hR⟩ : Set.Ioi (0 : ℝ)), q.2.2) = q :=
      Prod.ext rfl (Prod.ext (Subtype.ext hρ.symm) rfl)
    rw [hq_eq, hqx]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hc_arg :
        Continuous fun p : AddCircle (1 : ℝ) × Ω ↦
          (p.1, (⟨R, hR⟩ : Set.Ioi (0 : ℝ)), (p.2 : EuclideanSpace ℝ (Fin (n - 2)))) :=
      continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
    exact continuous_subtype_val.comp
      ((cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).continuous.comp hc_arg)
  continuous_invFun := by
    have hc_pol :
        Continuous fun u :
            {x : cylindricalSurface hn R Ω // x ∉ (∅ : Set (cylindricalSurface hn R Ω))} ↦
          (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm
            ⟨(u.1 : EuclideanSpace ℝ (Fin n)), fun hzero ↦
              hR.ne' (by
                simpa [hzero] using ((mem_cylindricalSurface_iff hn).mp u.1.2).1.symm)⟩ :=
      (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    exact (continuous_fst.comp hc_pol).prodMk
      (Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp hc_pol)) _)

/-- Ambient Euclidean coordinates of `cylinderTrivialization hn hR Ω (θ, y)`. -/
@[simp, grind =]
theorem coe_cylinderTrivialization {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) (p : AddCircle (1 : ℝ) × Ω) :
    ((cylinderTrivialization hn hR Ω p : cylindricalSurface hn R Ω) :
        EuclideanSpace ℝ (Fin n)) =
      (splitTwoEquiv (Nat.le_of_succ_le hn)).symm
        (WithLp.toLp 2
          (R • (addCircleHomeomorphSphereTwo p.1 : EuclideanSpace ℝ (Fin 2)),
            (p.2 : EuclideanSpace ℝ (Fin (n - 2))))) := by
  change (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) _ :
    EuclideanSpace ℝ (Fin n)) = _
  rw [coe_cylindricalPolarHomeomorph]

/-- Equivariance of `cylinderTrivialization`: shifting the angle by `α` applies
`cylinderRotation hn R Ω α`. -/
@[simp, grind =]
theorem coe_cylinderTrivialization_add {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) (θ α : AddCircle (1 : ℝ)) (y : Ω) :
    (cylinderTrivialization hn hR Ω (θ + α, y) : cylindricalSurface hn R Ω) =
      cylinderRotation hn R Ω α (cylinderTrivialization hn hR Ω (θ, y)) := by
  apply Subtype.ext
  rw [coe_cylinderTrivialization, coe_cylinderRotation, coe_cylinderTrivialization]
  dsimp only
  rw [planeRotation_splitTwoEquiv_symm, add_comm θ α,
    coe_addCircleHomeomorphSphereTwo_add, LinearIsometryEquiv.map_smul]

/-- Continuous projection $\pi : \mathcal{C}_{R,\Omega} \setminus \varnothing \to \Omega$
extracting $(x'', x_n)$. -/
def cylinderProjection {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2))))
    (u : {x : cylindricalSurface hn R Ω // x ∉ (∅ : Set (cylindricalSurface hn R Ω))}) : Ω :=
  ((cylinderTrivialization hn hR Ω).symm u).2

/-- Measurability of `cylinderProjection hn hR Ω`. -/
@[fun_prop]
theorem measurable_cylinderProjection {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) :
    Measurable (cylinderProjection hn hR Ω) :=
  (continuous_snd.comp (cylinderTrivialization hn hR Ω).symm.continuous).measurable

/-- Pushforward base measure $\nu$ on $\Omega$ induced
from $\mu_{R,\Omega}$ by `cylinderProjection hn hR Ω`. -/
def cylinderBaseMeasure {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) : Measure Ω :=
  ((cylinderSurfaceMeasure hn R Ω).comap Subtype.val).map (cylinderProjection hn hR Ω)

/-- Definitional characterization of `cylinderBaseMeasure`. -/
theorem cylinderBaseMeasure_def {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) :
    cylinderBaseMeasure hn hR Ω =
      ((cylinderSurfaceMeasure hn R Ω).comap Subtype.val).map (cylinderProjection hn hR Ω) := by
  rfl

/-- Product disintegration of the normalized surface measure $\mu_{R,\Omega}$ along
`cylinderTrivialization hn hR Ω`. -/
theorem integral_cylinder_eq_disintegration {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_pos : 0 < volume Ω) :
    IsProbabilityMeasure (cylinderBaseMeasure hn hR Ω) ∧
      ∀ f : cylindricalSurface hn R Ω → ℝ, Measurable f →
        (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        ∫ x, f x ∂(cylinderSurfaceMeasure hn R Ω) =
          ∫ θ, ∫ y, f (cylinderTrivialization hn hR Ω (θ, y))
            ∂(cylinderBaseMeasure hn hR Ω)
            ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (cylinderSurfaceMeasure hn R Ω) :=
    isProbabilityMeasure_cylinderSurfaceMeasure hn hR hΩ_meas hΩ_bdd hΩ_pos
  have hcomp :
      Prod.snd ∘ ((cylinderTrivialization hn hR Ω).toMeasurableEquiv.symm) =
        cylinderProjection hn hR Ω :=
    rfl
  simpa only [cylinderBaseMeasure_def, ← hcomp, Homeomorph.toMeasurableEquiv_coe] using
    integral_eq_haarAddCircle_prod_of_equivariant
      (cylinderSurfaceMeasure hn R Ω)
      (fun θ x ↦ cylinderRotation hn R Ω θ x) (measurePreserving_cylinderRotation hn R hΩ_meas)
      MeasurableSet.empty (measure_empty (μ := cylinderSurfaceMeasure hn R Ω))
      (cylinderTrivialization hn hR Ω).toMeasurableEquiv
      (coe_cylinderTrivialization_add hn hR Ω)

/-- **Cylindrical Surface Raimi Theorem**: for every `n ≥ 3`,
`R > 0`, bounded Borel set `Ω ⊂ ℝ^{n-2}` with `0 < volume Ω`, and `r ≥ 1`, the cylindrical
surface $\mathcal{C}_{R,\Omega}$ equipped with its normalized surface measure $\mu_{R,\Omega}$
admits a Raimi `r`-partition with respect to planar rotation `cylinderRotation`. -/
theorem cylinder_raimi {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_pos : 0 < volume Ω)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ E : Fin r → Set (cylindricalSurface hn R Ω),
      IsRaimiPartition (cylinderSurfaceMeasure hn R Ω)
        (fun θ x ↦ cylinderRotation hn R Ω θ x) E := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨hprob_ν, h_disint⟩ :=
    integral_cylinder_eq_disintegration hn hR hΩ_meas hΩ_bdd hΩ_pos
  have : IsProbabilityMeasure (cylinderBaseMeasure hn hR Ω) := hprob_ν
  exact ⟨circleBundleLiftPartition (∅ : Set (cylindricalSurface hn R Ω))
      (cylinderTrivialization hn hR Ω).toMeasurableEquiv (circleRaimiSet 1 r),
    general_circle_bundle_raimi
      (cylinderSurfaceMeasure hn R Ω)
      (cylinderBaseMeasure hn hR Ω)
      (fun θ x ↦ cylinderRotation hn R Ω θ x)
      (cylinderRotation_zero hn R Ω)
      (cylinderRotation_add hn R Ω)
      (measurable_cylinderRotation hn R Ω)
      MeasurableSet.empty
      (cylinderTrivialization hn hR Ω).toMeasurableEquiv
      (coe_cylinderTrivialization_add hn hR Ω)
      h_disint
      (isRaimiPartition_circleRaimiSet (T := 1) hr)⟩

/-- Intended-domain witness on the unit-radius cylinder in $\mathbb{R}^3$ over the unit interval
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1`: there exists a Raimi `2`-partition under
planar circle rotation. -/
theorem cylinder_fin_three_raimi_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    ∃ E : Fin 2 → Set (cylindricalSurface (by decide : 3 ≤ 3) 1 Ω),
      IsRaimiPartition (cylinderSurfaceMeasure (by decide : 3 ≤ 3) 1 Ω)
        (fun θ x ↦ cylinderRotation (by decide : 3 ≤ 3) 1 Ω θ x) E := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hΩ_meas : MeasurableSet Ω := isClosed_closedBall.measurableSet
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_closedBall
  have hΩ_pos : 0 < volume Ω :=
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) one_pos).trans_le
      (measure_mono ball_subset_closedBall)
  exact cylinder_raimi (by decide : 3 ≤ 3) one_pos hΩ_meas hΩ_bdd hΩ_pos (by decide : 1 ≤ 2)

/-- Counterexample for `\label{thm:cylinder-Raimi}` without `0 < volume Ω`: for any `n ≥ 3` and
`R > 0`, the nonempty bounded Borel singleton `Ω = {0} ⊂ ℝ^{n-2}` produces a $1$-dimensional
circle $\mathcal{C}_{R,\{0\}} \subset \mathbb{R}^n$ whose $(n - 1)$-dimensional Hausdorff
measure is zero, so no rescaling of $(n - 1)$-dimensional Hausdorff measure can normalize
$\mathcal{C}_{R,\{0\}}$ to a probability measure, and `cylinderSurfaceMeasure hn R {0}` is the
zero measure (violating `IsRaimiPartition`). -/
theorem not_pos_euclideanHausdorffMeasure_cylindricalSurface_singleton {n : ℕ} (hn : 3 ≤ n)
    {R : ℝ} (hR : 0 < R) :
    let Ω : Set (EuclideanSpace ℝ (Fin (n - 2))) := {0}
    Ω.Nonempty ∧ MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      μHE[n - 1] (cylindricalSurface hn R Ω) = 0 ∧
      cylinderSurfaceMeasure hn R Ω = 0 ∧
      ¬ IsProbabilityMeasure (cylinderSurfaceMeasure hn R Ω) ∧
      (∀ c : ℝ≥0∞, ¬ IsProbabilityMeasure
        (c • ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val :
          Measure (cylindricalSurface hn R Ω)))) ∧
      ∀ E : Fin 2 → Set (cylindricalSurface hn R Ω),
        ¬ IsRaimiPartition (cylinderSurfaceMeasure hn R Ω)
          (fun θ x ↦ cylinderRotation hn R Ω θ x) E := by
  let Ω : Set (EuclideanSpace ℝ (Fin (n - 2))) := {0}
  let emb : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n) := fun u ↦
    (splitTwoEquiv (Nat.le_of_succ_le hn)).symm (WithLp.toLp 2 (u, 0))
  have hemb_iso : Isometry emb := by
    intro u₁ u₂
    dsimp only [emb]
    rw [(splitTwoEquiv (Nat.le_of_succ_le hn)).symm.isometry.edist_eq]
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [WithLp.prod_edist_eq_add h2]
    change (edist u₁ u₂ ^ (2 : ℝ≥0∞).toReal +
        edist (0 : EuclideanSpace ℝ (Fin (n - 2))) 0 ^ (2 : ℝ≥0∞).toReal) ^
          (1 / (2 : ℝ≥0∞).toReal) = edist u₁ u₂
    simp only [edist_self, ENNReal.toReal_ofNat,
      ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2 by norm_num), add_zero]
    rw [← ENNReal.rpow_mul]
    norm_num
  have himg_eq :
      cylindricalSurface hn R Ω = emb '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
    ext x
    simp only [mem_cylindricalSurface_iff, Ω, mem_singleton_iff, mem_image,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨hR_eq, htail⟩
      refine ⟨planeFirstTwo (Nat.le_of_succ_le hn) x, hR_eq, ?_⟩
      apply (splitTwoEquiv (Nat.le_of_succ_le hn)).injective
      dsimp only [emb]
      rw [(splitTwoEquiv (Nat.le_of_succ_le hn)).apply_symm_apply]
      apply WithLp.ofLp_injective 2
      ext <;> simp [htail]
    · rintro ⟨u, hu, rfl⟩
      dsimp only [emb]
      rw [planeFirstTwo_splitTwoEquiv_symm, planeTail_splitTwoEquiv_symm]
      exact ⟨hu, rfl⟩
  have hfin : μHE[1] (cylindricalSurface hn R Ω) ≠ ⊤ := by
    rw [himg_eq, hemb_iso.euclideanHausdorffMeasure_image]
    have hs := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin 2)) hR
    rw [finrank_euclideanSpace_fin] at hs
    rw [hs]
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne
  have hzero : μHE[n - 1] (cylindricalSurface hn R Ω) = 0 :=
    (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : 1 < n - 1)
      (cylindricalSurface hn R Ω)).resolve_right hfin
  have hsub_zero (s : Set (cylindricalSurface hn R Ω)) :
      ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val) s = 0 := by
    rw [(MeasurableEmbedding.subtype_coe
      (measurableSet_cylindricalSurface hn R (measurableSet_singleton 0))).comap_apply]
    exact measure_mono_null (Subtype.coe_image_subset (cylindricalSurface hn R Ω) s) hzero
  have hmeas_zero : cylinderSurfaceMeasure hn R Ω = 0 := by
    rw [cylinderSurfaceMeasure_def, hzero, ENNReal.inv_zero]
    ext s _
    simp only [_root_.smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply,
      hsub_zero s, mul_zero]
  refine ⟨singleton_nonempty 0, measurableSet_singleton 0, Bornology.isBounded_singleton, hzero,
    hmeas_zero, fun hprob ↦ ?_, fun c hprob ↦ ?_, fun E ↦ ?_⟩
  · have h1 := hprob.measure_univ
    rw [hmeas_zero] at h1
    simp only [FunLike.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  · have h1 := hprob.measure_univ
    rw [_root_.smul_apply, smul_eq_mul, hsub_zero Set.univ, mul_zero] at h1
    exact zero_ne_one h1
  · exact not_isRaimiPartition_of_measure_zero (i₀ := 0) (by rw [hmeas_zero]; rfl)

end CylinderRaimi

end Papers.arxiv_2512_08676

end
