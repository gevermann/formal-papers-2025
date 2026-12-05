module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.VelocityFlow
public import Papers.arxiv_2501_18026.BoundedWeakLimits

import PaperLib.MeasureTheory.Integral.PeriodicCube
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spatial Divergence and Essential-Supremum Divergence Bounds

Formalizes the spatial divergence $\mathrm{div}\, u$ on $\mathbb{R}^d$ and on the unified spatial
domain $\Omega \in \{\mathbb{R}^d, \mathbb{T}^d\}$, the essential-supremum norms
$\|[\mathrm{div}\, v_s]^+\|_\infty$ and $\|[\mathrm{div}\, v_s]^-\|_\infty$ relative to the domain
Lebesgue measure $\lambda$, almost-everywhere bounds, continuity in time, and almost-everywhere
transfer between $\mathbb{R}^d$ and $\Omega$, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanDomain d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by change |x.ofLp i| ≤ 1 * ‖x‖; rw [one_mul]; exact PiLp.norm_apply_le x i

@[simp]
private theorem coordCLM_apply {d : ℕ} (i : Fin d) (x : EuclideanDomain d) :
    coordCLM i x = x.ofLp i := rfl

private abbrev stdBasis {d : ℕ} (i : Fin d) : EuclideanDomain d :=
  EuclideanSpace.basisFun (Fin d) ℝ i

private theorem norm_stdBasis {d : ℕ} (i : Fin d) : ‖stdBasis i‖ = 1 := by
  simp [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single]

private def stdToMat (d : ℕ) :
    (EuclideanDomain d →L[ℝ] EuclideanDomain d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  { toLinearMap := (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
    cont := ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional }

private theorem stdToMat_apply {d : ℕ} (L : EuclideanDomain d →L[ℝ] EuclideanDomain d)
    (i j : Fin d) : stdToMat d L i j = (L (stdBasis j)).ofLp i := by
  change (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap) i j = _
  rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]; rfl

private theorem stdToMat_trace {d : ℕ} (L : EuclideanDomain d →L[ℝ] EuclideanDomain d) :
    (stdToMat d L).trace = LinearMap.trace ℝ (EuclideanDomain d) L.toLinearMap :=
  (LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    L.toLinearMap).symm

private theorem fderiv_comp_add_const {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (u : EuclideanDomain d → F) (x c : EuclideanDomain d) :
    fderiv ℝ (fun y ↦ u (y + c)) x = fderiv ℝ u (x + c) := by
  by_cases hu : DifferentiableAt ℝ u (x + c)
  · exact (hu.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const c)).fderiv
  · have hnu : ¬DifferentiableAt ℝ (fun y ↦ u (y + c)) x := fun hd ↦ by
      have hd' : DifferentiableAt ℝ (fun y ↦ u (y + c)) ((fun z ↦ z - c) (x + c)) := by
        simpa [add_sub_cancel_right] using hd
      exact hu ((hd'.comp (x + c) (differentiableAt_id.sub_const c)).congr_of_eventuallyEq
        (.of_forall fun z ↦ by simp [sub_add_cancel]))
    rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hnu]

/-- Left upper bound `s ≤ ((max s.toNNReal t.toNNReal + 1 : ℝ≥0) : ℝ)`. -/
theorem le_coe_max_toNNReal_add_one_left (s t : ℝ) :
    s ≤ ((max s.toNNReal t.toNNReal + 1 : ℝ≥0) : ℝ) :=
  (Real.le_coe_toNNReal s).trans
    (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))

/-- Right upper bound `t ≤ ((max s.toNNReal t.toNNReal + 1 : ℝ≥0) : ℝ)`. -/
theorem le_coe_max_toNNReal_add_one_right (s t : ℝ) :
    t ≤ ((max s.toNNReal t.toNNReal + 1 : ℝ≥0) : ℝ) :=
  (Real.le_coe_toNNReal t).trans
    (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)))

/-- Divergence of a vector field $u : \mathbb{R}^d \to \mathbb{R}^d$ at $x$, defined as the trace
of `fderiv ℝ u x`. -/
@[expose] def liftDiv {d : ℕ} (u : EuclideanDomain d → EuclideanDomain d)
    (x : EuclideanDomain d) : ℝ :=
  LinearMap.trace ℝ (EuclideanDomain d) (fderiv ℝ u x).toLinearMap

/-- Definitional equality for `liftDiv`. -/
theorem liftDiv_def {d : ℕ} (u : EuclideanDomain d → EuclideanDomain d) :
    liftDiv u = fun x ↦ LinearMap.trace ℝ (EuclideanDomain d) (fderiv ℝ u x).toLinearMap := rfl

/-- Pointwise evaluation equality for `liftDiv`. -/
theorem liftDiv_apply {d : ℕ} (u : EuclideanDomain d → EuclideanDomain d)
    (x : EuclideanDomain d) :
    liftDiv u x = LinearMap.trace ℝ (EuclideanDomain d) (fderiv ℝ u x).toLinearMap := rfl

/-- Coordinate expansion of `liftDiv u x` along the canonical basis. -/
theorem liftDiv_eq_sum {d : ℕ} (u : EuclideanDomain d → EuclideanDomain d)
    (x : EuclideanDomain d) :
    liftDiv u x = ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.basisFun (Fin d) ℝ i)).ofLp i := by
  rw [liftDiv, ← stdToMat_trace]
  exact Finset.sum_congr rfl fun i _ ↦ stdToMat_apply _ i i

/-- Borel measurability of `liftDiv u`. -/
theorem measurable_liftDiv {d : ℕ} (u : EuclideanDomain d → EuclideanDomain d) :
    Measurable (liftDiv u) := by
  rw [show liftDiv u = fun x ↦ ∑ i : Fin d, coordCLM i (fderiv ℝ u x (stdBasis i)) from
    funext (liftDiv_eq_sum u)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (coordCLM i).continuous.measurable.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanDomain d) (stdBasis i)).continuous.measurable.comp
      (measurable_fderiv (𝕜 := ℝ) (f := u)))

/-- Pointwise bound on `|liftDiv u x|` for a `K`-Lipschitz vector field. -/
theorem abs_liftDiv_le_of_lipschitzWith {d : ℕ} {K : ℝ≥0}
    {u : EuclideanDomain d → EuclideanDomain d} (hu : LipschitzWith K u) (x : EuclideanDomain d) :
    |liftDiv u x| ≤ d * (K : ℝ) := by
  rw [liftDiv_eq_sum]
  calc |∑ i : Fin d, (fderiv ℝ u x (stdBasis i)).ofLp i|
      ≤ ∑ i : Fin d, |(fderiv ℝ u x (stdBasis i)).ofLp i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (K : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have h1 : |(fderiv ℝ u x (stdBasis i)).ofLp i| ≤ ‖fderiv ℝ u x (stdBasis i)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ u x (stdBasis i)) i
        have h2 : ‖fderiv ℝ u x (stdBasis i)‖ ≤ ‖fderiv ℝ u x‖ := by
          simpa [norm_stdBasis] using (fderiv ℝ u x).le_opNorm (stdBasis i)
        exact h1.trans (h2.trans (norm_fderiv_le_of_lipschitz ℝ hu))
    _ = d * (K : ℝ) := by simp

private theorem liftDiv_velocityLift_add {d : ℕ}
    (v : ℝ≥0 → DomainType d .torus → EuclideanDomain d) (s : ℝ) (x : EuclideanDomain d)
    {z : EuclideanDomain d} (hz : z ∈ integerLattice d) :
    liftDiv (velocityLift v s) (x + z) = liftDiv (velocityLift v s) x := by
  have heq : (fun y ↦ velocityLift v s (y + z)) = velocityLift v s :=
    funext fun y ↦ velocityLift_add_of_mem_integerLattice v s y hz
  simp only [liftDiv, ← fderiv_comp_add_const, heq]

/-- Spatial divergence $\mathrm{div}\, v_s(x)$ on $\Omega = \mathrm{DomainType}\ d\ k$. -/
@[expose] def domainDiv {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) (x : DomainType d k) : ℝ :=
  liftDiv (velocityLift v s) (domainLift d k x)

/-- Definitional equality for `domainDiv`. -/
theorem domainDiv_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) :
    domainDiv v s = fun x ↦ liftDiv (velocityLift v s) (domainLift d k x) := rfl

/-- Pointwise evaluation equality for `domainDiv`. -/
theorem domainDiv_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) (x : DomainType d k) :
    domainDiv v s x = liftDiv (velocityLift v s) (domainLift d k x) := rfl

@[simp, grind =]
theorem domainDiv_euclidean {d : ℕ} (v : ℝ≥0 → DomainType d .euclidean → EuclideanDomain d)
    (s : ℝ≥0) (x : DomainType d .euclidean) :
    domainDiv v s x = liftDiv (velocityLift v s) x := rfl

/-- Evaluation of `domainDiv` along the covering map `domainMk`. -/
theorem domainDiv_domainMk {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) (x : EuclideanDomain d) :
    domainDiv v s (domainMk d k x) = liftDiv (velocityLift v s) x := by
  cases k with
  | euclidean => rfl
  | torus =>
    have hadd : domainLift d .torus (FlatTorus.mk x) =
        x + (domainLift d .torus (FlatTorus.mk x) - x) := by abel
    change liftDiv (velocityLift v s) (domainLift d .torus (FlatTorus.mk x)) = _
    rw [hadd]; exact liftDiv_velocityLift_add v s x (domainLift_sub_mem_integerLattice x)

/-- Borel measurability of `domainDiv v s`. -/
theorem measurable_domainDiv {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) : Measurable (domainDiv v s) :=
  (measurable_liftDiv _).comp (measurable_domainLift d k)

/-- Pointwise bound on `|domainDiv v s x|`. -/
theorem abs_domainDiv_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s : ℝ≥0) (x : DomainType d k) : |domainDiv v s x| ≤ d * velocityLipConst v s := by
  have h := abs_liftDiv_le_of_lipschitzWith (lipschitzWith_velocityLift hv s) (domainLift d k x)
  rwa [Real.coe_toNNReal _ (by simpa using velocityLipConst_nonneg v hv s),
    Real.toNNReal_coe] at h

/-- Essential supremum norm $\|[\mathrm{div}\, v_s]^+\|_\infty$ on $\Omega$. -/
@[expose] def velocityDivPosNorm {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) : ℝ :=
  (eLpNorm (fun x ↦ max (domainDiv v s x) 0) ∞ (domainLebesgue d k)).toReal

/-- Definitional equality for `velocityDivPosNorm`. -/
theorem velocityDivPosNorm_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) :
    velocityDivPosNorm v s =
      (eLpNorm (fun x ↦ max (domainDiv v s x) 0) ∞ (domainLebesgue d k)).toReal := rfl

/-- Essential supremum norm $\|[\mathrm{div}\, v_s]^-\|_\infty$ on $\Omega$. -/
@[expose] def velocityDivNegNorm {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) : ℝ :=
  (eLpNorm (fun x ↦ max (-domainDiv v s x) 0) ∞ (domainLebesgue d k)).toReal

/-- Definitional equality for `velocityDivNegNorm`. -/
theorem velocityDivNegNorm_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) :
    velocityDivNegNorm v s =
      (eLpNorm (fun x ↦ max (-domainDiv v s x) 0) ∞ (domainLebesgue d k)).toReal := rfl

/-- Nonnegativity of `velocityDivPosNorm`. -/
theorem velocityDivPosNorm_nonneg {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) :
    0 ≤ velocityDivPosNorm v s := ENNReal.toReal_nonneg

/-- Nonnegativity of `velocityDivNegNorm`. -/
theorem velocityDivNegNorm_nonneg {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (s : ℝ≥0) :
    0 ≤ velocityDivNegNorm v s := ENNReal.toReal_nonneg

private theorem aestronglyMeasurable_divPart {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (sgn : ℝ) (s : ℝ≥0) :
    AEStronglyMeasurable (fun x ↦ max (sgn * domainDiv v s x) 0) (domainLebesgue d k) :=
  ((measurable_const.mul (measurable_domainDiv v s)).max measurable_const).aestronglyMeasurable

private theorem eLpNorm_part_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s : ℝ≥0) (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
    eLpNorm (fun x ↦ max (sgn * domainDiv v s x) 0) (∞ : ℝ≥0∞) (domainLebesgue d k) ≤
      ENNReal.ofReal ((d : ℝ) * velocityLipConst v s) := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_divPart v sgn s)]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ (d : ℝ) * velocityLipConst v s :=
    mul_nonneg (Nat.cast_nonneg d) (velocityLipConst_nonneg v hv s)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by nlinarith [abs_le.mp (abs_domainDiv_le hv s x), abs_le.mp hsgn]) h0

/-- Upper bound `velocityDivPosNorm v s ≤ d * velocityLipConst v s`. -/
theorem velocityDivPosNorm_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s : ℝ≥0) :
    velocityDivPosNorm v s ≤ d * velocityLipConst v s := by
  have h := eLpNorm_part_le hv s 1 (by norm_num); simp only [one_mul] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (velocityLipConst_nonneg v hv s)))

/-- Upper bound `velocityDivNegNorm v s ≤ d * velocityLipConst v s`. -/
theorem velocityDivNegNorm_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s : ℝ≥0) :
    velocityDivNegNorm v s ≤ d * velocityLipConst v s := by
  have h := eLpNorm_part_le hv s (-1) (by norm_num); simp only [neg_one_mul] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (velocityLipConst_nonneg v hv s)))

private theorem isAddFundamentalDomain_torusUnitCube_priv (d : ℕ) :
    IsAddFundamentalDomain (MeasureTheory.zLattice d) (torusUnitCube d) volume := by
  have heq : torusUnitCube d = MeasureTheory.unitCubeIco d := by
    ext x; simp [torusUnitCube_def, MeasureTheory.mem_unitCubeIco_iff]
  rw [heq]; exact MeasureTheory.isAddFundamentalDomain_unitCubeIco d

private theorem zLattice_mem_integerLattice {d : ℕ} (g : MeasureTheory.zLattice d) :
    (g : EuclideanDomain d) ∈ integerLattice d := by
  obtain ⟨k, hk⟩ := MeasureTheory.mem_zLattice_iff.mp g.2
  rw [← hk]; intro i; exact ⟨k i, rfl⟩

/-- Pullback of a `volume`-a.e. predicate along `domainLift d k` holds `domainLebesgue d k`-a.e.
-/
theorem ae_domainLebesgue_of_ae_volume {d : ℕ} {k : DomainKind}
    {P : EuclideanDomain d → Prop} (hP : ∀ᵐ x ∂(volume : Measure (EuclideanDomain d)), P x) :
    ∀ᵐ y ∂domainLebesgue d k, P (domainLift d k y) := by
  cases k with
  | euclidean => exact hP
  | torus =>
    obtain ⟨N, hNP, hNm, hN0⟩ := exists_measurable_superset_of_null hP
    rw [ae_iff, ← le_zero_iff]
    let S : Set (FlatTorus d) := domainLift d .torus ⁻¹' N
    have hm : Measurable (@FlatTorus.mk d) :=
      (lipschitzWith_one_flatTorusMk d).continuous.measurable
    have hmS : MeasurableSet S := hNm.preimage (measurable_domainLift d .torus)
    refine (measure_mono (t := S) fun y hy ↦ hNP hy).trans ?_
    change ((volume.restrict (torusUnitCube d)).map (@FlatTorus.mk d)) S ≤ 0
    rw [Measure.map_apply hm hmS, Measure.restrict_apply (hmS.preimage hm)]
    exact (measure_mono fun x hx ↦ by
      have hmem : domainLift d .torus (FlatTorus.mk x) ∈ N := hx.1
      rwa [domainLift_domainMk_torus_of_mem hx.2] at hmem).trans hN0.le

/-- Pullback of a `domainLebesgue d k`-a.e. predicate along `domainMk d k` holds `volume`-a.e. -/
theorem ae_volume_of_ae_domainLebesgue {d : ℕ} {k : DomainKind}
    {Q : DomainType d k → Prop} (hQ : ∀ᵐ y ∂domainLebesgue d k, Q y) :
    ∀ᵐ x ∂(volume : Measure (EuclideanDomain d)), Q (domainMk d k x) := by
  cases k with
  | euclidean => exact hQ
  | torus =>
    obtain ⟨M, hMQ, hMm, hM0⟩ := exists_measurable_superset_of_null hQ
    let M' : Set (FlatTorus d) := M
    have hmM : MeasurableSet M' := hMm
    rw [ae_iff, ← le_zero_iff]
    refine (measure_mono (t := (@FlatTorus.mk d) ⁻¹' M') fun x hx ↦ hMQ hx).trans ?_
    have hm := (lipschitzWith_one_flatTorusMk d).continuous.measurable
    have hpre0 : (volume : Measure (EuclideanDomain d))
        (((@FlatTorus.mk d) ⁻¹' M') ∩ torusUnitCube d) = 0 := by
      have hM0' : ((volume.restrict (torusUnitCube d)).map (@FlatTorus.mk d)) M' = 0 := hM0
      rwa [Measure.map_apply hm hmM, Measure.restrict_apply (hmM.preimage hm)] at hM0'
    have hinv : ∀ g : MeasureTheory.zLattice d,
        (g +ᵥ ((@FlatTorus.mk d) ⁻¹' M') : Set (EuclideanDomain d)) =
          (@FlatTorus.mk d) ⁻¹' M' := by
      intro g; ext x; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_preimage]
      have hmk : FlatTorus.mk ((-g) +ᵥ x) = FlatTorus.mk x := by
        change FlatTorus.mk (-(g : EuclideanDomain d) + x) = FlatTorus.mk x
        rw [FlatTorus.mk_eq_mk_iff]
        simpa [add_sub_cancel_right] using
          (integerLattice d).neg_mem (zLattice_mem_integerLattice g)
      change FlatTorus.mk ((-g) +ᵥ x) ∈ M' ↔ _; rw [hmk]
    exact ((isAddFundamentalDomain_torusUnitCube_priv d).measure_zero_of_invariant _ hinv hpre0).le

/-- Pointwise a.e. divergence bounds `-‖[div v_s]⁻‖_∞ ≤ div v_s ≤ ‖[div v_s]⁺‖_∞`. -/
theorem ae_domainDiv_bounds {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s : ℝ≥0) :
    ∀ᵐ x ∂domainLebesgue d k,
      -velocityDivNegNorm v s ≤ domainDiv v s x ∧ domainDiv v s x ≤ velocityDivPosNorm v s := by
  have hbound : ∀ (sgn : ℝ), |sgn| ≤ 1 → ∀ᵐ x ∂domainLebesgue d k, sgn * domainDiv v s x ≤
      (eLpNorm (fun y ↦ max (sgn * domainDiv v s y) 0) ∞ (domainLebesgue d k)).toReal := by
    intro sgn hsgn
    filter_upwards [eNorm_ae_le_eLpNormEssSup
      (fun x ↦ max (sgn * domainDiv v s x) 0) (domainLebesgue d k)] with x hx
    have hlt : eLpNorm (fun y ↦ max (sgn * domainDiv v s y) 0) ∞ (domainLebesgue d k) ≠ ⊤ :=
      ((eLpNorm_part_le hv s sgn hsgn).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← eLpNorm_exponent_top (aestronglyMeasurable_divPart v sgn s),
      Real.eNorm_of_nonneg (le_max_right _ _)] at hx
    exact (le_max_left _ _).trans
      ((ENNReal.toReal_mono hlt hx).trans_eq' (ENNReal.toReal_ofReal (le_max_right _ _)))
  filter_upwards [hbound (-1) (by norm_num), hbound 1 (by norm_num)] with x hn hp
  simp only [neg_one_mul, one_mul] at hn hp
  exact ⟨by simpa [velocityDivNegNorm] using neg_le.mp hn,
    by simpa [velocityDivPosNorm] using hp⟩

/-- Lifted a.e. divergence bounds on `EuclideanDomain d`. -/
theorem ae_liftDiv_velocityLift_bounds {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s : ℝ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanDomain d)),
      -velocityDivNegNorm v s.toNNReal ≤ liftDiv (velocityLift v s) x ∧
        liftDiv (velocityLift v s) x ≤ velocityDivPosNorm v s.toNNReal := by
  have heq : velocityLift v s = velocityLift v (s.toNNReal : ℝ) := by
    ext y; simp only [velocityLift_apply, Real.toNNReal_coe]
  filter_upwards [ae_volume_of_ae_domainLebesgue (ae_domainDiv_bounds hv s.toNNReal)] with x hx
  simpa [heq, domainDiv_domainMk, Real.toNNReal_coe] using hx

private theorem abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_sub_le_iff]; constructor
  · rcases le_total a 0 with ha | ha <;> linarith [max_eq_right ha, max_eq_left ha,
      le_max_right b 0, le_max_left b 0, abs_nonneg (a - b), le_abs_self (a - b)]
  · rcases le_total b 0 with hb | hb <;> linarith [max_eq_right hb, max_eq_left hb,
      le_max_right a 0, le_max_left a 0, abs_nonneg (a - b), neg_le_abs (a - b)]

private theorem div_norm_continuous_aux {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (sgn : ℝ)
    (hsgn : |sgn| ≤ 1) :
    Continuous fun t : ℝ≥0 ↦
      (eLpNorm (fun x ↦ max (sgn * domainDiv v t x) 0) ∞ (domainLebesgue d k)).toReal := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hV⟩ := Metric.continuousAt_iff.mp (continuous_velocityToBL v hv).continuousAt
    (ε / ((d : ℝ) + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  let u_diff := velocityLift v t - velocityLift v t₀
  have hu_lip : LipschitzWith ‖velocityToBL v hv t - velocityToBL v hv t₀‖₊ u_diff :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hbl := (velocityToBL v hv t - velocityToBL v hv t₀).dist_apply_le_lipConst_mul_dist
        (domainMk d k x) (domainMk d k y)
      have hmk : dist (domainMk d k x) (domainMk d k y) ≤ dist x y := by
        simpa using (lipschitzWith_one_domainMk d k).dist_le_mul x y
      simpa [u_diff, BoundedLipschitzMap.sub_apply, velocityLift_apply, Real.toNNReal_coe] using
        (hbl.trans (mul_le_mul_of_nonneg_left hmk (BoundedLipschitzMap.lipConst_nonneg _))).trans
          (mul_le_mul_of_nonneg_right
            (velocityToBL v hv t - velocityToBL v hv t₀).lipConst_le_norm dist_nonneg)
  have hdom_ae : ∀ᵐ y ∂domainLebesgue d k,
      |max (sgn * domainDiv v t y) 0 - max (sgn * domainDiv v t₀ y) 0| ≤
        d * ‖velocityToBL v hv t - velocityToBL v hv t₀‖ := by
    have hdiff := ae_domainLebesgue_of_ae_volume (k := k)
      ((lipschitzWith_velocityLift hv t).ae_differentiableAt.and
        (lipschitzWith_velocityLift hv t₀).ae_differentiableAt)
    refine hdiff.mono fun y ⟨hdt, hdt₀⟩ ↦ ?_
    have hf : (fderiv ℝ (velocityLift v t) (domainLift d k y)).toLinearMap -
        (fderiv ℝ (velocityLift v t₀) (domainLift d k y)).toLinearMap =
        (fderiv ℝ u_diff (domainLift d k y)).toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap (hdt.hasFDerivAt.sub hdt₀.hasFDerivAt).fderiv.symm
    refine (abs_max_zero_sub_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hsgn).trans ?_
    simpa [domainDiv, Real.toNNReal_coe, liftDiv, ← map_sub, hf] using
      abs_liftDiv_le_of_lipschitzWith hu_lip (domainLift d k y)
  have htri : ∀ a b : ℝ≥0,
      (∀ᵐ y ∂domainLebesgue d k,
        |max (sgn * domainDiv v a y) 0 - max (sgn * domainDiv v b y) 0| ≤
          d * ‖velocityToBL v hv t - velocityToBL v hv t₀‖) →
      (eLpNorm (fun y ↦ max (sgn * domainDiv v a y) 0) ∞ (domainLebesgue d k)).toReal ≤
        (eLpNorm (fun y ↦ max (sgn * domainDiv v b y) 0) ∞ (domainLebesgue d k)).toReal +
          (d : ℝ) * ‖velocityToBL v hv t - velocityToBL v hv t₀‖ := fun a b hab ↦ by
    let F : DomainType d k → ℝ := fun y ↦ max (sgn * domainDiv v b y) 0
    let G : DomainType d k → ℝ := fun y ↦ max (sgn * domainDiv v a y) 0 -
      max (sgn * domainDiv v b y) 0
    have hadd := eLpNorm_add_le (f := F) (g := G) (μ := domainLebesgue d k)
      (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
    rw [show F + G = fun y ↦ max (sgn * domainDiv v a y) 0 from by ext y; simp [F, G]] at hadd
    have hGm : AEStronglyMeasurable G (domainLebesgue d k) :=
      (aestronglyMeasurable_divPart v sgn a).sub (aestronglyMeasurable_divPart v sgn b)
    have hG_bound : eLpNorm G ∞ (domainLebesgue d k) ≤
        ENNReal.ofReal ((d : ℝ) * ‖velocityToBL v hv t - velocityToBL v hv t₀‖) := by
      rw [eLpNorm_exponent_top hGm]
      exact eLpNormEssSup_le_of_ae_bound
        (hab.mono fun y hy ↦ by simpa [G, Real.norm_eq_abs] using hy)
    have hF_ne : eLpNorm F ∞ (domainLebesgue d k) ≠ ⊤ :=
      ((eLpNorm_part_le hv b sgn hsgn).trans_lt ENNReal.ofReal_lt_top).ne
    have hG_ne : eLpNorm G ∞ (domainLebesgue d k) ≠ ⊤ :=
      (hG_bound.trans_lt ENNReal.ofReal_lt_top).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF_ne, hG_ne⟩) hadd).trans
      ((ENNReal.toReal_add hF_ne hG_ne).symm ▸ add_le_add le_rfl
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_bound).trans_eq
          (ENNReal.toReal_ofReal (by positivity))))
  have h1 := htri t t₀ hdom_ae
  have h2 := htri t₀ t (hdom_ae.mono fun y hy ↦ by rwa [abs_sub_comm])
  have hV_lt : ‖velocityToBL v hv t - velocityToBL v hv t₀‖ < ε / ((d : ℝ) + 1) := by
    simpa [dist_eq_norm] using hV ht
  have hdist : dist
      (eLpNorm (fun x ↦ max (sgn * domainDiv v t x) 0) ∞ (domainLebesgue d k)).toReal
      (eLpNorm (fun x ↦ max (sgn * domainDiv v t₀ x) 0) ∞ (domainLebesgue d k)).toReal ≤
      (d : ℝ) * ‖velocityToBL v hv t - velocityToBL v hv t₀‖ :=
    Real.dist_eq _ _ ▸ abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine hdist.trans_lt ((mul_le_mul_of_nonneg_left hV_lt.le (Nat.cast_nonneg d)).trans_lt ?_)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Continuity of `velocityDivPosNorm v`. -/
theorem continuous_velocityDivPosNorm {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) :
    Continuous (velocityDivPosNorm v) := by
  rw [show velocityDivPosNorm v = fun t ↦ (eLpNorm (fun x ↦ max (1 * domainDiv v t x) 0)
    (∞ : ℝ≥0∞) (domainLebesgue d k)).toReal by ext t; simp [velocityDivPosNorm]]
  exact div_norm_continuous_aux hv 1 (by norm_num)

/-- Continuity of `velocityDivNegNorm v`. -/
theorem continuous_velocityDivNegNorm {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) :
    Continuous (velocityDivNegNorm v) := by
  rw [show velocityDivNegNorm v = fun t ↦ (eLpNorm (fun x ↦ max ((-1) * domainDiv v t x) 0)
    (∞ : ℝ≥0∞) (domainLebesgue d k)).toReal by ext t; simp [velocityDivNegNorm]]
  exact div_norm_continuous_aux hv (-1) (by norm_num)

end Papers.arxiv_2501_18026

end
