module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19023.Defs
public import Papers.arxiv_2507_19023.RegionalCounterexample
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Higher-Dimensional Cylinder Geometry, Mollified Kernel, and Compact Heat Semigroup

Formalizes Step 1 of Appendix B and the generic compact
nonlocal heat semigroup infrastructure for Andrews and Chen, *Modulus of continuity for solutions
of non-local heat equations* (`arXiv:2507.19023v5`), used in
`Papers.arxiv_2507_19023.RegionalNdCounterexample` to refute `NonlocalRegionalModulusConjecture n`
for every dimension `n + 1 ≥ 2` (`1 ≤ n`) strictly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_19023.thinCylinder`: thin convex cylinder
  `Ω_ε = [-√(1 - ε²), √(1 - ε²)] × closedBall 0 ε` of diameter `2` in `ℝ^{n+1}`.
* `Papers.arxiv_2507_19023.boxKernelNd`, `Papers.arxiv_2507_19023.sliceVolume`,
  `Papers.arxiv_2507_19023.normSliceBoxKernel`,
  `Papers.arxiv_2507_19023.tendsto_normSliceBoxKernel_L1`:
  higher-dimensional reference box kernel `ρ_0`, transverse slice volume `c_ε`, normalized slice
  kernel `k_ε`, and its `L¹` convergence to `χ_{[-1/2, 1/2]}`.
* `Papers.arxiv_2507_19023.mollifierNd`, `Papers.arxiv_2507_19023.smoothKernelNd`,
  `Papers.arxiv_2507_19023.tendsto_smoothKernelNd_L1`: smooth radial non-increasing mollifier
  `γ_η`, smooth radial non-increasing kernel `ρ_η = ρ_0 * γ_η`, and `L¹` convergence `ρ_η → ρ_0`.
* `Papers.arxiv_2507_19023.nonlocalCompactCLM`,
  `Papers.arxiv_2507_19023.norm_exp_nonlocalCompactCLM_le`,
  `Papers.arxiv_2507_19023.hasDerivAt_exp_nonlocalCompactCLM`: continuous nonlocal operator and
  contractive exponential semigroup on `C(K, ℝ)` for compact domains `K`.

## Source correspondence

* `main.tex`:
  Appendix B, Step 1 (`\label{app:higher_dimensional_defect}`, lines 3395–3549).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

section CylinderAndSlice

private abbrev EN (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev E'N (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Prepend a longitudinal coordinate `q` to a transverse vector `p ∈ ℝⁿ`. -/
@[expose] def consE {n : ℕ} (q : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) q fun i ↦ p i)

/-- Project out the transverse coordinates `(x 1, ..., x n)` of `x ∈ ℝ^{n+1}`. -/
@[expose] def tailE {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x i.succ)

/-- The `0`-th coordinate of `consE q p` equals `q`. -/
@[simp]
theorem consE_zero {n : ℕ} (q : ℝ) (p : EuclideanSpace ℝ (Fin n)) : consE q p 0 = q := rfl

/-- The transverse projection of `consE q p` equals `p`. -/
@[simp]
theorem tailE_consE {n : ℕ} (q : ℝ) (p : EuclideanSpace ℝ (Fin n)) : tailE (consE q p) = p := by
  ext i; rfl

private def tailCLM (n : ℕ) : EN n →L[ℝ] E'N n :=
  LinearMap.mkContinuous
    { toFun := tailE, map_add' := fun _ _ ↦ by ext i; rfl, map_smul' := fun _ _ ↦ by ext i; rfl }
    1 fun x ↦ by
      change ‖tailE x‖ ≤ 1 * ‖x‖
      have hsq : ‖tailE x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, tailE]
        exact le_add_of_nonneg_left (sq_nonneg _)
      nlinarith [norm_nonneg (tailE x), norm_nonneg x]

private def consCLM (n : ℕ) : ℝ × E'N n →L[ℝ] EN n :=
  LinearMap.mkContinuous
    { toFun := fun qp ↦ consE qp.1 qp.2
      map_add' := fun _ _ ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      map_smul' := fun _ _ ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    2 fun qp ↦ by
      change ‖consE qp.1 qp.2‖ ≤ 2 * ‖qp‖
      have hsq : ‖consE qp.1 qp.2‖ ^ 2 = qp.1 ^ 2 + ‖qp.2‖ ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, consE]
      have h1 : |qp.1| ≤ ‖qp‖ := le_max_left _ _
      have h2 : ‖qp.2‖ ≤ ‖qp‖ := le_max_right _ _
      have hle : qp.1 ^ 2 + ‖qp.2‖ ^ 2 ≤ (2 * ‖qp‖) ^ 2 := by
        rw [← sq_abs qp.1]; nlinarith [abs_nonneg qp.1, norm_nonneg qp.2]
      nlinarith [norm_nonneg (consE qp.1 qp.2), norm_nonneg qp]

/-- Squared Euclidean norm decomposition `‖x‖² = (x 0)² + ‖tailE x‖²`. -/
theorem norm_sq_eq_head_add_tail {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖tailE x‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, tailE]

/-- Squared Euclidean norm formula `‖consE q p‖² = q² + ‖p‖²`. -/
theorem norm_sq_consE {n : ℕ} (q : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    ‖consE q p‖ ^ 2 = q ^ 2 + ‖p‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, consE]

/-- Head coordinate bound `|x 0| ≤ ‖x‖`. -/
theorem abs_head_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) : |x 0| ≤ ‖x‖ := by
  have h : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_head_add_tail]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [← sq_abs (x 0)] at h; nlinarith [abs_nonneg (x 0), norm_nonneg x]

private def prodToEN (n : ℕ) : ℝ × E'N n ≃ᵐ EN n :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))

private lemma prodToEN_apply {n : ℕ} (qp : ℝ × E'N n) : prodToEN n qp = consE qp.1 qp.2 := by
  change MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        (qp.1, fun i ↦ qp.2 i)) = _
  rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]; rfl

private lemma measurePreserving_prodToEN (n : ℕ) :
    MeasurePreserving (prodToEN n) (volume.prod volume) volume :=
  (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (n + 1))).symm).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm)).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin n)))

/-- Thin closed convex cylinder
`Ω_ε = [-√(1 - ε²), √(1 - ε²)] × closedBall 0 ε` in `ℝ^{n+1}`. -/
@[expose] def thinCylinder (n : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x 0 ∈ Icc (-Real.sqrt (1 - ε ^ 2)) (Real.sqrt (1 - ε ^ 2)) ∧
    ‖WithLp.toLp 2 (fun i : Fin n ↦ x i.succ)‖ ≤ ε}

/-- Definitional expansion of `thinCylinder`. -/
theorem thinCylinder_def (n : ℕ) (ε : ℝ) :
    thinCylinder n ε =
      {x : EuclideanSpace ℝ (Fin (n + 1)) |
        x 0 ∈ Icc (-Real.sqrt (1 - ε ^ 2)) (Real.sqrt (1 - ε ^ 2)) ∧
          ‖WithLp.toLp 2 (fun i : Fin n ↦ x i.succ)‖ ≤ ε} := rfl

@[simp]
theorem mem_thinCylinder_iff (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ thinCylinder n ε ↔
      x 0 ∈ Icc (-Real.sqrt (1 - ε ^ 2)) (Real.sqrt (1 - ε ^ 2)) ∧
        ‖WithLp.toLp 2 (fun i : Fin n ↦ x i.succ)‖ ≤ ε := Iff.rfl

private lemma four_fifths_lt_sqrt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5) :
    4 / 5 < Real.sqrt (1 - ε ^ 2) :=
  Real.lt_sqrt_of_sq_lt (by nlinarith)

private lemma thinCylinder_eq_inter (n : ℕ) (ε : ℝ) :
    thinCylinder n ε =
      ((fun x : EN n ↦ x 0) ⁻¹' Icc (-Real.sqrt (1 - ε ^ 2)) (Real.sqrt (1 - ε ^ 2))) ∩
        ((tailCLM n) ⁻¹' Metric.closedBall 0 ε) := by
  ext x
  rw [mem_thinCylinder_iff, mem_inter_iff, mem_preimage, mem_preimage, Metric.mem_closedBall,
    dist_zero_right]
  rfl

/-- Convexity of `thinCylinder n ε`. -/
theorem thinCylinder_convex (n : ℕ) (ε : ℝ) : Convex ℝ (thinCylinder n ε) := by
  rw [thinCylinder_eq_inter]
  have hl0 : (fun x : EN n ↦ x 0) = (EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap := by
    ext x; rfl
  refine Convex.inter ?_
    ((convex_closedBall (0 : E'N n) ε).linear_preimage (tailCLM n).toLinearMap)
  rw [hl0]; exact (convex_Icc _ _).linear_preimage _

/-- Closedness of `thinCylinder n ε`. -/
theorem thinCylinder_isClosed (n : ℕ) (ε : ℝ) : IsClosed (thinCylinder n ε) := by
  rw [thinCylinder_eq_inter]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (Metric.isClosed_closedBall.preimage (tailCLM n).continuous)

/-- Boundedness of `thinCylinder n ε` (when `0 ≤ ε ≤ 1`). -/
theorem thinCylinder_isBounded {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Bornology.IsBounded (thinCylinder n ε) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [mem_thinCylinder_iff] at hx
  have h0 : (x 0) ^ 2 ≤ 1 - ε ^ 2 := by
    rw [← sq_abs (x 0)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx.1) 2
    rwa [Real.sq_sqrt (by nlinarith)] at hsq
  have htail : ‖tailE x‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
  have hnsq : ‖x‖ ^ 2 ≤ 1 := by rw [norm_sq_eq_head_add_tail]; linarith
  nlinarith [norm_nonneg x]

/-- Compactness of `thinCylinder n ε`. -/
theorem thinCylinder_isCompact {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsCompact (thinCylinder n ε) :=
  Metric.isCompact_of_isClosed_isBounded (thinCylinder_isClosed n ε)
    (thinCylinder_isBounded hε0 hε1)

/-- Nonemptiness of `thinCylinder n ε`. -/
theorem thinCylinder_nonempty {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) :
    (thinCylinder n ε).Nonempty := by
  refine ⟨0, ⟨⟨by simp [Real.sqrt_nonneg], Real.sqrt_nonneg _⟩, ?_⟩⟩
  have hz : (WithLp.toLp 2 fun i : Fin n ↦ (0 : EN n) i.succ) = (0 : E'N n) := by
    ext i; simp
  rw [hz, norm_zero]; exact hε0

/-- Coordinate projection of `thinCylinder n ε` onto the `0`-th coordinate lies in `[-1, 1]`. -/
theorem thinCylinder_head_mem_Icc {n : ℕ} {ε : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ thinCylinder n ε) :
    z 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_thinCylinder_iff, mem_Icc] at hz
  have hsq : Real.sqrt (1 - ε ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ε])
  exact ⟨by linarith, by linarith⟩

/-- Diameter of `thinCylinder n ε` equals `2` for every dimension `n + 1 ≥ 2` (`1 ≤ n`) and
`0 ≤ ε ≤ 1`. -/
theorem thinCylinder_diam_eq_two {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Metric.diam (thinCylinder n ε) = 2 := by
  have ha_sq : Real.sqrt (1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [mem_thinCylinder_iff] at hx hy
    have h0 : (x 0 - y 0) ^ 2 ≤ 4 * (1 - ε ^ 2) := by
      rw [← sq_abs (x 0 - y 0)]
      have habs : |x 0 - y 0| ≤ 2 * Real.sqrt (1 - ε ^ 2) :=
        abs_le.mpr ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) habs 2, ha_sq]
    have htri : ‖tailE (x - y)‖ ≤ 2 * ε := by
      change ‖tailCLM n (x - y)‖ ≤ 2 * ε
      rw [(tailCLM n).map_sub x y]
      have hx2 : ‖tailCLM n x‖ ≤ ε := hx.2
      have hy2 : ‖tailCLM n y‖ ≤ ε := hy.2
      exact (norm_sub_le _ _).trans (by linarith)
    have htail : ‖tailE (x - y)‖ ^ 2 ≤ 4 * ε ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
    rw [dist_eq_norm]
    have hnsq : ‖x - y‖ ^ 2 ≤ 4 := by
      rw [norm_sq_eq_head_add_tail (x - y), PiLp.sub_apply]; linarith
    nlinarith [norm_nonneg (x - y)]
  · let e₀ : E'N n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let x : EN n := consE (-Real.sqrt (1 - ε ^ 2)) ((-ε) • e₀)
    let y : EN n := consE (Real.sqrt (1 - ε ^ 2)) (ε • e₀)
    have hx : x ∈ thinCylinder n ε := ⟨⟨by simp [x], by simp [x, Real.sqrt_nonneg]⟩, by
      change ‖tailE x‖ ≤ ε
      rw [tailE_consE, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hε0]⟩
    have hy : y ∈ thinCylinder n ε := ⟨⟨by simp [y, Real.sqrt_nonneg], by simp [y]⟩, by
      change ‖tailE y‖ ≤ ε
      rw [tailE_consE, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg hε0]⟩
    have hle := Metric.dist_le_diam_of_mem (thinCylinder_isBounded hε0 hε1) hx hy
    have hdiff : y - x = consE (2 * Real.sqrt (1 - ε ^ 2)) ((2 * ε) • e₀) := by
      change consCLM n (Real.sqrt (1 - ε ^ 2), ε • e₀) -
          consCLM n (-Real.sqrt (1 - ε ^ 2), (-ε) • e₀) =
        consCLM n (2 * Real.sqrt (1 - ε ^ 2), (2 * ε) • e₀)
      rw [← (consCLM n).map_sub]; congr 1
      refine Prod.ext (by dsimp; ring) ?_
      simp [sub_eq_add_neg, ← two_smul ℝ (ε • e₀), smul_smul, mul_comm]
    have hsq : ‖y - x‖ ^ 2 = 4 := by
      rw [hdiff, norm_sq_consE, norm_smul, he₀, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      nlinarith [ha_sq]
    have hnorm2 : ‖y - x‖ = 2 := by nlinarith [norm_nonneg (y - x)]
    rwa [dist_eq_norm, norm_sub_rev, hnorm2] at hle

/-- Higher-dimensional reference box kernel `ρ_0(X) = 1` for `‖X‖ ≤ 1/2` and `0` otherwise. -/
@[expose] def boxKernelNd (n : ℕ) (X : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if ‖X‖ ≤ 1 / 2 then (1 : ℝ) else 0

/-- Definitional expansion of `boxKernelNd`. -/
theorem boxKernelNd_def (n : ℕ) (X : EuclideanSpace ℝ (Fin (n + 1))) :
    boxKernelNd n X = if ‖X‖ ≤ 1 / 2 then (1 : ℝ) else 0 := rfl

private lemma boxKernelNd_eq_indicator (n : ℕ) :
    boxKernelNd n = (Metric.closedBall (0 : EN n) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
  ext X; simp only [boxKernelNd_def, indicator, Metric.mem_closedBall, dist_zero_right]

/-- The reference box kernel `boxKernelNd n` is nonnegative, radial, and non-increasing. -/
theorem boxKernelNd_radial (n : ℕ) : IsRadialNonnegAntitoneKernel (boxKernelNd n) := by
  refine ⟨fun X ↦ by dsimp [boxKernelNd]; split_ifs <;> norm_num, fun X Y hXY ↦ ?_⟩
  dsimp [boxKernelNd]; split_ifs with hY hX hX <;> try exact le_rfl
  · exact absurd (hXY.trans hY) hX
  · norm_num

/-- Integrability of `boxKernelNd n` on `ℝ^{n+1}`. -/
theorem boxKernelNd_integrable (n : ℕ) : Integrable (boxKernelNd n) := by
  rw [boxKernelNd_eq_indicator, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact integrableOn_const measure_closedBall_lt_top.ne

/-- Uniform upper bound `boxKernelNd n X ≤ 1`. -/
theorem boxKernelNd_le_one (n : ℕ) (X : EuclideanSpace ℝ (Fin (n + 1))) :
    boxKernelNd n X ≤ 1 := by
  dsimp [boxKernelNd]; split_ifs <;> norm_num

private def refBoxKernel1D (q : ℝ) : ℝ := if |q| ≤ 1 / 2 then (1 : ℝ) else 0

private lemma refBoxKernel1D_integrable : Integrable refBoxKernel1D := by
  have heq : refBoxKernel1D = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext q; simp only [refBoxKernel1D, indicator, mem_Icc, abs_le]
    split_ifs with h1 h2 h2 <;> try rfl
    · exact (h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩).elim
    · exact (h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩).elim
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const measure_Icc_lt_top.ne

/-- Transverse slice volume `c_ε = |B_ε^{n-1}|`. -/
@[expose] def sliceVolume (n : ℕ) (ε : ℝ) : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)

/-- Definitional expansion of `sliceVolume`. -/
theorem sliceVolume_def (n : ℕ) (ε : ℝ) :
    sliceVolume n ε = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) := rfl

/-- Positivity of the transverse slice volume `sliceVolume n ε` for `ε > 0`. -/
theorem sliceVolume_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < sliceVolume n ε := by
  rw [sliceVolume, Measure.real_def]
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : E'N n) hε).ne'
    measure_closedBall_lt_top.ne

/-- Normalized slice kernel `k_ε(q) = sliceKernel Ω_ε ρ_0 q / c_ε`. -/
@[expose] def normSliceBoxKernel (n : ℕ) (ε q : ℝ) : ℝ :=
  sliceKernel (thinCylinder n ε) (boxKernelNd n) q / sliceVolume n ε

/-- Definitional expansion of `normSliceBoxKernel`. -/
theorem normSliceBoxKernel_def (n : ℕ) (ε q : ℝ) :
    normSliceBoxKernel n ε q =
      sliceKernel (thinCylinder n ε) (boxKernelNd n) q / sliceVolume n ε := rfl

private lemma domainSlice_thinCylinder_eq_closedBall {n : ℕ} {ε q : ℝ}
    (hq : |q| ≤ Real.sqrt (1 - ε ^ 2)) :
    domainSlice (thinCylinder n ε) q = Metric.closedBall (0 : E'N n) ε := by
  ext p; rw [mem_domainSlice_iff, mem_thinCylinder_iff, Metric.mem_closedBall, dist_zero_right]
  exact and_iff_right (abs_le.mp hq)

private lemma domainSlice_thinCylinder_eq_empty {n : ℕ} {ε q : ℝ}
    (hq : Real.sqrt (1 - ε ^ 2) < |q|) :
    domainSlice (thinCylinder n ε) q = ∅ := by
  ext p
  simp only [mem_domainSlice_iff, mem_thinCylinder_iff, mem_Icc, mem_empty_iff_false, iff_false,
    not_and]
  intro hmem; exact absurd (abs_le.mpr hmem) (not_le.mpr hq)

/-- Exact transverse-ball representation of `sliceKernel (thinCylinder n ε) ρ` when `ρ` vanishes
outside `closedBall 0 (√(1 - ε²))`. -/
theorem sliceKernel_thinCylinder_eq_closedBall {n : ℕ} {ε : ℝ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcutoff : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), Real.sqrt (1 - ε ^ 2) < ‖x‖ → ρ x = 0)
    (q : ℝ) :
    sliceKernel (thinCylinder n ε) ρ q =
      ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε, ρ (consE q p) := by
  rw [sliceKernel_def]
  by_cases hq : |q| ≤ Real.sqrt (1 - ε ^ 2)
  · rw [domainSlice_thinCylinder_eq_closedBall hq]; rfl
  · rw [domainSlice_thinCylinder_eq_empty (not_le.mp hq), setIntegral_empty]
    exact (setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦
      hcutoff (consE q p) ((not_le.mp hq).trans_le (abs_head_le_norm (consE q p)))).symm

/-- Transverse-ball representation of `sliceKernel (thinCylinder n ε) (boxKernelNd n)` when
`0 < ε < 3/5`. -/
theorem sliceKernel_thinCylinder_boxKernelNd_eq_closedBall {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 3 / 5) (q : ℝ) :
    sliceKernel (thinCylinder n ε) (boxKernelNd n) q =
      ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε, boxKernelNd n (consE q p) := by
  refine sliceKernel_thinCylinder_eq_closedBall (fun x hx ↦ ?_) q
  have hhalf : 1 / 2 < ‖x‖ :=
    (by linarith [four_fifths_lt_sqrt hε0 hε1] : (1 / 2 : ℝ) < Real.sqrt (1 - ε ^ 2)).trans hx
  dsimp [boxKernelNd]; exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr (by linarith) hle).elim

private lemma boxKernelNd_integrableOn_slice {n : ℕ} (ε q : ℝ) :
    IntegrableOn (fun p : E'N n ↦ boxKernelNd n (consE q p))
      (Metric.closedBall (0 : E'N n) ε) := by
  have hmeas : Measurable (fun p : E'N n ↦ boxKernelNd n (consE q p)) := by
    rw [boxKernelNd_eq_indicator]
    exact (measurable_indicator_const_iff 1).mpr
      (Metric.isClosed_closedBall.measurableSet.preimage
        ((consCLM n).continuous.comp (continuous_const.prodMk continuous_id)).measurable)
  refine Integrable.mono' (integrableOn_const (C := 1) measure_closedBall_lt_top.ne)
    hmeas.aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet fun p _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((boxKernelNd_radial n).nonneg _)]
  exact boxKernelNd_le_one n _

/-- Nonnegativity of `normSliceBoxKernel n ε q`. -/
theorem normSliceBoxKernel_nonneg (n : ℕ) (ε q : ℝ) : 0 ≤ normSliceBoxKernel n ε q := by
  rw [normSliceBoxKernel, sliceKernel_def]
  refine div_nonneg (setIntegral_nonneg (by
    by_cases hq : |q| ≤ Real.sqrt (1 - ε ^ 2)
    · rw [domainSlice_thinCylinder_eq_closedBall hq]; exact Metric.isClosed_closedBall.measurableSet
    · rw [domainSlice_thinCylinder_eq_empty (not_le.mp hq)]; exact MeasurableSet.empty)
    fun p _ ↦ (boxKernelNd_radial n).nonneg _) ENNReal.toReal_nonneg

private lemma normSliceBoxKernel_le_refBoxKernel1D {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 3 / 5) (q : ℝ) :
    normSliceBoxKernel n ε q ≤ refBoxKernel1D q := by
  rw [normSliceBoxKernel, sliceKernel_thinCylinder_boxKernelNd_eq_closedBall hε0 hε1]
  by_cases hq : |q| ≤ 1 / 2
  · have hbox : refBoxKernel1D q = 1 := by
      dsimp [refBoxKernel1D]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hq).elim
    rw [hbox, div_le_one (sliceVolume_pos n hε0)]
    have hle : ∫ p in Metric.closedBall (0 : E'N n) ε, boxKernelNd n (consE q p) ≤
        ∫ _ in Metric.closedBall (0 : E'N n) ε, (1 : ℝ) :=
      setIntegral_mono_on (boxKernelNd_integrableOn_slice ε q)
        (integrableOn_const measure_closedBall_lt_top.ne)
        Metric.isClosed_closedBall.measurableSet fun p _ ↦ boxKernelNd_le_one n _
    simpa [sliceVolume, setIntegral_const, smul_eq_mul] using hle
  · have hgt : 1 / 2 < |q| := not_le.mp hq
    have hbox : refBoxKernel1D q = 0 := by
      dsimp [refBoxKernel1D]; exact ite_eq_right_iff.mpr fun hle ↦ (hq hle).elim
    rw [hbox]
    have hzero : ∫ p in Metric.closedBall (0 : E'N n) ε, boxKernelNd n (consE q p) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦ ?_
      have hnorm : 1 / 2 < ‖consE q p‖ := hgt.trans_le (abs_head_le_norm (consE q p))
      dsimp [boxKernelNd]; exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr (by linarith) hle).elim
    simp [hzero]

/-- Pointwise upper bound `normSliceBoxKernel n ε q ≤ χ_{[-1/2, 1/2]}(q)` when `0 < ε < 3/5`. -/
theorem normSliceBoxKernel_le_box {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 3 / 5) (q : ℝ) :
    normSliceBoxKernel n ε q ≤ if |q| ≤ 1 / 2 then (1 : ℝ) else 0 :=
  normSliceBoxKernel_le_refBoxKernel1D hε0 hε1 q

private lemma normSliceBoxKernel_eq_one_of_lt {n : ℕ} {ε q : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 3 / 5) (hq : |q| < 1 / 2)
    (hεq : ε < Real.sqrt (1 / 4 - q ^ 2)) :
    normSliceBoxKernel n ε q = 1 := by
  rw [normSliceBoxKernel, sliceKernel_thinCylinder_boxKernelNd_eq_closedBall hε0 hε1]
  have hsub : 0 < 1 / 4 - q ^ 2 := by rw [← sq_abs q]; nlinarith [abs_nonneg q]
  have heq : ∫ p in Metric.closedBall (0 : E'N n) ε, boxKernelNd n (consE q p) =
      ∫ _ in Metric.closedBall (0 : E'N n) ε, (1 : ℝ) := by
    refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    have h2 := pow_le_pow_left₀ (norm_nonneg p) (hp.trans hεq.le) 2
    rw [Real.sq_sqrt hsub.le] at h2
    have hsq : ‖consE q p‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [norm_sq_consE]; linarith
    have hnorm : ‖consE q p‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (consE q p)]
    dsimp [boxKernelNd]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (by linarith)).elim
  rw [heq]; simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  exact div_self (sliceVolume_pos n hε0).ne'

/-- Measurability of `normSliceBoxKernel n ε` when `0 < ε < 3/5`. -/
theorem aestronglyMeasurable_normSliceBoxKernel {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 3 / 5) :
    AEStronglyMeasurable (normSliceBoxKernel n ε) volume := by
  have heq : normSliceBoxKernel n ε = fun q ↦
      (∫ p in Metric.closedBall (0 : E'N n) ε, boxKernelNd n (consE q p)) / sliceVolume n ε := by
    ext q; rw [normSliceBoxKernel, sliceKernel_thinCylinder_boxKernelNd_eq_closedBall hε0 hε1]
  rw [heq]
  have hmeas_prod :
      Measurable (Function.uncurry fun q (p : E'N n) ↦ boxKernelNd n (consE q p)) := by
    rw [show (Function.uncurry fun q (p : E'N n) ↦ boxKernelNd n (consE q p)) =
        fun qp : ℝ × E'N n ↦ boxKernelNd n (consE qp.1 qp.2) from rfl, boxKernelNd_eq_indicator]
    exact (measurable_indicator_const_iff 1).mpr
      (Metric.isClosed_closedBall.measurableSet.preimage (consCLM n).continuous.measurable)
  have : Fact (volume (Metric.closedBall (0 : E'N n) ε) < ⊤) := ⟨measure_closedBall_lt_top⟩
  have hsm := hmeas_prod.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Metric.closedBall (0 : E'N n) ε))
  exact (StronglyMeasurable.div hsm stronglyMeasurable_const).aestronglyMeasurable

/-- Integrability of `|normSliceBoxKernel n ε q - χ_{[-1/2, 1/2]}(q)|` when `0 < ε < 3/5`. -/
theorem integrable_normSliceBoxKernel_sub {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 5) :
    Integrable (fun q : ℝ ↦ |normSliceBoxKernel n ε q - if |q| ≤ 1 / 2 then (1 : ℝ) else 0|) := by
  change Integrable (fun q : ℝ ↦ |normSliceBoxKernel n ε q - refBoxKernel1D q|)
  refine Integrable.mono' refBoxKernel1D_integrable
    ((aestronglyMeasurable_normSliceBoxKernel hε0 hε1).sub
      refBoxKernel1D_integrable.aestronglyMeasurable).norm
    (Filter.Eventually.of_forall fun q ↦ ?_)
  have h0 := normSliceBoxKernel_nonneg n ε q
  have h1 := normSliceBoxKernel_le_refBoxKernel1D (n := n) hε0 hε1 q
  rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform bound `|sliceKernel (thinCylinder n ε) (boxKernelNd n) q| ≤ sliceVolume n ε`. -/
theorem abs_sliceKernel_boxKernelNd_le (n : ℕ) (ε q : ℝ) :
    |sliceKernel (thinCylinder n ε) (boxKernelNd n) q| ≤ sliceVolume n ε := by
  rw [sliceKernel_def]
  by_cases hq : |q| ≤ Real.sqrt (1 - ε ^ 2)
  · rw [domainSlice_thinCylinder_eq_closedBall hq, abs_of_nonneg (setIntegral_nonneg
      Metric.isClosed_closedBall.measurableSet fun _ _ ↦ (boxKernelNd_radial n).nonneg _)]
    change ∫ p in Metric.closedBall (0 : E'N n) ε, boxKernelNd n (consE q p) ≤ sliceVolume n ε
    have hle : ∫ p in Metric.closedBall (0 : E'N n) ε, boxKernelNd n (consE q p) ≤
        ∫ _ in Metric.closedBall (0 : E'N n) ε, (1 : ℝ) :=
      setIntegral_mono_on (boxKernelNd_integrableOn_slice ε q)
        (integrableOn_const (μ := volume) measure_closedBall_lt_top.ne)
        Metric.isClosed_closedBall.measurableSet fun _ _ ↦ boxKernelNd_le_one n _
    simpa [sliceVolume, setIntegral_const, smul_eq_mul] using hle
  · rw [domainSlice_thinCylinder_eq_empty (not_le.mp hq), setIntegral_empty, abs_zero]
    exact ENNReal.toReal_nonneg

/-- Measurability of `sliceKernel (thinCylinder n ε) (boxKernelNd n)`. -/
theorem aestronglyMeasurable_sliceKernel_boxKernelNd (n : ℕ) (ε : ℝ) :
    AEStronglyMeasurable (sliceKernel (thinCylinder n ε) (boxKernelNd n)) volume := by
  let a : ℝ := Real.sqrt (1 - ε ^ 2)
  let B : Set (E'N n) := Metric.closedBall 0 ε
  have hmeas_prod :
      Measurable (Function.uncurry fun q (p : E'N n) ↦ boxKernelNd n (consE q p)) := by
    rw [show (Function.uncurry fun q (p : E'N n) ↦ boxKernelNd n (consE q p)) =
        fun qp : ℝ × E'N n ↦ boxKernelNd n (consE qp.1 qp.2) from rfl, boxKernelNd_eq_indicator]
    exact (measurable_indicator_const_iff 1).mpr
      (Metric.isClosed_closedBall.measurableSet.preimage (consCLM n).continuous.measurable)
  have : Fact (volume B < ⊤) := ⟨measure_closedBall_lt_top⟩
  have hsub := hmeas_prod.stronglyMeasurable.integral_prod_right (ν := volume.restrict B)
  have heq : sliceKernel (thinCylinder n ε) (boxKernelNd n) =
      (Icc (-a) a).indicator (fun q ↦ ∫ p in B, boxKernelNd n (consE q p)) := by
    ext q; rw [sliceKernel_def]
    by_cases hq : q ∈ Icc (-a) a
    · rw [indicator_of_mem hq, domainSlice_thinCylinder_eq_closedBall (abs_le.mpr hq)]; rfl
    · rw [indicator_of_notMem hq, domainSlice_thinCylinder_eq_empty (by
        by_contra! hle; exact hq (abs_le.mp hle)), setIntegral_empty]
  rw [heq]; exact hsub.aestronglyMeasurable.indicator measurableSet_Icc

/-- Integrability of `sliceKernel (thinCylinder n ε) (boxKernelNd n)`. -/
theorem integrable_sliceKernel_boxKernelNd (n : ℕ) (ε : ℝ) :
    Integrable (sliceKernel (thinCylinder n ε) (boxKernelNd n)) volume := by
  let a : ℝ := Real.sqrt (1 - ε ^ 2)
  refine Integrable.mono'
    ((continuousOn_const (c := sliceVolume n ε)).integrableOn_Icc.integrable_indicator
      measurableSet_Icc (s := Icc (-a) a))
    (aestronglyMeasurable_sliceKernel_boxKernelNd n ε)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hq : q ∈ Icc (-a) a
  · rw [indicator_of_mem hq]; exact abs_sliceKernel_boxKernelNd_le n ε q
  · rw [indicator_of_notMem hq, sliceKernel_def, domainSlice_thinCylinder_eq_empty (by
      by_contra! hle; exact hq (abs_le.mp hle)), setIntegral_empty, abs_zero]

/-- Convergence in `L¹(ℝ)` of the normalized slice kernel `k_ε` to `χ_{[-1/2, 1/2]}` as `ε → 0⁺`. -/
theorem tendsto_normSliceBoxKernel_L1 (n : ℕ) :
    Tendsto
      (fun ε ↦ ∫ q : ℝ, |normSliceBoxKernel n ε q - if |q| ≤ 1 / 2 then (1 : ℝ) else 0|)
      (𝓝[>] 0) (𝓝 0) := by
  change Tendsto (fun ε ↦ ∫ q : ℝ, |normSliceBoxKernel n ε q - refBoxKernel1D q|)
    (𝓝[>] 0) (𝓝 0)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := fun ε q ↦ |normSliceBoxKernel n ε q - refBoxKernel1D q|)
    (f := fun _ : ℝ ↦ (0 : ℝ)) (l := 𝓝[>] (0 : ℝ)) (μ := volume) (fun q ↦ refBoxKernel1D q)
    (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 5)] with ε hε
      exact ((aestronglyMeasurable_normSliceBoxKernel hε.1 hε.2).sub
        refBoxKernel1D_integrable.aestronglyMeasurable).norm)
    ?_ refBoxKernel1D_integrable ?_
  · simpa using hlim
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 5)] with ε hε
    refine Filter.Eventually.of_forall fun q ↦ ?_
    have h0 := normSliceBoxKernel_nonneg n ε q
    have h1 := normSliceBoxKernel_le_refBoxKernel1D (n := n) hε.1 hε.2 q
    rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 1 / 2 ∧ q ≠ -1 / 2 :=
      Filter.Eventually.and (compl_mem_ae_iff.mpr Real.volume_singleton)
        (compl_mem_ae_iff.mpr Real.volume_singleton)
    filter_upwards [hae] with q ⟨hq1, hq2⟩
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne (show |q| ≠ 1 / 2 by
      intro habs
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp habs with h | h
      · exact hq1 h
      · exact hq2 (by linarith)) with hlt | hgt
    · have hsub : 0 < Real.sqrt (1 / 4 - q ^ 2) := by
        rw [Real.sqrt_pos, ← sq_abs q]; nlinarith [abs_nonneg q]
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 3 / 5) hsub)] with ε hε
      rw [normSliceBoxKernel_eq_one_of_lt hε.1 (lt_of_lt_of_le hε.2 (min_le_left _ _)) hlt
        (lt_of_lt_of_le hε.2 (min_le_right _ _))]
      have hbox : refBoxKernel1D q = 1 := by
        dsimp [refBoxKernel1D]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hlt.le).elim
      simp [hbox]
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 5)] with ε hε
      have h0 := normSliceBoxKernel_nonneg n ε q
      have h1 := normSliceBoxKernel_le_refBoxKernel1D (n := n) hε.1 hε.2 q
      have hbox : refBoxKernel1D q = 0 := by
        dsimp [refBoxKernel1D]; exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hgt hle).elim
      rw [hbox] at h1 ⊢; simp [le_antisymm h1 h0]

/-- Fubini decomposition of a set integral over `thinCylinder n ε` into longitudinal and
transverse ball integrals. -/
theorem setIntegral_thinCylinder_eq {n : ℕ} {ε : ℝ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : IntegrableOn f (thinCylinder n ε)) :
    ∫ x in thinCylinder n ε, f x =
      ∫ q in Icc (-Real.sqrt (1 - ε ^ 2)) (Real.sqrt (1 - ε ^ 2)),
        ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε, f (consE q p) := by
  let I_ε : Set ℝ := Icc (-Real.sqrt (1 - ε ^ 2)) (Real.sqrt (1 - ε ^ 2))
  let B_ε : Set (E'N n) := Metric.closedBall (0 : E'N n) ε
  have hpre : prodToEN n ⁻¹' thinCylinder n ε = I_ε ×ˢ B_ε := by
    ext ⟨q, p⟩
    simp only [mem_preimage, prodToEN_apply, mem_thinCylinder_iff, consE_zero, mem_prod, I_ε, B_ε,
      Metric.mem_closedBall, dist_zero_right]
    exact and_congr_right fun _ ↦ iff_of_eq (congrArg (· ≤ ε) (congrArg norm (tailE_consE q p)))
  have hint : IntegrableOn (fun qp : ℝ × E'N n ↦ f (consE qp.1 qp.2)) (I_ε ×ˢ B_ε)
      (volume.prod volume) := by
    have hf' : IntegrableOn (fun qp : ℝ × E'N n ↦ f (prodToEN n qp)) (I_ε ×ˢ B_ε)
        (volume.prod volume) := by
      rw [← hpre]
      exact ((measurePreserving_prodToEN n).integrableOn_comp_preimage
        (prodToEN n).measurableEmbedding).mpr hf
    simpa [prodToEN_apply] using hf'
  have hprod := (measurePreserving_prodToEN n).setIntegral_preimage_emb
    (prodToEN n).measurableEmbedding f (thinCylinder n ε)
  rw [← hprod, hpre]
  simp_rw [prodToEN_apply]
  exact setIntegral_prod (fun qp : ℝ × E'N n ↦ f (consE qp.1 qp.2)) hint

/-- `L¹` contraction of the transverse slice projection on `thinCylinder n ε`:
`‖sliceKernel Ω_ε ρ₁ - sliceKernel Ω_ε ρ₂‖_{L¹(ℝ)} ≤ ‖ρ₁ - ρ₂‖_{L¹(ℝ^{n+1})}`
(`main.tex:3631`). -/
theorem integral_abs_sliceKernel_sub_le {n : ℕ} (ε : ℝ)
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (h₁ : Integrable ρ₁) (h₂ : Integrable ρ₂) :
    ∫ q : ℝ, |sliceKernel (thinCylinder n ε) ρ₁ q - sliceKernel (thinCylinder n ε) ρ₂ q| ≤
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), |ρ₁ x - ρ₂ x| := by
  let a : ℝ := Real.sqrt (1 - ε ^ 2)
  let B : Set (E'N n) := Metric.closedBall (0 : E'N n) ε
  have hcomp_int : ∀ {ρ : EN n → ℝ}, Integrable ρ →
      Integrable (fun qp : ℝ × E'N n ↦ ρ (consE qp.1 qp.2)) (volume.prod volume) := fun hρ ↦ by
    have hp := ((measurePreserving_prodToEN n).integrable_comp_emb
      (prodToEN n).measurableEmbedding).mpr hρ
    simpa [Function.comp_def, prodToEN_apply] using hp
  have hp1 := hcomp_int h₁
  have hp2 := hcomp_int h₂
  have hp_diff : Integrable (fun qp : ℝ × E'N n ↦ |ρ₁ (consE qp.1 qp.2) - ρ₂ (consE qp.1 qp.2)|)
      (volume.prod volume) := (hp1.sub hp2).norm
  have hsm : ∀ {ρ : EN n → ℝ},
      Integrable (fun qp : ℝ × E'N n ↦ ρ (consE qp.1 qp.2)) (volume.prod volume) →
      AEStronglyMeasurable (sliceKernel (thinCylinder n ε) ρ) volume := by
    intro ρ hρ
    have hsub : AEStronglyMeasurable
        (fun q ↦ ∫ p : E'N n, ρ (consE q p) ∂(volume.restrict B)) volume :=
      (hρ.aestronglyMeasurable.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_right'
    have heq : sliceKernel (thinCylinder n ε) ρ =
        (Icc (-a) a).indicator (fun q ↦ ∫ p in B, ρ (consE q p)) := by
      ext q; rw [sliceKernel_def]
      by_cases hq : q ∈ Icc (-a) a
      · rw [indicator_of_mem hq, domainSlice_thinCylinder_eq_closedBall (abs_le.mpr hq)]; rfl
      · rw [indicator_of_notMem hq, domainSlice_thinCylinder_eq_empty (by
          by_contra! hle; exact hq (abs_le.mp hle)), setIntegral_empty]
    rw [heq]
    exact hsub.indicator measurableSet_Icc
  have hint_rhs : Integrable (fun q : ℝ ↦ ∫ p : E'N n, |ρ₁ (consE q p) - ρ₂ (consE q p)|) :=
    hp_diff.integral_prod_left
  have hae_diff : ∀ᵐ q : ℝ ∂volume,
      |sliceKernel (thinCylinder n ε) ρ₁ q - sliceKernel (thinCylinder n ε) ρ₂ q| ≤
        ∫ p : E'N n, |ρ₁ (consE q p) - ρ₂ (consE q p)| := by
    filter_upwards [hp1.prod_right_ae, hp2.prod_right_ae] with q hq1 hq2
    rw [sliceKernel_def, sliceKernel_def]
    by_cases hq : |q| ≤ a
    · rw [domainSlice_thinCylinder_eq_closedBall hq]
      change |(∫ p in B, ρ₁ (consE q p)) - ∫ p in B, ρ₂ (consE q p)| ≤ _
      rw [← integral_sub hq1.integrableOn hq2.integrableOn]
      calc |∫ p in B, (ρ₁ (consE q p) - ρ₂ (consE q p))|
          ≤ ∫ p in B, |ρ₁ (consE q p) - ρ₂ (consE q p)| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun p ↦ ρ₁ (consE q p) - ρ₂ (consE q p))
        _ ≤ ∫ p : E'N n, |ρ₁ (consE q p) - ρ₂ (consE q p)| :=
            setIntegral_le_integral (hq1.sub hq2).norm
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    · rw [domainSlice_thinCylinder_eq_empty (not_le.mp hq)]
      simp_rw [setIntegral_empty]
      rw [sub_self, abs_zero]
      exact integral_nonneg fun _ ↦ abs_nonneg _
  have hint_lhs : Integrable
      (fun q : ℝ ↦ |sliceKernel (thinCylinder n ε) ρ₁ q - sliceKernel (thinCylinder n ε) ρ₂ q|) :=
    Integrable.mono' hint_rhs ((hsm hp1).sub (hsm hp2)).norm
      (hae_diff.mono fun q hq ↦ by rwa [Real.norm_eq_abs, abs_abs])
  calc ∫ q : ℝ, |sliceKernel (thinCylinder n ε) ρ₁ q - sliceKernel (thinCylinder n ε) ρ₂ q|
      ≤ ∫ q : ℝ, ∫ p : E'N n, |ρ₁ (consE q p) - ρ₂ (consE q p)| :=
        integral_mono_ae hint_lhs hint_rhs hae_diff
    _ = ∫ qp : ℝ × E'N n, |ρ₁ (consE qp.1 qp.2) - ρ₂ (consE qp.1 qp.2)| ∂(volume.prod volume) :=
        (integral_prod _ hp_diff).symm
    _ = ∫ x : EN n, |ρ₁ x - ρ₂ x| := by
        have h := (measurePreserving_prodToEN n).integral_comp
          (prodToEN n).measurableEmbedding (fun x ↦ |ρ₁ x - ρ₂ x|)
        simpa [Function.comp_def, prodToEN_apply] using h

end CylinderAndSlice

section MollifierAndCanizo

/-- Cañizo's hyperplane-reflection proof: the convolution of two nonnegative, radial,
non-increasing integrable kernels on a finite-dimensional inner product space is again
nonnegative, radial, and non-increasing. -/
private lemma canizo_convolution_radial_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℝ} (hf : IsRadialNonnegAntitoneKernel f) (hg : IsRadialNonnegAntitoneKernel g)
    (hint : ∀ x : E, Integrable (fun z ↦ f z * g (x - z))) :
    IsRadialNonnegAntitoneKernel (fun x ↦ ∫ z, f z * g (x - z)) := by
  refine ⟨fun x ↦ integral_nonneg fun z ↦ mul_nonneg (hf.nonneg z) (hg.nonneg _), ?_⟩
  intro x y hxy
  by_cases heq : x = y
  · rw [heq]
  · let u : E := y - x
    have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
    let e : E := ‖u‖⁻¹ • u
    have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hu_norm.ne']
    have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he_norm; norm_num at he_norm
    let m : E := (1 / 2 : ℝ) • (x + y)
    let R : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ {e})ᗮ.reflection
    have hR (r : E) : R r = r - (2 * ⟪r, e⟫) • e := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
        real_inner_comm]
      simp only [he_norm, one_pow, RCLike.ofReal_one, div_one, two_smul]; module
    let T : E ≃ᵃⁱ[ℝ] E :=
      ((AffineIsometryEquiv.vaddConst ℝ (-m)).trans R.toAffineIsometryEquiv).trans
        (AffineIsometryEquiv.vaddConst ℝ m)
    have hT_apply (z : E) : T z = z - (2 * ⟪z - m, e⟫) • e := by
      change R (z +ᵥ (-m)) +ᵥ m = _; rw [vadd_eq_add, vadd_eq_add, hR, ← sub_eq_add_neg]; module
    have hTx : T x = y := by
      rw [hT_apply]
      have hxm : x - m = (-1 / 2 : ℝ) • u := by dsimp [m, u]; module
      have hinner : ⟪x - m, e⟫ = -(‖u‖ / 2) := by
        rw [hxm, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hu_norm.ne']
      rw [hinner, show (2 * -(‖u‖ / 2)) • e = -u by
        dsimp [e]; rw [smul_smul, show 2 * -(‖u‖ / 2) * ‖u‖⁻¹ = -1 by field_simp [hu_norm.ne'],
          neg_one_smul]]
      dsimp [u]; abel
    have hTy : T y = x := by
      rw [hT_apply]
      have hym : y - m = (1 / 2 : ℝ) • u := by dsimp [m, u]; module
      have hinner : ⟪y - m, e⟫ = ‖u‖ / 2 := by
        rw [hym, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hu_norm.ne']
      rw [hinner, show (2 * (‖u‖ / 2)) • e = u by
        dsimp [e]; rw [smul_smul, show 2 * (‖u‖ / 2) * ‖u‖⁻¹ = 1 by field_simp [hu_norm.ne'],
          one_smul]]
      dsimp [u]; abel
    have hT_inner (z : E) : ⟪T z - m, e⟫ = -⟪z - m, e⟫ := by
      rw [hT_apply, show z - (2 * ⟪z - m, e⟫) • e - m = (z - m) - (2 * ⟪z - m, e⟫) • e by module,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
      ring
    have hme_nonneg : 0 ≤ ⟪m, e⟫ := by
      have hxyp : ⟪x + y, u⟫ = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
        dsimp [u]; rw [inner_add_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]; ring
      rw [show ⟪m, e⟫ = (2 * ‖u‖)⁻¹ * (‖y‖ ^ 2 - ‖x‖ ^ 2) by
        dsimp [m, e]; rw [real_inner_smul_left, real_inner_smul_right, hxyp]; ring]
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg x) hxy 2))
    have hT_norm_sq (z : E) : ‖T z‖ ^ 2 - ‖z‖ ^ 2 = -4 * ⟪z - m, e⟫ * ⟪m, e⟫ := by
      rw [hT_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
        real_inner_smul_right, show ⟪z, e⟫ = ⟪z - m, e⟫ + ⟪m, e⟫ by rw [inner_sub_left]; ring,
        sq_abs]
      ring
    have hxy_norm_sq (z : E) : ‖y - z‖ ^ 2 - ‖x - z‖ ^ 2 = -2 * ‖u‖ * ⟪z - m, e⟫ := by
      have hdiff : ‖y - z‖ ^ 2 - ‖x - z‖ ^ 2 = ⟪(y - z) - (x - z), (y - z) + (x - z)⟫ := by
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm (y - z) (x - z)]; ring
      have hue : u = ‖u‖ • e := by
        dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hu_norm.ne', one_smul]
      rw [hdiff, show (y - z) - (x - z) = u by dsimp [u]; abel,
        show (y - z) + (x - z) = (2 : ℝ) • (m - z) by dsimp [m]; module]
      conv_lhs => rw [hue]
      rw [real_inner_smul_left, real_inner_smul_right, show m - z = -(z - m) by module,
        inner_neg_right, real_inner_comm e (z - m)]
      ring
    let H : Set E := {z | ⟪z - m, e⟫ < 0}
    let H' : Set E := {z | 0 < ⟪z - m, e⟫}
    have hlin : Measurable (fun z : E ↦ ⟪z - m, e⟫) :=
      ((continuous_id.sub continuous_const).inner continuous_const).measurable
    have hH_meas : MeasurableSet H := measurableSet_lt hlin measurable_const
    have hH'_meas : MeasurableSet H' := measurableSet_lt measurable_const hlin
    have hZ_meas : MeasurableSet {z : E | ⟪z - m, e⟫ = 0} := hlin (measurableSet_singleton 0)
    have hnull : volume {z : E | ⟪z - m, e⟫ = 0} = 0 := by
      have heq : {z : E | ⟪z - m, e⟫ = 0} = {z : E | ⟪z, e⟫ = ⟪m, e⟫} := by
        ext z; simp [inner_sub_left, sub_eq_zero]
      rw [heq]; exact Measure.addHaar_setOf_inner_eq volume he_ne ⟪m, e⟫
    let F : E → ℝ := fun z ↦ f z * (g (x - z) - g (y - z))
    have hF_int : Integrable F :=
      ((hint x).sub (hint y)).congr (Filter.Eventually.of_forall fun z ↦ by dsimp [F]; ring)
    have hsplit : ∫ z, F z = (∫ z in H, F z) + ∫ z in H', F z := by
      have hdisj : Disjoint H H' := Set.disjoint_iff.mpr fun z ⟨hz1, hz2⟩ ↦ by
        change ⟪z - m, e⟫ < 0 at hz1
        change 0 < ⟪z - m, e⟫ at hz2
        exact absurd (lt_trans hz2 hz1) (lt_irrefl 0)
      have hunion : H ∪ H' = ({z : E | ⟪z - m, e⟫ = 0})ᶜ := by
        ext z; simp only [H, H', mem_union, mem_ofPred_eq, mem_compl_iff]
        rcases lt_trichotomy ⟪z - m, e⟫ 0 with h | h | h <;> simp [h, ne_of_lt, ne_of_gt]
      rw [← setIntegral_union hdisj hH'_meas hF_int.integrableOn hF_int.integrableOn, hunion,
        setIntegral_compl hZ_meas hF_int, Measure.restrict_eq_zero.mpr hnull]; simp
    have hT_mp : MeasurePreserving T volume volume := AffineIsometryEquiv.measurePreserving T
    have hT_pre : T ⁻¹' H' = H := by
      ext z; simp only [mem_preimage, H', H, mem_ofPred_eq, hT_inner, neg_pos]
    have hFT (z : E) : F (T z) = -(f (T z) * (g (x - z) - g (y - z))) := by
      dsimp [F]
      have hgx : g (x - T z) = g (y - z) :=
        hg.eq_of_norm_eq (by rw [← hTy, ← dist_eq_norm, ← dist_eq_norm, T.dist_map])
      have hgy : g (y - T z) = g (x - z) :=
        hg.eq_of_norm_eq (by rw [← hTx, ← dist_eq_norm, ← dist_eq_norm, T.dist_map])
      rw [hgx, hgy]; ring
    have hnonneg_H : 0 ≤ ∫ z in H, (f z - f (T z)) * (g (x - z) - g (y - z)) := by
      refine setIntegral_nonneg hH_meas fun z hz ↦ ?_
      have hzm : ⟪z - m, e⟫ < 0 := hz
      have hf_ge : f (T z) ≤ f z := hf.antitone_norm (by
        have hsq : ‖z‖ ^ 2 ≤ ‖T z‖ ^ 2 := by
          linarith [hT_norm_sq z, mul_nonneg (by linarith : 0 ≤ -4 * ⟪z - m, e⟫) hme_nonneg]
        nlinarith [norm_nonneg z, norm_nonneg (T z)])
      have hg_ge : g (y - z) ≤ g (x - z) := hg.antitone_norm (by
        have hsq : ‖x - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by have := hxy_norm_sq z; nlinarith
        nlinarith [norm_nonneg (x - z), norm_nonneg (y - z)])
      exact mul_nonneg (sub_nonneg.mpr hf_ge) (sub_nonneg.mpr hg_ge)
    have hF_sub : (∫ z in H, F z) + ∫ z in H', F z =
        ∫ z in H, (f z - f (T z)) * (g (x - z) - g (y - z)) := by
      rw [← hT_pre, ← hT_mp.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding F H',
        hT_pre]
      have hFT_int : IntegrableOn (fun z ↦ F (T z)) H := by
        rw [← hT_pre]
        exact (hT_mp.integrableOn_comp_preimage T.toHomeomorph.measurableEmbedding).mpr
          hF_int.integrableOn
      rw [← integral_add hF_int.integrableOn hFT_int]
      exact setIntegral_congr_fun hH_meas fun z _ ↦ by rw [hFT z]; dsimp [F]; ring
    have hdiff_eq : (∫ z, f z * g (x - z)) - ∫ z, f z * g (y - z) = ∫ z, F z := by
      rw [← integral_sub (hint x) (hint y)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp [F]; ring)
    linarith

/-- Unnormalized smooth radial bump function supported in `ball 0 η`, constructed from
`ContDiffBumpBase.ofInnerProductSpace`. -/
@[expose] def radialBump (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace (EuclideanSpace ℝ (Fin (n + 1)))).toFun
    2 ((η / 2)⁻¹ • x)

/-- Normalized smooth radial non-increasing mollifier `γ_η` supported in `closedBall 0 η`. -/
@[expose] def mollifierNd (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  radialBump n η x / ∫ y, radialBump n η y

/-- Definitional expansion of `mollifierNd`. -/
theorem mollifierNd_def (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    mollifierNd n η x = radialBump n η x / ∫ y, radialBump n η y := rfl

private lemma radialBump_contDiff (n : ℕ) (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialBump n η) :=
  (ContDiffBumpBase.ofInnerProductSpace (EN n)).smooth.comp_contDiff
    (contDiff_const.prodMk ((contDiff_const (c := (η / 2)⁻¹)).smul contDiff_id))
    fun _ ↦ ⟨by norm_num, mem_univ _⟩

private lemma radialBump_nonneg (n : ℕ) (η : ℝ) (x : EN n) : 0 ≤ radialBump n η x :=
  ((ContDiffBumpBase.ofInnerProductSpace (EN n)).mem_Icc _ _).1

private lemma radialBump_support {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Function.support (radialBump n η) = Metric.ball (0 : EN n) η := by
  ext x; rw [Function.mem_support]
  have hsupp := (ContDiffBumpBase.ofInnerProductSpace (EN n)).support 2 (by norm_num)
  have hmem : radialBump n η x ≠ 0 ↔
      (η / 2)⁻¹ • x ∈ Function.support
        ((ContDiffBumpBase.ofInnerProductSpace (EN n)).toFun 2) := Iff.rfl
  rw [hmem, hsupp, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (half_pos hη), ← div_eq_inv_mul, div_lt_iff₀ (half_pos hη)]
  constructor <;> intro h <;> linarith

private lemma radialBump_integral_pos {n : ℕ} {η : ℝ} (hη : 0 < η) :
    0 < ∫ y, radialBump n η y := by
  have hcs : HasCompactSupport (radialBump n η) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EN n) η)
      (by rw [radialBump_support hη]; exact Metric.ball_subset_closedBall)
  refine (integral_pos_iff_support_of_nonneg (radialBump_nonneg n η)
    ((radialBump_contDiff n η).continuous.integrable_of_hasCompactSupport hcs)).mpr ?_
  rw [radialBump_support hη]; exact Metric.measure_ball_pos volume 0 hη

private lemma mollifierNd_contDiff (n : ℕ) (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierNd n η) :=
  (radialBump_contDiff n η).div_const _

private lemma mollifierNd_radial (n : ℕ) (η : ℝ) :
    IsRadialNonnegAntitoneKernel (mollifierNd n η) := by
  have hint_nn : 0 ≤ ∫ y, radialBump n η y := integral_nonneg (radialBump_nonneg n η)
  refine ⟨fun x ↦ div_nonneg (radialBump_nonneg n η x) hint_nn, fun x y hxy ↦ ?_⟩
  rw [mollifierNd_def, mollifierNd_def]
  refine div_le_div_of_nonneg_right (Real.smoothTransition.monotone ?_) hint_nn
  have hnorm : ‖(η / 2)⁻¹ • x‖ ≤ ‖(η / 2)⁻¹ • y‖ := by
    rw [norm_smul, norm_smul]; exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
  linarith

private lemma mollifierNd_support {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Function.support (mollifierNd n η) = Metric.ball (0 : EN n) η := by
  ext x
  rw [Function.mem_support, mollifierNd_def, div_ne_zero_iff,
    and_iff_left (radialBump_integral_pos hη).ne']
  change x ∈ Function.support (radialBump n η) ↔ _
  rw [radialBump_support hη]

private lemma mollifierNd_hasCompactSupport {n : ℕ} {η : ℝ} (hη : 0 < η) :
    HasCompactSupport (mollifierNd n η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EN n) η)
    (by rw [mollifierNd_support hη]; exact Metric.ball_subset_closedBall)

private lemma mollifierNd_integrable {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Integrable (mollifierNd n η) :=
  (mollifierNd_contDiff n η).continuous.integrable_of_hasCompactSupport
    (mollifierNd_hasCompactSupport hη)

private lemma mollifierNd_integral_eq_one {n : ℕ} {η : ℝ} (hη : 0 < η) :
    ∫ x, mollifierNd n η x = 1 := by
  simp_rw [mollifierNd_def, integral_div]; exact div_self (radialBump_integral_pos hη).ne'

/-- Smooth radial non-increasing kernel `ρ_η = ρ_0 * γ_η`. -/
@[expose] def smoothKernelNd (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ y, boxKernelNd n y * mollifierNd n η (x - y)

/-- Definitional expansion of `smoothKernelNd`. -/
theorem smoothKernelNd_def (n : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    smoothKernelNd n η x = ∫ y, boxKernelNd n y * mollifierNd n η (x - y) := rfl

private def subLeftMap {n : ℕ} (x : EN n) : EN n ≃ᵃⁱ[ℝ] EN n :=
  (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)

private lemma subLeftMap_apply {n : ℕ} (x z : EN n) : subLeftMap x z = x - z := by
  change (-z) +ᵥ x = x - z; rw [vadd_eq_add, add_comm, sub_eq_add_neg]

private lemma smoothKernelNd_integrand_integrable {n : ℕ} {η : ℝ} (hη : 0 < η) (x : EN n) :
    Integrable (fun y ↦ boxKernelNd n y * mollifierNd n η (x - y)) := by
  have hmeas : AEStronglyMeasurable (fun y ↦ boxKernelNd n y * mollifierNd n η (x - y)) volume :=
    (boxKernelNd_integrable n).aestronglyMeasurable.mul
      ((mollifierNd_contDiff n η).continuous.comp (continuous_const.sub continuous_id)
        |>.aestronglyMeasurable)
  have hsub_int : Integrable (fun y : EN n ↦ mollifierNd n η (x - y)) volume :=
    (((AffineIsometryEquiv.measurePreserving (subLeftMap x)).integrable_comp_emb
      (subLeftMap x).toHomeomorph.measurableEmbedding).mpr (mollifierNd_integrable hη)).congr
      (Filter.Eventually.of_forall fun y ↦ by dsimp; rw [subLeftMap_apply])
  refine Integrable.mono' hsub_int hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((boxKernelNd_radial n).nonneg _),
    abs_of_nonneg ((mollifierNd_radial n η).nonneg _)]
  exact mul_le_of_le_one_left ((mollifierNd_radial n η).nonneg _) (boxKernelNd_le_one n y)

/-- Smoothness (`C^∞`) of `smoothKernelNd n η`. -/
theorem smoothKernelNd_contDiff {n : ℕ} {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothKernelNd n η) :=
  (mollifierNd_hasCompactSupport hη).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (boxKernelNd_integrable n).locallyIntegrable
    (mollifierNd_contDiff n η)

/-- `smoothKernelNd n η` is nonnegative, radial, and non-increasing in `‖x‖`. -/
theorem smoothKernelNd_radial {n : ℕ} {η : ℝ} (hη : 0 < η) :
    IsRadialNonnegAntitoneKernel (smoothKernelNd n η) :=
  canizo_convolution_radial_antitone (boxKernelNd_radial n) (mollifierNd_radial n η)
    (smoothKernelNd_integrand_integrable hη)

private lemma smoothKernelNd_eq_swap {n : ℕ} {η : ℝ} (x : EN n) :
    smoothKernelNd n η x = ∫ z, boxKernelNd n (x - z) * mollifierNd n η z := by
  rw [smoothKernelNd, ← (AffineIsometryEquiv.measurePreserving
    (subLeftMap x)).integral_comp (subLeftMap x).toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp [Function.comp_apply]; rw [subLeftMap_apply, sub_sub_cancel])

/-- Uniform upper bound `smoothKernelNd n η x ≤ 1`. -/
theorem smoothKernelNd_le_one {n : ℕ} {η : ℝ} (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    smoothKernelNd n η x ≤ 1 := by
  rw [smoothKernelNd_eq_swap]
  have hint_sub : Integrable (fun z ↦ boxKernelNd n (x - z) * mollifierNd n η z) :=
    (((AffineIsometryEquiv.measurePreserving (subLeftMap x)).integrable_comp_emb
      (subLeftMap x).toHomeomorph.measurableEmbedding).mpr
      (smoothKernelNd_integrand_integrable hη x)).congr
      (Filter.Eventually.of_forall fun z ↦ by dsimp; rw [subLeftMap_apply, sub_sub_cancel])
  calc ∫ z, boxKernelNd n (x - z) * mollifierNd n η z
      ≤ ∫ z, mollifierNd n η z :=
        integral_mono hint_sub (mollifierNd_integrable hη) fun z ↦
          mul_le_of_le_one_left ((mollifierNd_radial n η).nonneg z) (boxKernelNd_le_one n _)
    _ = 1 := mollifierNd_integral_eq_one hη

/-- Vanishing of `smoothKernelNd n η` outside `ball 0 (1/2 + η)`. -/
theorem smoothKernelNd_eq_zero_of_le {n : ℕ} {η : ℝ} (hη : 0 < η)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : 1 / 2 + η ≤ ‖x‖) :
    smoothKernelNd n η x = 0 := by
  rw [smoothKernelNd]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : ‖y‖ ≤ 1 / 2
  · have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
    have hnot : x - y ∉ Function.support (mollifierNd n η) := by
      rw [mollifierNd_support hη, Metric.mem_ball, dist_zero_right, not_lt]; linarith
    rw [Function.notMem_support.mp hnot, mul_zero]
  · have hbox : boxKernelNd n y = 0 := by
      dsimp [boxKernelNd]; exact ite_eq_right_iff.mpr fun hle ↦ (hy (by linarith)).elim
    rw [hbox, zero_mul]

private lemma smoothKernelNd_eq_one_of_le {n : ℕ} {η : ℝ} (hη : 0 < η) {x : EN n}
    (hx : ‖x‖ ≤ 1 / 2 - η) : smoothKernelNd n η x = 1 := by
  rw [smoothKernelNd_eq_swap]
  have heq : (fun z ↦ boxKernelNd n (x - z) * mollifierNd n η z) = mollifierNd n η := by
    ext z
    by_cases hz : z ∈ Function.support (mollifierNd n η)
    · rw [mollifierNd_support hη, Metric.mem_ball, dist_zero_right] at hz
      have hnorm : ‖x - z‖ ≤ 1 / 2 := (norm_sub_le x z).trans (by linarith)
      have hbox : boxKernelNd n (x - z) = 1 := by
        dsimp [boxKernelNd]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (by linarith)).elim
      rw [hbox, one_mul]
    · rw [Function.notMem_support.mp hz, mul_zero]
  rw [heq]; exact mollifierNd_integral_eq_one hη

/-- Compact support of `smoothKernelNd n η`. -/
theorem smoothKernelNd_hasCompactSupport {n : ℕ} {η : ℝ} (hη : 0 < η) :
    HasCompactSupport (smoothKernelNd n η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EN n) (1 / 2 + η))
    fun _ hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hlt
      exact hx (smoothKernelNd_eq_zero_of_le hη hlt.le)

/-- Integrability of `smoothKernelNd n η` on `ℝ^{n+1}`. -/
theorem smoothKernelNd_integrable {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Integrable (smoothKernelNd n η) :=
  (smoothKernelNd_contDiff hη).continuous.integrable_of_hasCompactSupport
    (smoothKernelNd_hasCompactSupport hη)

/-- Decay of `smoothKernelNd n η` to `0` at infinity (`Tendsto ... (cocompact _) (𝓝 0)`). -/
theorem smoothKernelNd_tendsto_cocompact {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Tendsto (smoothKernelNd n η) (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro δ hδ
  refine Filter.mem_of_superset
    (isCompact_closedBall (0 : EN n) (1 / 2 + η)).compl_mem_cocompact fun x hx ↦ ?_
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simpa [smoothKernelNd_eq_zero_of_le hη hx.le] using hδ

/-- `L¹` convergence `‖ρ_η - ρ_0‖_{L¹(ℝ^{n+1})} → 0` as `η → 0⁺`. -/
theorem tendsto_smoothKernelNd_L1 (n : ℕ) :
    Tendsto
      (fun η ↦ ∫ x : EuclideanSpace ℝ (Fin (n + 1)), |smoothKernelNd n η x - boxKernelNd n x|)
      (𝓝[>] 0) (𝓝 0) := by
  let d := Module.finrank ℝ (EN n)
  let V₁ : ℝ := volume.real (Metric.closedBall (0 : EN n) 1)
  let bound : ℝ → ℝ := fun η ↦ ((1 / 2 + η) ^ d - (1 / 2 - η) ^ d) * V₁
  have hbound_tend : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous bound := by fun_prop
    exact (show bound 0 = 0 by dsimp [bound]; ring) ▸ ht.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (eventually_nhdsWithin_of_forall fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η ⟨hη0, _⟩
  let A : Set (EN n) := Metric.closedBall 0 (1 / 2 + η) \ Metric.closedBall 0 (1 / 2 - η)
  have hA_meas : MeasurableSet A :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hA_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff hA_meas]
    exact integrableOn_const ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  have hint_lhs : Integrable (fun x : EN n ↦ |smoothKernelNd n η x - boxKernelNd n x|) :=
    ((smoothKernelNd_integrable hη0).sub (boxKernelNd_integrable n)).norm
  have hle_pt (x : EN n) :
      |smoothKernelNd n η x - boxKernelNd n x| ≤ A.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      exact abs_le.mpr ⟨by linarith [(smoothKernelNd_radial hη0).nonneg x, boxKernelNd_le_one n x],
        by linarith [smoothKernelNd_le_one hη0 x, (boxKernelNd_radial n).nonneg x]⟩
    · rw [indicator_of_notMem hxA]
      have hxA' : ¬(‖x‖ ≤ 1 / 2 + η ∧ ¬‖x‖ ≤ 1 / 2 - η) := by
        simpa [A, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right] using hxA
      by_cases hx_out : 1 / 2 + η < ‖x‖
      · have hbox : boxKernelNd n x = 0 := by
          dsimp [boxKernelNd]; exact ite_eq_right_iff.mpr fun hle ↦ ((by linarith : ¬‖x‖ ≤
            1 / 2) hle).elim
        simp [smoothKernelNd_eq_zero_of_le hη0 hx_out.le, hbox]
      · have hx_in : ‖x‖ ≤ 1 / 2 - η := by
          by_contra! hgt; exact hxA' ⟨not_lt.mp hx_out, not_le.mpr hgt⟩
        have hbox : boxKernelNd n x = 1 := by
          dsimp [boxKernelNd]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (by linarith)).elim
        simp [smoothKernelNd_eq_one_of_le hη0 hx_in, hbox]
  refine (integral_mono hint_lhs hA_int hle_pt).trans_eq ?_
  rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hsub : Metric.closedBall (0 : EN n) (1 / 2 - η) ⊆ Metric.closedBall 0 (1 / 2 + η) :=
    Metric.closedBall_subset_closedBall (by linarith)
  rw [measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) measure_closedBall_lt_top.ne,
    Measure.addHaar_closedBall' volume (0 : EN n) (by linarith : 0 ≤ 1 / 2 + η),
    Measure.addHaar_closedBall' volume (0 : EN n) (by linarith : 0 ≤ 1 / 2 - η),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  dsimp [bound, V₁, d]; rw [Measure.real_def]; ring

end MollifierAndCanizo

section CompactHeatSemigroup

/-- Extension by `0` outside a set `K` of a continuous function `f : C(K, ℝ)`. -/
@[expose] def compactExtSet {X : Type*} [TopologicalSpace X] (K : Set X) (f : C(K, ℝ))
    (x : X) : ℝ :=
  let _ := Classical.propDecidable
  if hx : x ∈ K then f ⟨x, hx⟩ else 0

/-- Evaluation of `compactExtSet K f` on points `x ∈ K`. -/
@[simp]
theorem compactExtSet_of_mem {X : Type*} [TopologicalSpace X] {K : Set X} (f : C(K, ℝ))
    {x : X} (hx : x ∈ K) : compactExtSet K f x = f ⟨x, hx⟩ := by
  simp [compactExtSet, hx]

/-- Uniform bound `|compactExtSet K f x| ≤ ‖f‖`. -/
theorem abs_compactExtSet_le {X : Type*} [TopologicalSpace X] {K : Set X} [CompactSpace K]
    (f : C(K, ℝ)) (x : X) : |compactExtSet K f x| ≤ ‖f‖ := by
  by_cases hx : x ∈ K
  · rw [compactExtSet_of_mem f hx]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
  · simp [compactExtSet, hx, norm_nonneg]

private lemma compactExtSet_sub_abs_le {X : Type*} [TopologicalSpace X] {K : Set X}
    [CompactSpace K] (f : C(K, ℝ)) (z : X) (x : K) :
    |compactExtSet K f z - f x| ≤ 2 * ‖f‖ :=
  (abs_sub _ _).trans (by
    linarith [abs_compactExtSet_le f z, show |f x| ≤ ‖f‖ by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x])

private lemma continuousOn_compactExtSet {X : Type*} [TopologicalSpace X] {K : Set X}
    (f : C(K, ℝ)) : ContinuousOn (compactExtSet K f) K :=
  continuousOn_iff_continuous_domRestrict.mpr
    (f.continuous.congr fun ⟨_, hx⟩ ↦ (compactExtSet_of_mem f hx).symm)

private lemma nonlocalCompactCLM_integrand_int {X : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K)
    (hK_vol : volume K ≠ ⊤) {ρ : X → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    {Mρ : ℝ} (hρ_bdd : ∀ x, ρ x ≤ Mρ) (hMρ : 0 ≤ Mρ) (f : C(K, ℝ)) (x : K) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    IntegrableOn (fun z : X ↦ ρ (z - x) * (compactExtSet K f z - f x)) K := by
  intro _
  refine Integrable.mono' (integrableOn_const (C := Mρ * (2 * ‖f‖)) hK_vol)
    (((hρ_cont.comp (continuous_id.sub continuous_const)).continuousOn.mul
      ((continuousOn_compactExtSet f).sub continuousOn_const)).aestronglyMeasurable
      hK.isClosed.measurableSet)
    (ae_restrict_of_forall_mem hK.isClosed.measurableSet fun z _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn _)]
  exact mul_le_mul (hρ_bdd _) (compactExtSet_sub_abs_le f z x) (abs_nonneg _) hMρ

/-- Bounded linear operator on `C(K, ℝ)` corresponding to the regional nonlocal operator
`L_K^ρ` for a compact domain `K` and bounded continuous nonnegative kernel `ρ`. -/
def nonlocalCompactCLM {X : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] (K : Set X) (hK : IsCompact K) (hK_vol : volume K ≠ ⊤)
    (ρ : X → ℝ) (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) {Mρ : ℝ}
    (hρ_bdd : ∀ x, ρ x ≤ Mρ) (hMρ : 0 ≤ Mρ) : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : Fact (volume K < ⊤) := ⟨hK_vol.lt_top⟩
  let opFun : C(K, ℝ) → K → ℝ := fun f x ↦ ∫ z in K, ρ (z - x) * (compactExtSet K f z - f x)
  have hop_cont (f : C(K, ℝ)) : Continuous (opFun f) := by
    refine MeasureTheory.continuous_of_dominated (μ := volume.restrict K)
      (bound := fun _ ↦ Mρ * (2 * ‖f‖))
      (fun x ↦ (((hρ_cont.comp (continuous_id.sub continuous_const)).continuousOn.mul
        ((continuousOn_compactExtSet f).sub continuousOn_const)).aestronglyMeasurable
        hK.isClosed.measurableSet))
      (fun x ↦ ae_restrict_of_forall_mem hK.isClosed.measurableSet fun z _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn _)]
        exact mul_le_mul (hρ_bdd _) (compactExtSet_sub_abs_le f z x) (abs_nonneg _) hMρ)
      (integrableOn_const hK_vol)
      (ae_restrict_of_forall_mem hK.isClosed.measurableSet fun z _ ↦
        (hρ_cont.comp (continuous_const.sub continuous_subtype_val)).mul
          (continuous_const.sub f.continuous))
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨opFun f, hop_cont f⟩
      map_add' := fun f g ↦ by
        ext x
        have hf := nonlocalCompactCLM_integrand_int hK hK_vol hρ_cont hρ_nn hρ_bdd hMρ f x
        have hg := nonlocalCompactCLM_integrand_int hK hK_vol hρ_cont hρ_nn hρ_bdd hMρ g x
        change ∫ z in K, ρ (z - x) * (compactExtSet K (f + g) z - (f x + g x)) =
            (∫ z in K, ρ (z - x) * (compactExtSet K f z - f x)) +
            ∫ z in K, ρ (z - x) * (compactExtSet K g z - g x)
        rw [← integral_add hf hg]
        refine setIntegral_congr_fun hK.isClosed.measurableSet fun z hz ↦ ?_
        rw [compactExtSet_of_mem (f + g) hz, compactExtSet_of_mem f hz, compactExtSet_of_mem g hz]
        simp [ContinuousMap.add_apply]; ring
      map_smul' := fun c f ↦ by
        ext x
        change ∫ z in K, ρ (z - x) * (compactExtSet K (c • f) z - c * f x) =
            c * ∫ z in K, ρ (z - x) * (compactExtSet K f z - f x)
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hK.isClosed.measurableSet fun z hz ↦ ?_
        rw [compactExtSet_of_mem (c • f) hz, compactExtSet_of_mem f hz]
        simp [ContinuousMap.smul_apply]; ring }
    (2 * Mρ * volume.real K) fun f ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      change |∫ z in K, ρ (z - x) * (compactExtSet K f z - f x)| ≤
        (2 * Mρ * volume.real K) * ‖f‖
      have hnorm : ‖∫ z in K, ρ (z - x) * (compactExtSet K f z - f x)‖ ≤
          ∫ _ in K, Mρ * (2 * ‖f‖) :=
        norm_integral_le_of_norm_le (integrableOn_const hK_vol)
          (ae_restrict_of_forall_mem hK.isClosed.measurableSet fun z _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn _)]
            exact mul_le_mul (hρ_bdd _) (compactExtSet_sub_abs_le f z x) (abs_nonneg _) hMρ)
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans_eq (by rw [setIntegral_const, smul_eq_mul]; ring)

/-- Pointwise evaluation of `nonlocalCompactCLM` agrees with `nonlocalOp K ρ`. -/
theorem nonlocalCompactCLM_apply {X : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K) (hK_vol : volume K ≠ ⊤)
    {ρ : X → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) {Mρ : ℝ}
    (hρ_bdd : ∀ x, ρ x ≤ Mρ) (hMρ : 0 ≤ Mρ) (f : C(K, ℝ)) (x : K) :
    nonlocalCompactCLM K hK hK_vol ρ hρ_cont hρ_nn hρ_bdd hMρ f x =
      nonlocalOp K ρ (compactExtSet K f) x := by
  change (∫ z in K, ρ (z - x) * (compactExtSet K f z - f x)) =
    nonlocalOp K ρ (compactExtSet K f) x
  rw [nonlocalOp_def, compactExtSet_of_mem f x.2]

/-- Contraction bound `‖exp(t L) f₀‖ ≤ ‖f₀‖` for `t ≥ 0` on `C(K, ℝ)`. -/
theorem norm_exp_nonlocalCompactCLM_le {X : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {K : Set X} (hK : IsCompact K) (hK_vol : volume K ≠ ⊤)
    {ρ : X → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) {Mρ : ℝ}
    (hρ_bdd : ∀ x, ρ x ≤ Mρ) (hMρ : 0 ≤ Mρ) (f₀ : C(K, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ‖NormedSpace.exp (t • nonlocalCompactCLM K hK hK_vol ρ hρ_cont hρ_nn hρ_bdd hMρ) f₀‖ ≤
      ‖f₀‖ := by
  intro _
  let L := nonlocalCompactCLM K hK hK_vol ρ hρ_cont hρ_nn hρ_bdd hMρ
  let Λ : ℝ := Mρ * volume.real K
  let P : C(K, ℝ) →L[ℝ] C(K, ℝ) := L + Λ • ContinuousLinearMap.id ℝ C(K, ℝ)
  have hΛ : 0 ≤ Λ := mul_nonneg hMρ ENNReal.toReal_nonneg
  have hP_norm : ‖P‖ ≤ Λ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hΛ fun f ↦ ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg hΛ (norm_nonneg f))]
    intro x
    have hcρ : ContinuousOn (fun z : X ↦ ρ (z - x)) K :=
      (hρ_cont.comp (continuous_id.sub continuous_const)).continuousOn
    have hint1 : IntegrableOn (fun z : X ↦ ρ (z - x) * compactExtSet K f z) K :=
      (hcρ.mul (continuousOn_compactExtSet f)).integrableOn_compact hK
    have hint2 : IntegrableOn (fun z : X ↦ ρ (z - x) * f x) K :=
      (hcρ.mul continuousOn_const).integrableOn_compact hK
    have hint_ρ : IntegrableOn (fun z : X ↦ ρ (z - x)) K := hcρ.integrableOn_compact hK
    have hP_eq : P f x =
        (∫ z in K, ρ (z - x) * compactExtSet K f z) + (Λ - ∫ z in K, ρ (z - x)) * f x := by
      change (∫ z in K, ρ (z - x) * (compactExtSet K f z - f x)) + Λ * f x = _
      have hsub : (∫ z in K, ρ (z - x) * (compactExtSet K f z - f x)) =
          (∫ z in K, ρ (z - x) * compactExtSet K f z) - ∫ z in K, ρ (z - x) * f x := by
        rw [← integral_sub hint1 hint2]
        exact setIntegral_congr_fun hK.isClosed.measurableSet fun z _ ↦ by ring
      rw [hsub, integral_mul_const]; ring
    have hQ_le : ∫ z in K, ρ (z - x) ≤ Λ := by
      have hle := setIntegral_mono_on hint_ρ (integrableOn_const hK_vol)
        hK.isClosed.measurableSet fun z _ ↦ hρ_bdd _
      simpa [Λ, setIntegral_const, smul_eq_mul, mul_comm] using hle
    have h1 : |∫ z in K, ρ (z - x) * compactExtSet K f z| ≤ (∫ z in K, ρ (z - x)) * ‖f‖ := by
      have hnorm : ‖∫ z in K, ρ (z - x) * compactExtSet K f z‖ ≤
          ∫ z in K, ρ (z - x) * ‖f‖ := by
        refine norm_integral_le_of_norm_le (hint_ρ.mul_const ‖f‖)
          (ae_restrict_of_forall_mem hK.isClosed.measurableSet fun z _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn (z - x))]
        exact mul_le_mul_of_nonneg_left (abs_compactExtSet_le f z) (hρ_nn (z - x))
      rwa [Real.norm_eq_abs, integral_mul_const] at hnorm
    have h2 : |f x| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
    rw [Real.norm_eq_abs, hP_eq]
    calc |(∫ z in K, ρ (z - x) * compactExtSet K f z) + (Λ - ∫ z in K, ρ (z - x)) * f x|
        ≤ |∫ z in K, ρ (z - x) * compactExtSet K f z| + |(Λ - ∫ z in K, ρ (z - x)) * f x| :=
          abs_add_le _ _
      _ = |∫ z in K, ρ (z - x) * compactExtSet K f z| + (Λ - ∫ z in K, ρ (z - x)) * |f x| := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hQ_le)]
      _ ≤ (∫ z in K, ρ (z - x)) * ‖f‖ + (Λ - ∫ z in K, ρ (z - x)) * ‖f‖ := by gcongr
      _ = Λ * ‖f‖ := by ring
  let +nondep : NormedAlgebra ℚ (C(K, ℝ) →L[ℝ] C(K, ℝ)) := .restrictScalars ℚ ℝ _
  have hsplit : t • L = t • P + (-t * Λ) • (1 : C(K, ℝ) →L[ℝ] C(K, ℝ)) := by
    have hL : L = P - Λ • (1 : C(K, ℝ) →L[ℝ] C(K, ℝ)) := by ext f x; simp [P, sub_eq_add_neg]
    rw [hL, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]; ring_nf
  have hexp_eq : NormedSpace.exp (t • L) = Real.exp (-t * Λ) • NormedSpace.exp (t • P) := by
    rw [hsplit, NormedSpace.exp_add_of_commute (((Commute.one_right P).smul_left t).smul_right _),
      NormedSpace.exp_real_smul_one, Algebra.smul_def]
    simp [Algebra.algebraMap_eq_smul_one]
  have hexp_P : ‖NormedSpace.exp (t • P)‖ ≤ Real.exp (Λ * t) := by
    refine (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le P t).trans ?_
    rw [Real.exp_le_exp, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hP_norm ht
  calc ‖NormedSpace.exp (t • L) f₀‖
      ≤ ‖NormedSpace.exp (t • L)‖ * ‖f₀‖ := (NormedSpace.exp (t • L)).le_opNorm f₀
    _ = (Real.exp (-t * Λ) * ‖NormedSpace.exp (t • P)‖) * ‖f₀‖ := by
        rw [hexp_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    _ ≤ (Real.exp (-t * Λ) * Real.exp (Λ * t)) * ‖f₀‖ := by gcongr
    _ = ‖f₀‖ := by rw [← Real.exp_add, show -t * Λ + Λ * t = 0 by ring, Real.exp_zero, one_mul]

/-- Time derivative `HasDerivAt` of `τ ↦ exp(τ • nonlocalCompactCLM ...) f₀ x`. -/
theorem hasDerivAt_exp_nonlocalCompactCLM {X : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K)
    (hK_vol : volume K ≠ ⊤) {ρ : X → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) {Mρ : ℝ}
    (hρ_bdd : ∀ x, ρ x ≤ Mρ) (hMρ : 0 ≤ Mρ) (f₀ : C(K, ℝ)) (x : K) (t : ℝ) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let L := nonlocalCompactCLM K hK hK_vol ρ hρ_cont hρ_nn hρ_bdd hMρ
    HasDerivAt (fun τ ↦ NormedSpace.exp (τ • L) f₀ x)
      (nonlocalOp K ρ (compactExtSet K (NormedSpace.exp (t • L) f₀)) x) t := by
  intro _ L
  have h1 := (ContinuousLinearMap.apply ℝ C(K, ℝ) f₀).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' L t)
  exact ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t h1).congr_deriv
    (nonlocalCompactCLM_apply hK hK_vol hρ_cont hρ_nn hρ_bdd hMρ _ x)

/-- Joint continuity of `(x, t) ↦ compactExtSet K (exp(t • L) f₀) x` on `K × [0, ∞)`. -/
theorem continuousOn_exp_nonlocalCompactCLM {X : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K)
    (hK_vol : volume K ≠ ⊤) {ρ : X → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) {Mρ : ℝ}
    (hρ_bdd : ∀ x, ρ x ≤ Mρ) (hMρ : 0 ≤ Mρ) (f₀ : C(K, ℝ)) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let L := nonlocalCompactCLM K hK hK_vol ρ hρ_cont hρ_nn hρ_bdd hMρ
    ContinuousOn (Function.uncurry fun x (t : ℝ) ↦ compactExtSet K (NormedSpace.exp (t • L) f₀) x)
      (K ×ˢ Ici (0 : ℝ)) := by
  intro _ L
  have hsem : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • L) f₀) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      ((ContinuousLinearMap.apply ℝ C(K, ℝ) f₀).hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_exp_smul_const' L τ)).continuousAt
  have hprod : Continuous (fun p : K × Ici (0 : ℝ) ↦ NormedSpace.exp ((p.2 : ℝ) • L) f₀ p.1) :=
    continuous_eval.comp ((hsem.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst)
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous fun p : ↥(K ×ˢ Ici (0 : ℝ)) ↦
      NormedSpace.exp ((p.1.2 : ℝ) • L) f₀ ⟨p.1.1, (mem_prod.mp p.2).1⟩ :=
    hprod.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
      fun p ↦ (mem_prod.mp p.2).1).prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
        fun p ↦ (mem_prod.mp p.2).2))
  exact Continuous.congr hcont fun p ↦ (compactExtSet_of_mem _ (mem_prod.mp p.2).1).symm

/-- Intertwining property `T (exp(t • L) f) = exp(t • L) (T f)` when `T * L = L * T`. -/
theorem commute_exp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T L : E →L[ℝ] E} (hcomm : T * L = L * T) (t : ℝ) (f : E) :
    T (NormedSpace.exp (t • L) f) = NormedSpace.exp (t • L) (T f) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hc : Commute T (NormedSpace.exp (t • L)) :=
    Commute.exp_right ((Commute.smul_right hcomm t))
  change (T * NormedSpace.exp (t • L)) f = (NormedSpace.exp (t • L) * T) f
  rw [hc.eq]

end CompactHeatSemigroup

end Papers.arxiv_2507_19023
