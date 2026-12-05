module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.BogovskiiShell

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Cut-Off Energy Identity and Ball Energy Monotonicity

This module formalizes the local ball energy functional `f(ρ)` (line 610), the cut-off integration
by parts identity `\eqref{ine3.1}` (lines 560–567), and the gradient Young absorption bound
`\eqref{ine3.2}` (lines 569–575) of Dong–Zhang (`arXiv:2504.17285v1`).

## Main declarations

* `Papers.«arxiv-2504.17285».frobInner`, `Papers.«arxiv-2504.17285».frobNormSq`,
  `Papers.«arxiv-2504.17285».outerProd`: Hilbert–Schmidt inner product and rank-one outer product
  on `ℝ³`.
* `Papers.«arxiv-2504.17285».energyBall`, `Papers.«arxiv-2504.17285».energyBall_nonneg`,
  `Papers.«arxiv-2504.17285».monotoneOn_energyBall`: local ball energy functional and radial
  monotonicity on `[R, 2R]`.
* `Papers.«arxiv-2504.17285».energy_identity_cutoff`: exact cut-off energy identity
  (`\eqref{ine3.1}`).
* `Papers.«arxiv-2504.17285».grad_cutoff_young_bound`: Young inequality absorption
  (`\eqref{ine3.2}`).

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 3,
  `\eqref{ine3.1}`–`\eqref{ine3.2}` (lines 559–575) and line 610.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Topology

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## Hilbert–Schmidt Inner Product and Rank-One Outer Product on `ℝ³` -/

/-- Hilbert–Schmidt (Frobenius) inner product `A : B = ∑_{i,j} A_{ij} B_{ij}` of two continuous
linear operators on `ℝ³`. -/
def frobInner (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin 3, ⟪A (EuclideanSpace.single j 1), B (EuclideanSpace.single j 1)⟫_ℝ

/-- Definitional unfolding of `frobInner`. -/
theorem frobInner_def (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    frobInner A B =
      ∑ j : Fin 3, ⟪A (EuclideanSpace.single j 1), B (EuclideanSpace.single j 1)⟫_ℝ :=
  rfl

/-- Hilbert–Schmidt (Frobenius) norm squared `|A|² = A : A` of a linear operator on `ℝ³`. -/
def frobNormSq (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℝ :=
  frobInner A A

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    frobNormSq A = frobInner A A :=
  rfl

/-- Rank-one outer product `(a ⊗ b)(h) = ⟪b, h⟫ a` on `ℝ³`. -/
def outerProd (a b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (innerSL ℝ b).smulRight a

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def (a b : EuclideanSpace ℝ (Fin 3)) :
    outerProd a b = (innerSL ℝ b).smulRight a :=
  rfl

@[simp, grind =]
theorem outerProd_apply (a b h : EuclideanSpace ℝ (Fin 3)) :
    outerProd a b h = ⟪b, h⟫_ℝ • a :=
  rfl

theorem frobInner_eq_sum (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    frobInner A B =
      ∑ i : Fin 3, ∑ j : Fin 3,
        A (EuclideanSpace.single j 1) i * B (EuclideanSpace.single j 1) i := by
  rw [frobInner_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

theorem frobNormSq_eq_sum_sq (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    frobNormSq A =
      ∑ i : Fin 3, ∑ j : Fin 3, (A (EuclideanSpace.single j 1) i) ^ 2 := by
  rw [frobNormSq_def, frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem frobNormSq_nonneg (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

theorem opNorm_sq_le_frobNormSq (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ‖A‖ ^ 2 ≤ frobNormSq A := by
  have hbound : ‖A‖ ≤ Real.sqrt (frobNormSq A) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h ↦ ?_
    have hh_sum : h = ∑ j : Fin 3, h j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
    have hAh : A h = ∑ j : Fin 3, h j • A (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hh_sum, map_sum]
      simp [map_smul]
    have hnorm_le : ‖A h‖ ≤ ∑ j : Fin 3, |h j| * ‖A (EuclideanSpace.single j 1)‖ := by
      rw [hAh]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
      (fun j ↦ |h j|) (fun j ↦ ‖A (EuclideanSpace.single j 1)‖)
    have hh_norm : ∑ j : Fin 3, |h j| ^ 2 = ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hA_norm : ∑ j : Fin 3, ‖A (EuclideanSpace.single j 1)‖ ^ 2 = frobNormSq A := by
      rw [frobNormSq_def, frobInner_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_self_eq_norm_sq]
    rw [hh_norm, hA_norm, Real.sqrt_sq (norm_nonneg h)] at hcs
    linarith [mul_comm ‖h‖ (Real.sqrt (frobNormSq A))]
  calc ‖A‖ ^ 2 ≤ (Real.sqrt (frobNormSq A)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg A) hbound 2
    _ = frobNormSq A := Real.sq_sqrt (frobNormSq_nonneg A)

theorem frobNormSq_le_three_mul_opNorm_sq
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    frobNormSq A ≤ 3 * ‖A‖ ^ 2 := by
  rw [frobNormSq_def, frobInner_def]
  have heach (j : Fin 3) : ⟪A (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫_ℝ ≤
      ‖A‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    have h1 : ‖A (EuclideanSpace.single j 1)‖ ≤ ‖A‖ := by
      calc ‖A (EuclideanSpace.single j 1)‖ ≤ ‖A‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            A.le_opNorm _
        _ = ‖A‖ := by rw [PiLp.norm_single, norm_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ∑ j : Fin 3, ⟪A (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫_ℝ
      ≤ ∑ _ : Fin 3, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ heach j
    _ = 3 * ‖A‖ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]

theorem norm_outerProd (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖outerProd a b‖ = ‖a‖ * ‖b‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [outerProd_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪b, h⟫_ℝ| * ‖a‖ ≤ (‖b‖ * ‖h‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm b h) (norm_nonneg a)
      _ = (‖a‖ * ‖b‖) * ‖h‖ := by ring
  · by_cases hb : b = 0
    · simp [hb]
    · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hle := (outerProd a b).le_opNorm b
      rw [outerProd_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖b‖)] at hle
      have hmul : (‖a‖ * ‖b‖) * ‖b‖ ≤ ‖outerProd a b‖ * ‖b‖ := by linarith [sq ‖b‖]
      exact le_of_mul_le_mul_right hmul hb_pos

theorem frobNormSq_outerProd (a b : EuclideanSpace ℝ (Fin 3)) :
    frobNormSq (outerProd a b) = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [frobNormSq_eq_sum_sq]
  have hentry (i j : Fin 3) :
      (outerProd a b (EuclideanSpace.single j 1) i) ^ 2 = (a i) ^ 2 * (b j) ^ 2 := by
    rw [outerProd_apply, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul]
    simp; ring
  simp_rw [hentry, ← Finset.mul_sum, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]

theorem abs_frobInner_le_three_mul_opNorm
    (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    |frobInner A B| ≤ 3 * (‖A‖ * ‖B‖) := by
  rw [frobInner_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have heach (j : Fin 3) :
      |⟪A (EuclideanSpace.single j 1), B (EuclideanSpace.single j 1)⟫_ℝ| ≤ ‖A‖ * ‖B‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hA : ‖A (EuclideanSpace.single j 1)‖ ≤ ‖A‖ := by
      simpa [PiLp.norm_single] using A.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    have hB : ‖B (EuclideanSpace.single j 1)‖ ≤ ‖B‖ := by
      simpa [PiLp.norm_single] using B.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    exact mul_le_mul hA hB (norm_nonneg _) (norm_nonneg A)
  calc ∑ j : Fin 3, |⟪A (EuclideanSpace.single j 1), B (EuclideanSpace.single j 1)⟫_ℝ|
      ≤ ∑ _ : Fin 3, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun j _ ↦ heach j
    _ = 3 * (‖A‖ * ‖B‖) := by simp [Finset.sum_const, Fintype.card_fin]

/-! ## Ball Energy Functional and Monotonicity -/

/-- Local ball energy functional `f(ρ)` from Section 3 (line 610) of Dong–Zhang:
`‖u‖_{L⁶(B_ρ)}² + ‖v‖_{L⁶(B_ρ)}² + ‖θ - \overline{θ}_R‖_{L⁶(B_ρ)}² + ‖∇u‖_{L²(B_ρ)}² +
‖∇v‖_{L²(B_ρ)}² + ‖∇θ‖_{L²(B_ρ)}²`. -/
def energyBall (R ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  MeasureTheory.lpNorm u 6 (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
    MeasureTheory.lpNorm v 6 (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
    MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) 6
      (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
    MeasureTheory.lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
    MeasureTheory.lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
    MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 ρ)) ^ 2

/-- Definitional unfolding of `energyBall`. -/
theorem energyBall_def (R ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    energyBall R ρ u v θ =
      MeasureTheory.lpNorm u 6 (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
        MeasureTheory.lpNorm v 6 (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) 6
          (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
        MeasureTheory.lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
        MeasureTheory.lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 ρ)) ^ 2 +
        MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 ρ)) ^ 2 :=
  rfl

/-- Nonnegativity of `energyBall`. -/
theorem energyBall_nonneg (R ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ energyBall R ρ u v θ := by
  rw [energyBall_def]
  positivity

private lemma lpNorm_sq_mono_ball {F : Type*} [NormedAddCommGroup F] {f : Euc3 → F}
    (hf : Continuous f) (p : ℝ≥0∞) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    lpNorm f p (volume.restrict (Metric.ball 0 ρ₁)) ^ 2 ≤
      lpNorm f p (volume.restrict (Metric.ball 0 ρ₂)) ^ 2 := by
  have hmem : MemLp f p (volume.restrict (Metric.ball 0 ρ₂)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc3) ρ₂)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc3) |ρ₂|).exists_bound_of_continuousOn
      hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable.restrict M ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hM x (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.le.trans (le_abs_self ρ₂))
  have hrest : volume.restrict (Metric.ball (0 : Euc3) ρ₁) ≤
      volume.restrict (Metric.ball (0 : Euc3) ρ₂) :=
    Measure.restrict_mono (Metric.ball_subset_ball hρ) le_rfl
  have hle : lpNorm f p (volume.restrict (Metric.ball 0 ρ₁)) ≤
      lpNorm f p (volume.restrict (Metric.ball 0 ρ₂)) :=
    ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne (eLpNorm_mono_measure f hrest)
  exact pow_le_pow_left₀ lpNorm_nonneg hle 2

/-- Radial monotonicity of `energyBall` on `[R, 2R]` for `C¹` fields. -/
theorem monotoneOn_energyBall {R : ℝ} (_hR : 0 < R)
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hθ : ContDiff ℝ 1 θ) :
    MonotoneOn (fun ρ ↦ energyBall R ρ u v θ) (Set.Icc R (2 * R)) := by
  intro ρ₁ _ ρ₂ _ hρ
  have hfu : Continuous (fderiv ℝ u) := (contDiff_one_iff_fderiv.mp hu).2
  have hfv : Continuous (fderiv ℝ v) := (contDiff_one_iff_fderiv.mp hv).2
  have hgθ : Continuous (gradient θ) :=
    (InnerProductSpace.toDual ℝ Euc3).symm.continuous.comp (contDiff_one_iff_fderiv.mp hθ).2
  dsimp only
  rw [energyBall_def, energyBall_def]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (lpNorm_sq_mono_ball hu.continuous 6 hρ)
    (lpNorm_sq_mono_ball hv.continuous 6 hρ))
    (lpNorm_sq_mono_ball (hθ.continuous.sub continuous_const) 6 hρ))
    (lpNorm_sq_mono_ball hfu 2 hρ))
    (lpNorm_sq_mono_ball hfv 2 hρ))
    (lpNorm_sq_mono_ball hgθ 2 hρ)

/-! ## Coordinate Calculus and Integration by Parts -/

private def partialCoord (j : Fin 3) (f : Euc3 → ℝ) (x : Euc3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

private lemma contDiff_partialCoord_infty (j : Fin 3) {f : Euc3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialCoord j f) :=
  ((hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const)

private lemma contDiff_coord_vec {u : Euc3 → Euc3} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    ContDiff ℝ ∞ (fun y : Euc3 ↦ u y i) :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (n := ∞) (i := i)).comp hu

private lemma contDiff_gradient_infty {f : Euc3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  hf.gradient_right (m := (∞ : ℕ∞ω)) (by simp)

private lemma hasCompactSupport_fderiv_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Euc3 → F} (hcf : HasCompactSupport f) :
    HasCompactSupport (fderiv ℝ f) :=
  HasCompactSupport.of_support_subset_isCompact hcf.isCompact fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hnot
    exact hx (fderiv_of_notMem_tsupport ℝ hnot)

private lemma hasCompactSupport_partialCoord {f : Euc3 → ℝ} (hcf : HasCompactSupport f)
    (j : Fin 3) : HasCompactSupport (partialCoord j f) :=
  HasCompactSupport.of_support_subset_isCompact hcf.isCompact fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hnot
    exact hx (by simp [partialCoord, fderiv_of_notMem_tsupport ℝ hnot])

private lemma hasCompactSupport_inner_right {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f g : Euc3 → F} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ ⟪f x, g x⟫_ℝ) :=
  HasCompactSupport.of_support_subset_isCompact hg.isCompact fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hnot
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])

private lemma integrable_of_cd0_cs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc3 → F} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    Integrable f volume :=
  hf.continuous.integrable_of_hasCompactSupport hcf

private lemma integrable_of_cont_cs {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (hcf : HasCompactSupport f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport hcf

private lemma continuous_integrableOn_ball {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (t : ℝ) :
    IntegrableOn f (Metric.ball 0 t) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).mono_set
    ball_subset_closedBall

private lemma integrable_fun_add {f g : Euc3 → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x ↦ f x + g x) volume :=
  hf.add hg

private lemma continuous_frobInner {A B : Euc3 → Euc3 →L[ℝ] Euc3}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ frobInner (A x) (B x)) :=
  continuous_finsetSum _ fun _ _ ↦
    (hA.clm_apply continuous_const).inner (hB.clm_apply continuous_const)

private lemma continuous_frobNormSq {A : Euc3 → Euc3 →L[ℝ] Euc3} (hA : Continuous A) :
    Continuous (fun x ↦ frobNormSq (A x)) :=
  continuous_frobInner hA hA

private lemma continuous_outerProd {a b : Euc3 → Euc3} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x ↦ outerProd (a x) (b x)) :=
  ((ContinuousLinearMap.smulRightL ℝ Euc3 Euc3).isBoundedBilinearMap.continuous).comp
    (((innerSL ℝ).continuous.comp hb).prodMk ha)

private lemma partialCoord_mul {f g : Euc3 → ℝ} {x : Euc3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialCoord j (fun y ↦ f y * g y) x =
      partialCoord j f x * g x + f x * partialCoord j g x := by
  change fderiv ℝ (f * g) x (EuclideanSpace.single j 1) = _
  rw [fderiv_mul hf hg]; simp [partialCoord]; ring

private lemma gradient_apply_eq_partialCoord (f : Euc3 → ℝ) (x : Euc3) (j : Fin 3) :
    gradient f x j = partialCoord j f x := by
  have h1 := EuclideanSpace.inner_single_right j (1 : ℝ) (gradient f x)
  simp only [one_mul, starRingEnd_apply, star_trivial] at h1
  rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]; rfl

private lemma inner_gradient_eq_sum_partialCoord (f : Euc3 → ℝ) (u : Euc3) (x : Euc3) :
    ⟪gradient f x, u⟫_ℝ = ∑ j : Fin 3, partialCoord j f x * u j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gradient_apply_eq_partialCoord, mul_comm]; rfl

private lemma directionalConvection_apply_eq_sum_partialCoord {u w : Euc3 → Euc3} {x : Euc3}
    (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    directionalConvection u w x i = ∑ j : Fin 3, u x j * partialCoord j (fun y ↦ w y i) x := by
  have hcomp : fderiv ℝ (fun y ↦ w y i) x =
      (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ w x) :=
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (w x) i).comp x hw.hasFDerivAt).fderiv
  have hux : u x = ∑ j : Fin 3, u x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
  rw [directionalConvection_apply]
  change ((PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ w x)) (u x) = _
  rw [← hcomp]
  conv_lhs => rw [hux, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [partialCoord, smul_eq_mul]

private lemma divOuterSelf_apply_eq_sum_partialCoord {v : Euc3 → Euc3} {x : Euc3}
    (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    divOuterSelf v x i = ∑ j : Fin 3, partialCoord j (fun y ↦ v y i * v y j) x := by
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (v x) i).comp x
      hv.hasFDerivAt).differentiableAt
  have hsm : (fun y ↦ v y i • v y) = (fun y ↦ v y i) • v := rfl
  rw [divOuterSelf_apply, hsm, divVec_eq_sum_single (hvi.smul hv)]
  refine Finset.sum_congr rfl fun j _ ↦ rfl

private lemma laplacian_scalar_eq_sum_partialCoord {f : Euc3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Euc3) :
    Laplacian.laplacian f x = ∑ j : Fin 3, partialCoord j (partialCoord j f) x := by
  let b : OrthonormalBasis (Fin 3) ℝ Euc3 := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by simp [b, EuclideanSpace.basisFun_apply]
  rw [iteratedFDeriv_two_apply, hbj]
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp)) x
  have hfd : HasFDerivAt (partialCoord j f)
      ((fderiv ℝ f x).comp (0 : Euc3 →L[ℝ] Euc3) +
        (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j (1 : ℝ))) x :=
    hdiff1.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
  change ((fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1) =
    (fderiv ℝ (partialCoord j f) x) (EuclideanSpace.single j 1)
  rw [hfd.fderiv]; simp

private lemma contDiff_laplacian_scalar {f : Euc3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Laplacian.laplacian f) := by
  have heq : Laplacian.laplacian f = fun x ↦ ∑ j : Fin 3, partialCoord j (partialCoord j f) x :=
    funext fun x ↦ laplacian_scalar_eq_sum_partialCoord hf x
  rw [heq]
  exact ContDiff.sum fun j _ ↦ contDiff_partialCoord_infty j (contDiff_partialCoord_infty j hf)

private lemma laplacian_vec_apply_eq_sum_partialCoord {u : Euc3 → Euc3}
    (hu : ContDiff ℝ ∞ u) (x : Euc3) (i : Fin 3) :
    Laplacian.laplacian u x i =
      ∑ j : Fin 3, partialCoord j (partialCoord j (fun y ↦ u y i)) x := by
  let projI : Euc3 →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i
  have hcomp : projI (Laplacian.laplacian u x) = Laplacian.laplacian (projI ∘ u) x :=
    (hu.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left.symm
  change projI (Laplacian.laplacian u x) = _
  rw [hcomp]
  exact laplacian_scalar_eq_sum_partialCoord (contDiff_coord_vec hu i) x

private lemma contDiff_laplacian_vec {u : Euc3 → Euc3} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (Laplacian.laplacian u) := by
  refine (contDiff_piLp (2 : ENNReal)).mpr fun i ↦ ?_
  have heq : (fun x ↦ Laplacian.laplacian u x i) =
      fun x ↦ ∑ j : Fin 3, partialCoord j (partialCoord j (fun y ↦ u y i)) x :=
    funext fun x ↦ laplacian_vec_apply_eq_sum_partialCoord hu x i
  rw [heq]
  exact ContDiff.sum fun j _ ↦
    contDiff_partialCoord_infty j (contDiff_partialCoord_infty j (contDiff_coord_vec hu i))

private lemma integral_partialCoord_mul_eq_neg_right {f g : Euc3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) (j : Fin 3) :
    (∫ x : Euc3, partialCoord j f x * g x) = -∫ x : Euc3, f x * partialCoord j g x := by
  have hzero : (∫ x : Euc3, partialCoord j (fun y ↦ f y * g y) x) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      ((hf.mul hg).of_le (by simp)) hcg.mul_left _
  have heq : (fun x : Euc3 ↦ partialCoord j (fun y ↦ f y * g y) x) =
      fun x ↦ partialCoord j f x * g x + f x * partialCoord j g x :=
    funext fun x ↦ partialCoord_mul (hf.differentiable (by simp) x)
      (hg.differentiable (by simp) x) j
  rw [heq, integral_add
    (integrable_of_cd0_cs ((contDiff_partialCoord_infty j hf).mul hg) hcg.mul_left)
    (integrable_of_cd0_cs (hf.mul (contDiff_partialCoord_infty j hg))
      (hasCompactSupport_partialCoord hcg j).mul_left)] at hzero
  linarith

private lemma integral_neg_laplacian_vec_inner {u φ : Euc3 → Euc3}
    (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    (∫ x : Euc3, ⟪-Laplacian.laplacian u x, φ x⟫_ℝ) =
      ∫ x : Euc3, frobInner (fderiv ℝ u x) (fderiv ℝ φ x) := by
  have hφ_cd (i : Fin 3) := contDiff_coord_vec hφ i
  have hφ_cs (i : Fin 3) : HasCompactSupport (fun y : Euc3 ↦ φ y i) :=
    HasCompactSupport.comp_left (g := fun z : Euc3 ↦ z i) hcφ rfl
  have hu_cd (i : Fin 3) := contDiff_coord_vec hu i
  have hlhs : (fun x : Euc3 ↦ ⟪-Laplacian.laplacian u x, φ x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        -(partialCoord j (partialCoord j (fun y ↦ u y i)) x * φ x i) := by
    ext x; rw [inner_neg_left, PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laplacian_vec_apply_eq_sum_partialCoord hu x i]
    change -(φ x i * ∑ j : Fin 3, partialCoord j (partialCoord j (fun y ↦ u y i)) x) = _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : (fun x : Euc3 ↦ frobInner (fderiv ℝ u x) (fderiv ℝ φ x)) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        partialCoord j (fun y ↦ u y i) x * partialCoord j (fun y ↦ φ y i) x := by
    ext x; rw [frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcu : fderiv ℝ (fun y ↦ u y i) x =
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ u x) :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (u x) i).comp x
        (hu.differentiable (by simp) x).hasFDerivAt).fderiv
    have hcφ' : fderiv ℝ (fun y ↦ φ y i) x =
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ φ x) :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (φ x) i).comp x
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    simp [partialCoord, hcu, hcφ']
  rw [hlhs, hrhs,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      integrable_of_cd0_cs
        ((contDiff_partialCoord_infty j
          (contDiff_partialCoord_infty j (hu_cd i))).mul (hφ_cd i)).neg
        (hφ_cs i).mul_left.neg,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      integrable_of_cd0_cs
        ((contDiff_partialCoord_infty j (hu_cd i)).mul (contDiff_partialCoord_infty j (hφ_cd i)))
        (hasCompactSupport_partialCoord (hφ_cs i) j).mul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      ((contDiff_partialCoord_infty j
        (contDiff_partialCoord_infty j (hu_cd i))).mul (hφ_cd i)).neg
      (hφ_cs i).mul_left.neg,
    MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      ((contDiff_partialCoord_infty j (hu_cd i)).mul (contDiff_partialCoord_infty j (hφ_cd i)))
      (hasCompactSupport_partialCoord (hφ_cs i) j).mul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_neg, integral_partialCoord_mul_eq_neg_right
    (contDiff_partialCoord_infty j (hu_cd i)) (hφ_cd i) (hφ_cs i) j, neg_neg]

private lemma integral_neg_laplacian_scalar_mul {f ψ : Euc3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x : Euc3, -Laplacian.laplacian f x * ψ x) =
      ∫ x : Euc3, ⟪gradient f x, gradient ψ x⟫_ℝ := by
  have hlhs : (fun x : Euc3 ↦ -Laplacian.laplacian f x * ψ x) =
      fun x ↦ ∑ j : Fin 3, -(partialCoord j (partialCoord j f) x * ψ x) := by
    ext x; rw [laplacian_scalar_eq_sum_partialCoord hf x, neg_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
  have hrhs : (fun x : Euc3 ↦ ⟪gradient f x, gradient ψ x⟫_ℝ) =
      fun x ↦ ∑ j : Fin 3, partialCoord j f x * partialCoord j ψ x := by
    ext x; rw [inner_gradient_eq_sum_partialCoord]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [gradient_apply_eq_partialCoord]
  rw [hlhs, hrhs,
    MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      ((contDiff_partialCoord_infty j (contDiff_partialCoord_infty j hf)).mul hψ).neg
      hcψ.mul_left.neg,
    MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      ((contDiff_partialCoord_infty j hf).mul (contDiff_partialCoord_infty j hψ))
      (hasCompactSupport_partialCoord hcψ j).mul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_neg, integral_partialCoord_mul_eq_neg_right
    (contDiff_partialCoord_infty j hf) hψ hcψ j, neg_neg]

private lemma integral_convection_scalar_sq {u : Euc3 → Euc3} {f ψ : Euc3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divVec u x = 0)
    (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x : Euc3, ⟪u x, gradient f x⟫_ℝ * (f x * ψ x)) =
      -(1 / 2 : ℝ) * ∫ x : Euc3, (f x) ^ 2 * ⟪u x, gradient ψ x⟫_ℝ := by
  have hu_cd (j : Fin 3) := contDiff_coord_vec hu j
  have hlhs : (fun x : Euc3 ↦ ⟪u x, gradient f x⟫_ℝ * (f x * ψ x)) =
      fun x ↦ ∑ j : Fin 3, partialCoord j f x * (f x * (u x j * ψ x)) := by
    ext x; rw [real_inner_comm, inner_gradient_eq_sum_partialCoord, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hstep (j : Fin 3) :
      (∫ x : Euc3, partialCoord j f x * (f x * (u x j * ψ x))) =
        -(1 / 2 : ℝ) * ∫ x : Euc3, (f x) ^ 2 * (partialCoord j (fun y ↦ u y j) x * ψ x +
          u x j * partialCoord j ψ x) := by
    have hibp := integral_partialCoord_mul_eq_neg_right hf (hf.mul ((hu_cd j).mul hψ))
      hcψ.mul_left.mul_left j
    have hprod : (fun x : Euc3 ↦ f x * partialCoord j (fun y ↦ f y * (u y j * ψ y)) x) =
        fun x ↦ partialCoord j f x * (f x * (u x j * ψ x)) +
          (f x) ^ 2 * (partialCoord j (fun y ↦ u y j) x * ψ x +
            u x j * partialCoord j ψ x) := by
      ext x
      have h1 := partialCoord_mul (hf.differentiable (by simp) x)
        (((hu_cd j).mul hψ).differentiable (by simp) x) j
      have h2 := partialCoord_mul ((hu_cd j).differentiable (by simp) x)
        (hψ.differentiable (by simp) x) j
      dsimp only at h1 h2; rw [h1, h2]; ring
    rw [hprod, integral_add
      (integrable_of_cd0_cs ((contDiff_partialCoord_infty j hf).mul (hf.mul ((hu_cd j).mul hψ)))
        hcψ.mul_left.mul_left.mul_left)
      (integrable_of_cd0_cs ((hf.pow 2).mul
        (((contDiff_partialCoord_infty j (hu_cd j)).mul hψ).add
          ((hu_cd j).mul (contDiff_partialCoord_infty j hψ))))
        ((hcψ.mul_left.add (hasCompactSupport_partialCoord hcψ j).mul_left).mul_left))] at hibp
    linarith
  rw [hlhs, MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
    ((contDiff_partialCoord_infty j hf).mul (hf.mul ((hu_cd j).mul hψ)))
    hcψ.mul_left.mul_left.mul_left]
  simp_rw [hstep, ← Finset.mul_sum]
  congr 1
  rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
    ((hf.pow 2).mul (((contDiff_partialCoord_infty j (hu_cd j)).mul hψ).add
      ((hu_cd j).mul (contDiff_partialCoord_infty j hψ))))
    ((hcψ.mul_left.add (hasCompactSupport_partialCoord hcψ j).mul_left).mul_left)]
  congr 1; ext x
  have hdiv_x : ∑ j : Fin 3, partialCoord j (fun y ↦ u y j) x = 0 := by
    dsimp only [partialCoord]
    rw [← divVec_eq_sum_single (hu.differentiable (by simp) x)]; exact hdiv x
  rw [real_inner_comm, inner_gradient_eq_sum_partialCoord, Finset.mul_sum]
  have hsplit : ∑ j : Fin 3, (f x) ^ 2 *
      (partialCoord j (fun y ↦ u y j) x * ψ x + u x j * partialCoord j ψ x) =
      (f x) ^ 2 * ψ x * ∑ j : Fin 3, partialCoord j (fun y ↦ u y j) x +
        ∑ j : Fin 3, (f x) ^ 2 * (partialCoord j ψ x * u x j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hdiv_x, mul_zero, zero_add]

private lemma contDiff_directionalConvection {u w : Euc3 → Euc3}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (directionalConvection u w) := by
  have heq : directionalConvection u w = fun x ↦ fderiv ℝ w x (u x) :=
    funext fun x ↦ directionalConvection_apply u w x
  rw [heq]
  exact (hw.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply hu

private lemma integral_convective_smul_self {u w : Euc3 → Euc3} {ψ : Euc3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divVec u x = 0)
    (hw : ContDiff ℝ ∞ w) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x : Euc3, ⟪directionalConvection u w x, ψ x • w x⟫_ℝ) =
      -(1 / 2 : ℝ) * ∫ x : Euc3, ‖w x‖ ^ 2 * ⟪u x, gradient ψ x⟫_ℝ := by
  have hw_cd (i : Fin 3) := contDiff_coord_vec hw i
  have hlhs : (fun x : Euc3 ↦ ⟪directionalConvection u w x, ψ x • w x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, ⟪u x, gradient (fun y ↦ w y i) x⟫_ℝ * (w x i * ψ x) := by
    ext x; rw [inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr : ⟪u x, gradient (fun y ↦ w y i) x⟫_ℝ =
        ∑ j : Fin 3, partialCoord j (fun y ↦ w y i) x * u x j := by
      rw [real_inner_comm, inner_gradient_eq_sum_partialCoord]
    rw [directionalConvection_apply_eq_sum_partialCoord (hw.differentiable (by simp) x) i, hr]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, MeasureTheory.integral_finsetSum _ fun i _ ↦ integrable_of_cd0_cs
    ((hu.inner ℝ (contDiff_gradient_infty (hw_cd i))).mul ((hw_cd i).mul hψ))
    hcψ.mul_left.mul_left]
  simp_rw [integral_convection_scalar_sq hu hdiv (hw_cd _) hψ hcψ, ← Finset.mul_sum]
  congr 1
  rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ integrable_of_cd0_cs
    (((hw_cd i).pow 2).mul (hu.inner ℝ (contDiff_gradient_infty hψ)))
    (hasCompactSupport_inner_right hcψ.gradient).mul_left]
  congr 1; ext x
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]

private lemma integral_convective_neg_test {u w : Euc3 → Euc3}
    (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divVec u x = 0)
    (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w) :
    (∫ x : Euc3, ⟪directionalConvection u u x, -w x⟫_ℝ) =
      ∫ x : Euc3, frobInner (outerProd (u x) (u x)) (fderiv ℝ w x) := by
  have hu_cd (i : Fin 3) := contDiff_coord_vec hu i
  have hw_cd (i : Fin 3) := contDiff_coord_vec hw i
  have hw_cs (i : Fin 3) : HasCompactSupport (fun y : Euc3 ↦ w y i) :=
    HasCompactSupport.comp_left (g := fun z : Euc3 ↦ z i) hcw rfl
  have hlhs : (fun x : Euc3 ↦ ⟪directionalConvection u u x, -w x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        -(u x j * partialCoord j (fun y ↦ u y i) x * w x i) := by
    ext x; rw [inner_neg_right, PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [directionalConvection_apply_eq_sum_partialCoord (hu.differentiable (by simp) x) i]
    change -(w x i * ∑ j : Fin 3, u x j * partialCoord j (fun y ↦ u y i) x) = _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : (fun x : Euc3 ↦ frobInner (outerProd (u x) (u x)) (fderiv ℝ w x)) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (u x i * u x j) * partialCoord j (fun y ↦ w y i) x := by
    ext x; rw [frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcw' : fderiv ℝ (fun y ↦ w y i) x =
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ w x) :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (w x) i).comp x
        (hw.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [outerProd_apply, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul]
    simp only [partialCoord, hcw', ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      one_mul, starRingEnd_apply, star_trivial]
    ring
  rw [hlhs, hrhs,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      integrable_of_cd0_cs
        (((hu_cd j).mul (contDiff_partialCoord_infty j (hu_cd i))).mul (hw_cd i)).neg
        (hw_cs i).mul_left.neg,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      integrable_of_cd0_cs
        (((hu_cd i).mul (hu_cd j)).mul (contDiff_partialCoord_infty j (hw_cd i)))
        (hasCompactSupport_partialCoord (hw_cs i) j).mul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      (((hu_cd j).mul (contDiff_partialCoord_infty j (hu_cd i))).mul (hw_cd i)).neg
      (hw_cs i).mul_left.neg,
    MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      (((hu_cd i).mul (hu_cd j)).mul (contDiff_partialCoord_infty j (hw_cd i)))
      (hasCompactSupport_partialCoord (hw_cs i) j).mul_left]
  have hibp (j : Fin 3) :
      (∫ x : Euc3, -(u x j * partialCoord j (fun y ↦ u y i) x * w x i)) =
        (∫ x : Euc3, partialCoord j (fun y ↦ u y j) x * (u x i * w x i)) +
          (∫ x : Euc3, (u x i * u x j) * partialCoord j (fun y ↦ w y i) x) := by
    have h1 := integral_partialCoord_mul_eq_neg_right
      (hu_cd i) ((hu_cd j).mul (hw_cd i)) (hw_cs i).mul_left j
    have hprod : (fun x : Euc3 ↦ u x i * partialCoord j (fun y ↦ u y j * w y i) x) =
        fun x ↦ partialCoord j (fun y ↦ u y j) x * (u x i * w x i) +
          (u x i * u x j) * partialCoord j (fun y ↦ w y i) x := by
      ext x
      have hp := partialCoord_mul ((hu_cd j).differentiable (by simp) x)
        ((hw_cd i).differentiable (by simp) x) j
      dsimp only at hp; rw [hp]; ring
    have hcomm : (fun x : Euc3 ↦ -(u x j * partialCoord j (fun y ↦ u y i) x * w x i)) =
        fun x ↦ -(partialCoord j (fun y ↦ u y i) x * (u x j * w x i)) :=
      funext fun x ↦ by ring
    rw [hcomm, integral_neg, h1, neg_neg, hprod, integral_add
      (integrable_of_cd0_cs
        ((contDiff_partialCoord_infty j (hu_cd j)).mul ((hu_cd i).mul (hw_cd i)))
        (hw_cs i).mul_left.mul_left)
      (integrable_of_cd0_cs
        (((hu_cd i).mul (hu_cd j)).mul (contDiff_partialCoord_infty j (hw_cd i)))
        (hasCompactSupport_partialCoord (hw_cs i) j).mul_left)]
  simp_rw [hibp, Finset.sum_add_distrib]
  have hdiv_sum : (∑ j : Fin 3, ∫ x : Euc3,
      partialCoord j (fun y ↦ u y j) x * (u x i * w x i)) = 0 := by
    rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      ((contDiff_partialCoord_infty j (hu_cd j)).mul ((hu_cd i).mul (hw_cd i)))
      (hw_cs i).mul_left.mul_left]
    have hzero_fn : (fun x : Euc3 ↦ ∑ j : Fin 3,
        partialCoord j (fun y ↦ u y j) x * (u x i * w x i)) = fun _ ↦ (0 : ℝ) := by
      ext x; rw [← Finset.sum_mul]; dsimp only [partialCoord]
      rw [← divVec_eq_sum_single (hu.differentiable (by simp) x), hdiv x, zero_mul]
    rw [hzero_fn, integral_zero]
  rw [hdiv_sum, zero_add]

private lemma integral_gradient_divFree_eq_zero {pr : Euc3 → ℝ} {φ : Euc3 → Euc3}
    (hpr : ContDiff ℝ ∞ pr) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hdivφ : ∀ x, divVec φ x = 0) :
    (∫ x : Euc3, ⟪gradient pr x, φ x⟫_ℝ) = 0 := by
  have hφ_cd (j : Fin 3) := contDiff_coord_vec hφ j
  have hφ_cs (j : Fin 3) : HasCompactSupport (fun y : Euc3 ↦ φ y j) :=
    HasCompactSupport.comp_left (g := fun z : Euc3 ↦ z j) hcφ rfl
  have hlhs : (fun x : Euc3 ↦ ⟪gradient pr x, φ x⟫_ℝ) =
      fun x ↦ ∑ j : Fin 3, partialCoord j pr x * φ x j := funext fun x ↦
    inner_gradient_eq_sum_partialCoord pr (φ x) x
  rw [hlhs, MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
    ((contDiff_partialCoord_infty j hpr).mul (hφ_cd j)) (hφ_cs j).mul_left]
  simp_rw [integral_partialCoord_mul_eq_neg_right hpr (hφ_cd _) (hφ_cs _) _, ← integral_neg]
  rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦
    integrable_of_cd0_cs (hpr.mul (contDiff_partialCoord_infty j (hφ_cd j))).neg
      (hasCompactSupport_partialCoord (hφ_cs j) j).mul_left.neg]
  have hzero_fn : (fun x : Euc3 ↦ ∑ j : Fin 3, -(pr x * partialCoord j (fun y ↦ φ y j) x)) =
      fun _ ↦ (0 : ℝ) := by
    ext x; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; dsimp only [partialCoord]
    rw [← divVec_eq_sum_single (hφ.differentiable (by simp) x), hdivφ x, mul_zero, neg_zero]
  rw [hzero_fn, integral_zero]

private lemma integral_divOuterSelf_inner {v φ : Euc3 → Euc3}
    (hv : ContDiff ℝ ∞ v) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    (∫ x : Euc3, ⟪divOuterSelf v x, φ x⟫_ℝ) =
      -∫ x : Euc3, frobInner (outerProd (v x) (v x)) (fderiv ℝ φ x) := by
  have hv_cd (i : Fin 3) := contDiff_coord_vec hv i
  have hφ_cd (i : Fin 3) := contDiff_coord_vec hφ i
  have hφ_cs (i : Fin 3) : HasCompactSupport (fun y : Euc3 ↦ φ y i) :=
    HasCompactSupport.comp_left (g := fun z : Euc3 ↦ z i) hcφ rfl
  have hlhs : (fun x : Euc3 ↦ ⟪divOuterSelf v x, φ x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        partialCoord j (fun y ↦ v y i * v y j) x * φ x i := by
    ext x; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [divOuterSelf_apply_eq_sum_partialCoord (hv.differentiable (by simp) x) i]
    change φ x i * ∑ j : Fin 3, partialCoord j (fun y ↦ v y i * v y j) x = _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hrhs : (fun x : Euc3 ↦ frobInner (outerProd (v x) (v x)) (fderiv ℝ φ x)) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (v x i * v x j) * partialCoord j (fun y ↦ φ y i) x := by
    ext x; rw [frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcφ' : fderiv ℝ (fun y ↦ φ y i) x =
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ φ x) :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (φ x) i).comp x
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [outerProd_apply, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul]
    simp only [partialCoord, hcφ', ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      one_mul, starRingEnd_apply, star_trivial]
    ring
  rw [hlhs, hrhs,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      integrable_of_cd0_cs
        ((contDiff_partialCoord_infty j ((hv_cd i).mul (hv_cd j))).mul (hφ_cd i))
        (hφ_cs i).mul_left,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      integrable_of_cd0_cs
        (((hv_cd i).mul (hv_cd j)).mul (contDiff_partialCoord_infty j (hφ_cd i)))
        (hasCompactSupport_partialCoord (hφ_cs i) j).mul_left,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      ((contDiff_partialCoord_infty j ((hv_cd i).mul (hv_cd j))).mul (hφ_cd i))
      (hφ_cs i).mul_left,
    MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      (((hv_cd i).mul (hv_cd j)).mul (contDiff_partialCoord_infty j (hφ_cd i)))
      (hasCompactSupport_partialCoord (hφ_cs i) j).mul_left,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_partialCoord_mul_eq_neg_right ((hv_cd i).mul (hv_cd j)) (hφ_cd i) (hφ_cs i) j

private lemma integral_grad_thermal_couple {v : Euc3 → Euc3} {ϑ ψ : Euc3 → ℝ}
    (hv : ContDiff ℝ ∞ v) (hϑ : ContDiff ℝ ∞ ϑ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) :
    (∫ x : Euc3, (⟪gradient ϑ x, ψ x • v x⟫_ℝ + divVec v x * (ϑ x * ψ x))) =
      -∫ x : Euc3, ϑ x * ⟪v x, gradient ψ x⟫_ℝ := by
  have hv_cd (j : Fin 3) := contDiff_coord_vec hv j
  have hdiv_cd : ContDiff ℝ ∞ (divVec v) := by
    have heq : divVec v = fun x ↦ ∑ j : Fin 3, partialCoord j (fun y ↦ v y j) x :=
      funext fun x ↦ divVec_eq_sum_single (hv.differentiable (by simp) x)
    rw [heq]; exact ContDiff.sum fun j _ ↦ contDiff_partialCoord_infty j (hv_cd j)
  have hlhs : (fun x : Euc3 ↦ ⟪gradient ϑ x, ψ x • v x⟫_ℝ) =
      fun x ↦ ∑ j : Fin 3, partialCoord j ϑ x * (v x j * ψ x) := by
    ext x; rw [inner_smul_right, inner_gradient_eq_sum_partialCoord, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint1 : Integrable (fun x : Euc3 ↦ ⟪gradient ϑ x, ψ x • v x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((contDiff_gradient_infty hϑ).inner ℝ (hψ.smul hv))
      (hasCompactSupport_inner_right hcψ.smul_right)
  have hint2 : Integrable (fun x : Euc3 ↦ divVec v x * (ϑ x * ψ x)) volume :=
    integrable_of_cd0_cs (hdiv_cd.mul (hϑ.mul hψ)) hcψ.mul_left.mul_left
  rw [integral_add hint1 hint2,
    hlhs, MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_of_cd0_cs
      ((contDiff_partialCoord_infty j hϑ).mul ((hv_cd j).mul hψ)) hcψ.mul_left.mul_left]
  simp_rw [integral_partialCoord_mul_eq_neg_right hϑ ((hv_cd _).mul hψ) hcψ.mul_left _]
  rw [Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum _ fun j _ ↦
    integrable_of_cd0_cs (hϑ.mul (contDiff_partialCoord_infty j ((hv_cd j).mul hψ)))
      (hasCompactSupport_partialCoord hcψ.mul_left j).mul_left]
  have hneg : ∀ a b : ℝ, -a + b = -(a - b) := fun a b ↦ by ring
  rw [hneg, ← integral_sub
    (MeasureTheory.integrable_finsetSum _ fun j _ ↦
      integrable_of_cd0_cs (hϑ.mul (contDiff_partialCoord_infty j ((hv_cd j).mul hψ)))
        (hasCompactSupport_partialCoord hcψ.mul_left j).mul_left)
    hint2]
  congr 2; ext x
  have hprod : ∑ j : Fin 3, ϑ x * partialCoord j (fun y ↦ v y j * ψ y) x =
      ϑ x * ψ x * ∑ j : Fin 3, partialCoord j (fun y ↦ v y j) x +
        ϑ x * ∑ j : Fin 3, partialCoord j ψ x * v x j := by
    have hterm (j : Fin 3) : ϑ x * partialCoord j (fun y ↦ v y j * ψ y) x =
        ϑ x * ψ x * partialCoord j (fun y ↦ v y j) x + ϑ x * (partialCoord j ψ x * v x j) := by
      have hp := partialCoord_mul ((hv_cd j).differentiable (by simp) x)
        (hψ.differentiable (by simp) x) j
      dsimp only at hp; rw [hp]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hprod]; dsimp only [partialCoord]
  rw [← divVec_eq_sum_single (hv.differentiable (by simp) x), real_inner_comm,
    inner_gradient_eq_sum_partialCoord]
  dsimp only [partialCoord]
  ring

/-! ## Cut-Off Energy Identity (`\eqref{ine3.1}`) and Young Absorption (`\eqref{ine3.2}`) -/

/-- Cut-off energy identity (`\eqref{ine3.1}`, lines 560–567 of `main.tex`): testing the 3D steady
tropical climate equations against `u η² - w`, `v η²`, and `(θ - \overline{θ}_R) η²` where
`div w = u · ∇(η²)` and `tsupport η, tsupport w ⊆ B_t`. -/
theorem energy_identity_cutoff
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {R t : ℝ} (_hR : 0 < R) (_ht : 0 < t)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ Metric.ball 0 t)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw_cd : ContDiff ℝ ∞ w) (hw_supp : tsupport w ⊆ Metric.ball 0 t)
    (hw_div : ∀ x, divVec w x = ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) :
    (∫ x in Metric.ball 0 t,
        (frobNormSq (fderiv ℝ u x) * (η x) ^ 2 +
          frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
          ‖gradient θ x‖ ^ 2 * (η x) ^ 2)) =
      -(∫ x in Metric.ball 0 t,
        (frobInner (fderiv ℝ u x) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x)) +
          frobInner (fderiv ℝ v x) (outerProd (v x) (gradient (fun y ↦ (η y) ^ 2) x)) +
          ⟪gradient θ x, (θ x - thetaMean R θ) • gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ)) +
      (1 / 2 : ℝ) * (∫ x in Metric.ball 0 t,
        (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + (θ x - thetaMean R θ) ^ 2) *
          ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) +
      (∫ x in Metric.ball 0 t, frobInner (fderiv ℝ u x) (fderiv ℝ w x)) +
      (∫ x in Metric.ball 0 t,
        frobInner (outerProd (v x) (v x)) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x))) +
      (∫ x in Metric.ball 0 t,
        (θ x - thetaMean R θ) * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) -
      (∫ x in Metric.ball 0 t,
        frobInner (outerProd (u x) (u x) + outerProd (v x) (v x)) (fderiv ℝ w x)) := by
  let ϑ : Euc3 → ℝ := fun x ↦ θ x - thetaMean R θ
  let ψ : Euc3 → ℝ := fun x ↦ (η x) ^ 2
  let φ : Euc3 → Euc3 := fun x ↦ ψ x • u x - w x
  rcases hsol.sub_const (thetaMean R θ) with
    ⟨hu_cd, hpr_cd, hv_cd, hϑ_cd, heq1, heq2, heq3, hdiv_u⟩
  have hgrad_ϑ : gradient ϑ = gradient θ := by
    ext x j; rw [gradient_apply_eq_partialCoord, gradient_apply_eq_partialCoord]
    have hθ_d := hsol.2.2.2.1.differentiable (by simp) x
    change fderiv ℝ (θ - fun _ ↦ thetaMean R θ) x (EuclideanSpace.single j 1) = _
    rw [fderiv_sub hθ_d (differentiableAt_const _)]
    simp [partialCoord]
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
      ((subset_tsupport η).trans (hη_supp.trans ball_subset_closedBall))
  have hw_cs : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
      ((subset_tsupport w).trans (hw_supp.trans ball_subset_closedBall))
  have hψ_cd : ContDiff ℝ ∞ ψ := hη_cd.pow 2
  have hψ_cs : HasCompactSupport ψ := hη_cs.mul_left
  have hφ_cd : ContDiff ℝ ∞ φ := (hψ_cd.smul hu_cd).sub hw_cd
  have hφ_cs : HasCompactSupport φ := hψ_cs.smul_right.sub hw_cs
  have hdiv_φ : ∀ x, divVec φ x = 0 := fun x ↦ by
    have hu_d := hu_cd.differentiable (by simp) x
    have hψ_d := hψ_cd.differentiable (by simp) x
    have hw_d := hw_cd.differentiable (by simp) x
    have hsub : divVec φ x = divVec (fun y ↦ ψ y • u y) x - divVec w x := by
      change divVec (fun y ↦ ψ y • u y - w y) x = _
      rw [divVec_eq_sum_single ((hψ_d.fun_smul hu_d).fun_sub hw_d),
        divVec_eq_sum_single (hψ_d.fun_smul hu_d), divVec_eq_sum_single hw_d,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : DifferentiableAt ℝ (fun y ↦ (ψ y • u y) j) x :=
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (n := ∞) (i := j)).comp
          (hψ_cd.smul hu_cd)).differentiable (by simp) x
      have h2 : DifferentiableAt ℝ (fun y ↦ w y j) x :=
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (n := ∞) (i := j)).comp
          hw_cd).differentiable (by simp) x
      change fderiv ℝ ((fun y ↦ (ψ y • u y) j) - fun y ↦ w y j) x
        (EuclideanSpace.single j 1) = _
      rw [fderiv_sub h1 h2]; rfl
    rw [hsub, divVec_smul_fun hψ_d hu_d, hdiv_u x, mul_zero, add_zero, hw_div x,
      real_inner_comm, sub_self]
  have hfderiv_φ : ∀ x, fderiv ℝ φ x =
      ψ x • fderiv ℝ u x + outerProd (u x) (gradient ψ x) - fderiv ℝ w x := fun x ↦ by
    dsimp only [φ]
    rw [fderiv_fun_sub ((hψ_cd.differentiable (by simp) x).fun_smul
          (hu_cd.differentiable (by simp) x)) (hw_cd.differentiable (by simp) x),
      fderiv_fun_smul (hψ_cd.differentiable (by simp) x) (hu_cd.differentiable (by simp) x)]
    congr 1; congr 1; ext h
    simp [outerProd_apply, gradient, InnerProductSpace.toDual_symm_apply, mul_comm]
  have h_out (x : Euc3) (hx : x ∉ Metric.ball 0 t) :
      η x = 0 ∧ ψ x = 0 ∧ gradient ψ x = 0 ∧ w x = 0 ∧ fderiv ℝ w x = 0 := by
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_supp hm)
    have hψ_eq : ψ = η * η := funext fun y ↦ sq (η y)
    have hψ_out : x ∉ tsupport ψ := fun hm ↦ hx (hη_supp (tsupport_mul_subset_left (hψ_eq ▸ hm)))
    exact ⟨hη0, by simp [ψ, hη0], by rw [gradient, fderiv_of_notMem_tsupport ℝ hψ_out, map_zero],
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hw_supp hm),
      fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hw_supp hm)⟩
  have hset1 : (∫ x in Metric.ball 0 t,
      (frobNormSq (fderiv ℝ u x) * (η x) ^ 2 +
        frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
        ‖gradient θ x‖ ^ 2 * (η x) ^ 2)) =
      ∫ x : Euc3, (frobNormSq (fderiv ℝ u x) * ψ x +
        frobNormSq (fderiv ℝ v x) * ψ x +
        ‖gradient ϑ x‖ ^ 2 * ψ x) := by
    rw [hgrad_ϑ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rcases h_out x hx with ⟨hη0, _, _, _, _⟩; simp [hη0]
  have hset2 : (∫ x in Metric.ball 0 t,
      (frobInner (fderiv ℝ u x) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x)) +
        frobInner (fderiv ℝ v x) (outerProd (v x) (gradient (fun y ↦ (η y) ^ 2) x)) +
        ⟪gradient θ x, (θ x - thetaMean R θ) • gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ)) =
      ∫ x : Euc3, (frobInner (fderiv ℝ u x) (outerProd (u x) (gradient ψ x)) +
        frobInner (fderiv ℝ v x) (outerProd (v x) (gradient ψ x)) +
        ⟪gradient ϑ x, ϑ x • gradient ψ x⟫_ℝ) := by
    rw [hgrad_ϑ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rcases h_out x hx with ⟨_, _, hgψ0, _, _⟩
      simp [ψ, hgψ0, outerProd_def, frobInner_def]
  have hset3 : (∫ x in Metric.ball 0 t,
      (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + (θ x - thetaMean R θ) ^ 2) *
        ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) =
      ∫ x : Euc3, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + ϑ x ^ 2) * ⟪u x, gradient ψ x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rcases h_out x hx with ⟨_, _, hgψ0, _, _⟩; simp [ψ, hgψ0]
  have hset4 : (∫ x in Metric.ball 0 t, frobInner (fderiv ℝ u x) (fderiv ℝ w x)) =
      ∫ x : Euc3, frobInner (fderiv ℝ u x) (fderiv ℝ w x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rcases h_out x hx with ⟨_, _, _, _, hdw0⟩; simp [hdw0, frobInner_def]
  have hset5 : (∫ x in Metric.ball 0 t,
      frobInner (outerProd (v x) (v x)) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x))) =
      ∫ x : Euc3, frobInner (outerProd (v x) (v x)) (outerProd (u x) (gradient ψ x)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rcases h_out x hx with ⟨_, _, hgψ0, _, _⟩; simp [ψ, hgψ0, outerProd_def, frobInner_def]
  have hset6 : (∫ x in Metric.ball 0 t,
      (θ x - thetaMean R θ) * ⟪v x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) =
      ∫ x : Euc3, ϑ x * ⟪v x, gradient ψ x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rcases h_out x hx with ⟨_, _, hgψ0, _, _⟩; simp [ψ, hgψ0]
  have hset7 : (∫ x in Metric.ball 0 t,
      frobInner (outerProd (u x) (u x) + outerProd (v x) (v x)) (fderiv ℝ w x)) =
      ∫ x : Euc3, frobInner (outerProd (u x) (u x) + outerProd (v x) (v x)) (fderiv ℝ w x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rcases h_out x hx with ⟨_, _, _, _, hdw0⟩; simp [hdw0, frobInner_def]
  rw [hset1, hset2, hset3, hset4, hset5, hset6, hset7]
  have hfu_c : Continuous (fderiv ℝ u) :=
    (hu_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous
  have hfv_c : Continuous (fderiv ℝ v) :=
    (hv_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous
  have hfw_c : Continuous (fderiv ℝ w) :=
    (hw_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous
  have hfw_cs : HasCompactSupport (fderiv ℝ w) :=
    hasCompactSupport_fderiv_of_hasCompactSupport hw_cs
  have hgψ_cd : ContDiff ℝ ∞ (gradient ψ) := contDiff_gradient_infty hψ_cd
  have hgϑ_cd : ContDiff ℝ ∞ (gradient ϑ) := contDiff_gradient_infty hϑ_cd
  have hfrob_c {A B : Euc3 → Euc3 →L[ℝ] Euc3} (hA : Continuous A) (hB : Continuous B) :
      Continuous (fun x ↦ frobInner (A x) (B x)) :=
    continuous_frobInner hA hB
  have hout_c {a b : Euc3 → Euc3} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun x ↦ outerProd (a x) (b x)) :=
    continuous_outerProd ha hb
  have hgψ_cs : HasCompactSupport (gradient ψ) := hψ_cs.gradient
  have hout_gψ_cs (a : Euc3 → Euc3) :
      HasCompactSupport (fun x ↦ outerProd (a x) (gradient ψ x)) :=
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      have hg0 : gradient ψ x = 0 := by
        rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
      exact hx (by ext h; simp [outerProd_apply, hg0])
  have hfrob_cs_right {A B : Euc3 → Euc3 →L[ℝ] Euc3} (hcs : HasCompactSupport B) :
      HasCompactSupport (fun x ↦ frobInner (A x) (B x)) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot, frobInner_def])
  have hdo_cd : ContDiff ℝ ∞ (divOuterSelf v) := by
    refine (contDiff_piLp (2 : ENNReal)).mpr fun i ↦ ?_
    have heq : (fun x ↦ divOuterSelf v x i) =
        fun x ↦ ∑ j : Fin 3, partialCoord j (fun y ↦ v y i * v y j) x :=
      funext fun x ↦ divOuterSelf_apply_eq_sum_partialCoord (hv_cd.differentiable (by simp) x) i
    rw [heq]; exact ContDiff.sum fun j _ ↦
      contDiff_partialCoord_infty j
        ((contDiff_coord_vec hv_cd i).mul (contDiff_coord_vec hv_cd j))
  have hdiv_v_cd : ContDiff ℝ ∞ (divVec v) := by
    have heq : divVec v = fun x ↦ ∑ j : Fin 3, partialCoord j (fun y ↦ v y j) x :=
      funext fun x ↦ divVec_eq_sum_single (hv_cd.differentiable (by simp) x)
    rw [heq]
    exact ContDiff.sum fun j _ ↦ contDiff_partialCoord_infty j (contDiff_coord_vec hv_cd j)
  -- PDE equation 1 integrated against `φ`
  have h1_zero : (∫ x : Euc3,
      ⟪-Laplacian.laplacian u x + directionalConvection u u x + gradient pr x + divOuterSelf v x,
        φ x⟫_ℝ) = 0 := by
    have h0 : (fun x : Euc3 ↦
        ⟪-Laplacian.laplacian u x + directionalConvection u u x + gradient pr x + divOuterSelf v x,
          φ x⟫_ℝ) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by rw [heq1 x, inner_zero_left]
    rw [h0, integral_zero]
  have h1_split : (fun x : Euc3 ↦
      ⟪-Laplacian.laplacian u x + directionalConvection u u x + gradient pr x + divOuterSelf v x,
        φ x⟫_ℝ) =
      fun x ↦ ⟪-Laplacian.laplacian u x, φ x⟫_ℝ +
        (⟪directionalConvection u u x, ψ x • u x⟫_ℝ + ⟪directionalConvection u u x, -w x⟫_ℝ) +
        ⟪gradient pr x, φ x⟫_ℝ + ⟪divOuterSelf v x, φ x⟫_ℝ := by
    ext x; rw [inner_add_left, inner_add_left, inner_add_left]
    have hφ_eq : φ x = ψ x • u x + (-w x) := sub_eq_add_neg _ _
    have hc : ⟪directionalConvection u u x, φ x⟫_ℝ =
        ⟪directionalConvection u u x, ψ x • u x⟫_ℝ +
          ⟪directionalConvection u u x, -w x⟫_ℝ := by
      rw [hφ_eq, inner_add_right]
    rw [hc]
  have hi1 : Integrable (fun x : Euc3 ↦ ⟪-Laplacian.laplacian u x, φ x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((contDiff_laplacian_vec hu_cd).neg.inner ℝ hφ_cd)
      (hasCompactSupport_inner_right hφ_cs)
  have hi2a : Integrable (fun x : Euc3 ↦ ⟪directionalConvection u u x, ψ x • u x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((contDiff_directionalConvection hu_cd hu_cd).inner ℝ (hψ_cd.smul hu_cd))
      (hasCompactSupport_inner_right hψ_cs.smul_right)
  have hi2b : Integrable (fun x : Euc3 ↦ ⟪directionalConvection u u x, -w x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((contDiff_directionalConvection hu_cd hu_cd).inner ℝ hw_cd.neg)
      (hasCompactSupport_inner_right hw_cs.neg)
  have hi3 : Integrable (fun x : Euc3 ↦ ⟪gradient pr x, φ x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((contDiff_gradient_infty hpr_cd).inner ℝ hφ_cd)
      (hasCompactSupport_inner_right hφ_cs)
  have hi4 : Integrable (fun x : Euc3 ↦ ⟪divOuterSelf v x, φ x⟫_ℝ) volume :=
    integrable_of_cd0_cs (hdo_cd.inner ℝ hφ_cd) (hasCompactSupport_inner_right hφ_cs)
  rw [h1_split,
    integral_add
      (integrable_fun_add (integrable_fun_add hi1 (integrable_fun_add hi2a hi2b)) hi3) hi4,
    integral_add (integrable_fun_add hi1 (integrable_fun_add hi2a hi2b)) hi3,
    integral_add hi1 (integrable_fun_add hi2a hi2b),
    integral_add hi2a hi2b,
    integral_neg_laplacian_vec_inner hu_cd hφ_cd hφ_cs,
    integral_convective_smul_self hu_cd hdiv_u hu_cd hψ_cd hψ_cs,
    integral_convective_neg_test hu_cd hdiv_u hw_cd hw_cs,
    integral_gradient_divFree_eq_zero hpr_cd hφ_cd hφ_cs hdiv_φ,
    integral_divOuterSelf_inner hv_cd hφ_cd hφ_cs] at h1_zero
  -- PDE equations 2 and 3 integrated against `ψ • v` and `ϑ * ψ`
  have h23_zero : (∫ x : Euc3,
      (⟪-Laplacian.laplacian v x + directionalConvection u v x + gradient ϑ x +
          directionalConvection v u x, ψ x • v x⟫_ℝ +
        (-Laplacian.laplacian ϑ x + ⟪u x, gradient ϑ x⟫_ℝ + divVec v x) * (ϑ x * ψ x))) = 0 := by
    have h0 : (fun x : Euc3 ↦
        ⟪-Laplacian.laplacian v x + directionalConvection u v x + gradient ϑ x +
            directionalConvection v u x, ψ x • v x⟫_ℝ +
          (-Laplacian.laplacian ϑ x + ⟪u x, gradient ϑ x⟫_ℝ + divVec v x) * (ϑ x * ψ x)) =
        fun _ ↦ (0 : ℝ) :=
      funext fun x ↦ by rw [heq2 x, heq3 x]; simp
    rw [h0, integral_zero]
  have h23_split : (fun x : Euc3 ↦
      ⟪-Laplacian.laplacian v x + directionalConvection u v x + gradient ϑ x +
          directionalConvection v u x, ψ x • v x⟫_ℝ +
      (-Laplacian.laplacian ϑ x + ⟪u x, gradient ϑ x⟫_ℝ + divVec v x) * (ϑ x * ψ x)) =
      fun x ↦ ⟪-Laplacian.laplacian v x, ψ x • v x⟫_ℝ +
        ⟪directionalConvection u v x, ψ x • v x⟫_ℝ +
        (⟪gradient ϑ x, ψ x • v x⟫_ℝ + divVec v x * (ϑ x * ψ x)) +
        ⟪directionalConvection v u x, ψ x • v x⟫_ℝ +
        (-Laplacian.laplacian ϑ x * (ϑ x * ψ x)) +
        ⟪u x, gradient ϑ x⟫_ℝ * (ϑ x * ψ x) := by
    ext x; rw [inner_add_left, inner_add_left, inner_add_left]; ring
  have hj1 : Integrable (fun x : Euc3 ↦ ⟪-Laplacian.laplacian v x, ψ x • v x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((contDiff_laplacian_vec hv_cd).neg.inner ℝ (hψ_cd.smul hv_cd))
      (hasCompactSupport_inner_right hψ_cs.smul_right)
  have hj2 : Integrable (fun x : Euc3 ↦ ⟪directionalConvection u v x, ψ x • v x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((contDiff_directionalConvection hu_cd hv_cd).inner ℝ (hψ_cd.smul hv_cd))
      (hasCompactSupport_inner_right hψ_cs.smul_right)
  have hj3 : Integrable (fun x : Euc3 ↦
      ⟪gradient ϑ x, ψ x • v x⟫_ℝ + divVec v x * (ϑ x * ψ x)) volume :=
    integrable_of_cd0_cs
      ((hgϑ_cd.inner ℝ (hψ_cd.smul hv_cd)).add (hdiv_v_cd.mul (hϑ_cd.mul hψ_cd)))
      ((hasCompactSupport_inner_right hψ_cs.smul_right).add hψ_cs.mul_left.mul_left)
  have hj4 : Integrable (fun x : Euc3 ↦ ⟪directionalConvection v u x, ψ x • v x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((contDiff_directionalConvection hv_cd hu_cd).inner ℝ (hψ_cd.smul hv_cd))
      (hasCompactSupport_inner_right hψ_cs.smul_right)
  have hj5 : Integrable (fun x : Euc3 ↦ -Laplacian.laplacian ϑ x * (ϑ x * ψ x)) volume :=
    integrable_of_cd0_cs ((contDiff_laplacian_scalar hϑ_cd).neg.mul (hϑ_cd.mul hψ_cd))
      hψ_cs.mul_left.mul_left
  have hj6 : Integrable (fun x : Euc3 ↦ ⟪u x, gradient ϑ x⟫_ℝ * (ϑ x * ψ x)) volume :=
    integrable_of_cd0_cs ((hu_cd.inner ℝ hgϑ_cd).mul (hϑ_cd.mul hψ_cd))
      hψ_cs.mul_left.mul_left
  have hlv : (∫ x : Euc3, ⟪-Laplacian.laplacian v x, ψ x • v x⟫_ℝ) =
      ∫ x : Euc3, frobInner (fderiv ℝ v x) (fderiv ℝ (fun y ↦ ψ y • v y) x) :=
    integral_neg_laplacian_vec_inner hv_cd (hψ_cd.smul hv_cd) hψ_cs.smul_right
  have hlϑ : (∫ x : Euc3, -Laplacian.laplacian ϑ x * (ϑ x * ψ x)) =
      ∫ x : Euc3, ⟪gradient ϑ x, gradient (fun y ↦ ϑ y * ψ y) x⟫_ℝ :=
    integral_neg_laplacian_scalar_mul hϑ_cd (hϑ_cd.mul hψ_cd) hψ_cs.mul_left
  rw [h23_split,
    integral_add (integrable_fun_add (integrable_fun_add (integrable_fun_add
      (integrable_fun_add hj1 hj2) hj3) hj4) hj5) hj6,
    integral_add (integrable_fun_add (integrable_fun_add
      (integrable_fun_add hj1 hj2) hj3) hj4) hj5,
    integral_add (integrable_fun_add (integrable_fun_add hj1 hj2) hj3) hj4,
    integral_add (integrable_fun_add hj1 hj2) hj3,
    integral_add hj1 hj2,
    hlv,
    integral_convective_smul_self hu_cd hdiv_u hv_cd hψ_cd hψ_cs,
    integral_grad_thermal_couple hv_cd hϑ_cd hψ_cd hψ_cs,
    hlϑ,
    integral_convection_scalar_sq hu_cd hdiv_u hϑ_cd hψ_cd hψ_cs] at h23_zero
  -- Expand product derivatives in `h1_zero` and `h23_zero`
  have hexp_u : (∫ x : Euc3, frobInner (fderiv ℝ u x) (fderiv ℝ φ x)) =
      (∫ x : Euc3, frobNormSq (fderiv ℝ u x) * ψ x) +
      (∫ x : Euc3, frobInner (fderiv ℝ u x) (outerProd (u x) (gradient ψ x))) -
      (∫ x : Euc3, frobInner (fderiv ℝ u x) (fderiv ℝ w x)) := by
    have hpt : (fun x : Euc3 ↦ frobInner (fderiv ℝ u x) (fderiv ℝ φ x)) =
        fun x ↦ frobNormSq (fderiv ℝ u x) * ψ x +
          frobInner (fderiv ℝ u x) (outerProd (u x) (gradient ψ x)) -
          frobInner (fderiv ℝ u x) (fderiv ℝ w x) := by
      ext x; rw [hfderiv_φ x, frobInner_def, frobNormSq_def, frobInner_def, frobInner_def,
        frobInner_def, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sub_apply, add_apply, smul_apply,
        inner_sub_right, inner_add_right, inner_smul_right]; ring
    have hu1 : Integrable (fun x : Euc3 ↦ frobNormSq (fderiv ℝ u x) * ψ x) volume :=
      integrable_of_cont_cs ((hfrob_c hfu_c hfu_c).mul hψ_cd.continuous) hψ_cs.mul_left
    have hu2 : Integrable (fun x : Euc3 ↦
        frobInner (fderiv ℝ u x) (outerProd (u x) (gradient ψ x))) volume :=
      integrable_of_cont_cs (hfrob_c hfu_c (hout_c hu_cd.continuous hgψ_cd.continuous))
        (hfrob_cs_right (hout_gψ_cs u))
    have hu3 : Integrable (fun x : Euc3 ↦ frobInner (fderiv ℝ u x) (fderiv ℝ w x)) volume :=
      integrable_of_cont_cs (hfrob_c hfu_c hfw_c) (hfrob_cs_right hfw_cs)
    rw [hpt, integral_sub (integrable_fun_add hu1 hu2) hu3, integral_add hu1 hu2]
  have hexp_v : (∫ x : Euc3, frobInner (outerProd (v x) (v x)) (fderiv ℝ φ x)) =
      (∫ x : Euc3, frobInner (outerProd (v x) (v x)) (fderiv ℝ u x) * ψ x) +
      (∫ x : Euc3, frobInner (outerProd (v x) (v x)) (outerProd (u x) (gradient ψ x))) -
      (∫ x : Euc3, frobInner (outerProd (v x) (v x)) (fderiv ℝ w x)) := by
    have hpt : (fun x : Euc3 ↦ frobInner (outerProd (v x) (v x)) (fderiv ℝ φ x)) =
        fun x ↦ frobInner (outerProd (v x) (v x)) (fderiv ℝ u x) * ψ x +
          frobInner (outerProd (v x) (v x)) (outerProd (u x) (gradient ψ x)) -
          frobInner (outerProd (v x) (v x)) (fderiv ℝ w x) := by
      ext x; rw [hfderiv_φ x, frobInner_def, frobInner_def, frobInner_def, frobInner_def,
        Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sub_apply, add_apply, smul_apply,
        inner_sub_right, inner_add_right, inner_smul_right]; ring
    have hvv_c := hout_c hv_cd.continuous hv_cd.continuous
    have hv1 : Integrable (fun x : Euc3 ↦
        frobInner (outerProd (v x) (v x)) (fderiv ℝ u x) * ψ x) volume :=
      integrable_of_cont_cs ((hfrob_c hvv_c hfu_c).mul hψ_cd.continuous) hψ_cs.mul_left
    have hv2 : Integrable (fun x : Euc3 ↦
        frobInner (outerProd (v x) (v x)) (outerProd (u x) (gradient ψ x))) volume :=
      integrable_of_cont_cs (hfrob_c hvv_c (hout_c hu_cd.continuous hgψ_cd.continuous))
        (hfrob_cs_right (hout_gψ_cs u))
    have hv3 : Integrable (fun x : Euc3 ↦
        frobInner (outerProd (v x) (v x)) (fderiv ℝ w x)) volume :=
      integrable_of_cont_cs (hfrob_c hvv_c hfw_c) (hfrob_cs_right hfw_cs)
    rw [hpt, integral_sub (integrable_fun_add hv1 hv2) hv3, integral_add hv1 hv2]
  have hexp_dv : (∫ x : Euc3, frobInner (fderiv ℝ v x) (fderiv ℝ (fun y ↦ ψ y • v y) x)) =
      (∫ x : Euc3, frobNormSq (fderiv ℝ v x) * ψ x) +
      (∫ x : Euc3, frobInner (fderiv ℝ v x) (outerProd (v x) (gradient ψ x))) := by
    have hpt : (fun x : Euc3 ↦ frobInner (fderiv ℝ v x) (fderiv ℝ (fun y ↦ ψ y • v y) x)) =
        fun x ↦ frobNormSq (fderiv ℝ v x) * ψ x +
          frobInner (fderiv ℝ v x) (outerProd (v x) (gradient ψ x)) := by
      ext x
      have hfd : fderiv ℝ (fun y ↦ ψ y • v y) x =
          ψ x • fderiv ℝ v x + outerProd (v x) (gradient ψ x) := by
        rw [fderiv_fun_smul (hψ_cd.differentiable (by simp) x) (hv_cd.differentiable (by simp) x)]
        congr 1; ext h
        simp [outerProd_apply, gradient, InnerProductSpace.toDual_symm_apply, mul_comm]
      rw [hfd, frobInner_def, frobNormSq_def, frobInner_def, frobInner_def,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]; ring
    have hdv1 : Integrable (fun x : Euc3 ↦ frobNormSq (fderiv ℝ v x) * ψ x) volume :=
      integrable_of_cont_cs ((hfrob_c hfv_c hfv_c).mul hψ_cd.continuous) hψ_cs.mul_left
    have hdv2 : Integrable (fun x : Euc3 ↦
        frobInner (fderiv ℝ v x) (outerProd (v x) (gradient ψ x))) volume :=
      integrable_of_cont_cs (hfrob_c hfv_c (hout_c hv_cd.continuous hgψ_cd.continuous))
        (hfrob_cs_right (hout_gψ_cs v))
    rw [hpt, integral_add hdv1 hdv2]
  have hcs_ϑgψ : HasCompactSupport (fun x ↦ ϑ x • gradient ψ x) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t) fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      have hb : x ∉ Metric.ball 0 t := fun hm ↦ hnot (ball_subset_closedBall hm)
      exact hx (by simp [(h_out x hb).2.2.1])
  have hexp_gϑ : (∫ x : Euc3, ⟪gradient ϑ x, gradient (fun y ↦ ϑ y * ψ y) x⟫_ℝ) =
      (∫ x : Euc3, ‖gradient ϑ x‖ ^ 2 * ψ x) +
      (∫ x : Euc3, ⟪gradient ϑ x, ϑ x • gradient ψ x⟫_ℝ) := by
    have hpt : (fun x : Euc3 ↦ ⟪gradient ϑ x, gradient (fun y ↦ ϑ y * ψ y) x⟫_ℝ) =
        fun x ↦ ‖gradient ϑ x‖ ^ 2 * ψ x + ⟪gradient ϑ x, ϑ x • gradient ψ x⟫_ℝ := by
      ext x
      have hgr : gradient (fun y ↦ ϑ y * ψ y) x = ψ x • gradient ϑ x + ϑ x • gradient ψ x := by
        ext j; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          gradient_apply_eq_partialCoord, gradient_apply_eq_partialCoord,
          gradient_apply_eq_partialCoord,
          partialCoord_mul (hϑ_cd.differentiable (by simp) x)
            (hψ_cd.differentiable (by simp) x) j,
          smul_eq_mul, smul_eq_mul]; ring
      rw [hgr, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hgϑ1 : Integrable (fun x : Euc3 ↦ ‖gradient ϑ x‖ ^ 2 * ψ x) volume :=
      integrable_of_cont_cs ((hgϑ_cd.continuous.norm.pow 2).mul hψ_cd.continuous) hψ_cs.mul_left
    have hgϑ2 : Integrable (fun x : Euc3 ↦ ⟪gradient ϑ x, ϑ x • gradient ψ x⟫_ℝ) volume :=
      integrable_of_cd0_cs (hgϑ_cd.inner ℝ (hϑ_cd.smul hgψ_cd))
        (hasCompactSupport_inner_right hcs_ϑgψ)
    rw [hpt, integral_add hgϑ1 hgϑ2]
  have hexp_vu : (∫ x : Euc3, ⟪directionalConvection v u x, ψ x • v x⟫_ℝ) =
      ∫ x : Euc3, frobInner (outerProd (v x) (v x)) (fderiv ℝ u x) * ψ x := by
    congr 1; ext x
    have hcol (j : Fin 3) : ⟪outerProd (v x) (v x) (EuclideanSpace.single j 1),
        fderiv ℝ u x (EuclideanSpace.single j 1)⟫_ℝ =
        ∑ i : Fin 3, v x i * (v x j * partialCoord j (fun y ↦ u y i) x) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcu : fderiv ℝ (fun y ↦ u y i) x =
          (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ u x) :=
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (u x) i).comp x
          (hu_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [outerProd_apply, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul]
      simp only [partialCoord, hcu, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
        one_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    rw [inner_smul_right, PiLp.inner_apply, frobInner_def, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hcol, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [directionalConvection_apply_eq_sum_partialCoord (hu_cd.differentiable (by simp) x) i]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    change ψ x * (v x i * ∑ j : Fin 3, v x j * partialCoord j (fun y ↦ u y i) x) = _
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp_u, hexp_v] at h1_zero
  rw [hexp_dv, hexp_gϑ, hexp_vu] at h23_zero
  have hk1a : Integrable (fun x : Euc3 ↦ frobNormSq (fderiv ℝ u x) * ψ x) volume :=
    integrable_of_cont_cs ((hfrob_c hfu_c hfu_c).mul hψ_cd.continuous) hψ_cs.mul_left
  have hk1b : Integrable (fun x : Euc3 ↦ frobNormSq (fderiv ℝ v x) * ψ x) volume :=
    integrable_of_cont_cs ((hfrob_c hfv_c hfv_c).mul hψ_cd.continuous) hψ_cs.mul_left
  have hk1c : Integrable (fun x : Euc3 ↦ ‖gradient ϑ x‖ ^ 2 * ψ x) volume :=
    integrable_of_cont_cs ((hgϑ_cd.continuous.norm.pow 2).mul hψ_cd.continuous) hψ_cs.mul_left
  have hk2a : Integrable (fun x : Euc3 ↦
      frobInner (fderiv ℝ u x) (outerProd (u x) (gradient ψ x))) volume :=
    integrable_of_cont_cs (hfrob_c hfu_c (hout_c hu_cd.continuous hgψ_cd.continuous))
      (hfrob_cs_right (hout_gψ_cs u))
  have hk2b : Integrable (fun x : Euc3 ↦
      frobInner (fderiv ℝ v x) (outerProd (v x) (gradient ψ x))) volume :=
    integrable_of_cont_cs (hfrob_c hfv_c (hout_c hv_cd.continuous hgψ_cd.continuous))
      (hfrob_cs_right (hout_gψ_cs v))
  have hk2c : Integrable (fun x : Euc3 ↦ ⟪gradient ϑ x, ϑ x • gradient ψ x⟫_ℝ) volume :=
    integrable_of_cd0_cs (hgϑ_cd.inner ℝ (hϑ_cd.smul hgψ_cd))
      (hasCompactSupport_inner_right hcs_ϑgψ)
  have hk3a : Integrable (fun x : Euc3 ↦ ‖u x‖ ^ 2 * ⟪u x, gradient ψ x⟫_ℝ) volume :=
    integrable_of_cont_cs
      ((hu_cd.continuous.norm.pow 2).mul (hu_cd.continuous.inner hgψ_cd.continuous))
      (hasCompactSupport_inner_right hgψ_cs).mul_left
  have hk3b : Integrable (fun x : Euc3 ↦ ‖v x‖ ^ 2 * ⟪u x, gradient ψ x⟫_ℝ) volume :=
    integrable_of_cont_cs
      ((hv_cd.continuous.norm.pow 2).mul (hu_cd.continuous.inner hgψ_cd.continuous))
      (hasCompactSupport_inner_right hgψ_cs).mul_left
  have hk3c : Integrable (fun x : Euc3 ↦ ϑ x ^ 2 * ⟪u x, gradient ψ x⟫_ℝ) volume :=
    integrable_of_cd0_cs ((hϑ_cd.pow 2).mul (hu_cd.inner ℝ hgψ_cd))
      (hasCompactSupport_inner_right hgψ_cs).mul_left
  have hk4a : Integrable (fun x : Euc3 ↦
      frobInner (outerProd (u x) (u x)) (fderiv ℝ w x)) volume :=
    integrable_of_cont_cs (hfrob_c (hout_c hu_cd.continuous hu_cd.continuous) hfw_c)
      (hfrob_cs_right hfw_cs)
  have hk4b : Integrable (fun x : Euc3 ↦
      frobInner (outerProd (v x) (v x)) (fderiv ℝ w x)) volume :=
    integrable_of_cont_cs (hfrob_c (hout_c hv_cd.continuous hv_cd.continuous) hfw_c)
      (hfrob_cs_right hfw_cs)
  have hg2_fn : (fun x : Euc3 ↦ (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + ϑ x ^ 2) * ⟪u x, gradient ψ x⟫_ℝ) =
      fun x ↦ ‖u x‖ ^ 2 * ⟪u x, gradient ψ x⟫_ℝ + ‖v x‖ ^ 2 * ⟪u x, gradient ψ x⟫_ℝ +
        ϑ x ^ 2 * ⟪u x, gradient ψ x⟫_ℝ := funext fun x ↦ by ring
  have hg3_fn : (fun x : Euc3 ↦
      frobInner (outerProd (u x) (u x) + outerProd (v x) (v x)) (fderiv ℝ w x)) =
      fun x ↦ frobInner (outerProd (u x) (u x)) (fderiv ℝ w x) +
        frobInner (outerProd (v x) (v x)) (fderiv ℝ w x) := by
    ext x; rw [frobInner_def, frobInner_def, frobInner_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [inner_add_left]
  rw [integral_add (integrable_fun_add hk1a hk1b) hk1c, integral_add hk1a hk1b,
    integral_add (integrable_fun_add hk2a hk2b) hk2c, integral_add hk2a hk2b,
    hg2_fn, integral_add (integrable_fun_add hk3a hk3b) hk3c, integral_add hk3a hk3b,
    hg3_fn, integral_add hk4a hk4b]
  linarith only [h1_zero, h23_zero]

/-- Young inequality absorption (`\eqref{ine3.2}`, lines 569–575 of `main.tex`) of the three
gradient cross-terms in `\eqref{ine3.1}`. -/
theorem grad_cutoff_young_bound
    {R t : ℝ}
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hθ : ContDiff ℝ 1 θ)
    (hη : ContDiff ℝ 1 η) (_hη_supp : tsupport η ⊆ Metric.ball 0 t) :
    -(∫ x in Metric.ball 0 t,
        (frobInner (fderiv ℝ u x) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x)) +
          frobInner (fderiv ℝ v x) (outerProd (v x) (gradient (fun y ↦ (η y) ^ 2) x)) +
          ⟪gradient θ x, (θ x - thetaMean R θ) • gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ)) ≤
      (1 / 2 : ℝ) * (∫ x in Metric.ball 0 t,
        (frobNormSq (fderiv ℝ u x) * (η x) ^ 2 +
          frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
          ‖gradient θ x‖ ^ 2 * (η x) ^ 2)) +
      2 * (∫ x in Metric.ball 0 t,
        (‖outerProd (u x) (gradient η x)‖ ^ 2 +
          ‖outerProd (v x) (gradient η x)‖ ^ 2 +
          ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2)) := by
  have hgrad_sq (x : Euc3) : gradient (fun y ↦ (η y) ^ 2) x = (2 * η x) • gradient η x := by
    ext j; rw [PiLp.smul_apply, gradient_apply_eq_partialCoord, gradient_apply_eq_partialCoord,
      smul_eq_mul]
    have heq : (fun y : Euc3 ↦ (η y) ^ 2) = fun y ↦ η y * η y := funext fun y ↦ sq (η y)
    rw [heq, partialCoord_mul (hη.differentiable (by simp) x) (hη.differentiable (by simp) x) j]
    ring
  have hpt_vec (A : Euc3 →L[ℝ] Euc3) (a : Euc3) (x : Euc3) :
      -(frobInner A (outerProd a (gradient (fun y ↦ (η y) ^ 2) x))) ≤
        (1 / 2 : ℝ) * (frobNormSq A * (η x) ^ 2) + 2 * ‖outerProd a (gradient η x)‖ ^ 2 := by
    rw [hgrad_sq x, frobInner_eq_sum, frobNormSq_eq_sum_sq, norm_outerProd, mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hentry : outerProd a ((2 * η x) • gradient η x) (EuclideanSpace.single j 1) i =
        2 * η x * (a i * gradient η x j) := by
      rw [outerProd_apply, inner_smul_left, EuclideanSpace.inner_single_right,
        PiLp.smul_apply, smul_eq_mul]
      simp only [starRingEnd_apply, star_trivial, one_mul]; ring
    rw [hentry]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (A (EuclideanSpace.single j 1) i * η x + 2 * (a i * gradient η x j))]
  have hpt_θ (x : Euc3) :
      -(⟪gradient θ x, (θ x - thetaMean R θ) • gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) ≤
        (1 / 2 : ℝ) * (‖gradient θ x‖ ^ 2 * (η x) ^ 2) +
          2 * ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2 := by
    rw [hgrad_sq x, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
      ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (gradient θ x j * η x + 2 * ((θ x - thetaMean R θ) * gradient η x j))]
  have hfu_c : Continuous (fderiv ℝ u) := (contDiff_one_iff_fderiv.mp hu).2
  have hfv_c : Continuous (fderiv ℝ v) := (contDiff_one_iff_fderiv.mp hv).2
  have hgθ_c : Continuous (gradient θ) :=
    (InnerProductSpace.toDual ℝ Euc3).symm.continuous.comp (contDiff_one_iff_fderiv.mp hθ).2
  have hgη_c : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ Euc3).symm.continuous.comp (contDiff_one_iff_fderiv.mp hη).2
  have hgη2_c : Continuous (gradient (fun y ↦ (η y) ^ 2)) :=
    ((continuous_const.mul hη.continuous).smul hgη_c).congr fun x ↦ (hgrad_sq x).symm
  have hint_lhs : IntegrableOn (fun x : Euc3 ↦
      frobInner (fderiv ℝ u x) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x)) +
        frobInner (fderiv ℝ v x) (outerProd (v x) (gradient (fun y ↦ (η y) ^ 2) x)) +
        ⟪gradient θ x, (θ x - thetaMean R θ) • gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ)
      (Metric.ball 0 t) volume :=
    continuous_integrableOn_ball
      (((continuous_frobInner hfu_c (continuous_outerProd hu.continuous hgη2_c)).add
        (continuous_frobInner hfv_c (continuous_outerProd hv.continuous hgη2_c))).add
        (hgθ_c.inner ((hθ.continuous.sub continuous_const).smul hgη2_c))) t
  have hint_r1 : IntegrableOn (fun x : Euc3 ↦
      frobNormSq (fderiv ℝ u x) * (η x) ^ 2 +
        frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
        ‖gradient θ x‖ ^ 2 * (η x) ^ 2)
      (Metric.ball 0 t) volume :=
    continuous_integrableOn_ball
      ((((continuous_frobNormSq hfu_c).mul (hη.continuous.pow 2)).add
        ((continuous_frobNormSq hfv_c).mul (hη.continuous.pow 2))).add
        ((hgθ_c.norm.pow 2).mul (hη.continuous.pow 2))) t
  have hint_r2 : IntegrableOn (fun x : Euc3 ↦
      ‖outerProd (u x) (gradient η x)‖ ^ 2 +
        ‖outerProd (v x) (gradient η x)‖ ^ 2 +
        ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2)
      (Metric.ball 0 t) volume := by
    have heq : (fun x : Euc3 ↦
        ‖outerProd (u x) (gradient η x)‖ ^ 2 + ‖outerProd (v x) (gradient η x)‖ ^ 2 +
          ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2) =
        fun x ↦ (‖u x‖ * ‖gradient η x‖) ^ 2 + (‖v x‖ * ‖gradient η x‖) ^ 2 +
          ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2 := by
      ext x; rw [norm_outerProd, norm_outerProd]
    rw [heq]
    exact continuous_integrableOn_ball
      ((((hu.continuous.norm.mul hgη_c.norm).pow 2).add
        ((hv.continuous.norm.mul hgη_c.norm).pow 2)).add
        (((hθ.continuous.sub continuous_const).smul hgη_c).norm.pow 2)) t
  rw [← integral_neg]
  calc (∫ x in Metric.ball 0 t,
          -(frobInner (fderiv ℝ u x) (outerProd (u x) (gradient (fun y ↦ (η y) ^ 2) x)) +
            frobInner (fderiv ℝ v x) (outerProd (v x) (gradient (fun y ↦ (η y) ^ 2) x)) +
            ⟪gradient θ x, (θ x - thetaMean R θ) • gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ))
      ≤ ∫ x in Metric.ball 0 t,
          ((1 / 2 : ℝ) * (frobNormSq (fderiv ℝ u x) * (η x) ^ 2 +
              frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
              ‖gradient θ x‖ ^ 2 * (η x) ^ 2) +
            2 * (‖outerProd (u x) (gradient η x)‖ ^ 2 +
              ‖outerProd (v x) (gradient η x)‖ ^ 2 +
              ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2)) :=
        integral_mono_ae hint_lhs.neg ((hint_r1.const_mul (1 / 2)).add (hint_r2.const_mul 2))
          (Filter.Eventually.of_forall fun x ↦ by
            linarith [hpt_vec (fderiv ℝ u x) (u x) x, hpt_vec (fderiv ℝ v x) (v x) x, hpt_θ x])
    _ = (1 / 2 : ℝ) * (∫ x in Metric.ball 0 t,
          (frobNormSq (fderiv ℝ u x) * (η x) ^ 2 +
            frobNormSq (fderiv ℝ v x) * (η x) ^ 2 +
            ‖gradient θ x‖ ^ 2 * (η x) ^ 2)) +
        2 * (∫ x in Metric.ball 0 t,
          (‖outerProd (u x) (gradient η x)‖ ^ 2 +
            ‖outerProd (v x) (gradient η x)‖ ^ 2 +
            ‖(θ x - thetaMean R θ) • gradient η x‖ ^ 2)) := by
        rw [integral_add (hint_r1.const_mul (1 / 2)) (hint_r2.const_mul 2),
          integral_const_mul, integral_const_mul]

end Papers.arxiv_2504_17285

end
end
