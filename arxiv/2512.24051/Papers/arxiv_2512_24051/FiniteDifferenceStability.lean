module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.FiniteDifference

import PaperLib.Analysis.Calculus.StrongRademacher
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stability, Semiconcavity Preservation, and $L^1$ Gradient Approximation for Finite Differences

Section 2.1 stability and semiconcavity preservation (Proposition 2.2) and $L^1$ finite-difference
gradient approximation (Lemma 2.5) for Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for
numerical approximation of convex Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`,
`Basti_Camilli_accepted.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The Crandall–Lions $L^\infty$ rate `O((h + dt)^{1/2})` (`Theorem 2.3` and
`Remark 2.4`) lives in `Papers/arxiv-2512.24051/FiniteDifferenceLinfty.lean`.

## Main declarations

- **Scheme bounds and Proposition 2.2**: `numHamSupNorm`, `numHamPartialSupNorm`,
  `abs_numHam_sub_le_sum`, `lipschitzWith_fdStep`, `lipschitzWith_fdScheme`,
  `abs_fwdDiff_fdScheme_le_sSup`, `abs_bwdDiff_fdScheme_le_sSup`,
  `eLpNorm_fwdDiff_fdScheme_top_le`, `norm_gradient_fdScheme_le`,
  `eLpNorm_gradient_fdScheme_top_le`, `abs_fdScheme_le`, `eLpNorm_fdScheme_top_le`,
  `abs_fdScheme_succ_sub_le`, `isPeriodicSemiConcaveDiff_fdStep`,
  `isPeriodicSemiConcaveDiff_fdScheme`, `isPeriodicSemiconcave_fdScheme`, and
  `prop_properties_scheme`.
- **Lemma 2.5 ($L^1$ finite-difference gradient bound)**: `lemma_finite_difference` and
  `fdScheme_finite_difference_l1_bound`.
- **Viscosity solution space-time Lipschitz regularity**: `viscosity_lipschitz_regularity`.

## Source correspondence

- `Basti_Camilli_accepted.tex` (`arXiv:2512.24051v2`):
  - Proposition 2.2 (Appendix): `prop_properties_scheme` and component
    stability/Lipschitz/semiconcavity lemmas. Consistent with the interpolation semiconcavity
    convention of Section 1.1, an initial datum `g` with interpolation semiconcavity constant `Cg`
    has symmetric second-difference upper bound `2 * Cg`, and the scheme preserves both
    `Dynamics.IsPeriodicSemiConcaveDiff (2 * Cg)` and `IsPeriodicSemiconcave Cg`.
  - Lemma 2.5 (Appendix): `lemma_finite_difference` and `fdScheme_finite_difference_l1_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Filter Finset MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Periodic $L^\infty$ Helpers, Box Bounds, and Proposition 2.2 -/

section SchemeStability

variable {d : ℕ}

private lemma coord_abs_le_norm (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |p i| ≤ ‖p‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le p i

private lemma isLatticePeriodic_gradient {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Dynamics.IsLatticePeriodic u) : Dynamics.IsLatticePeriodic (gradient u) := by
  intro x k
  have hd_shift (k' : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt (Dynamics.intShift k')
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y := by
    have heq : Dynamics.intShift k' = fun z ↦ z + Dynamics.intLatticeVec k' :=
      funext fun z ↦ Dynamics.intShift_def k' z
    rw [heq]
    exact (hasFDerivAt_id (𝕜 := ℝ) y).add_const (Dynamics.intLatticeVec k')
  have hfderiv : fderiv ℝ u (Dynamics.intShift k x) = fderiv ℝ u x := by
    have hshift_eq : u ∘ Dynamics.intShift k = u := funext fun y ↦ hu y k
    by_cases hdx : DifferentiableAt ℝ u (Dynamics.intShift k x)
    · have hcomp : HasFDerivAt (u ∘ Dynamics.intShift k)
          ((fderiv ℝ u (Dynamics.intShift k x)).comp (ContinuousLinearMap.id ℝ _)) x :=
        hdx.hasFDerivAt.comp x (hd_shift k x)
      rw [hshift_eq, ContinuousLinearMap.comp_id] at hcomp
      exact hcomp.fderiv.symm
    · have hdx' : ¬ DifferentiableAt ℝ u x := fun h ↦ hdx <| by
        have hinv : u = u ∘ Dynamics.intShift (-k) := (funext fun y ↦ hu y (-k)).symm
        have hcancel : Dynamics.intShift (-k) (Dynamics.intShift k x) = x := by
          ext i; simp [Dynamics.intShift_def, Dynamics.intLatticeVec_def]
        rw [hinv]
        exact DifferentiableAt.comp (Dynamics.intShift k x) (by rwa [hcancel])
          (hd_shift (-k) (Dynamics.intShift k x)).differentiableAt
      rw [fderiv_zero_of_not_differentiableAt hdx, fderiv_zero_of_not_differentiableAt hdx']
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient, hfderiv]

private lemma eLpNorm_top_fundamentalCube_eq_volume {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {w : EuclideanSpace ℝ (Fin d) → E} (hw : Dynamics.IsLatticePeriodic w)
    (hw_meas : Measurable w) :
    eLpNorm w ⊤ (volume.restrict (Dynamics.fundamentalCube d)) = eLpNorm w ⊤ volume := by
  rw [eLpNorm_exponent_top
      (hw_meas.aestronglyMeasurable (μ := volume.restrict (Dynamics.fundamentalCube d))),
    eLpNorm_exponent_top (hw_meas.aestronglyMeasurable (μ := volume))]
  refine le_antisymm
    (eLpNormEssSup_le_of_ae_eNorm_bound
      (ae_restrict_of_ae (ae_le_eLpNormEssSup (f := w) (μ := volume)))) ?_
  set M := eLpNormEssSup w (volume.restrict (Dynamics.fundamentalCube d))
  have hae_cube : ∀ᵐ x ∂volume.restrict (Dynamics.fundamentalCube d), ‖w x‖ₑ ≤ M :=
    ae_le_eLpNormEssSup (f := w) (μ := volume.restrict (Dynamics.fundamentalCube d))
  have hnull_cube : volume ({x | ¬ ‖w x‖ₑ ≤ M} ∩ Dynamics.fundamentalCube d) = 0 := by
    rwa [ae_iff, Measure.restrict_apply' Dynamics.measurableSet_fundamentalCube] at hae_cube
  have hunion : volume (⋃ k : Fin d → ℤ,
      Dynamics.intShift k ⁻¹' ({y | ¬ ‖w y‖ₑ ≤ M} ∩ Dynamics.fundamentalCube d)) = 0 := by
    refine measure_iUnion_null fun k : Fin d → ℤ ↦ ?_
    change volume ((fun y ↦ y + Dynamics.intLatticeVec k) ⁻¹'
      ({y | ¬ ‖w y‖ₑ ≤ M} ∩ Dynamics.fundamentalCube d)) = 0
    rwa [measure_preimage_add_right]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  rw [ae_iff]
  refine measure_mono_null (fun x (hx : ¬ ‖w x‖ₑ ≤ M) ↦ ?_) hunion
  obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x
  refine Set.mem_iUnion.mpr ⟨k, ?_, hk⟩
  change ¬‖w (Dynamics.intShift k x)‖ₑ ≤ M
  rwa [hw x k]

private lemma bddAbove_range_abs_of_periodic_continuous {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_per : Dynamics.IsLatticePeriodic v) (hv_cont : Continuous v) :
    BddAbove (Set.range fun x ↦ |v x|) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (Real.sqrt d)).exists_bound_of_continuousOn hv_cont.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x
  have hmem : Dynamics.intShift k x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) :=
    mem_closedBall_zero_iff.mpr (Dynamics.norm_le_sqrt_of_mem_fundamentalCube hk)
  simpa only [Real.norm_eq_abs, hv_per x k] using hM (Dynamics.intShift k x) hmem

lemma eLpNorm_top_fundamentalCube_eq_ofReal_sSup {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_per : Dynamics.IsLatticePeriodic v) (hv_cont : Continuous v) :
    eLpNorm v ⊤ (volume.restrict (Dynamics.fundamentalCube d)) =
      ENNReal.ofReal (sSup (Set.range fun x ↦ |v x|)) := by
  rw [eLpNorm_top_fundamentalCube_eq_volume hv_per hv_cont.measurable,
    eLpNorm_exponent_top hv_cont.aestronglyMeasurable]
  have hbdd := bddAbove_range_abs_of_periodic_continuous hv_per hv_cont
  let S := sSup (Set.range fun x ↦ |v x|)
  have hle_S (x : EuclideanSpace ℝ (Fin d)) : |v x| ≤ S := le_csSup hbdd ⟨x, rfl⟩
  have h1 : eLpNormEssSup v volume ≤ ENNReal.ofReal S :=
    eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hle_S x))
  refine le_antisymm h1 ?_
  have hne_top : eLpNormEssSup v volume ≠ ⊤ := (h1.trans_lt ENNReal.ofReal_lt_top).ne
  set M := (eLpNormEssSup v volume).toReal
  have hae : ∀ᵐ x ∂volume, |v x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := volume)] with x hx
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_toReal hne_top]
    exact hx
  have hforall (x : EuclideanSpace ℝ (Fin d)) : |v x| ≤ M := by
    by_contra! hgt
    have hnull : volume {b | M < |v b|} = 0 := by simpa only [not_le] using ae_iff.mp hae
    exact (isOpen_lt continuous_const hv_cont.abs).measure_ne_zero volume ⟨x, hgt⟩ hnull
  have hS_le : S ≤ M := csSup_le ⟨|v 0|, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hforall x)
  exact (ENNReal.ofReal_le_ofReal hS_le).trans_eq (ENNReal.ofReal_toReal hne_top)

/-- Supremum of `|F|` on `numHamBox d (max R 0)`. -/
def numHamSupNorm (R : ℝ) (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun pq ↦ |F pq|) '' numHamBox d (max R 0))

lemma numHamSupNorm_def (R : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    numHamSupNorm R F = sSup ((fun pq ↦ |F pq|) '' numHamBox d (max R 0)) := by
  rw [numHamSupNorm]

lemma numHamSupNorm_nonneg (R : ℝ)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    0 ≤ numHamSupNorm R F := by
  rw [numHamSupNorm_def]
  have hbdd : BddAbove ((fun pq ↦ |F pq|) '' numHamBox d (max R 0)) :=
    ((isCompact_numHamBox (le_max_right R 0)).image hF.abs).bddAbove
  exact (abs_nonneg (F 0)).trans
    (le_csSup hbdd ⟨0, zero_mem_numHamBox (le_max_right R 0), rfl⟩)

lemma abs_le_numHamSupNorm {R : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    {pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hpq : pq ∈ numHamBox d R) :
    |F pq| ≤ numHamSupNorm R F := by
  rw [numHamSupNorm_def]
  rw [mem_numHamBox_iff] at hpq
  have hpq' : pq ∈ numHamBox d (max R 0) := mem_numHamBox_iff.mpr
    ⟨fun i ↦ (hpq.1 i).trans (le_max_left R 0), fun i ↦ (hpq.2 i).trans (le_max_left R 0)⟩
  exact le_csSup (((isCompact_numHamBox (le_max_right R 0)).image hF.abs).bddAbove)
    ⟨pq, hpq', rfl⟩

/-- Uniform partial-derivative bound on `numHamBox d (max R 0)` bounding every `|F_{p_i}|` and
`|F_{q_i}|`. -/
def numHamPartialSupNorm (R : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun pq ↦ ∑ i : Fin d, (|numHamPartialP i F pq| + |numHamPartialQ i F pq|)) ''
    numHamBox d (max R 0))

lemma numHamPartialSupNorm_def (R : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    numHamPartialSupNorm R F =
      sSup ((fun pq ↦ ∑ i : Fin d, (|numHamPartialP i F pq| + |numHamPartialQ i F pq|)) ''
        numHamBox d (max R 0)) := by
  rw [numHamPartialSupNorm]

private lemma continuous_sum_abs_numHamPartials
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun pq ↦ ∑ i : Fin d, (|numHamPartialP i F pq| + |numHamPartialQ i F pq|)) := by
  have hP (i : Fin d) : Continuous (numHamPartialP i F) := by
    rw [funext (numHamPartialP_def i F)]
    exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hQ (i : Fin d) : Continuous (numHamPartialQ i F) := by
    rw [funext (numHamPartialQ_def i F)]
    exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  fun_prop

lemma numHamPartialSupNorm_nonneg (R : ℝ)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) :
    0 ≤ numHamPartialSupNorm R F := by
  rw [numHamPartialSupNorm_def]
  let S := fun pq ↦ ∑ i : Fin d, (|numHamPartialP i F pq| + |numHamPartialQ i F pq|)
  have hbdd : BddAbove (S '' numHamBox d (max R 0)) :=
    ((isCompact_numHamBox (le_max_right R 0)).image
      (continuous_sum_abs_numHamPartials hF)).bddAbove
  have h0 : 0 ≤ S 0 := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact h0.trans (le_csSup hbdd ⟨0, zero_mem_numHamBox (le_max_right R 0), rfl⟩)

lemma abs_numHamPartial_le {R : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F)
    {pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hpq : pq ∈ numHamBox d R)
    (i : Fin d) :
    |numHamPartialP i F pq| ≤ numHamPartialSupNorm R F ∧
      |numHamPartialQ i F pq| ≤ numHamPartialSupNorm R F := by
  rw [numHamPartialSupNorm_def]
  rw [mem_numHamBox_iff] at hpq
  let S := fun w ↦ ∑ j : Fin d, (|numHamPartialP j F w| + |numHamPartialQ j F w|)
  have hpq' : pq ∈ numHamBox d (max R 0) := mem_numHamBox_iff.mpr
    ⟨fun j ↦ (hpq.1 j).trans (le_max_left R 0), fun j ↦ (hpq.2 j).trans (le_max_left R 0)⟩
  have hbdd : BddAbove (S '' numHamBox d (max R 0)) :=
    ((isCompact_numHamBox (le_max_right R 0)).image
      (continuous_sum_abs_numHamPartials hF)).bddAbove
  have hS : S pq ≤ sSup (S '' numHamBox d (max R 0)) := le_csSup hbdd ⟨pq, hpq', rfl⟩
  have hterm : |numHamPartialP i F pq| + |numHamPartialQ i F pq| ≤ S pq :=
    Finset.single_le_sum
      (f := fun j ↦ |numHamPartialP j F pq| + |numHamPartialQ j F pq|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  exact ⟨by linarith [abs_nonneg (numHamPartialQ i F pq)],
    by linarith [abs_nonneg (numHamPartialP i F pq)]⟩

theorem exists_numHamBox_mvt
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) {R : ℝ}
    {pq pq' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hpq : pq ∈ numHamBox d R) (hpq' : pq' ∈ numHamBox d R) :
    ∃ ξ ∈ numHamBox d R, F pq' - F pq =
      ∑ i : Fin d, (numHamPartialP i F ξ * (pq'.1 i - pq.1 i) +
        numHamPartialQ i F ξ * (pq'.2 i - pq.2 i)) := by
  let gline : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun t ↦ (1 - t) • pq + t • pq'
  let φ : ℝ → ℝ := fun t ↦ F (gline t)
  have hderiv (t : ℝ) : HasDerivAt φ (fderiv ℝ F (gline t) (pq' - pq)) t := by
    have hg : HasDerivAt gline (pq' - pq) t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const pq).add
        ((hasDerivAt_id' t).smul_const pq')).congr_deriv (by ext <;> simp <;> ring)
    exact (hF.differentiable one_ne_zero (gline t)).hasFDerivAt.comp_hasDerivAt t hg
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ fderiv ℝ F (gline t) (pq' - pq)) zero_lt_one
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
  refine ⟨gline t₀, convex_numHamBox R hpq hpq' (sub_nonneg.mpr ht₀.2.le) ht₀.1.le (by ring), ?_⟩
  have h0 : φ 0 = F pq := by simp [φ, gline]
  have h1 : φ 1 = F pq' := by simp [φ, gline]
  rw [h0, h1, sub_zero, div_one] at hslope
  rw [← hslope, fderiv_numHam_apply]; rfl

/-- Coordinatewise `ℓ^1` Lipschitz bound for `F` on `numHamBox d R`. -/
theorem abs_numHam_sub_le_sum {R : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F)
    {pq pq' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hpq : pq ∈ numHamBox d R) (hpq' : pq' ∈ numHamBox d R) :
    |F pq' - F pq| ≤
      numHamPartialSupNorm R F * ∑ i : Fin d, (|pq'.1 i - pq.1 i| + |pq'.2 i - pq.2 i|) := by
  obtain ⟨ξ, hξ, hmvt⟩ := exists_numHamBox_mvt hF hpq hpq'
  rw [hmvt, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs
    (fun i : Fin d ↦ numHamPartialP i F ξ * (pq'.1 i - pq.1 i) +
      numHamPartialQ i F ξ * (pq'.2 i - pq.2 i)) Finset.univ).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  obtain ⟨hP, hQ⟩ := abs_numHamPartial_le hF hξ i
  calc |numHamPartialP i F ξ * (pq'.1 i - pq.1 i) + numHamPartialQ i F ξ * (pq'.2 i - pq.2 i)|
      ≤ |numHamPartialP i F ξ| * |pq'.1 i - pq.1 i| +
          |numHamPartialQ i F ξ| * |pq'.2 i - pq.2 i| := by
        simpa only [abs_mul] using abs_add_le (numHamPartialP i F ξ * (pq'.1 i - pq.1 i))
          (numHamPartialQ i F ξ * (pq'.2 i - pq.2 i))
    _ ≤ numHamPartialSupNorm R F * |pq'.1 i - pq.1 i| +
          numHamPartialSupNorm R F * |pq'.2 i - pq.2 i| :=
        add_le_add (mul_le_mul_of_nonneg_right hP (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hQ (abs_nonneg _))
    _ = numHamPartialSupNorm R F * (|pq'.1 i - pq.1 i| + |pq'.2 i - pq.2 i|) := by ring

private lemma fdStep_add_sub_le {R h dt : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_p : ∀ i x, |Dynamics.coordFwdDiff i h v x| ≤ R)
    (hv_q : ∀ i x, |Dynamics.coordBwdDiff i h v x| ≤ R)
    {δ : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hδ : ∀ y, v (y + δ) - v y ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    fdStep F h dt v (x + δ) - fdStep F h dt v x ≤ B := by
  have hle := hM.fdStep_mono (v := fun y ↦ v (y + δ)) (w := fun y ↦ v y + B) (x := x)
    (fun i ↦ by rw [fwdDiff_comp_add_right]; exact hv_p i (x + δ))
    (fun i ↦ by rw [bwdDiff_comp_add_right]; exact hv_q i (x + δ))
    (fun i ↦ by rw [fwdDiff_add_const]; exact hv_p i x)
    (fun i ↦ by rw [bwdDiff_add_const]; exact hv_q i x)
    (by linarith [hδ x])
    (fun i ↦ by linarith [hδ (x + h • EuclideanSpace.single i 1)])
    (fun i ↦ by linarith [hδ (x - h • EuclideanSpace.single i 1)])
  rw [fdStep_comp_add_right, fdStep_add_const] at hle
  linarith

/-- Nonexpansiveness of spatial shift differences under a monotone finite-difference step. -/
theorem abs_fdStep_add_sub_le {R h dt : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_p : ∀ i x, |Dynamics.coordFwdDiff i h v x| ≤ R)
    (hv_q : ∀ i x, |Dynamics.coordBwdDiff i h v x| ≤ R)
    {δ : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hδ : ∀ y, |v (y + δ) - v y| ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    |fdStep F h dt v (x + δ) - fdStep F h dt v x| ≤ B := by
  have h1 := fdStep_add_sub_le hM hv_p hv_q (fun y ↦ (le_abs_self _).trans (hδ y)) x
  have h2 := fdStep_add_sub_le hM hv_p hv_q (δ := -δ)
    (fun y ↦ by
      have hy := hδ (y - δ)
      rw [sub_add_cancel] at hy
      have hneg : v (y + -δ) - v y = -(v y - v (y - δ)) := by rw [← sub_eq_add_neg]; ring
      rw [hneg]; exact (neg_le_abs _).trans hy) (x + δ)
  rw [add_neg_cancel_right] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- `fdStep F h dt` preserves `LipschitzWith K` whenever `(K : ℝ) ≤ R` and `(F3)` holds. -/
theorem lipschitzWith_fdStep {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : LipschitzWith K v) (hK : (K : ℝ) ≤ R) :
    LipschitzWith K (fdStep F h dt v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hv_p (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) : |Dynamics.coordFwdDiff i h v z| ≤ R :=
    (abs_fwdDiff_le_of_lipschitzWith hv hM.h_pos i z).trans hK
  have hv_q (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) : |Dynamics.coordBwdDiff i h v z| ≤ R :=
    (abs_bwdDiff_le_of_lipschitzWith hv hM.h_pos i z).trans hK
  have hstep := abs_fdStep_add_sub_le hM hv_p hv_q (δ := x - y) (B := (K : ℝ) * dist x y)
    (fun z ↦ by
      have hd := hv.dist_le_mul (z + (x - y)) z
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm] at hd
      exact hd) y
  simpa only [Real.dist_eq, add_sub_cancel] using hstep

/-- Every scheme iterate `fdScheme F g h dt n` is `K`-Lipschitz whenever `g` is `K`-Lipschitz and
`(K : ℝ) ≤ R`. -/
theorem lipschitzWith_fdScheme {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) :
    LipschitzWith K (fdScheme F g h dt n) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => simpa using lipschitzWith_fdStep hM ih hK

theorem abs_fwdDiff_fdScheme_le {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |Dynamics.coordFwdDiff i h (fdScheme F g h dt n) x| ≤ K :=
  abs_fwdDiff_le_of_lipschitzWith (lipschitzWith_fdScheme hM hg hK n) hM.h_pos i x

theorem abs_bwdDiff_fdScheme_le {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |Dynamics.coordBwdDiff i h (fdScheme F g h dt n) x| ≤ K :=
  abs_bwdDiff_le_of_lipschitzWith (lipschitzWith_fdScheme hM hg hK n) hM.h_pos i x

theorem fdScheme_slopes_mem_numHamBox {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (-fwdDiffVec h (fdScheme F g h dt n) x, bwdDiffVec h (fdScheme F g h dt n) x) ∈
      numHamBox d K :=
  mem_numHamBox_iff.mpr
    ⟨fun i ↦ abs_neg_fwdDiffVec_apply_le_of_lipschitzWith (lipschitzWith_fdScheme hM hg hK n)
        hM.h_pos x i,
      fun i ↦ by simpa using abs_bwdDiff_fdScheme_le hM hg hK n i x⟩

/-- Coordinatewise forward-difference $L^\infty$ contraction
`|\delta_h^{(i)} u_n^\varepsilon(x)| \le \sup_y |\delta_h^{(i)} g(y)|` (Proposition 2.2(i)). -/
theorem abs_fwdDiff_fdScheme_le_sSup {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |Dynamics.coordFwdDiff i h (fdScheme F g h dt n) x| ≤
      sSup (Set.range fun y ↦ |Dynamics.coordFwdDiff i h g y|) := by
  have hh := hM.h_pos
  let S := sSup (Set.range fun y ↦ |Dynamics.coordFwdDiff i h g y|)
  have hbdd : BddAbove (Set.range fun y ↦ |Dynamics.coordFwdDiff i h g y|) :=
    ⟨K, by rintro _ ⟨y, rfl⟩; exact abs_fwdDiff_le_of_lipschitzWith hg hh i y⟩
  have hshift : ∀ m : ℕ, ∀ z : EuclideanSpace ℝ (Fin d),
      |fdScheme F g h dt m (z + h • EuclideanSpace.single i 1) - fdScheme F g h dt m z| ≤
        h * S := by
    intro m
    induction m with
    | zero =>
      intro z
      have hle : |Dynamics.coordFwdDiff i h g z| ≤ S := le_csSup hbdd ⟨z, rfl⟩
      rw [Dynamics.coordFwdDiff_apply, abs_div, abs_of_pos hh] at hle
      simpa only [fdScheme_zero, mul_comm h S] using (div_le_iff₀ hh).mp hle
    | succ m ih =>
      intro z
      rw [fdScheme_succ]
      exact abs_fdStep_add_sub_le hM
        (fun j w ↦ (abs_fwdDiff_fdScheme_le hM hg hK m j w).trans hK)
        (fun j w ↦ (abs_bwdDiff_fdScheme_le hM hg hK m j w).trans hK) ih z
  rw [Dynamics.coordFwdDiff_apply, abs_div, abs_of_pos hh]
  exact (div_le_iff₀ hh).mpr (by linarith [hshift n x])

/-- Coordinatewise backward-difference $L^\infty$ contraction
`|\delta_{-h}^{(i)} u_n^\varepsilon(x)| \le \sup_y |\delta_{-h}^{(i)} g(y)|`. -/
theorem abs_bwdDiff_fdScheme_le_sSup {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |Dynamics.coordBwdDiff i h (fdScheme F g h dt n) x| ≤
      sSup (Set.range fun y ↦ |Dynamics.coordBwdDiff i h g y|) := by
  have heq_range : (Set.range fun y ↦ |Dynamics.coordBwdDiff i h g y|) =
      (Set.range fun y ↦ |Dynamics.coordFwdDiff i h g y|) := by
    ext r; constructor <;> rintro ⟨y, rfl⟩
    · refine ⟨y - h • EuclideanSpace.single i 1, ?_⟩
      dsimp only; rw [bwdDiff_eq_fwdDiff_sub]
    · refine ⟨y + h • EuclideanSpace.single i 1, ?_⟩
      dsimp only; rw [bwdDiff_eq_fwdDiff_sub, add_sub_cancel_right]
  rw [bwdDiff_eq_fwdDiff_sub, heq_range]
  exact abs_fwdDiff_fdScheme_le_sSup hM hg hK n i _

/-- Coordinatewise forward-difference `eLpNorm ... ⊤` contraction on `fundamentalCube d`. -/
theorem eLpNorm_fwdDiff_fdScheme_top_le {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_per : Dynamics.IsLatticePeriodic g) (hg_lip : LipschitzWith K g) (hK : (K : ℝ) ≤ R)
    (n : ℕ) (i : Fin d) :
    eLpNorm (Dynamics.coordFwdDiff i h (fdScheme F g h dt n)) ⊤
        (volume.restrict (Dynamics.fundamentalCube d)) ≤
      eLpNorm (Dynamics.coordFwdDiff i h g) ⊤ (volume.restrict (Dynamics.fundamentalCube d)) := by
  have hun_cont := (lipschitzWith_fdScheme hM hg_lip hK n).continuous
  have hc_un : Continuous (Dynamics.coordFwdDiff i h (fdScheme F g h dt n)) := by
    rw [Dynamics.coordFwdDiff_def]
    exact ((hun_cont.comp (continuous_id.add continuous_const)).sub hun_cont).div_const h
  have hc_g : Continuous (Dynamics.coordFwdDiff i h g) := by
    rw [Dynamics.coordFwdDiff_def]
    exact ((hg_lip.continuous.comp (continuous_id.add continuous_const)).sub
      hg_lip.continuous).div_const h
  rw [eLpNorm_top_fundamentalCube_eq_ofReal_sSup
      ((isLatticePeriodic_fdScheme F hg_per h dt n).fwdDiff i h) hc_un,
    eLpNorm_top_fundamentalCube_eq_ofReal_sSup (hg_per.fwdDiff i h) hc_g]
  refine ENNReal.ofReal_le_ofReal (csSup_le ⟨_, 0, rfl⟩ ?_)
  rintro _ ⟨x, rfl⟩
  exact abs_fwdDiff_fdScheme_le_sSup hM hg_lip hK n i x

/-- Pointwise gradient norm bound `‖gradient (fdScheme F g h dt n) x‖ ≤ K` everywhere. -/
theorem norm_gradient_fdScheme_le {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fdScheme F g h dt n) x‖ ≤ K := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_fdScheme hM hg hK n)

/-- Essential-supremum gradient contraction
`‖D u_n^ε‖_{L^\infty(\mathbb{T}^d)} ≤ ‖D g‖_{L^\infty(\mathbb{T}^d)}` (Proposition 2.2(i)). -/
theorem eLpNorm_gradient_fdScheme_top_le {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_per : Dynamics.IsLatticePeriodic g) (hg_lip : LipschitzWith K g) (hK : (K : ℝ) ≤ R)
    (n : ℕ) :
    eLpNorm (gradient (fdScheme F g h dt n)) ⊤ (volume.restrict (Dynamics.fundamentalCube d)) ≤
      eLpNorm (gradient g) ⊤ (volume.restrict (Dynamics.fundamentalCube d)) := by
  let Lg : ℝ≥0 := ⟨Metric.lipschitzSeminorm g, Metric.lipschitzSeminorm_nonneg g⟩
  have hg_Lg : LipschitzWith Lg g := hg_lip.isLipschitz.lipschitzWith_lipschitzSeminorm
  have hLg_R : (Lg : ℝ) ≤ R := (Metric.lipschitzSeminorm_le_coe hg_lip).trans hK
  have hun_Lg : LipschitzWith Lg (fdScheme F g h dt n) := lipschitzWith_fdScheme hM hg_Lg hLg_R n
  have hsemi_le : Metric.lipschitzSeminorm (fdScheme F g h dt n) ≤ Metric.lipschitzSeminorm g :=
    Metric.lipschitzSeminorm_le_coe hun_Lg
  rw [eLpNorm_top_fundamentalCube_eq_volume
      (isLatticePeriodic_gradient (isLatticePeriodic_fdScheme F hg_per h dt n))
      (TauCeti.measurable_gradient _),
    eLpNorm_top_fundamentalCube_eq_volume (isLatticePeriodic_gradient hg_per)
      (TauCeti.measurable_gradient _),
    eLpNorm_exponent_top (TauCeti.measurable_gradient _).aestronglyMeasurable,
    eLpNorm_exponent_top (TauCeti.measurable_gradient _).aestronglyMeasurable,
    ← ofReal_lipschitzSeminorm_eq_eLpNormEssSup_gradient (μ := volume) hun_Lg.isLipschitz,
    ← ofReal_lipschitzSeminorm_eq_eLpNormEssSup_gradient (μ := volume) hg_lip.isLipschitz]
  exact ENNReal.ofReal_le_ofReal hsemi_le

/-- Drift-shifted $L^\infty$ bound `|u_n^ε(x) + n * dt * F(0, 0)| ≤ B` for any uniform bound `B`
on `|g|`. -/
theorem abs_fdScheme_add_drift_le {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |fdScheme F g h dt n x + (n : ℝ) * dt * F (0, 0)| ≤ B := by
  induction n generalizing x with
  | zero => simpa using hB x
  | succ n ih =>
    have hc_hi := hM.fdStep_mono (v := fdScheme F g h dt n)
      (w := fun _ ↦ B - (n : ℝ) * dt * F (0, 0)) (x := x)
      (fun i ↦ (abs_fwdDiff_fdScheme_le hM hg hK n i x).trans hK)
      (fun i ↦ (abs_bwdDiff_fdScheme_le hM hg hK n i x).trans hK)
      (fun i ↦ by rw [fwdDiff_const, abs_zero]; exact hM.R_pos.le)
      (fun i ↦ by rw [bwdDiff_const, abs_zero]; exact hM.R_pos.le)
      (by linarith [(abs_le.mp (ih x)).2])
      (fun i ↦ by linarith [(abs_le.mp (ih (x + h • EuclideanSpace.single i 1))).2])
      (fun i ↦ by linarith [(abs_le.mp (ih (x - h • EuclideanSpace.single i 1))).2])
    have hc_lo := hM.fdStep_mono (v := fun _ ↦ -B - (n : ℝ) * dt * F (0, 0))
      (w := fdScheme F g h dt n) (x := x)
      (fun i ↦ by rw [fwdDiff_const, abs_zero]; exact hM.R_pos.le)
      (fun i ↦ by rw [bwdDiff_const, abs_zero]; exact hM.R_pos.le)
      (fun i ↦ (abs_fwdDiff_fdScheme_le hM hg hK n i x).trans hK)
      (fun i ↦ (abs_bwdDiff_fdScheme_le hM hg hK n i x).trans hK)
      (by linarith [(abs_le.mp (ih x)).1])
      (fun i ↦ by linarith [(abs_le.mp (ih (x + h • EuclideanSpace.single i 1))).1])
      (fun i ↦ by linarith [(abs_le.mp (ih (x - h • EuclideanSpace.single i 1))).1])
    rw [fdStep_const] at hc_hi hc_lo
    rw [fdScheme_succ, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pointwise $L^\infty$ stability bound
`|u_n^ε(x)| ≤ sup_y |g(y)| + n * dt * |H 0|` (Proposition 2.2(ii)). -/
theorem abs_fdScheme_le {R h dt : ℝ} {K : ℝ≥0}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) (hF0 : F (0, 0) = H 0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_per : Dynamics.IsLatticePeriodic g)
    (hg_lip : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |fdScheme F g h dt n x| ≤ sSup (Set.range fun y ↦ |g y|) + (n : ℝ) * dt * |H 0| := by
  have hbdd := bddAbove_range_abs_of_periodic_continuous hg_per hg_lip.continuous
  have hdr := abs_fdScheme_add_drift_le hM hg_lip hK
    (fun y ↦ le_csSup hbdd ⟨y, rfl⟩) n x
  rw [hF0] at hdr
  have htri := abs_sub_le (fdScheme F g h dt n x + (n : ℝ) * dt * H 0) 0 ((n : ℝ) * dt * H 0)
  simp only [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at htri
  have hprod : |(n : ℝ) * dt * H 0| = (n : ℝ) * dt * |H 0| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hM.dt_pos]
  linarith

/-- Essential-supremum $L^\infty$ stability bound on `fundamentalCube d`
`‖u_n^ε‖_{L^\infty(\mathbb{T}^d)} ≤ ‖g‖_{L^\infty(\mathbb{T}^d)} + n * dt * |H 0|`. -/
theorem eLpNorm_fdScheme_top_le {R h dt : ℝ} {K : ℝ≥0}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) (hF0 : F (0, 0) = H 0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_per : Dynamics.IsLatticePeriodic g)
    (hg_lip : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) :
    eLpNorm (fdScheme F g h dt n) ⊤ (volume.restrict (Dynamics.fundamentalCube d)) ≤
      eLpNorm g ⊤ (volume.restrict (Dynamics.fundamentalCube d)) +
        ENNReal.ofReal ((n : ℝ) * dt * |H 0|) := by
  have hS_nn : 0 ≤ sSup (Set.range fun y ↦ |g y|) :=
    (abs_nonneg (g 0)).trans
      (le_csSup (bddAbove_range_abs_of_periodic_continuous hg_per hg_lip.continuous) ⟨0, rfl⟩)
  rw [eLpNorm_top_fundamentalCube_eq_ofReal_sSup
      (isLatticePeriodic_fdScheme F hg_per h dt n)
      (lipschitzWith_fdScheme hM hg_lip hK n).continuous,
    eLpNorm_top_fundamentalCube_eq_ofReal_sSup hg_per hg_lip.continuous,
    ← ENNReal.ofReal_add hS_nn (by have := hM.dt_pos; positivity)]
  refine ENNReal.ofReal_le_ofReal (csSup_le ⟨_, 0, rfl⟩ ?_)
  rintro _ ⟨x, rfl⟩
  exact abs_fdScheme_le hM hF0 hg_per hg_lip hK n x

/-- Uniform discrete time-step bound `|u_{n+1}^ε(x) - u_n^ε(x)| ≤ dt * numHamSupNorm K F`. -/
theorem abs_fdScheme_succ_sub_le {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hM : IsMonotoneFDScheme R h dt F)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |fdScheme F g h dt (n + 1) x - fdScheme F g h dt n x| ≤ dt * numHamSupNorm K F := by
  have heq : fdScheme F g h dt (n + 1) x - fdScheme F g h dt n x =
      -dt * F (-fwdDiffVec h (fdScheme F g h dt n) x, bwdDiffVec h (fdScheme F g h dt n) x) := by
    rw [fdScheme_succ_apply]; ring
  rw [heq, abs_mul, abs_neg, abs_of_pos hM.dt_pos]
  exact mul_le_mul_of_nonneg_left
    (abs_le_numHamSupNorm hF (fdScheme_slopes_mem_numHamBox hM hg hK n x)) hM.dt_pos.le

private lemma convexOn_fderiv_le_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF_cd : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F) (X Y : E) :
    fderiv ℝ F Y (X - Y) ≤ F X - F Y := by
  let gline : ℝ → E := fun t ↦ (1 - t) • Y + t • X
  have hg0 : gline 0 = Y := by simp [gline]
  have hg_der : HasDerivAt gline (X - Y) 0 :=
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0)).smul_const Y).add
      ((hasDerivAt_id' 0).smul_const X)).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hF_der : HasFDerivAt F (fderiv ℝ F Y) (gline 0) := by
    rw [hg0]; exact (hF_cd.differentiable one_ne_zero Y).hasFDerivAt
  have hφ_der : HasDerivAt (F ∘ gline) (fderiv ℝ F Y (X - Y)) 0 :=
    hF_der.comp_hasDerivAt 0 hg_der
  refine le_of_tendsto hφ_der.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hconv := hF_conv.2 (x := Y) (y := X) trivial trivial
    (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hsub : (F ∘ gline) t - (F ∘ gline) 0 ≤ t * (F X - F Y) := by
    simp only [Function.comp_apply, hg0, gline]
    simp only [smul_eq_mul] at hconv; linarith
  simpa only [zero_add, smul_eq_mul] using
    (inv_mul_le_iff₀ ht.1).mpr (by linarith)

private lemma convexOn_second_diff_ge_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF_cd : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F) (X Y Z : E) :
    fderiv ℝ F Y ((X - Y) + (Z - Y)) ≤ F X - 2 * F Y + F Z := by
  rw [map_add]
  linarith [convexOn_fderiv_le_sub hF_cd hF_conv X Y, convexOn_fderiv_le_sub hF_cd hF_conv Z Y]

/-- Preservation of symmetric second-difference periodic semiconcavity under `fdStep`
(Appendix lines 977–1034). -/
theorem isPeriodicSemiConcaveDiff_fdStep {R h dt C_diff : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hM : IsMonotoneFDScheme R h dt F) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_lip : LipschitzWith K v) (hK : (K : ℝ) ≤ R)
    (hv_sc : Dynamics.IsPeriodicSemiConcaveDiff C_diff v) :
    Dynamics.IsPeriodicSemiConcaveDiff C_diff (fdStep F h dt v) := by
  have hh := hM.h_pos; have hdt := hM.dt_pos
  refine ⟨isLatticePeriodic_fdStep F h dt hv_sc.1, fun x k ↦ ?_⟩
  let D : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ v (y + k) + v (y - k) - 2 * v y
  have hD_le (y : EuclideanSpace ℝ (Fin d)) : D y ≤ C_diff * ‖k‖ ^ 2 := hv_sc.2 y k
  let A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (-fwdDiffVec h v y, bwdDiffVec h v y)
  have hAx_mem : A x ∈ numHamBox d R := mem_numHamBox_iff.mpr
    ⟨fun i ↦ (abs_neg_fwdDiffVec_apply_le_of_lipschitzWith hv_lip hh x i).trans hK,
     fun i ↦ by
       dsimp only [A]; rw [bwdDiffVec_apply]
       exact (abs_bwdDiff_le_of_lipschitzWith hv_lip hh i x).trans hK⟩
  obtain ⟨hp_nn, hq_nn, hcfl⟩ :=
    (rem_monotonicity_cfl hF_cd hM.R_pos hh hdt).mp hM (A x) hAx_mem
  have hstep_eq : fdStep F h dt v (x + k) + fdStep F h dt v (x - k) - 2 * fdStep F h dt v x =
      D x - dt * (F (A (x + k)) - 2 * F (A x) + F (A (x - k))) := by
    simp only [fdStep_apply, D, A]; ring
  have hconv_lb := convexOn_second_diff_ge_fderiv hF_cd hF_conv (A (x + k)) (A x) (A (x - k))
  let U := (A (x + k) - A x) + (A (x - k) - A x)
  have hU1 (i : Fin d) : U.1 i = -(D (x + h • EuclideanSpace.single i 1) - D x) / h := by
    simp only [U, A, Prod.fst_add, Prod.fst_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      fwdDiffVec_apply, Dynamics.coordFwdDiff_apply, D]
    have hp1 : x + k + h • EuclideanSpace.single i 1 = x + h • EuclideanSpace.single i 1 + k := by
      abel
    have hm1 : x - k + h • EuclideanSpace.single i 1 = x + h • EuclideanSpace.single i 1 - k := by
      abel
    rw [hp1, hm1]; field_simp [hh.ne']; ring
  have hU2 (i : Fin d) : U.2 i = (D x - D (x - h • EuclideanSpace.single i 1)) / h := by
    simp only [U, A, Prod.snd_add, Prod.snd_sub, PiLp.add_apply, PiLp.sub_apply,
      bwdDiffVec_apply, Dynamics.coordBwdDiff_apply, D]
    have hp1 : x + k - h • EuclideanSpace.single i 1 = x - h • EuclideanSpace.single i 1 + k := by
      abel
    have hm1 : x - k - h • EuclideanSpace.single i 1 = x - h • EuclideanSpace.single i 1 - k := by
      abel
    rw [hp1, hm1]; field_simp [hh.ne']; ring
  have hcomb : D x - dt * fderiv ℝ F (A x) U =
      (1 - (dt / h) * ∑ i : Fin d, (numHamPartialP i F (A x) + numHamPartialQ i F (A x))) * D x +
        (dt / h) * ∑ i : Fin d, (numHamPartialP i F (A x) *
          D (x + h • EuclideanSpace.single i 1) +
            numHamPartialQ i F (A x) * D (x - h • EuclideanSpace.single i 1)) := by
    rw [fderiv_numHam_apply]
    have hsum_eq : ∑ i : Fin d,
          (numHamPartialP i F (A x) * U.1 i + numHamPartialQ i F (A x) * U.2 i) =
        (1 / h) * ∑ i : Fin d, ((numHamPartialP i F (A x) + numHamPartialQ i F (A x)) * D x -
          (numHamPartialP i F (A x) * D (x + h • EuclideanSpace.single i 1) +
            numHamPartialQ i F (A x) * D (x - h • EuclideanSpace.single i 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hU1 i, hU2 i]; field_simp [hh.ne']; ring
    rw [hsum_eq]; simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]; field_simp [hh.ne']; ring
  have hc0 : 0 ≤ 1 - (dt / h) *
      ∑ i : Fin d, (numHamPartialP i F (A x) + numHamPartialQ i F (A x)) := by
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hh]; exact hcfl
  have hsum_bd : ∑ i : Fin d, (numHamPartialP i F (A x) * D (x + h • EuclideanSpace.single i 1) +
        numHamPartialQ i F (A x) * D (x - h • EuclideanSpace.single i 1)) ≤
      (∑ i : Fin d, (numHamPartialP i F (A x) + numHamPartialQ i F (A x))) *
        (C_diff * ‖k‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc numHamPartialP i F (A x) * D (x + h • EuclideanSpace.single i 1) +
          numHamPartialQ i F (A x) * D (x - h • EuclideanSpace.single i 1)
        ≤ numHamPartialP i F (A x) * (C_diff * ‖k‖ ^ 2) +
            numHamPartialQ i F (A x) * (C_diff * ‖k‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hD_le _) (hp_nn i))
            (mul_le_mul_of_nonneg_left (hD_le _) (hq_nn i))
      _ = (numHamPartialP i F (A x) + numHamPartialQ i F (A x)) * (C_diff * ‖k‖ ^ 2) := by ring
  calc fdStep F h dt v (x + k) + fdStep F h dt v (x - k) - 2 * fdStep F h dt v x
      ≤ D x - dt * fderiv ℝ F (A x) U := by rw [hstep_eq]; nlinarith
    _ ≤ (1 - (dt / h) * ∑ i : Fin d, (numHamPartialP i F (A x) + numHamPartialQ i F (A x))) *
          (C_diff * ‖k‖ ^ 2) +
        (dt / h) * ((∑ i : Fin d, (numHamPartialP i F (A x) + numHamPartialQ i F (A x))) *
          (C_diff * ‖k‖ ^ 2)) := by
        rw [hcomb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hD_le x) hc0)
          (mul_le_mul_of_nonneg_left hsum_bd (div_nonneg hdt.le hh.le))
    _ = C_diff * ‖k‖ ^ 2 := by ring

/-- Preservation of `Dynamics.IsPeriodicSemiConcaveDiff C_diff` across all scheme iterates `n`. -/
theorem isPeriodicSemiConcaveDiff_fdScheme {R h dt C_diff : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lip : LipschitzWith K g) (hK : (K : ℝ) ≤ R)
    (hg_sc : Dynamics.IsPeriodicSemiConcaveDiff C_diff g) (n : ℕ) :
    Dynamics.IsPeriodicSemiConcaveDiff C_diff (fdScheme F g h dt n) := by
  induction n with
  | zero => simpa using hg_sc
  | succ n ih =>
    simpa using isPeriodicSemiConcaveDiff_fdStep hF_cd hF_conv hM
      (lipschitzWith_fdScheme hM hg_lip hK n) hK ih

/-- Preservation of `IsPeriodicSemiconcave C` across all scheme iterates `n`
(Proposition 2.2(iii)). -/
theorem isPeriodicSemiconcave_fdScheme {R h dt C : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lip : LipschitzWith K g) (hK : (K : ℝ) ≤ R)
    (hg_sc : IsPeriodicSemiconcave C g) (n : ℕ) :
    IsPeriodicSemiconcave C (fdScheme F g h dt n) := by
  rw [isPeriodicSemiconcave_iff_diff (lipschitzWith_fdScheme hM hg_lip hK n).continuous]
  exact isPeriodicSemiConcaveDiff_fdScheme hF_cd hF_conv hM hg_lip hK
    ((isPeriodicSemiconcave_iff_diff hg_lip.continuous).mp hg_sc) n

/-- Symmetric second-difference quotient upper bound for `\eqref{semiconc_solutions_finite_diff}`:
`Δ_k u_n^ε(x) / ‖k‖ ^ 2 ≤ C_diff` for all `x` and `k ≠ 0`. -/
theorem symmSecondDiff_div_norm_sq_fdScheme_le {R h dt C_diff : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lip : LipschitzWith K g) (hK : (K : ℝ) ≤ R)
    (hg_sc : Dynamics.IsPeriodicSemiConcaveDiff C_diff g) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    (fdScheme F g h dt n (x + k) + fdScheme F g h dt n (x - k) - 2 * fdScheme F g h dt n x) /
        ‖k‖ ^ 2 ≤ C_diff :=
  (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hk))).mpr
    ((isPeriodicSemiConcaveDiff_fdScheme hF_cd hF_conv hM hg_lip hK hg_sc n).2 x k)

/-- **Proposition 2.2 (`\label{prop:properties_scheme}`, lines 331–356 & Appendix lines 884–1035):
Stability and Semiconcavity of the Explicit Finite-Difference Scheme**.
Under `(G1)` (`IsPaperInitialDatum Kg Cg g` with `(Kg : ℝ) ≤ R`) and `(F1)`–`(F3)`
(`IsNumericalHamiltonian H F` and `IsMonotoneFDScheme R h dt F`), every iterate
`u_n^ε = fdScheme F g h dt n` (`n : ℕ`) satisfies:
- **(i) Discrete and continuous Lipschitz bounds**: coordinatewise forward-difference $L^\infty$
  contraction `‖δ_h^{(i)} u_n^ε‖_{L^\infty} ≤ ‖δ_h^{(i)} g‖_{L^\infty}`, `LipschitzWith Kg u_n^ε`,
  and `‖D u_n^ε‖_{L^\infty} ≤ ‖D g‖_{L^\infty}`;
- **(ii) $L^\infty$ stability**: `‖u_n^ε‖_{L^\infty} ≤ ‖g‖_{L^\infty} + n * dt * |H 0|`;
- **(iii) Semiconcavity preservation**: `Dynamics.IsPeriodicSemiConcaveDiff (2 * Cg) u_n^ε`
  (`\eqref{semiconc_solutions_finite_diff}`) and `IsPeriodicSemiconcave Cg u_n^ε`. -/
theorem prop_properties_scheme {R h dt : ℝ} {Kg Cg : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPaperInitialDatum Kg Cg g) (hF : IsNumericalHamiltonian H F)
    (hKg : (Kg : ℝ) ≤ R) (hmono : IsMonotoneFDScheme R h dt F) (n : ℕ) :
    (∀ i : Fin d,
      eLpNorm (Dynamics.coordFwdDiff i h (fdScheme F g h dt n)) ⊤
          (volume.restrict (Dynamics.fundamentalCube d)) ≤
        eLpNorm (Dynamics.coordFwdDiff i h g) ⊤ (volume.restrict (Dynamics.fundamentalCube d))) ∧
    LipschitzWith Kg (fdScheme F g h dt n) ∧
    eLpNorm (gradient (fdScheme F g h dt n)) ⊤ (volume.restrict (Dynamics.fundamentalCube d)) ≤
      eLpNorm (gradient g) ⊤ (volume.restrict (Dynamics.fundamentalCube d)) ∧
    eLpNorm (fdScheme F g h dt n) ⊤ (volume.restrict (Dynamics.fundamentalCube d)) ≤
      eLpNorm g ⊤ (volume.restrict (Dynamics.fundamentalCube d)) +
        ENNReal.ofReal ((n : ℝ) * dt * |H 0|) ∧
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ)) (fdScheme F g h dt n) ∧
    IsPeriodicSemiconcave (Cg : ℝ) (fdScheme F g h dt n) :=
  ⟨fun i ↦ eLpNorm_fwdDiff_fdScheme_top_le hmono hg.isLatticePeriodic hg.lipschitzWith hKg n i,
    lipschitzWith_fdScheme hmono hg.lipschitzWith hKg n,
    eLpNorm_gradient_fdScheme_top_le hmono hg.isLatticePeriodic hg.lipschitzWith hKg n,
    eLpNorm_fdScheme_top_le hmono hF.zero_eq hg.isLatticePeriodic hg.lipschitzWith hKg n,
    isPeriodicSemiConcaveDiff_fdScheme hF.contDiff_one hF.convexOn hmono hg.lipschitzWith hKg
      hg.isPeriodicSemiConcaveDiff n,
    isPeriodicSemiconcave_fdScheme hF.contDiff_one hF.convexOn hmono hg.lipschitzWith hKg
      (isPeriodicSemiconcave_iff.mpr hg.isPeriodicSemiConcaveInterp) n⟩

end SchemeStability

/-! ### Lemma 2.5: $L^1$ Finite-Difference Gradient Approximation -/

section FiniteDifferenceGradL1

/-- **Lemma 2.5 (`\label{lemma:finite_difference}`, lines 372–382 & Appendix lines 1037–1061):
$L^1$ Finite-Difference Gradient Error Bound**.
For every semiconcavity constant `C : ℝ`, there exists `C₁ ≥ 0` depending only on `C` such that for
every dimension `d : ℕ`, every periodic `C`-semiconcave function `v`, every step `h > 0`, and every
coordinate `i : Fin d`, both `∫_{\mathbb{T}^d} |δ_h^{(i)} v - D_i v| ≤ C₁ * h` and
`∫_{\mathbb{T}^d} |δ_{-h}^{(i)} v - D_i v| ≤ C₁ * h`. -/
theorem lemma_finite_difference (C : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ},
        IsPeriodicSemiconcave C v →
        ∀ {h : ℝ}, 0 < h → ∀ i : Fin d,
          (∫ x in Dynamics.fundamentalCube d,
              |Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x| ≤ C₁ * h) ∧
          (∫ x in Dynamics.fundamentalCube d,
              |Dynamics.coordBwdDiff i h v x - EuclideanSpace.partialDeriv i v x| ≤ C₁ * h) :=
  ⟨2 * max (2 * C) 0, by positivity,
    fun hv _ hh i ↦ finite_difference_l1_grad_bound hv hh i⟩

/-- Coordinatewise $L^1$ finite-difference gradient bound for every scheme iterate
`fdScheme F g h dt n` under `(G1)` and `(F1)`–`(F3)`. -/
theorem fdScheme_finite_difference_l1_bound {d : ℕ} {R h dt : ℝ} {Kg Cg : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPaperInitialDatum Kg Cg g) (hF : IsNumericalHamiltonian H F)
    (hKg : (Kg : ℝ) ≤ R) (hmono : IsMonotoneFDScheme R h dt F) (n : ℕ) (i : Fin d) :
    (∫ x in Dynamics.fundamentalCube d,
        |Dynamics.coordFwdDiff i h (fdScheme F g h dt n) x -
          EuclideanSpace.partialDeriv i (fdScheme F g h dt n) x| ≤
      (4 * (Cg : ℝ)) * h) ∧
    (∫ x in Dynamics.fundamentalCube d,
        |Dynamics.coordBwdDiff i h (fdScheme F g h dt n) x -
          EuclideanSpace.partialDeriv i (fdScheme F g h dt n) x| ≤
      (4 * (Cg : ℝ)) * h) := by
  have hsc := (prop_properties_scheme hg hF hKg hmono n).2.2.2.2.2
  have hbd := finite_difference_l1_grad_bound hsc hmono.h_pos i
  have hmax : 2 * max (2 * (Cg : ℝ)) 0 = 4 * (Cg : ℝ) := by
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ 2 * (Cg : ℝ))]; ring
  simpa only [hmax] using hbd

end FiniteDifferenceGradL1

/-! ### Viscosity Solution Space-Time Lipschitz Regularity -/

section ViscosityRegularity

variable {d : ℕ}

private lemma isEvolutiveHJSubsolutionOn_shift_add
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {I I' : Set ℝ} (hI : IsOpen I) (hI' : IsOpen I')
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : TauCeti.PDE.IsEvolutiveHJSubsolutionOn (fun _ p ↦ H p) I Set.univ u)
    (τ₀ : ℝ) (hτ : ∀ t ∈ I', t + τ₀ ∈ I) (z : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    TauCeti.PDE.IsEvolutiveHJSubsolutionOn (fun _ p ↦ H p) I' Set.univ
      (fun t x ↦ u (t + τ₀) (x + z) + c) := by
  rw [TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff] at hu ⊢
  intro t₀ x₀ φ hφ htouch
  rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch with ⟨ht₀, -, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr ((hI'.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hle
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ φ (t - τ₀) (y - z) - c
  have hS_cd : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1 - τ₀, q.2 - z)) :=
    (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀ + τ₀, x₀ + z) := by
    have hφ' : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀ + τ₀ - τ₀, x₀ + z - z) := by
      simpa only [add_sub_cancel_right] using hφ
    exact (hφ'.comp (t₀ + τ₀, x₀ + z)
      (hS_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).sub contDiffAt_const
  have hψ_touch : TauCeti.PDE.TouchesEvoFromAboveOn I Set.univ u ψ (t₀ + τ₀) (x₀ + z) := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨hτ t₀ ht₀, trivial, by simp [ψ, ← heq], ?_⟩
    rw [nhdsWithin_eq_nhds.mpr ((hI.prod isOpen_univ).mem_nhds ⟨hτ t₀ ht₀, trivial⟩)]
    have htend : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1 - τ₀, q.2 - z))
        (𝓝 (t₀ + τ₀, x₀ + z)) (𝓝 (t₀, x₀)) := by
      simpa using hS_cd.continuous.tendsto (t₀ + τ₀, x₀ + z)
    filter_upwards [htend.eventually hle] with q hq
    simp only [sub_add_cancel] at hq
    change u q.1 q.2 ≤ φ (q.1 - τ₀) (q.2 - z) - c; linarith
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  have hd_ψ : deriv (fun t ↦ ψ t (x₀ + z)) (t₀ + τ₀) = deriv (fun t ↦ φ t x₀) t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ φ t x₀)
        (fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, 0)) t₀ := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hφ_diff.hasFDerivAt.comp_hasDerivAt t₀
          (HasDerivAt.prodMk (hasDerivAt_id' t₀) (hasDerivAt_const t₀ x₀))
    have h2 : HasDerivAt (fun t ↦ ψ t (x₀ + z))
        (fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, 0)) (t₀ + τ₀) := by
      have hg : HasDerivAt (fun t : ℝ ↦ (t - τ₀, x₀))
          (1, (0 : EuclideanSpace ℝ (Fin d))) (t₀ + τ₀) :=
        HasDerivAt.prodMk ((hasDerivAt_id' (t₀ + τ₀)).sub_const τ₀)
          (hasDerivAt_const (t₀ + τ₀) x₀)
      have hfd : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (t₀, x₀))
          (t₀ + τ₀ - τ₀, x₀) := by simpa only [add_sub_cancel_right] using hφ_diff.hasFDerivAt
      simpa only [ψ, Function.comp_def, Function.uncurry_apply_pair, add_sub_cancel_right] using
        (hfd.comp_hasDerivAt (t₀ + τ₀) hg).sub_const c
    rw [h1.deriv, h2.deriv]
  have hg_ψ : gradient (ψ (t₀ + τ₀)) (x₀ + z) = gradient (φ t₀) x₀ := by
    have h1 : HasGradientAt (φ t₀) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t₀, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x₀ :=
        (hasFDerivAt_const (𝕜 := ℝ) t₀ x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀)
      simpa only [Function.comp_def, Function.uncurry_apply_pair,
        LinearIsometryEquiv.apply_symm_apply] using hφ_diff.hasFDerivAt.comp x₀ hinr
    have h2 : HasGradientAt (ψ (t₀ + τ₀))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) (x₀ + z) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t₀, y - z))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) (x₀ + z) :=
        ((hasFDerivAt_const (𝕜 := ℝ) t₀ (x₀ + z)).prodMk
          ((hasFDerivAt_id (𝕜 := ℝ) (x₀ + z)).sub_const z)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      have hfd : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (t₀, x₀))
          (t₀, (x₀ + z) - z) := by simpa only [add_sub_cancel_right] using hφ_diff.hasFDerivAt
      simpa only [ψ, add_sub_cancel_right, Function.comp_def, Function.uncurry_apply_pair,
        LinearIsometryEquiv.apply_symm_apply] using (hfd.comp (x₀ + z) hinr).sub_const c
    rw [h1.gradient, h2.gradient]
  have hv := hu (t₀ + τ₀) (x₀ + z) ψ hψ_cd hψ_touch
  rwa [hd_ψ, hg_ψ] at hv

private lemma isEvolutiveHJSupersolutionOn_shift_add
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {I I' : Set ℝ} (hI : IsOpen I) (hI' : IsOpen I')
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : TauCeti.PDE.IsEvolutiveHJSupersolutionOn (fun _ p ↦ H p) I Set.univ u)
    (τ₀ : ℝ) (hτ : ∀ t ∈ I', t + τ₀ ∈ I) (z : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    TauCeti.PDE.IsEvolutiveHJSupersolutionOn (fun _ p ↦ H p) I' Set.univ
      (fun t x ↦ u (t + τ₀) (x + z) + c) := by
  rw [TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff_neg] at hu ⊢
  exact (isEvolutiveHJSubsolutionOn_shift_add hI hI' hu τ₀ hτ z (-c)).congr
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ by ring)

/-- Space-time Lipschitz regularity of periodic forward Hamilton–Jacobi viscosity solutions with
continuous `H` and `Kg`-Lipschitz periodic initial datum `g` (without convexity of `H`). -/
lemma viscosity_lipschitz_regularity
    {H g : EuclideanSpace ℝ (Fin d) → ℝ} {Kg : ℝ≥0} {T : ℝ}
    (hH : Continuous H) (hg_per : Dynamics.IsLatticePeriodic g)
    (hg_lip : LipschitzWith Kg g) (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsForwardHJViscositySolution H g T u) :
    let M_H := sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg)
    0 ≤ M_H ∧ (∀ t ∈ Set.Icc 0 T, LipschitzWith Kg (u t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        |u t x - u s x| ≤ M_H * |t - s|) := by
  intro M_H
  rcases isForwardHJViscositySolution_iff.mp hu with ⟨hu_cont, hu_per, hu_zero, hu_sol⟩
  rcases TauCeti.PDE.isEvolutiveHJSolutionOn_iff.mp hu_sol with ⟨hu_sub, hu_sup⟩
  have hbdd_H : BddAbove ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) :=
    ((isCompact_closedBall 0 Kg).image hH.abs).bddAbove
  have hMH_nn : 0 ≤ M_H := (abs_nonneg (H 0)).trans
    (le_csSup hbdd_H ⟨0, mem_closedBall_self Kg.coe_nonneg, rfl⟩)
  have hH_le {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ Kg) : |H p| ≤ M_H :=
    le_csSup hbdd_H ⟨p, mem_closedBall_zero_iff.mpr hp, rfl⟩
  have hV0_per : Dynamics.IsLatticePeriodic (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
    fun _ _ ↦ rfl
  have h_sp : ∀ t ∈ Set.Icc 0 T, LipschitzWith Kg (u t) := fun t ht ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hside (a b : EuclideanSpace ℝ (Fin d)) : u t a - u t b ≤ (Kg : ℝ) * dist a b := by
      let u₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦ u s (w + (a - b))
      let u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦ u s w + (Kg : ℝ) * dist a b
      have hu₁_cont : ContinuousOn (Function.uncurry u₁) (Set.Icc 0 T ×ˢ Set.univ) :=
        hu_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
          fun _ hq ↦ ⟨hq.1, trivial⟩
      have hu₂_cont : ContinuousOn (Function.uncurry u₂) (Set.Icc 0 T ×ˢ Set.univ) :=
        hu_cont.add continuousOn_const
      have hcmp :=
        Dynamics.le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic
        hH continuous_const hV0_per hT hu₁_cont hu₂_cont
        (fun s hs w k ↦ by
          dsimp only [u₁]
          rw [Dynamics.intShift_def, show w + Dynamics.intLatticeVec k + (a - b) =
            (w + (a - b)) + Dynamics.intLatticeVec k by abel, ← Dynamics.intShift_def]
          exact hu_per s hs (w + (a - b)) k)
        (fun s hs w k ↦ by dsimp only [u₂]; rw [hu_per s hs w k])
        ((isEvolutiveHJSubsolutionOn_shift_add isOpen_Ioo isOpen_Ioo hu_sub
          0 (fun s hs ↦ by simpa using hs) (a - b) 0).congr
          (fun _ _ _ ↦ (sub_zero _).symm) (fun _ _ _ _ ↦ by dsimp only [u₁]; simp))
        ((isEvolutiveHJSupersolutionOn_shift_add isOpen_Ioo isOpen_Ioo hu_sup
          0 (fun s hs ↦ by simpa using hs) 0 ((Kg : ℝ) * dist a b)).congr
          (fun _ _ _ ↦ (sub_zero _).symm) (fun _ _ _ _ ↦ by dsimp only [u₂]; simp))
        (fun w ↦ by
          dsimp only [u₁, u₂]; rw [hu_zero, hu_zero]
          have hd := hg_lip.dist_le_mul (w + (a - b)) w
          rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm] at hd
          linarith [le_abs_self (g (w + (a - b)) - g w)]) t ht b
      dsimp only [u₁, u₂] at hcmp; rw [add_sub_cancel] at hcmp; linarith
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by have h := hside y x; rw [dist_comm] at h; linarith, hside x y⟩
  have h_init_t : ∀ h₀ ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      |u h₀ x - g x| ≤ M_H * h₀ := fun h₀ hh₀ x ↦ by
    have h_m (m : ℕ) : |u h₀ x - Dynamics.periodicMollify g m x| ≤
        (Kg : ℝ) / ((m : ℝ) + 1) + M_H * h₀ := by
      let gm := Dynamics.periodicMollify g m
      have hgm_cd : ContDiff ℝ ∞ gm := Dynamics.contDiff_periodicMollify hg_lip.continuous m
      have hgm_per : Dynamics.IsLatticePeriodic gm := hg_per.periodicMollify m
      have hgm_lip : LipschitzWith Kg gm := Dynamics.lipschitzWith_periodicMollify hg_lip m
      let δm : ℝ := (Kg : ℝ) / ((m : ℝ) + 1)
      let v_hi : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ gm y + δm + M_H * s
      let v_lo : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ gm y - δm - M_H * s
      have hv_hi_cd : ContDiff ℝ 1 (Function.uncurry v_hi) :=
        (((hgm_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd).add
          contDiff_const).add (contDiff_const.mul contDiff_fst)
      have hv_lo_cd : ContDiff ℝ 1 (Function.uncurry v_lo) :=
        (((hgm_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd).sub
          contDiff_const).sub (contDiff_const.mul contDiff_fst)
      have hv_hi_cont : ContinuousOn (Function.uncurry v_hi) (Set.Icc 0 T ×ˢ Set.univ) :=
        hv_hi_cd.continuous.continuousOn
      have hv_lo_cont : ContinuousOn (Function.uncurry v_lo) (Set.Icc 0 T ×ˢ Set.univ) :=
        hv_lo_cd.continuous.continuousOn
      have hgrad_gm (y : EuclideanSpace ℝ (Fin d)) : ‖gradient gm y‖ ≤ Kg := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact norm_fderiv_le_of_lipschitz ℝ hgm_lip
      have hgrad_hi (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
          gradient (v_hi s) y = gradient gm y := by
        have hg1 := ((hgm_cd.differentiable (by simp) y).hasGradientAt).hasFDerivAt
        have hfun : v_hi s = fun z ↦ gm z + (δm + M_H * s) := by ext z; simp [v_hi, add_assoc]
        rw [hfun]; exact (hasGradientAt_iff_hasFDerivAt.mpr (hg1.add_const _)).gradient
      have hgrad_lo (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
          gradient (v_lo s) y = gradient gm y := by
        have hg1 := ((hgm_cd.differentiable (by simp) y).hasGradientAt).hasFDerivAt
        have hfun : v_lo s = fun z ↦ gm z - (δm + M_H * s) := by ext z; simp [v_lo, sub_sub]
        rw [hfun]; exact (hasGradientAt_iff_hasFDerivAt.mpr (hg1.sub_const _)).gradient
      have hv_hi_sup : TauCeti.PDE.IsEvolutiveHJSupersolutionOn (fun _ p ↦ H p - 0)
          (Set.Ioo 0 T) Set.univ v_hi := by
        rw [TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff_classical (isOpen_Ioo.prod isOpen_univ)
          hv_hi_cd.contDiffOn]
        intro s _ y _
        rw [show deriv (fun τ ↦ v_hi τ y) s = M_H by simp [v_hi], hgrad_hi, sub_zero]
        linarith [(abs_le.mp (hH_le (hgrad_gm y))).1]
      have hv_lo_sub : TauCeti.PDE.IsEvolutiveHJSubsolutionOn (fun _ p ↦ H p - 0)
          (Set.Ioo 0 T) Set.univ v_lo := by
        rw [TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff_classical (isOpen_Ioo.prod isOpen_univ)
          hv_lo_cd.contDiffOn]
        intro s _ y _
        have hd : HasDerivAt (fun τ ↦ v_lo τ y) (-M_H) s := by
          simpa only [zero_sub, mul_one] using
            (hasDerivAt_const s (gm y - δm)).fun_sub ((hasDerivAt_id' s).const_mul M_H)
        rw [hd.deriv, hgrad_lo, sub_zero]
        linarith [(abs_le.mp (hH_le (hgrad_gm y))).2]
      have hcmp_hi :=
        Dynamics.le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic
        hH continuous_const hV0_per hT hu_cont hv_hi_cont hu_per
        (fun s _ y k ↦ by dsimp only [v_hi]; rw [hgm_per y k])
        (hu_sub.congr (fun _ _ _ ↦ (sub_zero _).symm) (fun _ _ _ _ ↦ rfl)) hv_hi_sup
        (fun y ↦ by
          dsimp only [v_hi, δm]; rw [hu_zero, mul_zero, add_zero]
          linarith [(abs_le.mp (Dynamics.abs_periodicMollify_sub_le hg_lip m y)).1])
        h₀ hh₀ x
      have hcmp_lo :=
        Dynamics.le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic
        hH continuous_const hV0_per hT hv_lo_cont hu_cont
        (fun s _ y k ↦ by dsimp only [v_lo]; rw [hgm_per y k]) hu_per
        hv_lo_sub (hu_sup.congr (fun _ _ _ ↦ (sub_zero _).symm) (fun _ _ _ _ ↦ rfl))
        (fun y ↦ by
          dsimp only [v_lo, δm]; rw [hu_zero, mul_zero, sub_zero]
          linarith [(abs_le.mp (Dynamics.abs_periodicMollify_sub_le hg_lip m y)).2])
        h₀ hh₀ x
      dsimp only [v_hi, v_lo, δm] at hcmp_hi hcmp_lo
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htend_gm :=
      (Dynamics.tendstoUniformly_periodicMollify hg_per hg_lip.continuous).tendsto_at x
    have htend_rhs : Tendsto (fun m : ℕ ↦ (Kg : ℝ) / ((m : ℝ) + 1) + M_H * h₀) atTop
        (𝓝 (M_H * h₀)) := by
      have h0 : Tendsto (fun m : ℕ ↦ (Kg : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (Kg : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using h0.add (tendsto_const_nhds (x := M_H * h₀))
    exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub htend_gm).abs) htend_rhs
      (Eventually.of_forall h_m)
  refine ⟨hMH_nn, h_sp, fun t ht s hs x ↦ ?_⟩
  have hord : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, a ≤ b →
      |u b x - u a x| ≤ M_H * (b - a) := fun a ha b hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    rcases ha.1.eq_or_lt with rfl | ha_pos
    · simpa [hu_zero x] using h_init_t b hb x
    have hTh : 0 < T - (b - a) := by linarith [hb.2]
    let h₀ := b - a
    have hh₀_mem : h₀ ∈ Set.Icc 0 T := ⟨by linarith, by linarith [ha.1, hb.2]⟩
    let w_sh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y ↦ u (τ + h₀) y
    let u_hi : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y ↦ u τ y + M_H * h₀
    let u_lo : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y ↦ u τ y + -(M_H * h₀)
    have hw_cont : ContinuousOn (Function.uncurry w_sh) (Set.Icc 0 (T - h₀) ×ˢ Set.univ) :=
      hu_cont.comp ((continuous_fst.fun_add continuous_const).prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨⟨by dsimp only; linarith [hq.1.1, hh₀_mem.1],
          by dsimp only; linarith [hq.1.2]⟩, trivial⟩
    have hu_cont' : ContinuousOn (Function.uncurry u) (Set.Icc 0 (T - h₀) ×ˢ Set.univ) :=
      hu_cont.mono (Set.prod_mono (Set.Icc_subset_Icc_right (by linarith [hh₀_mem.1])) subset_rfl)
    have hu_hi_cont : ContinuousOn (Function.uncurry u_hi) (Set.Icc 0 (T - h₀) ×ˢ Set.univ) :=
      hu_cont'.add continuousOn_const
    have hu_lo_cont : ContinuousOn (Function.uncurry u_lo) (Set.Icc 0 (T - h₀) ×ˢ Set.univ) :=
      hu_cont'.add continuousOn_const
    have htau_in : ∀ τ ∈ Set.Ioo 0 (T - h₀), τ + h₀ ∈ Set.Ioo 0 T :=
      fun τ hτ ↦ ⟨by linarith [hτ.1, hh₀_mem.1], by linarith [hτ.2]⟩
    have hcmp1 := Dynamics.le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic
      hH continuous_const hV0_per hTh hw_cont hu_hi_cont
      (fun τ hτ ↦ hu_per (τ + h₀) ⟨by linarith [hτ.1, hh₀_mem.1], by linarith [hτ.2]⟩)
      (fun τ hτ y k ↦ by dsimp only [u_hi]; rw [hu_per τ ⟨hτ.1, by linarith [hτ.2, hh₀_mem.1]⟩ y k])
      ((isEvolutiveHJSubsolutionOn_shift_add isOpen_Ioo isOpen_Ioo hu_sub
        h₀ htau_in 0 0).congr (fun _ _ _ ↦ (sub_zero _).symm)
        (fun _ _ _ _ ↦ by dsimp only [w_sh]; simp))
      ((isEvolutiveHJSupersolutionOn_shift_add isOpen_Ioo isOpen_Ioo hu_sup
        0 (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, hh₀_mem.1]⟩) 0 (M_H * h₀)).congr
        (fun _ _ _ ↦ (sub_zero _).symm) (fun _ _ _ _ ↦ by dsimp only [u_hi]; simp))
      (fun y ↦ by
        dsimp only [w_sh, u_hi]; rw [zero_add, hu_zero]
        linarith [(abs_le.mp (h_init_t h₀ hh₀_mem y)).2])
      a ⟨ha.1, by linarith [hb.2]⟩ x
    have hcmp2 := Dynamics.le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic
      hH continuous_const hV0_per hTh hu_lo_cont hw_cont
      (fun τ hτ y k ↦ by dsimp only [u_lo]; rw [hu_per τ ⟨hτ.1, by linarith [hτ.2, hh₀_mem.1]⟩ y k])
      (fun τ hτ ↦ hu_per (τ + h₀) ⟨by linarith [hτ.1, hh₀_mem.1], by linarith [hτ.2]⟩)
      ((isEvolutiveHJSubsolutionOn_shift_add isOpen_Ioo isOpen_Ioo hu_sub
        0 (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, hh₀_mem.1]⟩) 0 (-(M_H * h₀))).congr
        (fun _ _ _ ↦ (sub_zero _).symm) (fun _ _ _ _ ↦ by dsimp only [u_lo]; simp))
      ((isEvolutiveHJSupersolutionOn_shift_add isOpen_Ioo isOpen_Ioo hu_sup
        h₀ htau_in 0 0).congr (fun _ _ _ ↦ (sub_zero _).symm)
        (fun _ _ _ _ ↦ by dsimp only [w_sh]; simp))
      (fun y ↦ by
        dsimp only [w_sh, u_lo]; rw [zero_add, hu_zero]
        linarith [(abs_le.mp (h_init_t h₀ hh₀_mem y)).1])
      a ⟨ha.1, by linarith [hb.2]⟩ x
    dsimp only [w_sh, u_hi, u_lo, h₀] at hcmp1 hcmp2; rw [add_sub_cancel] at hcmp1 hcmp2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord s hs t ht hst
  · rw [abs_sub_comm (u t x), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hord t ht s hs hts

end ViscosityRegularity

end Papers.arxiv_2512_24051
