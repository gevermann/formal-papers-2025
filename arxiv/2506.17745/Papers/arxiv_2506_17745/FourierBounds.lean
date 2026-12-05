module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Papers.arxiv_2506_17745.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Fourier Transform Bounds and Characteristic Function Estimates (Section 6)

Plancherel bridges for the paper's Fourier transform normalization `fourierTransformCW`,
coordinate integration by parts for partial derivatives, weighted `L²` Fourier bounds (Lemma 6.1
and its gradient variant for Theorem 1.1), and characteristic function comparison bounds via
max-sliced Zolotarev and Kantorovich–Wasserstein distances (Lemma 6.2 and its `W₁` variant).

## Main declarations

- `Papers.arxiv_2506_17745.fourierTransformCW_eq_bochnerFourierInv`: exact scaling relation
  between `fourierTransformCW` and `MeasureTheory.bochnerFourierInv`.
- `Papers.arxiv_2506_17745.integral_norm_sq_fourierTransformCW_eq`,
  `Papers.arxiv_2506_17745.integral_mul_conj_fourierTransformCW_eq`: Plancherel norm and
  Parseval inner-product identities for `fourierTransformCW`.
- `Papers.arxiv_2506_17745.fourierTransformCW_partialDeriv_single`: integration by parts
  formula `ℱ(∂_k^p u)(t) = (-i t_k)^p ℱ(u)(t)` for compactly supported `C^p` functions.
- `Papers.arxiv_2506_17745.lemma_6_1_fourier_l2_bound`,
  `Papers.arxiv_2506_17745.fourier_l2_grad_bound`: weighted `L²` Fourier transform bounds
  (Lemma 6.1 and its first-order gradient variant).
- `Papers.arxiv_2506_17745.lemma_6_2_charFun_sub_le_edist`,
  `Papers.arxiv_2506_17745.lemma_6_2_charFun_sub_le`,
  `Papers.arxiv_2506_17745.charFun_sub_le_wasserstein_edist`: characteristic function difference
  bounds in terms of max-sliced Zolotarev and Kantorovich–Wasserstein distances (Lemma 6.2).

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Section 6
  (lines 976–1098): eq. `(6.1)`, Lemma 6.1 eq. `(6.2)`, and Lemma 6.2 eq. `(6.3)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_17745

open scoped ENNReal NNReal MeasureTheory BigOperators InnerProductSpace
open MeasureTheory Set Filter

/-! ### Plancherel bridges for `fourierTransformCW` -/

/-- Exact scaling bridge between the paper's Fourier transform `fourierTransformCW` and the
unitary inverse Bochner–Fourier transform `MeasureTheory.bochnerFourierInv`. -/
theorem fourierTransformCW_eq_bochnerFourierInv {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    fourierTransformCW u t =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) •
        MeasureTheory.bochnerFourierInv (fun x ↦ (u x : ℂ)) t := by
  rw [fourierTransformCW_def, MeasureTheory.bochnerFourierInv_def, smul_smul]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    simp [finrank_euclideanSpace]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow : (2 * Real.pi) ^ ((d : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) = 1 := by
    rw [hfin, ← Real.rpow_add hpos]
    have hzero : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero]
  rw [hpow, one_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, real_inner_comm t x, mul_comm Complex.I]

private theorem integrable_ofReal_comp {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Integrable u volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (u x : ℂ)) volume :=
  Complex.ofRealCLM.integrable_comp hu

private theorem memLp_ofReal_comp {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₂ : MemLp u 2 volume) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (u x : ℂ)) 2 volume :=
  Complex.ofRealCLM.comp_memLp' hu₂

private theorem integrable_norm_sq_fourierTransformCW {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u volume) (hu₂ : MemLp u 2 volume) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖fourierTransformCW u t‖ ^ 2) volume := by
  have hf := integrable_ofReal_comp hu
  have hf₂ := memLp_ofReal_comp hu₂
  have hlp : MemLp (bochnerFourier (fun x ↦ (u x : ℂ))) 2 volume :=
    hf.memLp_bochnerFourier_two hf₂
  have hsq : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖bochnerFourier (fun x ↦ (u x : ℂ)) t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
  have hneg : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖bochnerFourier (fun x ↦ (u x : ℂ)) (-t)‖ ^ 2) volume :=
    hsq.comp_neg
  have hconst : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi) ^ d * ‖bochnerFourier (fun x ↦ (u x : ℂ)) (-t)‖ ^ 2) volume :=
    hneg.const_mul ((2 * Real.pi) ^ d)
  refine hconst.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  symm
  rw [fourierTransformCW_eq_bochnerFourierInv, bochnerFourierInv_eq_bochnerFourier_neg,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  have hexp : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

/-- Plancherel norm identity for `fourierTransformCW`:
`∫ ‖û(t)‖² dt = (2π)^d ∫ u(x)² dx`. -/
theorem integral_norm_sq_fourierTransformCW_eq {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u volume) (hu₂ : MemLp u 2 volume) :
    ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW u t‖ ^ 2 =
      (2 * Real.pi) ^ d * ∫ x : EuclideanSpace ℝ (Fin d), (u x) ^ 2 := by
  have hf := integrable_ofReal_comp hu
  have hf₂ := memLp_ofReal_comp hu₂
  have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖fourierTransformCW u t‖ ^ 2) =
      fun t ↦ (2 * Real.pi) ^ d * ‖bochnerFourier (fun x ↦ (u x : ℂ)) (-t)‖ ^ 2 := by
    funext t
    rw [fourierTransformCW_eq_bochnerFourierInv, bochnerFourierInv_eq_bochnerFourier_neg,
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    have hexp : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [heq, integral_const_mul,
    integral_neg_eq_self (f := fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖bochnerFourier (fun x ↦ (u x : ℂ)) t‖ ^ 2),
    hf.integral_norm_sq_bochnerFourier_eq hf₂]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [Complex.norm_real, sq_abs]

/-- Parseval inner-product identity for `fourierTransformCW`:
`∫ û(t) conj(v̂(t)) dt = (2π)^d ∫ u(x) v(x) dx`. -/
theorem integral_mul_conj_fourierTransformCW_eq {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv : Integrable v volume) (hv₂ : MemLp v 2 volume) :
    ∫ t : EuclideanSpace ℝ (Fin d),
      fourierTransformCW u t * starRingEnd ℂ (fourierTransformCW v t) =
        ((2 * Real.pi) ^ d : ℂ) * ∫ x : EuclideanSpace ℝ (Fin d), ((u x * v x : ℝ) : ℂ) := by
  have hfu := integrable_ofReal_comp hu
  have hfu₂ := memLp_ofReal_comp hu₂
  have hfv := integrable_ofReal_comp hv
  have hfv₂ := memLp_ofReal_comp hv₂
  have hscale : (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) = ((2 * Real.pi) ^ d : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    have hexp : (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
    push_cast
    rfl
  have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦
        fourierTransformCW u t * starRingEnd ℂ (fourierTransformCW v t)) =
      fun t ↦ ((2 * Real.pi) ^ d : ℂ) *
        inner ℂ (bochnerFourier (fun x ↦ (v x : ℂ)) (-t))
          (bochnerFourier (fun x ↦ (u x : ℂ)) (-t)) := by
    funext t
    rw [fourierTransformCW_eq_bochnerFourierInv, fourierTransformCW_eq_bochnerFourierInv,
      bochnerFourierInv_eq_bochnerFourier_neg, bochnerFourierInv_eq_bochnerFourier_neg,
      Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      RCLike.inner_apply]
    calc (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          bochnerFourier (fun x ↦ (u x : ℂ)) (-t) *
          ((((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
            starRingEnd ℂ (bochnerFourier (fun x ↦ (v x : ℂ)) (-t)))
        = ((((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) *
          (bochnerFourier (fun x ↦ (u x : ℂ)) (-t) *
            starRingEnd ℂ (bochnerFourier (fun x ↦ (v x : ℂ)) (-t))) := by ring
      _ = ((2 * Real.pi) ^ d : ℂ) *
          (bochnerFourier (fun x ↦ (u x : ℂ)) (-t) *
            starRingEnd ℂ (bochnerFourier (fun x ↦ (v x : ℂ)) (-t))) := by
          rw [hscale]
  rw [heq, integral_const_mul,
    integral_neg_eq_self (f := fun t : EuclideanSpace ℝ (Fin d) ↦
      inner ℂ (bochnerFourier (fun x ↦ (v x : ℂ)) t)
        (bochnerFourier (fun x ↦ (u x : ℂ)) t)),
    hfv.integral_inner_bochnerFourier_eq hfv₂ hfu hfu₂]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]

/-! ### Integration by parts for coordinate partial derivatives -/

private theorem partialDeriv_single_eq_iteratedFDeriv {d : ℕ} (p : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (p : ℕ∞) u)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update 0 k p) u x =
      iteratedFDeriv ℝ p u x (fun _ ↦ EuclideanSpace.single k 1) := by
  symm
  refine iteratedFDeriv_eq_partialDeriv_of_count (Function.update 0 k p)
    (multiIndexLen_single k p) hu x (fun _ ↦ k) ?_
  intro i
  by_cases hik : k = i
  · subst hik
    simp [Function.update_self]
  · have hne : i ≠ k := fun h ↦ hik h.symm
    simp [hik, Function.update_of_ne hne]

private theorem partialDeriv_single_one_eq_fderiv {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (1 : ℕ∞) u)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update 0 k 1) u x = fderiv ℝ u x (EuclideanSpace.single k 1) := by
  rw [partialDeriv_single_eq_iteratedFDeriv 1 hu k x, iteratedFDeriv_one_apply]

private theorem partialDeriv_single_succ {d : ℕ} (p : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞) u)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update 0 k (p + 1)) u x =
      partialDeriv (Function.update 0 k 1) (partialDeriv (Function.update 0 k p) u) x := by
  have hu_p : ContDiff ℝ (p : ℕ∞) u := hu.of_le (by exact_mod_cast Nat.le_succ p)
  have hv_c1 : ContDiff ℝ (1 : ℕ∞) (partialDeriv (Function.update 0 k p) u) := by
    have hu' : ContDiff ℝ ((1 + multiIndexLen (Function.update 0 k p) : ℕ) : WithTop ℕ∞) u := by
      rw [multiIndexLen_single, add_comm]
      exact_mod_cast hu
    exact_mod_cast contDiff_partialDeriv (Function.update 0 k p) hu' le_rfl
  rw [partialDeriv_single_one_eq_fderiv hv_c1 k x,
    partialDeriv_single_eq_iteratedFDeriv (p + 1) hu k x]
  have hfun : partialDeriv (Function.update 0 k p) u =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin d)) ℝ
        (fun _ ↦ EuclideanSpace.single k 1)) ∘ (iteratedFDeriv ℝ p u) := by
    funext y
    exact partialDeriv_single_eq_iteratedFDeriv p hu_p k y
  rw [hfun]
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ p u) x := by
    have hc1 : ContDiff ℝ (1 : ℕ∞) (iteratedFDeriv ℝ p u) := by
      have hle : ((1 : ℕ) : WithTop ℕ∞) + ((p : ℕ) : WithTop ℕ∞) ≤
          ((p + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (by omega : 1 + p ≤ p + 1)
      exact_mod_cast (hu.of_le hle).iteratedFDeriv_right le_rfl
    exact hc1.differentiable (by simp) x
  have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin d)) ℝ
    (fun _ ↦ EuclideanSpace.single k 1)).hasFDerivAt.comp x hdiff.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_succ_apply_left]
  rfl

private theorem partialDeriv_eq_zero_of_norm_gt {d : ℕ} (α : Fin d → ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : r < ‖x‖) :
    partialDeriv α u x = 0 := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | r < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have hev : u =ᶠ[nhds x] (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hsupp y hy
  have hderiv : iteratedFDeriv ℝ (multiIndexLen α) u x =
      iteratedFDeriv ℝ (multiIndexLen α) (0 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    (hev.iteratedFDeriv ℝ (multiIndexLen α)).eq_of_nhds
  rw [partialDeriv_def, hderiv]
  simp

private theorem hasCompactSupport_of_norm_gt_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hx (hsupp x hlt)

private theorem integrable_and_memLp_of_cont_supp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : Continuous f)
    {r : ℝ} (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → f x = 0) :
    Integrable f volume ∧ MemLp f 2 volume := by
  have hcs := hasCompactSupport_of_norm_gt_zero hsupp
  exact ⟨hcont.integrable_of_hasCompactSupport hcs, hcont.memLp_of_hasCompactSupport hcs⟩

private theorem fourierTransformCW_partialDeriv_single_one {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (1 : ℕ∞) u)
    {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0)
    (k : Fin d) (t : EuclideanSpace ℝ (Fin d)) :
    fourierTransformCW (partialDeriv (Function.update 0 k 1) u) t =
      (-Complex.I * (t k : ℂ)) * fourierTransformCW u t := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ m =>
    let e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
    let e₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) := e₁.trans e₂
    have he_mp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
    have he_symm_mp : MeasurePreserving e.symm volume volume := he_mp.symm
    let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := partialDeriv (Function.update 0 k 1) u
    have hv_eq : ∀ x, v x = fderiv ℝ u x (EuclideanSpace.single k 1) :=
      partialDeriv_single_one_eq_fderiv hu k
    have hv_cont : Continuous v := by
      have hu' : ContDiff ℝ ((0 + multiIndexLen (Function.update 0 k 1) : ℕ) : WithTop ℕ∞) u := by
        rw [multiIndexLen_single, zero_add]
        exact_mod_cast hu
      have hc0 := contDiff_partialDeriv (Function.update 0 k 1) hu' le_rfl
      exact hc0.continuous
    have hv_supp : ∀ x, r < ‖x‖ → v x = 0 :=
      fun x hx ↦ partialDeriv_eq_zero_of_norm_gt _ hsupp hx
    have hF_u_int : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (u x : ℂ)) volume := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (u x : ℂ)) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp hu.continuous)
      refine hcont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) ?_
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      exact hx (by simp [hsupp x hlt])
    have hF_v_int : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (v x : ℂ)) volume := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (v x : ℂ)) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp hv_cont)
      refine hcont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) ?_
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      exact hx (by simp [hv_supp x hlt])
    have he_symm_apply : ∀ (s : ℝ) (y : Fin m → ℝ) (j : Fin (m + 1)),
        (e.symm (s, y)) j = k.insertNth (α := fun _ ↦ ℝ) s y j := by
      intro s y j
      rfl
    have he_symm_line : ∀ (s : ℝ) (y : Fin m → ℝ),
        e.symm (s, y) = e.symm (0, y) + s • EuclideanSpace.single k 1 := by
      intro s y
      ext j
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_symm_apply, he_symm_apply]
      change k.insertNth (α := fun _ ↦ ℝ) s y j =
        k.insertNth (α := fun _ ↦ ℝ) 0 y j + s * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) j
      by_cases hjk : j = k
      · subst hjk
        simp [Fin.insertNth_apply_same]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
        simp [Fin.insertNth_apply_succAbove]
    have he_symm_k : ∀ (s : ℝ) (y : Fin m → ℝ), (e.symm (s, y)) k = s := by
      intro s y
      rw [he_symm_apply, Fin.insertNth_apply_same]
    have he_symm_inner : ∀ (s : ℝ) (y : Fin m → ℝ),
        inner ℝ t (e.symm (s, y)) = inner ℝ t (e.symm (0, y)) + s * t k := by
      intro s y
      rw [he_symm_line s y, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_single_right]
      simp
    have h1d : ∀ y : Fin m → ℝ,
        ∫ s : ℝ, Complex.exp (Complex.I * (inner ℝ t (e.symm (s, y)) : ℂ)) *
            (v (e.symm (s, y)) : ℂ) =
          (-Complex.I * (t k : ℂ)) *
            ∫ s : ℝ, Complex.exp (Complex.I * (inner ℝ t (e.symm (s, y)) : ℂ)) *
              (u (e.symm (s, y)) : ℂ) := by
      intro y
      let R : ℝ := r + 1
      have hR_pos : r < R := by linarith
      have hR_nonneg : -R ≤ R := by linarith
      let φ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun s ↦ e.symm (s, y)
      have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (EuclideanSpace.single k 1) s := by
        intro s
        have hline : φ = fun s ↦ e.symm (0, y) + s • EuclideanSpace.single k 1 := by
          funext s'; exact he_symm_line s' y
        rw [hline]
        simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single k (1 : ℝ)) |>.const_add
          (e.symm (0, y))
      let Efun : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (inner ℝ t (φ s) : ℂ))
      have hE_eq : ∀ s : ℝ,
          Efun s = Complex.exp (Complex.I * (inner ℝ t (e.symm (0, y)) : ℂ)) *
            Complex.exp (Complex.I * (t k : ℂ) * (s : ℂ)) := by
        intro s
        simp only [Efun, φ, he_symm_inner s y, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
          Complex.exp_add]
        congr 2
        ring
      have hE_deriv : ∀ s : ℝ, HasDerivAt Efun (Complex.I * (t k : ℂ) * Efun s) s := by
        intro s
        have hinner : HasDerivAt (fun s : ℝ ↦ Complex.I * (t k : ℂ) * (s : ℂ))
            (Complex.I * (t k : ℂ)) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (t k : ℂ))
        have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (t k : ℂ) * (s : ℂ)))
            (Complex.exp (Complex.I * (t k : ℂ) * (s : ℂ)) * (Complex.I * (t k : ℂ))) s :=
          hinner.cexp
        have hmul := hexp.const_mul (Complex.exp (Complex.I * (inner ℝ t (e.symm (0, y)) : ℂ)))
        have hfun : Efun = fun s : ℝ ↦
            Complex.exp (Complex.I * (inner ℝ t (e.symm (0, y)) : ℂ)) *
              Complex.exp (Complex.I * (t k : ℂ) * (s : ℂ)) := funext hE_eq
        rw [hfun]
        convert hmul using 1
        ring
      have hu_deriv : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ (u (φ s) : ℂ)) (v (φ s) : ℂ) s := by
        intro s
        have h1 : HasDerivAt (fun s : ℝ ↦ u (φ s)) (v (φ s)) s := by
          rw [hv_eq]
          exact ((hu.differentiable (by simp) (φ s)).hasFDerivAt).comp_hasDerivAt s (hφ_deriv s)
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
      let g : ℝ → ℂ := fun s ↦ Efun s * (u (φ s) : ℂ)
      let g' : ℝ → ℂ := fun s ↦
        Complex.I * (t k : ℂ) * Efun s * (u (φ s) : ℂ) + Efun s * (v (φ s) : ℂ)
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
        intro s
        exact (hE_deriv s).mul (hu_deriv s)
      have hvanish : ∀ s : ℝ, r < |s| → u (φ s) = 0 ∧ v (φ s) = 0 := by
        intro s hs
        have hnorm : r < ‖φ s‖ := by
          calc r < |s| := hs
            _ = |(φ s) k| := by rw [he_symm_k s y]
            _ ≤ ‖φ s‖ := PiLp.norm_apply_le (φ s) k
        exact ⟨hsupp (φ s) hnorm, hv_supp (φ s) hnorm⟩
      have hg_end_pos : g R = 0 := by
        have h1 := (hvanish R (by rw [abs_of_nonneg (by linarith)]; exact hR_pos)).1
        simp [g, h1]
      have hg_end_neg : g (-R) = 0 := by
        have h1 := (hvanish (-R) (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hR_pos)).1
        simp [g, h1]
      have hφ_cont : Continuous φ := by
        have hline : φ = fun s ↦ e.symm (0, y) + s • EuclideanSpace.single k 1 :=
          funext fun s ↦ he_symm_line s y
        rw [hline]
        fun_prop
      have hE_cont : Continuous Efun := by
        have hfun : Efun = fun s : ℝ ↦
            Complex.exp (Complex.I * (inner ℝ t (e.symm (0, y)) : ℂ)) *
              Complex.exp (Complex.I * (t k : ℂ) * (s : ℂ)) := funext hE_eq
        rw [hfun]
        fun_prop
      have hterm1_cont : Continuous (fun s : ℝ ↦ Efun s * (u (φ s) : ℂ)) :=
        hE_cont.mul (Complex.continuous_ofReal.comp (hu.continuous.comp hφ_cont))
      have hterm2_cont : Continuous (fun s : ℝ ↦ Efun s * (v (φ s) : ℂ)) :=
        hE_cont.mul (Complex.continuous_ofReal.comp (hv_cont.comp hφ_cont))
      have hg'_cont : Continuous g' :=
        ((continuous_const.mul hE_cont).mul
          (Complex.continuous_ofReal.comp (hu.continuous.comp hφ_cont))).add hterm2_cont
      have hftc : ∫ s in (-R)..R, g' s = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
          (hg'_cont.intervalIntegrable _ _), hg_end_pos, hg_end_neg, sub_self]
      have hint_eq_interval : ∀ {f : ℝ → ℂ}, (∀ s : ℝ, r < |s| → f s = 0) →
          ∫ s : ℝ, f s = ∫ s in (-R)..R, f s := by
        intro f hf
        rw [intervalIntegral.integral_of_le hR_nonneg]
        symm
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        by_cases hs : s ∈ Set.Ioc (-R) R
        · simp [hs]
        · simp only [Set.indicator_of_notMem hs]
          have hgt : r < |s| := by
            simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
            rcases hs with hle | hlt
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          exact (hf s hgt).symm
      have hterm1_eq : ∫ s : ℝ, Efun s * (u (φ s) : ℂ) =
          ∫ s in (-R)..R, Efun s * (u (φ s) : ℂ) :=
        hint_eq_interval fun s hs ↦ by simp [(hvanish s hs).1]
      have hterm2_eq : ∫ s : ℝ, Efun s * (v (φ s) : ℂ) =
          ∫ s in (-R)..R, Efun s * (v (φ s) : ℂ) :=
        hint_eq_interval fun s hs ↦ by simp [(hvanish s hs).2]
      have hsplit : ∫ s in (-R)..R, g' s =
          (Complex.I * (t k : ℂ)) * (∫ s in (-R)..R, Efun s * (u (φ s) : ℂ)) +
            ∫ s in (-R)..R, Efun s * (v (φ s) : ℂ) := by
        have h1 : IntervalIntegrable (fun s : ℝ ↦
            Complex.I * (t k : ℂ) * (Efun s * (u (φ s) : ℂ))) volume (-R) R :=
          (continuous_const.mul hterm1_cont).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun s : ℝ ↦ Efun s * (v (φ s) : ℂ)) volume (-R) R :=
          hterm2_cont.intervalIntegrable _ _
        have hrew : g' = fun s ↦
            Complex.I * (t k : ℂ) * (Efun s * (u (φ s) : ℂ)) + Efun s * (v (φ s) : ℂ) := by
          funext s; simp only [g']; ring
        rw [hrew, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
      rw [hsplit, ← hterm1_eq, ← hterm2_eq] at hftc
      change ∫ s : ℝ, Efun s * (v (φ s) : ℂ) =
        (-Complex.I * (t k : ℂ)) * ∫ s : ℝ, Efun s * (u (φ s) : ℂ)
      linear_combination hftc
    rw [fourierTransformCW_def, fourierTransformCW_def]
    rw [← he_symm_mp.integral_comp' (g := fun x ↦
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (v x : ℂ)),
      ← he_symm_mp.integral_comp' (g := fun x ↦
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (u x : ℂ))]
    have hprod_v : Integrable (fun z : ℝ × (Fin m → ℝ) ↦
        Complex.exp (Complex.I * (inner ℝ t (e.symm z) : ℂ)) * (v (e.symm z) : ℂ))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (he_symm_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_v_int
    have hprod_u : Integrable (fun z : ℝ × (Fin m → ℝ) ↦
        Complex.exp (Complex.I * (inner ℝ t (e.symm z) : ℂ)) * (u (e.symm z) : ℂ))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (he_symm_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_u_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ hprod_v, integral_prod_symm _ hprod_u,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ h1d y)

/-- Integration by parts for coordinate partial derivatives under `fourierTransformCW`:
`ℱ(∂_k^p u)(t) = (-i t_k)^p ℱ(u)(t)`. -/
theorem fourierTransformCW_partialDeriv_single {d : ℕ} (p : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (p : ℕ∞) u)
    {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0)
    (k : Fin d) (t : EuclideanSpace ℝ (Fin d)) :
    fourierTransformCW (partialDeriv (Function.update 0 k p) u) t =
      (-Complex.I * (t k : ℂ)) ^ p * fourierTransformCW u t := by
  induction p with
  | zero =>
    have hupd : Function.update (0 : Fin d → ℕ) k 0 = 0 := by
      ext j; by_cases hj : j = k <;> simp [hj]
    rw [hupd, pow_zero, one_mul]
    congr 1
    funext x
    exact partialDeriv_zero_index u x
  | succ p ih =>
    have hu_p : ContDiff ℝ (p : ℕ∞) u := hu.of_le (by exact_mod_cast Nat.le_succ p)
    have hv_c1 : ContDiff ℝ (1 : ℕ∞) (partialDeriv (Function.update 0 k p) u) := by
      have hu' : ContDiff ℝ ((1 + multiIndexLen (Function.update 0 k p) : ℕ) : WithTop ℕ∞) u := by
        rw [multiIndexLen_single, add_comm]
        exact_mod_cast hu
      exact_mod_cast contDiff_partialDeriv (Function.update 0 k p) hu' le_rfl
    have hv_supp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ →
        partialDeriv (Function.update 0 k p) u x = 0 :=
      fun x hx ↦ partialDeriv_eq_zero_of_norm_gt _ hsupp hx
    have hfun : partialDeriv (Function.update 0 k (p + 1)) u =
        partialDeriv (Function.update 0 k 1) (partialDeriv (Function.update 0 k p) u) := by
      funext x
      exact partialDeriv_single_succ p hu k x
    rw [hfun, fourierTransformCW_partialDeriv_single_one hv_c1 hr hv_supp k t, ih hu_p, pow_succ]
    ring

/-! ### Lemma 6.1 and gradient variant -/

private theorem volume_closedBall_toReal {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
      r ^ d * unitBallVol d := by
  rw [unitBallVol_def, Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin d)) hr]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    simp [finrank_euclideanSpace]
  rw [hfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d)]

private theorem norm_pow_two_mul_le_sum {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖t‖ ^ (2 * p) ≤ (d : ℝ) ^ (p - 1) * ∑ k : Fin d, (t k) ^ (2 * p) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hnorm_sq : ‖t‖ ^ 2 = ∑ k : Fin d, (t k) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ by positivity)]
    congr 1; funext k; simp [Real.norm_eq_abs, sq_abs]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_pow p
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ (d : ℝ)⁻¹ :=
    fun _ _ ↦ by positivity
  have hw_sum : ∑ _k ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hd_pos.ne']
  have ha_mem : ∀ k ∈ (Finset.univ : Finset (Fin d)), (t k) ^ 2 ∈ Set.Ici (0 : ℝ) :=
    fun k _ ↦ sq_nonneg (t k)
  have hjensen := hconv.map_sum_le hw_nonneg hw_sum ha_mem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen (pow_nonneg hd_pos.le p)
  have hlhs : (d : ℝ) ^ p * ((d : ℝ)⁻¹ * ∑ k : Fin d, (t k) ^ 2) ^ p = ‖t‖ ^ (2 * p) := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd_pos.ne', one_pow, one_mul,
      ← hnorm_sq, pow_mul]
  have hrhs : (d : ℝ) ^ p * ((d : ℝ)⁻¹ * ∑ k : Fin d, ((t k) ^ 2) ^ p) =
      (d : ℝ) ^ (p - 1) * ∑ k : Fin d, (t k) ^ (2 * p) := by
    have hpow_d : (d : ℝ) ^ p * (d : ℝ)⁻¹ = (d : ℝ) ^ (p - 1) := by
      cases p with
      | zero => omega
      | succ q => simp [pow_succ, mul_assoc, mul_inv_cancel₀ hd_pos.ne']
    rw [← mul_assoc, hpow_d]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]
  rw [← hlhs, ← hrhs]
  exact hmul

private theorem aestronglyMeasurable_fourierTransformCW {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u volume) (hu₂ : MemLp u 2 volume) :
    AEStronglyMeasurable (fourierTransformCW u) volume := by
  have hfun : fourierTransformCW u = fun t ↦
      ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • bochnerFourier (fun x ↦ (u x : ℂ)) (-t) := by
    funext t
    rw [fourierTransformCW_eq_bochnerFourierInv, bochnerFourierInv_eq_bochnerFourier_neg]
  rw [hfun]
  have hlp := (integrable_ofReal_comp hu).memLp_bochnerFourier_two (memLp_ofReal_comp hu₂)
  exact (hlp.aestronglyMeasurable.comp_measurePreserving
    (Measure.measurePreserving_neg volume)).const_smul (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ))

/-- Lemma 6.1 (`Cramer-Wold.for.Zolotarev.distance.4.tex`, eq. `(6.2)`):
for any `C^p` function `u` supported on `B_r` with `|D^α u| ≤ 1` for all `|α| = p`,
`∫ |û(t)|² |t|^{2p} dt ≤ d^p ω_d (2π r)^d`. -/
theorem lemma_6_1_fourier_l2_bound {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {r : ℝ} (hr : 0 ≤ r) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedPartialDeriv p u)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ (2 * p)) volume ∧
      ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ (2 * p) ≤
        (d : ℝ) ^ p * unitBallVol d * (2 * Real.pi * r) ^ d := by
  rw [hasBoundedPartialDeriv_iff] at hu
  obtain ⟨hu_cd, hu_bd⟩ := hu
  have hu_int := integrable_and_memLp_of_cont_supp hu_cd.continuous hsupp
  let v : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ partialDeriv (Function.update 0 k p) u
  have hv_cont : ∀ k : Fin d, Continuous (v k) := by
    intro k
    have hu' : ContDiff ℝ ((0 + multiIndexLen (Function.update 0 k p) : ℕ) : WithTop ℕ∞) u := by
      rw [multiIndexLen_single, zero_add]
      exact_mod_cast hu_cd
    exact (contDiff_partialDeriv (Function.update 0 k p) hu' le_rfl).continuous
  have hv_supp : ∀ k : Fin d, ∀ x, r < ‖x‖ → v k x = 0 :=
    fun k x hx ↦ partialDeriv_eq_zero_of_norm_gt _ hsupp hx
  have hv_im : ∀ k : Fin d, Integrable (v k) volume ∧ MemLp (v k) 2 volume :=
    fun k ↦ integrable_and_memLp_of_cont_supp (hv_cont k) (hv_supp k)
  have hv_ft : ∀ k : Fin d, ∀ t : EuclideanSpace ℝ (Fin d),
      ‖fourierTransformCW (v k) t‖ ^ 2 = (t k) ^ (2 * p) * ‖fourierTransformCW u t‖ ^ 2 := by
    intro k t
    rw [fourierTransformCW_partialDeriv_single p hu_cd hr hsupp k t,
      norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm p 2, pow_mul, sq_abs, ← pow_mul]
  have hv_int_ft : ∀ k : Fin d,
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖fourierTransformCW (v k) t‖ ^ 2) volume :=
    fun k ↦ integrable_norm_sq_fourierTransformCW (hv_im k).1 (hv_im k).2
  have hdom_int : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      (d : ℝ) ^ (p - 1) * ∑ k : Fin d, ‖fourierTransformCW (v k) t‖ ^ 2) volume :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hv_int_ft k).const_mul _
  have hpt : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ (2 * p) ≤
        (d : ℝ) ^ (p - 1) * ∑ k : Fin d, ‖fourierTransformCW (v k) t‖ ^ 2 := by
    intro t
    calc ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ (2 * p)
        ≤ ‖fourierTransformCW u t‖ ^ 2 *
            ((d : ℝ) ^ (p - 1) * ∑ k : Fin d, (t k) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left (norm_pow_two_mul_le_sum hd hp t) (sq_nonneg _)
      _ = (d : ℝ) ^ (p - 1) * ∑ k : Fin d, (t k) ^ (2 * p) * ‖fourierTransformCW u t‖ ^ 2 := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (d : ℝ) ^ (p - 1) * ∑ k : Fin d, ‖fourierTransformCW (v k) t‖ ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ (hv_ft k t).symm
  have hmeas : AEStronglyMeasurable
      (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ (2 * p)) volume :=
    (((aestronglyMeasurable_fourierTransformCW hu_int.1 hu_int.2).norm).pow 2).mul
      (continuous_norm.pow (2 * p)).aestronglyMeasurable
  have hint : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ (2 * p)) volume := by
    refine hdom_int.mono' hmeas (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt t
  refine ⟨hint, ?_⟩
  have hv_l2_le : ∀ k : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d), (v k x) ^ 2 ≤ r ^ d * unitBallVol d := by
    intro k
    have h_ind_int : Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ (1 : ℝ)))
        volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have h_vsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (v k x) ^ 2) volume :=
      (hv_im k).2.integrable_sq
    calc ∫ x : EuclideanSpace ℝ (Fin d), (v k x) ^ 2
        ≤ ∫ x : EuclideanSpace ℝ (Fin d),
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ (1 : ℝ)) x := by
          refine integral_mono h_vsq_int h_ind_int fun x ↦ ?_
          by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
          · rw [Set.indicator_of_mem hx]
            have hle : |v k x| ≤ 1 := hu_bd (Function.update 0 k p) (multiIndexLen_single k p) x
            nlinarith [abs_le.mp hle]
          · rw [Set.indicator_of_notMem hx]
            simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
            rw [hv_supp k x hx]
            norm_num
      _ = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
            Measure.real]
      _ = r ^ d * unitBallVol d := volume_closedBall_toReal hr
  have hsum_le : ∑ k : Fin d, ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW (v k) t‖ ^ 2 ≤
      (d : ℝ) * ((2 * Real.pi) ^ d * (r ^ d * unitBallVol d)) := by
    calc ∑ k : Fin d, ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW (v k) t‖ ^ 2
        = ∑ k : Fin d, (2 * Real.pi) ^ d * ∫ x : EuclideanSpace ℝ (Fin d), (v k x) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦
            integral_norm_sq_fourierTransformCW_eq (hv_im k).1 (hv_im k).2
      _ ≤ ∑ _k : Fin d, (2 * Real.pi) ^ d * (r ^ d * unitBallVol d) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hv_l2_le k) (by positivity)
      _ = (d : ℝ) * ((2 * Real.pi) ^ d * (r ^ d * unitBallVol d)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  calc ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ (2 * p)
      ≤ ∫ t : EuclideanSpace ℝ (Fin d),
          (d : ℝ) ^ (p - 1) * ∑ k : Fin d, ‖fourierTransformCW (v k) t‖ ^ 2 :=
        integral_mono hint hdom_int hpt
    _ = (d : ℝ) ^ (p - 1) * ∑ k : Fin d,
          ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW (v k) t‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hv_int_ft k]
    _ ≤ (d : ℝ) ^ (p - 1) * ((d : ℝ) * ((2 * Real.pi) ^ d * (r ^ d * unitBallVol d))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (d : ℝ) ^ p * unitBallVol d * (2 * Real.pi * r) ^ d := by
        have hpow_d : (d : ℝ) ^ (p - 1) * (d : ℝ) = (d : ℝ) ^ p := by
          cases p with
          | zero => omega
          | succ q => simp [pow_succ]
        rw [mul_pow (2 * Real.pi) r d]
        calc (d : ℝ) ^ (p - 1) * ((d : ℝ) * ((2 * Real.pi) ^ d * (r ^ d * unitBallVol d)))
            = ((d : ℝ) ^ (p - 1) * (d : ℝ)) * unitBallVol d * ((2 * Real.pi) ^ d * r ^ d) := by
              ring
          _ = (d : ℝ) ^ p * unitBallVol d * ((2 * Real.pi) ^ d * r ^ d) := by rw [hpow_d]

private theorem sum_sq_fderiv_single_le_norm_sq {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∑ k : Fin d, (L (EuclideanSpace.single k 1)) ^ 2 ≤ ‖L‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun k : Fin d ↦ L (EuclideanSpace.single k 1))
  have hg_expand : g = ∑ k : Fin d, L (EuclideanSpace.single k 1) • EuclideanSpace.single k 1 := by
    ext j
    simp [g, Pi.single_apply]
  have hLg : L g = ∑ k : Fin d, (L (EuclideanSpace.single k 1)) ^ 2 := by
    conv_lhs => rw [hg_expand]
    simp [map_sum, map_smul, smul_eq_mul, sq]
  have hgnorm_sq : ‖g‖ ^ 2 = ∑ k : Fin d, (L (EuclideanSpace.single k 1)) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ by positivity)]
    congr 1; funext k; simp [g, Real.norm_eq_abs, sq_abs]
  have hle : ‖g‖ ^ 2 ≤ ‖L‖ * ‖g‖ := by
    calc ‖g‖ ^ 2 = L g := hgnorm_sq.trans hLg.symm
      _ ≤ |L g| := le_abs_self _
      _ = ‖L g‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖g‖ := L.le_opNorm g
  rw [← hgnorm_sq]
  by_cases hg0 : ‖g‖ = 0
  · simp [hg0]
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    have hgn : ‖g‖ ≤ ‖L‖ := by nlinarith
    exact pow_le_pow_left₀ (norm_nonneg g) hgn 2

/-- Gradient variant of Lemma 6.1 for Theorem 1.1: for any `C¹` function `u` supported on `B_r`
with `‖∇u(x)‖ ≤ L`, `∫ |û(t)|² |t|² dt ≤ L² ω_d (2π r)^d` (without an extra factor of `d`). -/
theorem fourier_l2_grad_bound {d : ℕ} {r L : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (1 : ℕ∞) u)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0)
    (hgrad : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ u x‖ ≤ L) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ 2) volume ∧
      ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ 2 ≤
        L ^ 2 * unitBallVol d * (2 * Real.pi * r) ^ d := by
  let v : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ partialDeriv (Function.update 0 k 1) u
  have hv_cont : ∀ k : Fin d, Continuous (v k) := by
    intro k
    have hu' : ContDiff ℝ ((0 + multiIndexLen (Function.update 0 k 1) : ℕ) : WithTop ℕ∞) u := by
      rw [multiIndexLen_single, zero_add]
      exact_mod_cast hu
    exact (contDiff_partialDeriv (Function.update 0 k 1) hu' le_rfl).continuous
  have hv_supp : ∀ k : Fin d, ∀ x, r < ‖x‖ → v k x = 0 :=
    fun k x hx ↦ partialDeriv_eq_zero_of_norm_gt _ hsupp hx
  have hv_im : ∀ k : Fin d, Integrable (v k) volume ∧ MemLp (v k) 2 volume :=
    fun k ↦ integrable_and_memLp_of_cont_supp (hv_cont k) (hv_supp k)
  have hv_ft : ∀ k : Fin d, ∀ t : EuclideanSpace ℝ (Fin d),
      ‖fourierTransformCW (v k) t‖ ^ 2 = (t k) ^ 2 * ‖fourierTransformCW u t‖ ^ 2 := by
    intro k t
    rw [fourierTransformCW_partialDeriv_single 1 hu hr hsupp k t,
      pow_one, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hv_int_ft : ∀ k : Fin d,
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖fourierTransformCW (v k) t‖ ^ 2) volume :=
    fun k ↦ integrable_norm_sq_fourierTransformCW (hv_im k).1 (hv_im k).2
  have hsum_eq : (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ 2) =
      fun t ↦ ∑ k : Fin d, ‖fourierTransformCW (v k) t‖ ^ 2 := by
    funext t
    have hnorm_sq : ‖t‖ ^ 2 = ∑ k : Fin d, (t k) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ by positivity)]
      congr 1; funext k; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hv_ft k t, mul_comm]
  have hint : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ 2) volume := by
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun k _ ↦ hv_int_ft k
  refine ⟨hint, ?_⟩
  have hv_sq_int : ∀ k : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (v k x) ^ 2) volume :=
    fun k ↦ (hv_im k).2.integrable_sq
  have h_ind_int : Integrable
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ L ^ 2)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hsum_x_le : ∫ x : EuclideanSpace ℝ (Fin d), ∑ k : Fin d, (v k x) ^ 2 ≤
      L ^ 2 * (r ^ d * unitBallVol d) := by
    calc ∫ x : EuclideanSpace ℝ (Fin d), ∑ k : Fin d, (v k x) ^ 2
        ≤ ∫ x : EuclideanSpace ℝ (Fin d),
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ L ^ 2) x := by
          refine integral_mono (integrable_finsetSum Finset.univ fun k _ ↦ hv_sq_int k)
            h_ind_int fun x ↦ ?_
          by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
          · rw [Set.indicator_of_mem hx]
            have hgrad_sq : ∑ k : Fin d, (v k x) ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 := by
              have hrew : ∑ k : Fin d, (v k x) ^ 2 =
                  ∑ k : Fin d, (fderiv ℝ u x (EuclideanSpace.single k 1)) ^ 2 :=
                Finset.sum_congr rfl fun k _ ↦ by
                  dsimp only [v]
                  rw [partialDeriv_single_one_eq_fderiv hu k x]
              rw [hrew]
              exact sum_sq_fderiv_single_le_norm_sq (fderiv ℝ u x)
            exact hgrad_sq.trans (pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2)
          · rw [Set.indicator_of_notMem hx]
            simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
            have hzero : ∑ k : Fin d, (v k x) ^ 2 = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by rw [hv_supp k x hx]; norm_num
            rw [hzero]
      _ = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal * L ^ 2 := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real]
      _ = L ^ 2 * (r ^ d * unitBallVol d) := by
          rw [volume_closedBall_toReal hr]; ring
  calc ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ 2
      = ∫ t : EuclideanSpace ℝ (Fin d), ∑ k : Fin d, ‖fourierTransformCW (v k) t‖ ^ 2 := by
        rw [hsum_eq]
    _ = ∑ k : Fin d, ∫ t : EuclideanSpace ℝ (Fin d), ‖fourierTransformCW (v k) t‖ ^ 2 :=
        integral_finsetSum Finset.univ fun k _ ↦ hv_int_ft k
    _ = ∑ k : Fin d, (2 * Real.pi) ^ d * ∫ x : EuclideanSpace ℝ (Fin d), (v k x) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦
          integral_norm_sq_fourierTransformCW_eq (hv_im k).1 (hv_im k).2
    _ = (2 * Real.pi) ^ d * ∑ k : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), (v k x) ^ 2 := by
        rw [Finset.mul_sum]
    _ = (2 * Real.pi) ^ d * ∫ x : EuclideanSpace ℝ (Fin d), ∑ k : Fin d, (v k x) ^ 2 := by
        rw [integral_finsetSum Finset.univ fun k _ ↦ hv_sq_int k]
    _ ≤ (2 * Real.pi) ^ d * (L ^ 2 * (r ^ d * unitBallVol d)) :=
        mul_le_mul_of_nonneg_left hsum_x_le (by positivity)
    _ = L ^ 2 * unitBallVol d * (2 * Real.pi * r) ^ d := by
        rw [mul_pow (2 * Real.pi) r d]; ring

/-! ### Lemma 6.2 and Wasserstein variant -/

private theorem iteratedDeriv_cos_mul (r : ℝ) (n : ℕ) :
    ∀ s : ℝ, iteratedDeriv n (fun x : ℝ ↦ Real.cos (r * x)) s =
      r ^ n * Real.cos (r * s + n * (Real.pi / 2)) := by
  induction n with
  | zero =>
    intro s
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun x : ℝ ↦ Real.cos (r * x)) =
        fun x ↦ r ^ n * Real.cos (r * x + n * (Real.pi / 2)) := funext ih
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ r * x + n * (Real.pi / 2)) r s := by
      simpa using ((hasDerivAt_id s).const_mul r).add_const ((n : ℝ) * (Real.pi / 2))
    have h2 : HasDerivAt (fun x : ℝ ↦ r ^ n * Real.cos (r * x + n * (Real.pi / 2)))
        (r ^ n * (-Real.sin (r * s + n * (Real.pi / 2)) * r)) s :=
      (h1.cos).const_mul (r ^ n)
    rw [h2.deriv, pow_succ]
    have hangle : r * s + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        (r * s + (n : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
      push_cast; ring
    rw [hangle, Real.cos_add_pi_div_two]
    ring

private theorem iteratedDeriv_sin_mul (r : ℝ) (n : ℕ) :
    ∀ s : ℝ, iteratedDeriv n (fun x : ℝ ↦ Real.sin (r * x)) s =
      r ^ n * Real.sin (r * s + n * (Real.pi / 2)) := by
  induction n with
  | zero =>
    intro s
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun x : ℝ ↦ Real.sin (r * x)) =
        fun x ↦ r ^ n * Real.sin (r * x + n * (Real.pi / 2)) := funext ih
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ r * x + n * (Real.pi / 2)) r s := by
      simpa using ((hasDerivAt_id s).const_mul r).add_const ((n : ℝ) * (Real.pi / 2))
    have h2 : HasDerivAt (fun x : ℝ ↦ r ^ n * Real.sin (r * x + n * (Real.pi / 2)))
        (r ^ n * (Real.cos (r * s + n * (Real.pi / 2)) * r)) s :=
      (h1.sin).const_mul (r ^ n)
    rw [h2.deriv, pow_succ]
    have hangle : r * s + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        (r * s + (n : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
      push_cast; ring
    rw [hangle, Real.sin_add_pi_div_two]
    ring

private theorem hasBoundedDeriv1D_scaled_cos (p : ℕ) {r : ℝ} (hr : 0 < r) :
    HasBoundedDeriv1D p (fun s : ℝ ↦ (r ^ p)⁻¹ * Real.cos (r * s)) := by
  rw [hasBoundedDeriv1D_iff]
  refine ⟨?_, fun s ↦ ?_⟩
  · have hinf : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (r ^ p)⁻¹ * Real.cos (r * s)) :=
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    exact hinf.of_le (by simp)
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_cos_mul, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero p hr.ne'), one_mul]
    exact Real.abs_cos_le_one _

private theorem hasBoundedDeriv1D_scaled_sin (p : ℕ) {r : ℝ} (hr : 0 < r) :
    HasBoundedDeriv1D p (fun s : ℝ ↦ (r ^ p)⁻¹ * Real.sin (r * s)) := by
  rw [hasBoundedDeriv1D_iff]
  refine ⟨?_, fun s ↦ ?_⟩
  · have hinf : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (r ^ p)⁻¹ * Real.sin (r * s)) :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    exact hinf.of_le (by simp)
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_sin_mul, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero p hr.ne'), one_mul]
    exact Real.abs_sin_le_one _

/-- Lemma 6.2 (`Cramer-Wold.for.Zolotarev.distance.4.tex`, eq. `(6.3)`), extended-real form:
for probability measures `μ, ν` on `ℝ^d` and any `t ∈ ℝ^d`,
`|f_μ(t) - f_ν(t)| ≤ 2 |t|^p sup_{|θ| = 1} ζ_p(μ_θ, ν_θ)`. -/
theorem lemma_6_2_charFun_sub_le_edist {d p : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal ‖charFun μ t - charFun ν t‖ ≤
      ENNReal.ofReal (2 * ‖t‖ ^ p) * maxSlicedZolotarevEDist p μ ν := by
  by_cases ht : t = 0
  · subst ht
    simp [charFun_zero]
  · set r : ℝ := ‖t‖
    have hr : 0 < r := norm_pos_iff.mpr ht
    let θ : EuclideanSpace ℝ (Fin d) := r⁻¹ • t
    have hθ_norm : ‖θ‖ = 1 := by
      simp [θ, norm_smul, inv_mul_cancel₀ hr.ne', r]
    have hrt : r • θ = t := by
      simp [θ, smul_smul, mul_inv_cancel₀ hr.ne']
    let μθ : Measure ℝ := μ.directionalMarginal θ
    let νθ : Measure ℝ := ν.directionalMarginal θ
    have hcf_μ : charFun μ t = charFun μθ r := by
      rw [← hrt, MeasureTheory.charFun_directionalMarginal]
    have hcf_ν : charFun ν t = charFun νθ r := by
      rw [← hrt, MeasureTheory.charFun_directionalMarginal]
    let v₁ : ℝ → ℝ := fun s ↦ (r ^ p)⁻¹ * Real.cos (r * s)
    let v₂ : ℝ → ℝ := fun s ↦ (r ^ p)⁻¹ * Real.sin (r * s)
    have hre_eq : (charFun μθ r - charFun νθ r).re =
        r ^ p * (∫ s : ℝ, v₁ s ∂μθ - ∫ s : ℝ, v₁ s ∂νθ) := by
      rw [Complex.sub_re, MeasureTheory.charFun_re, MeasureTheory.charFun_re]
      have h1 : ∫ s : ℝ, v₁ s ∂μθ = (r ^ p)⁻¹ * ∫ s : ℝ, Real.cos (r * s) ∂μθ :=
        integral_const_mul _ _
      have h2 : ∫ s : ℝ, v₁ s ∂νθ = (r ^ p)⁻¹ * ∫ s : ℝ, Real.cos (r * s) ∂νθ :=
        integral_const_mul _ _
      rw [h1, h2]
      have hcomm : ∀ s : ℝ, inner ℝ s r = r * s := fun s ↦ by
        simp [RCLike.inner_apply]
      simp_rw [hcomm]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hr.ne'), one_mul]
    have him_eq : (charFun μθ r - charFun νθ r).im =
        r ^ p * (∫ s : ℝ, v₂ s ∂μθ - ∫ s : ℝ, v₂ s ∂νθ) := by
      rw [Complex.sub_im, MeasureTheory.charFun_im, MeasureTheory.charFun_im]
      have h1 : ∫ s : ℝ, v₂ s ∂μθ = (r ^ p)⁻¹ * ∫ s : ℝ, Real.sin (r * s) ∂μθ :=
        integral_const_mul _ _
      have h2 : ∫ s : ℝ, v₂ s ∂νθ = (r ^ p)⁻¹ * ∫ s : ℝ, Real.sin (r * s) ∂νθ :=
        integral_const_mul _ _
      rw [h1, h2]
      have hcomm : ∀ s : ℝ, inner ℝ s r = r * s := fun s ↦ by
        simp [RCLike.inner_apply]
      simp_rw [hcomm]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hr.ne'), one_mul]
    have hre_le : ENNReal.ofReal |(charFun μθ r - charFun νθ r).re| ≤
        ENNReal.ofReal (r ^ p) * maxSlicedZolotarevEDist p μ ν := by
      rw [hre_eq, abs_mul, abs_of_pos (pow_pos hr p), ENNReal.ofReal_mul (pow_nonneg hr.le p)]
      refine mul_le_mul_right
        (le_trans (b := zolotarevEDist1D p μθ νθ) ?_ ?_) (ENNReal.ofReal (r ^ p))
      · rw [zolotarevEDist1D_def]
        exact le_iSup₂_of_le v₁ (hasBoundedDeriv1D_scaled_cos p hr) le_rfl
      · rw [maxSlicedZolotarevEDist_def]
        exact le_iSup₂_of_le θ hθ_norm le_rfl
    have him_le : ENNReal.ofReal |(charFun μθ r - charFun νθ r).im| ≤
        ENNReal.ofReal (r ^ p) * maxSlicedZolotarevEDist p μ ν := by
      rw [him_eq, abs_mul, abs_of_pos (pow_pos hr p), ENNReal.ofReal_mul (pow_nonneg hr.le p)]
      refine mul_le_mul_right
        (le_trans (b := zolotarevEDist1D p μθ νθ) ?_ ?_) (ENNReal.ofReal (r ^ p))
      · rw [zolotarevEDist1D_def]
        exact le_iSup₂_of_le v₂ (hasBoundedDeriv1D_scaled_sin p hr) le_rfl
      · rw [maxSlicedZolotarevEDist_def]
        exact le_iSup₂_of_le θ hθ_norm le_rfl
    rw [hcf_μ, hcf_ν]
    calc ENNReal.ofReal ‖charFun μθ r - charFun νθ r‖
        ≤ ENNReal.ofReal (|(charFun μθ r - charFun νθ r).re| +
            |(charFun μθ r - charFun νθ r).im|) :=
          ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)
      _ = ENNReal.ofReal |(charFun μθ r - charFun νθ r).re| +
            ENNReal.ofReal |(charFun μθ r - charFun νθ r).im| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ ENNReal.ofReal (r ^ p) * maxSlicedZolotarevEDist p μ ν +
            ENNReal.ofReal (r ^ p) * maxSlicedZolotarevEDist p μ ν :=
          add_le_add hre_le him_le
      _ = ENNReal.ofReal (2 * r ^ p) * maxSlicedZolotarevEDist p μ ν := by
          rw [← add_mul, ← ENNReal.ofReal_add (pow_nonneg hr.le p) (pow_nonneg hr.le p), two_mul]

/-- Lemma 6.2 (`Cramer-Wold.for.Zolotarev.distance.4.tex`, eq. `(6.3)`), real-valued form when
`maxSlicedZolotarevEDist p μ ν ≠ ⊤`. -/
theorem lemma_6_2_charFun_sub_le {d p : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : maxSlicedZolotarevEDist p μ ν ≠ ⊤)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖charFun μ t - charFun ν t‖ ≤
      2 * ‖t‖ ^ p * maxSlicedZolotarevDist p μ ν := by
  have hed := lemma_6_2_charFun_sub_le_edist (p := p) μ ν t
  have hne : ENNReal.ofReal (2 * ‖t‖ ^ p) * maxSlicedZolotarevEDist p μ ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hle := ENNReal.toReal_mono hne hed
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← maxSlicedZolotarevDist_def] at hle
  exact hle

private theorem lipschitzWith_one_scaled_cos {r : ℝ} (hr : 0 < r) :
    LipschitzWith 1 (fun s : ℝ ↦ r⁻¹ * Real.cos (r * s)) := by
  refine lipschitzWith_of_nnNorm_deriv_le ?_ (fun s ↦ ?_)
  · exact (Real.differentiable_cos.comp (differentiable_id.const_mul r)).const_mul r⁻¹
  · have hd : HasDerivAt (fun s : ℝ ↦ r⁻¹ * Real.cos (r * s)) (-Real.sin (r * s)) s := by
      have h1 : HasDerivAt (fun s : ℝ ↦ r * s) r s := by
        simpa using (hasDerivAt_id s).const_mul r
      convert (h1.cos).const_mul r⁻¹ using 1
      field_simp [hr.ne']
    rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_neg]
    exact Real.abs_sin_le_one _

private theorem lipschitzWith_one_scaled_sin {r : ℝ} (hr : 0 < r) :
    LipschitzWith 1 (fun s : ℝ ↦ r⁻¹ * Real.sin (r * s)) := by
  refine lipschitzWith_of_nnNorm_deriv_le ?_ (fun s ↦ ?_)
  · exact (Real.differentiable_sin.comp (differentiable_id.const_mul r)).const_mul r⁻¹
  · have hd : HasDerivAt (fun s : ℝ ↦ r⁻¹ * Real.sin (r * s)) (Real.cos (r * s)) s := by
      have h1 : HasDerivAt (fun s : ℝ ↦ r * s) r s := by
        simpa using (hasDerivAt_id s).const_mul r
      convert (h1.sin).const_mul r⁻¹ using 1
      field_simp [hr.ne']
    rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _

private theorem ofReal_abs_integral_sub_le_wassersteinEDist_one
    {μ ν : Measure ℝ}
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal |∫ s, f s ∂μ - ∫ s, f s ∂ν| ≤ TauCeti.wassersteinEDist 1 μ ν := by
  have h1 : ENNReal.ofReal (∫ s, f s ∂μ - ∫ s, f s ∂ν) ≤ TauCeti.wassersteinEDist 1 μ ν :=
    TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hμ hν
  have hf_neg : LipschitzWith 1 (fun s ↦ -f s) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_neg_neg]
    exact hf.dist_le_mul x y
  have h2 : ENNReal.ofReal (-(∫ s, f s ∂μ - ∫ s, f s ∂ν)) ≤ TauCeti.wassersteinEDist 1 μ ν := by
    have hsub : -(∫ s, f s ∂μ - ∫ s, f s ∂ν) =
        ∫ s, (-f s) ∂μ - ∫ s, (-f s) ∂ν := by
      rw [integral_neg, integral_neg]; ring
    rw [hsub]
    exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf_neg hμ.neg hν.neg
  rcases le_total 0 (∫ s, f s ∂μ - ∫ s, f s ∂ν) with hpos | hneg
  · rw [abs_of_nonneg hpos]; exact h1
  · rw [abs_of_nonpos hneg]; exact h2

/-- Kantorovich–Wasserstein (`W₁`) variant of Lemma 6.2 for Theorem 1.1:
for probability measures `μ, ν` on `ℝ^d` and any `t ∈ ℝ^d`,
`|f_μ(t) - f_ν(t)| ≤ 2 |t| · maxSlicedWassersteinEDist 1 μ ν`. -/
theorem charFun_sub_le_wasserstein_edist {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal ‖charFun μ t - charFun ν t‖ ≤
      ENNReal.ofReal (2 * ‖t‖) * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν := by
  by_cases ht : t = 0
  · subst ht
    simp [charFun_zero]
  · set r : ℝ := ‖t‖
    have hr : 0 < r := norm_pos_iff.mpr ht
    let θ : EuclideanSpace ℝ (Fin d) := r⁻¹ • t
    have hθ_norm : ‖θ‖ = 1 := by
      simp [θ, norm_smul, inv_mul_cancel₀ hr.ne', r]
    have hrt : r • θ = t := by
      simp [θ, smul_smul, mul_inv_cancel₀ hr.ne']
    let μθ : Measure ℝ := μ.directionalMarginal θ
    let νθ : Measure ℝ := ν.directionalMarginal θ
    have hcf_μ : charFun μ t = charFun μθ r := by
      rw [← hrt, MeasureTheory.charFun_directionalMarginal]
    have hcf_ν : charFun ν t = charFun νθ r := by
      rw [← hrt, MeasureTheory.charFun_directionalMarginal]
    let v₁ : ℝ → ℝ := fun s ↦ r⁻¹ * Real.cos (r * s)
    let v₂ : ℝ → ℝ := fun s ↦ r⁻¹ * Real.sin (r * s)
    have hv₁_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable v₁ ρ := by
      intro ρ _
      refine Integrable.of_bound
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
          |>.aestronglyMeasurable) r⁻¹ (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) (Real.abs_cos_le_one _)
    have hv₂_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable v₂ ρ := by
      intro ρ _
      refine Integrable.of_bound
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
          |>.aestronglyMeasurable) r⁻¹ (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) (Real.abs_sin_le_one _)
    have hre_eq : (charFun μθ r - charFun νθ r).re =
        r * (∫ s : ℝ, v₁ s ∂μθ - ∫ s : ℝ, v₁ s ∂νθ) := by
      rw [Complex.sub_re, MeasureTheory.charFun_re, MeasureTheory.charFun_re]
      have h1 : ∫ s : ℝ, v₁ s ∂μθ = r⁻¹ * ∫ s : ℝ, Real.cos (r * s) ∂μθ :=
        integral_const_mul _ _
      have h2 : ∫ s : ℝ, v₁ s ∂νθ = r⁻¹ * ∫ s : ℝ, Real.cos (r * s) ∂νθ :=
        integral_const_mul _ _
      rw [h1, h2]
      have hcomm : ∀ s : ℝ, inner ℝ s r = r * s := fun s ↦ by
        simp [RCLike.inner_apply]
      simp_rw [hcomm]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have him_eq : (charFun μθ r - charFun νθ r).im =
        r * (∫ s : ℝ, v₂ s ∂μθ - ∫ s : ℝ, v₂ s ∂νθ) := by
      rw [Complex.sub_im, MeasureTheory.charFun_im, MeasureTheory.charFun_im]
      have h1 : ∫ s : ℝ, v₂ s ∂μθ = r⁻¹ * ∫ s : ℝ, Real.sin (r * s) ∂μθ :=
        integral_const_mul _ _
      have h2 : ∫ s : ℝ, v₂ s ∂νθ = r⁻¹ * ∫ s : ℝ, Real.sin (r * s) ∂νθ :=
        integral_const_mul _ _
      rw [h1, h2]
      have hcomm : ∀ s : ℝ, inner ℝ s r = r * s := fun s ↦ by
        simp [RCLike.inner_apply]
      simp_rw [hcomm]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have hθ_le : TauCeti.wassersteinEDist 1 μθ νθ ≤
        MeasureTheory.maxSlicedWassersteinEDist 1 μ ν := by
      rw [MeasureTheory.maxSlicedWassersteinEDist_eq_iSup_inner]
      exact le_iSup₂_of_le θ hθ_norm.le (by
        simp_rw [μθ, νθ, Measure.directionalMarginal_def, real_inner_comm]; exact le_rfl)
    have hre_le : ENNReal.ofReal |(charFun μθ r - charFun νθ r).re| ≤
        ENNReal.ofReal r * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν := by
      rw [hre_eq, abs_mul, abs_of_pos hr, ENNReal.ofReal_mul hr.le]
      refine mul_le_mul_right
        (le_trans (ofReal_abs_integral_sub_le_wassersteinEDist_one
          (lipschitzWith_one_scaled_cos hr) (hv₁_int μθ) (hv₁_int νθ)) hθ_le) (ENNReal.ofReal r)
    have him_le : ENNReal.ofReal |(charFun μθ r - charFun νθ r).im| ≤
        ENNReal.ofReal r * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν := by
      rw [him_eq, abs_mul, abs_of_pos hr, ENNReal.ofReal_mul hr.le]
      refine mul_le_mul_right
        (le_trans (ofReal_abs_integral_sub_le_wassersteinEDist_one
          (lipschitzWith_one_scaled_sin hr) (hv₂_int μθ) (hv₂_int νθ)) hθ_le) (ENNReal.ofReal r)
    rw [hcf_μ, hcf_ν]
    calc ENNReal.ofReal ‖charFun μθ r - charFun νθ r‖
        ≤ ENNReal.ofReal (|(charFun μθ r - charFun νθ r).re| +
            |(charFun μθ r - charFun νθ r).im|) :=
          ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)
      _ = ENNReal.ofReal |(charFun μθ r - charFun νθ r).re| +
            ENNReal.ofReal |(charFun μθ r - charFun νθ r).im| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ ENNReal.ofReal r * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν +
            ENNReal.ofReal r * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν :=
          add_le_add hre_le him_le
      _ = ENNReal.ofReal (2 * r) * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν := by
          rw [← add_mul, ← ENNReal.ofReal_add hr.le hr.le, two_mul]

end Papers.arxiv_2506_17745
