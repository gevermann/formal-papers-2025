module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.ScoreMoments

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Score Fokker–Planck Equation and Material Derivative (`arXiv:2508.16306v1`)

This module establishes the score Fokker–Planck equation (`Lemma A.9`) and the pointwise spatial
representation of the material score derivative `s'_r(t, z)` along the rescaled Probability Flow ODE
(`Lemma A.10`, first step), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.toEuclideanLin_apply_eq`: coordinate action of `Matrix.toEuclideanLin`.
* `Papers.arxiv_2508_16306.fderiv_rescaledScore_apply`: Fréchet derivative of `rescaledScore`.
* `Papers.arxiv_2508_16306.coordDeriv_norm_rescaledScore_sq`,
  `Papers.arxiv_2508_16306.gradient_norm_rescaledScore_sq`: gradient of `‖s_r(t, ·)‖^2`.
* `Papers.arxiv_2508_16306.rescaledScore_fpe_coord`,
  `Papers.arxiv_2508_16306.rescaledScore_fpe`,
  `Papers.arxiv_2508_16306.rescaledScore_fpe_jacobian`: `Lemma A.9` (score Fokker–Planck
  equation).
* `Papers.arxiv_2508_16306.rescaledScoreMaterialDeriv_eq`: spatial identity for `s'_r(t, z)`.

## Source correspondence

* `main.tex`, Lemma A.9 (, lines 670–698) and
  Lemma A.10 (, lines 714–721).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-- Coordinatewise action of `Matrix.toEuclideanLin` on `EuclideanSpace ℝ (Fin d)`. -/
theorem toEuclideanLin_apply_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (A.toEuclideanLin x) i = ∑ j : Fin d, A i j * x j := by
  rw [show (A.toEuclideanLin x) i = (A.mulVec x.ofLp) i from
    congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (Matrix.toLpLin_apply (p := 2) (q := 2) A x)]
  exact Matrix.mulVec_apply_eq_sum A x.ofLp i

private theorem gradient_apply_eq_coordDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f z i = coordDeriv i f z := by
  have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) i 1 (gradient f z)
  simp only [conj_trivial, one_mul] at h
  rw [← h, gradient, InnerProductSpace.toDual_symm_apply, coordDeriv_def]

/-- Smoothness (`ContDiff ℝ ∞`) of any coordinate partial `coordDeriv i f` of a smooth scalar
function on `ℝ^d`. -/
theorem contDiff_coordDeriv_of_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (coordDeriv i f) := by
  have hfn : coordDeriv i f = fun w ↦ fderiv ℝ f w (EuclideanSpace.single i 1) :=
    funext fun w ↦ coordDeriv_def i f w
  rw [hfn]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Smoothness (`ContDiff ℝ ∞`) of each coordinate `z ↦ rescaledScore pData t z i` for `t > 0`. -/
theorem contDiff_rescaledScore_coord {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    ContDiff ℝ ∞ (fun w ↦ rescaledScore pData t w i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_rescaledScore pData ht)

/-- Symmetry of mixed coordinate partials `∂_i ∂_j f = ∂_j ∂_i f` for smooth scalar functions on
`ℝ^d`. -/
theorem coordDeriv_comm_of_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (coordDeriv j f) z = coordDeriv j (coordDeriv i f) z := by
  have hcoord : ∀ a b : Fin d, coordDeriv a (coordDeriv b f) z =
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    let ev : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
    have hfn : coordDeriv b f = ev ∘ fderiv ℝ f :=
      funext fun w ↦ by simp [ev, coordDeriv_def]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    rw [coordDeriv_def, hfn, (ev.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]
    rfl
  rw [hcoord i j, hcoord j i]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Fréchet derivative of `rescaledScore pData t` acts via `rescaledScoreJacobian pData t z`. -/
theorem fderiv_rescaledScore_apply {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rescaledScore pData t) z v =
      (rescaledScoreJacobian pData t z).toEuclideanLin v := by
  have hdiff : DifferentiableAt ℝ (rescaledScore pData t) z :=
    (contDiff_rescaledScore pData ht).differentiable (by simp) z
  ext i
  let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hpr : (fderiv ℝ (rescaledScore pData t) z v) i =
      fderiv ℝ (fun w ↦ rescaledScore pData t w i) z v := by
    change pr (fderiv ℝ (rescaledScore pData t) z v) =
      fderiv ℝ (pr ∘ rescaledScore pData t) z v
    rw [(pr.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  have hv_sum : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hpr]
  conv_lhs => rw [hv_sum]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, ← coordDeriv_def, ← rescaledScoreJacobian_apply,
    toEuclideanLin_apply_eq, mul_comm]

/-- Coordinate derivative `∂_i (‖s_r(t, ·)‖^2)(z) = 2 ∑_j (∇ s_r(t, z))_{ij} s_r(t, z)_j`. -/
theorem coordDeriv_norm_rescaledScore_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z =
      2 * ∑ j : Fin d, rescaledScoreJacobian pData t z i j * rescaledScore pData t z j := by
  have hnorm : (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) =
      fun w ↦ ∑ j : Fin d, (rescaledScore pData t w j) ^ 2 := by
    ext w
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hsq : ∀ j : Fin d, HasFDerivAt (fun w ↦ (rescaledScore pData t w j) ^ 2)
      ((2 * rescaledScore pData t z j) •
        fderiv ℝ (fun w ↦ rescaledScore pData t w j) z) z := fun j ↦ by
    have hd : DifferentiableAt ℝ (fun w ↦ rescaledScore pData t w j) z :=
      (contDiff_rescaledScore_coord pData ht j).differentiable (by simp) z
    simpa [pow_two, two_mul, add_smul] using hd.hasFDerivAt.fun_mul hd.hasFDerivAt
  rw [hnorm, coordDeriv_def, (HasFDerivAt.fun_sum fun j _ ↦ hsq j).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, ← coordDeriv_def, ← rescaledScoreJacobian_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rescaledScoreJacobian_symm pData ht z j i]
  ring

/-- Gradient identity `∇ (‖s_r(t, ·)‖^2)(z) = 2 (∇ s_r(t, z)) s_r(t, z)`. -/
theorem gradient_norm_rescaledScore_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z =
      (2 : ℝ) • (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z) := by
  ext i
  rw [gradient_apply_eq_coordDeriv, coordDeriv_norm_rescaledScore_sq pData ht i z,
    PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_eq]

/-- **Lemma A.9 (coordinatewise)** (, `main.tex`, lines 670–698):
`∂_t s_r(t, z)_i = e^{2t} Δ (s_r(t, ·)_i)(z) + e^{2t} ∂_i (‖s_r(t, ·)‖^2)(z)`. -/
theorem rescaledScore_fpe_coord {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    deriv (fun τ ↦ rescaledScore pData τ z i) t =
      Real.exp (2 * t) * vecLaplacian (rescaledScore pData t) z i +
        Real.exp (2 * t) * coordDeriv i (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z := by
  let L : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ Real.log (rescaledDensity pData p.1 p.2)
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hL_on : ContDiffOn ℝ ∞ L {p | 0 < p.1} :=
    (contDiffOn_rescaledDensity pData).log fun p hp ↦ (rescaledDensity_pos pData hp p.2).ne'
  have hL_at : ∀ τ : ℝ, 0 < τ → ∀ w, ContDiffAt ℝ ∞ L (τ, w) := fun τ hτ w ↦
    hL_on.contDiffAt (hopen.mem_nhds (x := (τ, w)) hτ)
  let et : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
  let ei : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
  have hswap : fderiv ℝ (fderiv ℝ L) (t, z) et ei = fderiv ℝ (fderiv ℝ L) (t, z) ei et :=
    ((hL_at t ht z).isSymmSndFDerivAt (by simp)).eq et ei
  have hL_ei : ∀ τ : ℝ, 0 < τ → ∀ w, fderiv ℝ L (τ, w) ei = rescaledScore pData τ w i := by
    intro τ hτ w
    let inr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hcomp : HasFDerivAt (fun u ↦ L (τ, u)) ((fderiv ℝ L (τ, w)).comp inr) w := by
      have h1 : HasFDerivAt L (fderiv ℝ L (τ, w)) ((τ, 0) + inr w) := by
        rw [show ((τ, 0) + inr w : ℝ × EuclideanSpace ℝ (Fin d)) = (τ, w) by ext <;> simp [inr]]
        exact ((hL_at τ hτ w).differentiableAt (by simp)).hasFDerivAt
      have hfn : (fun u ↦ L (τ, u)) = fun u ↦ L ((τ, 0) + inr u) :=
        funext fun u ↦ by congr 1; ext <;> simp [inr]
      rw [hfn]
      exact h1.comp w (inr.hasFDerivAt.const_add (τ, 0))
    rw [rescaledScore_def, gradient_apply_eq_coordDeriv, coordDeriv_def]
    change fderiv ℝ L (τ, w) (inr (EuclideanSpace.single i 1)) =
      fderiv ℝ (fun u ↦ L (τ, u)) w (EuclideanSpace.single i 1)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hL_et : ∀ τ : ℝ, 0 < τ → ∀ w,
      fderiv ℝ L (τ, w) et =
        Real.exp (2 * τ) *
          ((∑ j : Fin d, rescaledScoreJacobian pData τ w j j) +
            ‖rescaledScore pData τ w‖ ^ 2) := by
    intro τ hτ w
    let inl : ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hcomp : HasDerivAt (fun s ↦ L (s, w)) (fderiv ℝ L (τ, w) et) τ := by
      have h1 : HasFDerivAt L (fderiv ℝ L (τ, w)) ((0, w) + inl τ) := by
        rw [show ((0, w) + inl τ : ℝ × EuclideanSpace ℝ (Fin d)) = (τ, w) by ext <;> simp [inl]]
        exact ((hL_at τ hτ w).differentiableAt (by simp)).hasFDerivAt
      have hfn : (fun s ↦ L (s, w)) = fun s ↦ L ((0, w) + inl s) :=
        funext fun s ↦ by congr 1; ext <;> simp [inl]
      have hfd : HasFDerivAt (fun s ↦ L (s, w)) ((fderiv ℝ L (τ, w)).comp inl) τ := by
        rw [hfn]
        exact h1.comp τ (inl.hasFDerivAt.const_add (0, w))
      simpa [inl, et] using hfd.hasDerivAt
    have hq_diff : DifferentiableAt ℝ (fun s ↦ rescaledDensity pData s w) τ := by
      have hq_at := (contDiffOn_rescaledDensity pData).contDiffAt (hopen.mem_nhds (x := (τ, w)) hτ)
      exact (hq_at.comp τ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hlog : HasDerivAt (fun s ↦ L (s, w))
        (deriv (fun s ↦ rescaledDensity pData s w) τ / rescaledDensity pData τ w) τ :=
      hq_diff.hasDerivAt.log (rescaledDensity_pos pData hτ w).ne'
    rw [hcomp.unique hlog, deriv_rescaledDensity_eq_exp_mul_scalarLaplacian pData hτ w,
      mul_div_assoc, scalarLaplacian_rescaledDensity_div_eq_div_add_norm_sq pData hτ w]
  have hlhs : deriv (fun τ ↦ rescaledScore pData τ z i) t =
      fderiv ℝ (fderiv ℝ L) (t, z) et ei := by
    have hev : (fun τ ↦ rescaledScore pData τ z i) =ᶠ[𝓝 t] fun τ ↦ fderiv ℝ L (τ, z) ei := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ using (hL_ei τ hτ z).symm
    let ev : StrongDual ℝ (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ei
    let inl : ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hd_fL : DifferentiableAt ℝ (fderiv ℝ L) (t, z) :=
      ((hL_at t ht z).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun p ↦ fderiv ℝ L p ei)
        (ev.comp (fderiv ℝ (fderiv ℝ L) (t, z))) ((0, z) + inl t) := by
      rw [show ((0, z) + inl t : ℝ × EuclideanSpace ℝ (Fin d)) = (t, z) by ext <;> simp [inl]]
      exact ev.hasFDerivAt.comp (t, z) hd_fL.hasFDerivAt
    have hfn : (fun τ ↦ fderiv ℝ L (τ, z) ei) =
        fun τ ↦ (fun p ↦ fderiv ℝ L p ei) ((0, z) + inl τ) :=
      funext fun τ ↦ by congr 1; ext <;> simp [inl]
    have hfd : HasFDerivAt (fun τ ↦ fderiv ℝ L (τ, z) ei)
        ((ev.comp (fderiv ℝ (fderiv ℝ L) (t, z))).comp inl) t := by
      rw [hfn]
      exact h1.comp t (inl.hasFDerivAt.const_add (0, z))
    rw [hev.deriv_eq, hfd.hasDerivAt.deriv]
    simp [ev, et, inl]
  have hrhs : fderiv ℝ (fderiv ℝ L) (t, z) ei et =
      coordDeriv i (fun w ↦ fderiv ℝ L (t, w) et) z := by
    let ev : StrongDual ℝ (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ et
    let inr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hd_fL : DifferentiableAt ℝ (fderiv ℝ L) (t, z) :=
      ((hL_at t ht z).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun p ↦ fderiv ℝ L p et)
        (ev.comp (fderiv ℝ (fderiv ℝ L) (t, z))) ((t, 0) + inr z) := by
      rw [show ((t, 0) + inr z : ℝ × EuclideanSpace ℝ (Fin d)) = (t, z) by ext <;> simp [inr]]
      exact ev.hasFDerivAt.comp (t, z) hd_fL.hasFDerivAt
    have hfn : (fun w ↦ fderiv ℝ L (t, w) et) =
        fun w ↦ (fun p ↦ fderiv ℝ L p et) ((t, 0) + inr w) :=
      funext fun w ↦ by congr 1; ext <;> simp [inr]
    have hfd : HasFDerivAt (fun w ↦ fderiv ℝ L (t, w) et)
        ((ev.comp (fderiv ℝ (fderiv ℝ L) (t, z))).comp inr) z := by
      rw [hfn]
      exact h1.comp z (inr.hasFDerivAt.const_add (t, 0))
    rw [coordDeriv_def, hfd.fderiv]
    simp [ev, ei, inr]
  have hfun_et : (fun w ↦ fderiv ℝ L (t, w) et) =
      fun w ↦ Real.exp (2 * t) *
        ((∑ j : Fin d, rescaledScoreJacobian pData t w j j) +
          ‖rescaledScore pData t w‖ ^ 2) :=
    funext fun w ↦ hL_et t ht w
  have hdiff_jac : ∀ j : Fin d,
      DifferentiableAt ℝ (fun w ↦ rescaledScoreJacobian pData t w j j) z := fun j ↦ by
    have hsm : ContDiff ℝ ∞ (fun w ↦ rescaledScoreJacobian pData t w j j) := by
      simp_rw [rescaledScoreJacobian_apply]
      exact contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht j) j
    exact hsm.differentiable (by simp) z
  have hdiff_sum :
      DifferentiableAt ℝ (fun w ↦ ∑ j : Fin d, rescaledScoreJacobian pData t w j j) z :=
    DifferentiableAt.fun_sum fun j _ ↦ hdiff_jac j
  have hdiff_nsq : DifferentiableAt ℝ (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z := by
    have hsm : ContDiff ℝ ∞ (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) := by
      have hnorm : (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) =
          fun w ↦ ∑ j : Fin d, (rescaledScore pData t w j) ^ 2 := by
        ext w
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      exact ContDiff.sum fun j _ ↦ (contDiff_rescaledScore_coord pData ht j).pow 2
    exact hsm.differentiable (by simp) z
  rw [hlhs, hswap, hrhs, hfun_et, coordDeriv_def,
    ((hdiff_sum.hasFDerivAt.fun_add hdiff_nsq.hasFDerivAt).const_mul (Real.exp (2 * t))).fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, mul_add]
  congr 1
  · congr 1
    rw [(HasFDerivAt.fun_sum fun j _ ↦ (hdiff_jac j).hasFDerivAt).fderiv,
      sum_apply, vecLaplacian_apply, scalarLaplacian_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← coordDeriv_def]
    simp_rw [rescaledScoreJacobian_apply]
    change coordDeriv i (coordDeriv j (fun u ↦ rescaledScore pData t u j)) z =
      coordDeriv j (coordDeriv j (fun u ↦ rescaledScore pData t u i)) z
    rw [coordDeriv_comm_of_contDiff (contDiff_rescaledScore_coord pData ht j) i j z]
    have heq : coordDeriv i (fun u ↦ rescaledScore pData t u j) =
        coordDeriv j (fun u ↦ rescaledScore pData t u i) :=
      funext fun w ↦ by
        rw [← rescaledScoreJacobian_apply, ← rescaledScoreJacobian_apply,
          rescaledScoreJacobian_symm pData ht w j i]
    rw [heq]
  · rw [coordDeriv_def]

/-- **Lemma A.9 (vector form)** (, `main.tex`, lines 670–698):
`∂_t s_r(t, z) = e^{2t} Δ s_r(t, z) + e^{2t} ∇ ‖s_r(t, z)‖^2`. -/
theorem rescaledScore_fpe {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    deriv (fun τ ↦ rescaledScore pData τ z) t =
      Real.exp (2 * t) • vecLaplacian (rescaledScore pData t) z +
        Real.exp (2 * t) • gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z := by
  have hdiff : DifferentiableAt ℝ (fun τ ↦ rescaledScore pData τ z) t := by
    have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst
    have hs_at := (contDiffOn_rescaledScore pData).contDiffAt (hopen.mem_nhds (x := (t, z)) ht)
    exact (hs_at.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  ext i
  let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hpr : deriv (fun τ ↦ rescaledScore pData τ z) t i =
      deriv (fun τ ↦ rescaledScore pData τ z i) t :=
    ((pr.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv).symm
  rw [hpr, rescaledScore_fpe_coord pData ht i z, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, gradient_apply_eq_coordDeriv]

/-- **Lemma A.9 (Jacobian form)** (, `main.tex`, line 675):
`∂_t s_r(t, z) = e^{2t} Δ s_r(t, z) + 2 e^{2t} (∇ s_r(t, z)) s_r(t, z)`. -/
theorem rescaledScore_fpe_jacobian {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    deriv (fun τ ↦ rescaledScore pData τ z) t =
      Real.exp (2 * t) • vecLaplacian (rescaledScore pData t) z +
        (2 * Real.exp (2 * t)) •
          (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z) := by
  rw [rescaledScore_fpe pData ht z, gradient_norm_rescaledScore_sq pData ht z, smul_smul,
    mul_comm (Real.exp (2 * t)) 2]

/-- Pointwise identity for the material score derivative along the rescaled Probability Flow ODE
(`Lemma A.10`, `main.tex`, lines 714–721):
`s'_r(t, z) = e^{2t} (Δ s_r(t, z) + (∇ s_r(t, z)) s_r(t, z))`. -/
theorem rescaledScoreMaterialDeriv_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    rescaledScoreMaterialDeriv pData t z =
      Real.exp (2 * t) •
        (vecLaplacian (rescaledScore pData t) z +
          (rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)) := by
  rw [rescaledScoreMaterialDeriv_def, rescaledPFODEField_apply, fderiv_rescaledScore_apply pData ht,
    rescaledScore_fpe_jacobian pData ht z, map_smul, smul_add, add_assoc]
  congr 1
  rw [← add_smul]
  congr 1
  ring

end Papers.arxiv_2508_16306
