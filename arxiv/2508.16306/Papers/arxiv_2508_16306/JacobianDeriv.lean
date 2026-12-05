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

public import Papers.arxiv_2508_16306.JacobianFourthOrder

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Time Derivative of the Rescaled Score Jacobian Frobenius Moment (`arXiv:2508.16306v1`)

This module proves the exact time-derivative identity for `t ↦ E_{q_t}[‖∇ s_r(t, z)‖_F^2]` used
in `Lemma A.16` and `Lemma A.17`, together with the `q_t`-integrability of the cross term
`⟪Δ s_r(t, z), ∇‖s_r(t, z)‖^2⟫`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.integrable_vecLaplacian_inner_grad_norm_sq`: `q_t`-integrability of
  `z ↦ ⟪Δ s_r(t, z), ∇‖s_r(t, z)‖^2⟫`.
* `Papers.arxiv_2508_16306.hasDerivAt_integral_frob_rescaledScoreJacobian_sq`: exact derivative
  `d/dt E_{q_t}[‖∇ s_r(t, z)‖_F^2] = e^{2t} (∫ Δ q_t ‖∇ s_r‖_F^2 - 2 E_{q_t}[‖Δ s_r‖^2] -
  3 E_{q_t}[⟪Δ s_r, ∇‖s_r‖^2⟫] - E_{q_t}[‖∇‖s_r‖^2‖^2])`.

## Source correspondence

* `main.tex`, Lemma A.16 (, lines
  894–907).

## Formalization Notes

None (the time-derivative identity in lines 894–907 holds verbatim; the downstream Young step
in lines 912–928 is treated separately).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff Filter
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Algebraic and Continuity Helpers -/

private theorem frob_norm_sq_eq_sum_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem norm_sq_eq_sum_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private theorem mul_pow_bound {B x y a b : ℝ} {k l : ℕ} (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hx : |x| ≤ a * B ^ k) (hy : |y| ≤ b * B ^ l) :
    |x * y| ≤ (a * b) * B ^ (k + l) := by
  rw [abs_mul, pow_add]
  have hm := mul_le_mul hx hy (abs_nonneg _) (mul_nonneg ha (pow_nonneg (by linarith) k))
  linarith [show a * B ^ k * (b * B ^ l) = a * b * (B ^ k * B ^ l) by ring]

private theorem add_pow_bound {B x y a b : ℝ} {k l : ℕ} (hB : 1 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ a * B ^ k) (hy : |y| ≤ b * B ^ l) :
    |x + y| ≤ (a + b) * B ^ (max k l) := by
  have hx' := hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_left k l)) ha)
  have hy' := hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_right k l)) hb)
  exact (abs_add_le x y).trans (by linarith)

private theorem coordDeriv_mul {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun w ↦ f w * g w) z =
      coordDeriv i f z * g z + f z * coordDeriv i g z := by
  rw [coordDeriv_def, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_def]
  ring

private theorem continuous_finset_sum_local {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Time Derivative of `(∇ s_r)_{ij}` and Integrability -/

private theorem deriv_rescaledScoreJacobian_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    deriv (fun τ ↦ rescaledScoreJacobian pData τ z i j) t =
      Real.exp (2 * t) *
        (∑ k : Fin d,
            coordDeriv j (coordDeriv k (coordDeriv k (fun w ↦ rescaledScore pData t w i))) z +
          coordDeriv j (coordDeriv i (fun w ↦ ‖rescaledScore pData t w‖ ^ 2)) z) := by
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ rescaledScore pData p.1 p.2 i
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hf_on : ContDiffOn ℝ ∞ f {p | 0 < p.1} :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (contDiffOn_rescaledScore pData)
  have hf_at : ∀ τ : ℝ, 0 < τ → ∀ w, ContDiffAt ℝ ∞ f (τ, w) := fun τ hτ w ↦
    hf_on.contDiffAt (hopen.mem_nhds (x := (τ, w)) hτ)
  let et : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
  let ej : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single j 1)
  have hswap : fderiv ℝ (fderiv ℝ f) (t, z) et ej = fderiv ℝ (fderiv ℝ f) (t, z) ej et :=
    ((hf_at t ht z).isSymmSndFDerivAt (by simp)).eq et ej
  have hf_ej : ∀ τ : ℝ, 0 < τ → ∀ w,
      fderiv ℝ f (τ, w) ej = rescaledScoreJacobian pData τ w i j := fun τ hτ w ↦ by
    let inr := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hcomp : HasFDerivAt (fun u ↦ f (τ, u)) ((fderiv ℝ f (τ, w)).comp inr) w := by
      have h1 : HasFDerivAt f (fderiv ℝ f (τ, w)) ((τ, 0) + inr w) := by
        rw [show ((τ, 0) + inr w : ℝ × EuclideanSpace ℝ (Fin d)) = (τ, w) by ext <;> simp [inr]]
        exact ((hf_at τ hτ w).differentiableAt (by simp)).hasFDerivAt
      have hfn : (fun u ↦ f (τ, u)) = fun u ↦ f ((τ, 0) + inr u) :=
        funext fun u ↦ by congr 1; ext <;> simp [inr]
      rw [hfn]; exact h1.comp w (inr.hasFDerivAt.const_add (τ, 0))
    rw [rescaledScoreJacobian_apply, coordDeriv_def]
    change fderiv ℝ f (τ, w) (inr (EuclideanSpace.single j 1)) =
      fderiv ℝ (fun u ↦ f (τ, u)) w (EuclideanSpace.single j 1)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hf_et : ∀ τ : ℝ, 0 < τ → ∀ w,
      fderiv ℝ f (τ, w) et = deriv (fun s ↦ rescaledScore pData s w i) τ := fun τ hτ w ↦ by
    let inl := ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hcomp : HasDerivAt (fun s ↦ f (s, w)) (fderiv ℝ f (τ, w) et) τ := by
      have h1 : HasFDerivAt f (fderiv ℝ f (τ, w)) ((0, w) + inl τ) := by
        rw [show ((0, w) + inl τ : ℝ × EuclideanSpace ℝ (Fin d)) = (τ, w) by ext <;> simp [inl]]
        exact ((hf_at τ hτ w).differentiableAt (by simp)).hasFDerivAt
      have hfn : (fun s ↦ f (s, w)) = fun s ↦ f ((0, w) + inl s) :=
        funext fun s ↦ by congr 1; ext <;> simp [inl]
      have hfd : HasFDerivAt (fun s ↦ f (s, w)) ((fderiv ℝ f (τ, w)).comp inl) τ := by
        rw [hfn]; exact h1.comp τ (inl.hasFDerivAt.const_add (0, w))
      simpa [inl, et] using hfd.hasDerivAt
    exact hcomp.deriv.symm
  have hlhs : deriv (fun τ ↦ rescaledScoreJacobian pData τ z i j) t =
      fderiv ℝ (fderiv ℝ f) (t, z) et ej := by
    have hev : (fun τ ↦ rescaledScoreJacobian pData τ z i j) =ᶠ[𝓝 t]
        fun τ ↦ fderiv ℝ f (τ, z) ej := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ using (hf_ej τ hτ z).symm
    let ev : StrongDual ℝ (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ej
    let inl := ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hd_ff : DifferentiableAt ℝ (fderiv ℝ f) (t, z) :=
      ((hf_at t ht z).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun p ↦ fderiv ℝ f p ej)
        (ev.comp (fderiv ℝ (fderiv ℝ f) (t, z))) ((0, z) + inl t) := by
      rw [show ((0, z) + inl t : ℝ × EuclideanSpace ℝ (Fin d)) = (t, z) by ext <;> simp [inl]]
      exact ev.hasFDerivAt.comp (t, z) hd_ff.hasFDerivAt
    have hfn : (fun τ ↦ fderiv ℝ f (τ, z) ej) =
        fun τ ↦ (fun p ↦ fderiv ℝ f p ej) ((0, z) + inl τ) :=
      funext fun τ ↦ by congr 1; ext <;> simp [inl]
    have hfd : HasFDerivAt (fun τ ↦ fderiv ℝ f (τ, z) ej)
        ((ev.comp (fderiv ℝ (fderiv ℝ f) (t, z))).comp inl) t := by
      rw [hfn]; exact h1.comp t (inl.hasFDerivAt.const_add (0, z))
    rw [hev.deriv_eq, hfd.hasDerivAt.deriv]
    simp [ev, et, inl]
  have hrhs : fderiv ℝ (fderiv ℝ f) (t, z) ej et =
      coordDeriv j (fun w ↦ fderiv ℝ f (t, w) et) z := by
    let ev : StrongDual ℝ (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ et
    let inr := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hd_ff : DifferentiableAt ℝ (fderiv ℝ f) (t, z) :=
      ((hf_at t ht z).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun p ↦ fderiv ℝ f p et)
        (ev.comp (fderiv ℝ (fderiv ℝ f) (t, z))) ((t, 0) + inr z) := by
      rw [show ((t, 0) + inr z : ℝ × EuclideanSpace ℝ (Fin d)) = (t, z) by ext <;> simp [inr]]
      exact ev.hasFDerivAt.comp (t, z) hd_ff.hasFDerivAt
    have hfn : (fun w ↦ fderiv ℝ f (t, w) et) =
        fun w ↦ (fun p ↦ fderiv ℝ f p et) ((t, 0) + inr w) :=
      funext fun w ↦ by congr 1; ext <;> simp [inr]
    have hfd : HasFDerivAt (fun w ↦ fderiv ℝ f (t, w) et)
        ((ev.comp (fderiv ℝ (fderiv ℝ f) (t, z))).comp inr) z := by
      rw [hfn]; exact h1.comp z (inr.hasFDerivAt.const_add (t, 0))
    rw [coordDeriv_def, hfd.fderiv]
    simp [ev, ej, inr]
  have hfun_et : (fun w ↦ fderiv ℝ f (t, w) et) = fun w ↦
      Real.exp (2 * t) * (vecLaplacian (rescaledScore pData t) w i +
        coordDeriv i (fun y ↦ ‖rescaledScore pData t y‖ ^ 2) w) := funext fun w ↦ by
    rw [hf_et t ht w, rescaledScore_fpe_coord pData ht i w]; ring
  have hs_i : ContDiff ℝ ∞ (fun w ↦ rescaledScore pData t w i) :=
    contDiff_rescaledScore_coord pData ht i
  have hlap_diff : DifferentiableAt ℝ (fun w ↦ vecLaplacian (rescaledScore pData t) w i) z := by
    have hsm : ContDiff ℝ ∞ (fun w ↦ vecLaplacian (rescaledScore pData t) w i) := by
      simp_rw [vecLaplacian_apply, scalarLaplacian_def]
      exact ContDiff.sum fun k _ ↦ contDiff_coordDeriv_of_contDiff
        (contDiff_coordDeriv_of_contDiff hs_i k) k
    exact hsm.differentiable (by simp) z
  have hnsq_diff : DifferentiableAt ℝ
      (coordDeriv i (fun y ↦ ‖rescaledScore pData t y‖ ^ 2)) z := by
    have hnsq : ContDiff ℝ ∞ (fun y ↦ ‖rescaledScore pData t y‖ ^ 2) := by
      rw [show (fun y ↦ ‖rescaledScore pData t y‖ ^ 2) =
          fun y ↦ ∑ m : Fin d, (rescaledScore pData t y m) ^ 2 from
        funext fun y ↦ norm_sq_eq_sum_sq _]
      exact ContDiff.sum fun m _ ↦ (contDiff_rescaledScore_coord pData ht m).pow 2
    exact (contDiff_coordDeriv_of_contDiff hnsq i).differentiable (by simp) z
  rw [hlhs, hswap, hrhs, hfun_et, coordDeriv_def,
    ((hlap_diff.hasFDerivAt.fun_add hnsq_diff.hasFDerivAt).const_mul (Real.exp (2 * t))).fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, ← coordDeriv_def]
  congr 1
  congr 1
  have hlap_eq : (fun w ↦ vecLaplacian (rescaledScore pData t) w i) =
      fun w ↦ ∑ k : Fin d, coordDeriv k (coordDeriv k (fun y ↦ rescaledScore pData t y i)) w :=
    funext fun w ↦ by rw [vecLaplacian_apply, scalarLaplacian_def]
  rw [hlap_eq, coordDeriv_def, (HasFDerivAt.fun_sum fun k _ ↦
    ((contDiff_coordDeriv_of_contDiff (contDiff_coordDeriv_of_contDiff hs_i k) k).differentiable
      (by simp) z).hasFDerivAt).fderiv, sum_apply]
  simp only [← coordDeriv_def]

private theorem differentiableAt_rescaledScoreJacobian_time {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {τ : ℝ} (hτ : 0 < τ) (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    DifferentiableAt ℝ (fun s ↦ rescaledScoreJacobian pData s z i j) τ := by
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ rescaledScore pData p.1 p.2 i
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hf_on : ContDiffOn ℝ ∞ f {p | 0 < p.1} :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (contDiffOn_rescaledScore pData)
  let ej : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single j 1)
  let inr := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hev : (fun s ↦ rescaledScoreJacobian pData s z i j) =ᶠ[𝓝 τ]
      fun s ↦ fderiv ℝ f (s, z) ej := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with s hs
    rw [rescaledScoreJacobian_apply, coordDeriv_def]
    have hf_at := hf_on.contDiffAt (hopen.mem_nhds (x := (s, z)) hs)
    have hcomp : HasFDerivAt (fun u ↦ f (s, u)) ((fderiv ℝ f (s, z)).comp inr) z := by
      have h1 : HasFDerivAt f (fderiv ℝ f (s, z)) ((s, 0) + inr z) := by
        rw [show ((s, 0) + inr z : ℝ × EuclideanSpace ℝ (Fin d)) = (s, z) by ext <;> simp [inr]]
        exact (hf_at.differentiableAt (by simp)).hasFDerivAt
      have hfn : (fun u ↦ f (s, u)) = fun u ↦ f ((s, 0) + inr u) :=
        funext fun u ↦ by congr 1; ext <;> simp [inr]
      rw [hfn]; exact h1.comp z (inr.hasFDerivAt.const_add (s, 0))
    change fderiv ℝ (fun u ↦ f (s, u)) z (EuclideanSpace.single j 1) =
      fderiv ℝ f (s, z) ej
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]; rfl
  have hd_ff : DifferentiableAt ℝ (fderiv ℝ f) (τ, z) :=
    ((hf_on.contDiffAt (hopen.mem_nhds (x := (τ, z)) hτ)).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero
  let ev : StrongDual ℝ (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ej
  let inl := ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have h1 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ f p ej) ((0, z) + inl τ) := by
    rw [show ((0, z) + inl τ : ℝ × EuclideanSpace ℝ (Fin d)) = (τ, z) by ext <;> simp [inl]]
    exact ev.differentiableAt.comp (τ, z) hd_ff
  have hd_line : DifferentiableAt ℝ (fun s ↦ fderiv ℝ f (s, z) ej) τ := by
    have hfn : (fun s ↦ fderiv ℝ f (s, z) ej) =
        fun s ↦ (fun p ↦ fderiv ℝ f p ej) ((0, z) + inl s) :=
      funext fun s ↦ by congr 1; ext <;> simp [inl]
    rw [hfn]; exact h1.comp τ (inl.differentiableAt.const_add (0, z))
  exact hd_line.congr_of_eventuallyEq hev

private theorem continuous_coordDeriv_three_rescaledScore {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i j k l : Fin d) :
    Continuous (fun w ↦ coordDeriv l (coordDeriv k (coordDeriv j
      (fun u ↦ rescaledScore pData t u i))) w) :=
  (contDiff_coordDeriv_of_contDiff
    (contDiff_coordDeriv_of_contDiff
      (contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht i) j) k) l).continuous

private theorem continuous_coordDeriv_norm_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    Continuous (fun w ↦ coordDeriv j (coordDeriv i (fun y ↦ ‖rescaledScore pData t y‖ ^ 2)) w) := by
  have hnsq : ContDiff ℝ ∞ (fun y ↦ ‖rescaledScore pData t y‖ ^ 2) := by
    rw [show (fun y ↦ ‖rescaledScore pData t y‖ ^ 2) =
        fun y ↦ ∑ m : Fin d, (rescaledScore pData t y m) ^ 2 from
      funext fun y ↦ norm_sq_eq_sum_sq _]
    exact ContDiff.sum fun m _ ↦ (contDiff_rescaledScore_coord pData ht m).pow 2
  exact (contDiff_coordDeriv_of_contDiff (contDiff_coordDeriv_of_contDiff hnsq i) j).continuous

private theorem continuous_rescaledScoreJacobian_local {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Continuous (rescaledScoreJacobian pData t) := by
  have hdef : rescaledScoreJacobian pData t = fun z ↦
      Matrix.of fun i j ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z :=
    funext (rescaledScoreJacobian_def pData t)
  rw [hdef]
  exact continuous_matrix fun i j ↦
    (contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht i) j).continuous

/-- `q_t`-integrability of `z ↦ ⟪Δ s_r(t, z), ∇‖s_r(t, z)‖^2⟫` for `t > 0`. -/
theorem integrable_vecLaplacian_inner_grad_norm_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ ⟪vecLaplacian (rescaledScore pData t) z,
      gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z⟫) (rescaledMarginal pData t) := by
  obtain ⟨C, hC0, hC⟩ := pointwise_quartic_bounds pData ht le_rfl
  have hlap := continuous_vecLaplacian_rescaledScore pData ht
  have hgrad : Continuous (gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2)) := by
    have heq : gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) =
        fun z ↦ (2 : ℝ) • (rescaledScoreJacobian pData t z).toEuclideanLin
          (rescaledScore pData t z) :=
      funext (gradient_norm_rescaledScore_sq pData ht)
    rw [heq]
    exact (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ)).smul
      (continuous_rescaledScoreJacobian_mul_rescaledScore pData ht)
  have hmeas : AEStronglyMeasurable (fun z ↦ ⟪vecLaplacian (rescaledScore pData t) z,
      gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z⟫) volume :=
    (hlap.inner hgrad).aestronglyMeasurable
  obtain ⟨M, _, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ht le_rfl 4 6
  have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
    ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
  rw [rescaledMarginal_eq_withDensity pData ht,
    integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((integrable_convGaussPDF pData
    (mul_pos two_pos (rescaledVariance_pos ht))).const_mul (C ^ 2 * M)).mono'
    (((contDiff_rescaledDensity pData ht).continuous.aestronglyMeasurable.mul hmeas).congr
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [Pi.mul_apply, ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z),
          smul_eq_mul]))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hq0 := rescaledDensity_nonneg pData t z
  have hM_nn : 0 ≤ posteriorQuarticMoment pData t z := by
    linarith [one_le_posteriorQuarticMoment pData ht z]
  have hMz : rescaledDensity pData t z * (posteriorQuarticMoment pData t z) ^ 6 ≤
      M * convGaussPDF pData (2 * rescaledVariance t) z := by
    simpa [posteriorQuarticMoment_def] using hM t ⟨le_rfl, le_rfl⟩ z
  obtain ⟨_, _, _, _, hlap_b, hgrad_b, _⟩ := hC t ⟨le_rfl, le_rfl⟩ z
  have hinn : ‖⟪vecLaplacian (rescaledScore pData t) z,
      gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z⟫‖ ≤
      C ^ 2 * (posteriorQuarticMoment pData t z) ^ 6 :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_mul hlap_b hgrad_b (norm_nonneg _)
        (mul_nonneg hC0 (pow_nonneg hM_nn 3))).trans_eq (by ring))
  rw [ENNReal.toReal_ofReal hq0, smul_eq_mul, norm_mul, Real.norm_of_nonneg hq0]
  calc rescaledDensity pData t z *
        ‖⟪vecLaplacian (rescaledScore pData t) z,
          gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z⟫‖
      ≤ rescaledDensity pData t z * (C ^ 2 * (posteriorQuarticMoment pData t z) ^ 6) :=
        mul_le_mul_of_nonneg_left hinn hq0
    _ = C ^ 2 * (rescaledDensity pData t z * (posteriorQuarticMoment pData t z) ^ 6) := by ring
    _ ≤ C ^ 2 * (M * convGaussPDF pData (2 * rescaledVariance t) z) :=
        mul_le_mul_of_nonneg_left hMz (sq_nonneg C)
    _ = C ^ 2 * M * convGaussPDF pData (2 * rescaledVariance t) z := by ring

/-! ### Main Theorem: Exact Time Derivative of `E_{q_t}[‖∇ s_r(t, z)‖_F^2]` -/

/-- Exact time-derivative identity for the Frobenius norm squared of the rescaled score Jacobian
(`Lemma A.16`, `main.tex`, lines 894–907):
`d/dt E_{q_t}[‖∇ s_r(t, z)‖_F^2] = e^{2t} (∫ Δ q_t(z) ‖∇ s_r(t, z)‖_F^2 dz -
2 E_{q_t}[‖Δ s_r‖^2] - 3 E_{q_t}[⟪Δ s_r, ∇‖s_r‖^2⟫] - E_{q_t}[‖∇‖s_r‖^2‖^2])`. -/
theorem hasDerivAt_integral_frob_rescaledScoreJacobian_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ)
      (Real.exp (2 * t) *
        ((∫ z, scalarLaplacian (rescaledDensity pData t) z *
            ‖rescaledScoreJacobian pData t z‖ ^ 2) -
          2 * ∫ z, ‖vecLaplacian (rescaledScore pData t) z‖ ^ 2 ∂rescaledMarginal pData t -
          3 * ∫ z, ⟪vecLaplacian (rescaledScore pData t) z,
            gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z⟫ ∂rescaledMarginal pData t -
          ∫ z, ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2
            ∂rescaledMarginal pData t)) t := by
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := by positivity
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hab : a ≤ b := le_trans hat.le htb.le
  obtain ⟨C, hC0, hC⟩ := pointwise_quartic_bounds pData ha hab
  obtain ⟨M₀, _, hM₀⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 4 6
  let C_dtJ : ℝ := Real.exp (2 * b) *
    ((d : ℝ) * C + 2 * (d : ℝ) * C ^ 2 + 2 * (d : ℝ) * C ^ 2)
  let M : ℝ := max (C ^ 2 * M₀) ((C ^ 3 + 2 * (d : ℝ) ^ 2 * C * C_dtJ) * M₀)
  have hconv_nn : ∀ z, 0 ≤ convGaussPDF pData (2 * rescaledVariance b) z :=
    convGaussPDF_nonneg pData (mul_pos two_pos (rescaledVariance_pos (lt_trans ht htb)))
  have hderiv_J_bound : ∀ τ ∈ Icc a b, ∀ z (i j : Fin d),
      |deriv (fun s ↦ rescaledScoreJacobian pData s z i j) τ| ≤
        C_dtJ * (posteriorQuarticMoment pData τ z) ^ 4 := fun τ hτ z i j ↦ by
    have hτ_pos : 0 < τ := lt_of_lt_of_le ha hτ.1
    have hM1 := one_le_posteriorQuarticMoment pData hτ_pos z
    obtain ⟨hs, hjac, hcd2, hcd3, _, _, _⟩ := hC τ hτ z
    have hcd_nsq : |coordDeriv j (coordDeriv i (fun w ↦ ‖rescaledScore pData τ w‖ ^ 2)) z| ≤
        (2 * (d : ℝ) * C ^ 2 + 2 * (d : ℝ) * C ^ 2) * (posteriorQuarticMoment pData τ z) ^ 4 := by
      have hfn : coordDeriv i (fun w ↦ ‖rescaledScore pData τ w‖ ^ 2) = fun w ↦
          2 * ∑ k : Fin d, rescaledScoreJacobian pData τ w i k * rescaledScore pData τ w k :=
        funext (coordDeriv_norm_rescaledScore_sq pData hτ_pos i)
      have hs_diff : ∀ k : Fin d, DifferentiableAt ℝ (fun w ↦ rescaledScore pData τ w k) z :=
        fun k ↦ (contDiff_rescaledScore_coord pData hτ_pos k).differentiable (by simp) z
      have hJ_diff : ∀ k : Fin d,
          DifferentiableAt ℝ (fun w ↦ rescaledScoreJacobian pData τ w i k) z := fun k ↦ by
        simp_rw [rescaledScoreJacobian_apply]
        exact (contDiff_coordDeriv_of_contDiff
          (contDiff_rescaledScore_coord pData hτ_pos i) k).differentiable (by simp) z
      have hsum_diff : ∀ k : Fin d, DifferentiableAt ℝ
          (fun w ↦ rescaledScoreJacobian pData τ w i k * rescaledScore pData τ w k) z :=
        fun k ↦ (hJ_diff k).mul (hs_diff k)
      rw [hfn, coordDeriv_def,
        ((HasFDerivAt.fun_sum fun k _ ↦ (hsum_diff k).hasFDerivAt).const_mul 2).fderiv,
        smul_apply, sum_apply, smul_eq_mul]
      have hterm : ∀ k : Fin d,
          |fderiv ℝ (fun w ↦ rescaledScoreJacobian pData τ w i k *
              rescaledScore pData τ w k) z (EuclideanSpace.single j 1)| ≤
            (C ^ 2 + C ^ 2) * (posteriorQuarticMoment pData τ z) ^ 4 := fun k ↦ by
        rw [← coordDeriv_def, coordDeriv_mul j (hJ_diff k) (hs_diff k)]
        have hs_k : |rescaledScore pData τ z k| ≤ C * (posteriorQuarticMoment pData τ z) ^ 1 := by
          rw [pow_one]
          exact (by simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (rescaledScore pData τ z) k :
            |rescaledScore pData τ z k| ≤ ‖rescaledScore pData τ z‖).trans hs
        have hJ_sq : ∀ a' b', |rescaledScoreJacobian pData τ z a' b'| ≤
            C * (posteriorQuarticMoment pData τ z) ^ 2 := fun a' b' ↦ by
          have hsq : |rescaledScoreJacobian pData τ z a' b'| ^ 2 ≤
              ‖rescaledScoreJacobian pData τ z‖ ^ 2 := by
            rw [frob_norm_sq_eq_sum_sq, sq_abs]
            exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b')).trans
              (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ a'))
          have hle : |rescaledScoreJacobian pData τ z a' b'| ≤
              ‖rescaledScoreJacobian pData τ z‖ := by
            nlinarith [abs_nonneg (rescaledScoreJacobian pData τ z a' b'),
              norm_nonneg (rescaledScoreJacobian pData τ z)]
          exact hle.trans hjac
        have hdJ_ik : |coordDeriv j (fun w ↦ rescaledScoreJacobian pData τ w i k) z| ≤
            C * (posteriorQuarticMoment pData τ z) ^ 3 := by
          simp_rw [rescaledScoreJacobian_apply]
          exact hcd2 i k j
        have hds_k : |coordDeriv j (fun w ↦ rescaledScore pData τ w k) z| ≤
            C * (posteriorQuarticMoment pData τ z) ^ 2 := by
          rw [← rescaledScoreJacobian_apply]
          exact hJ_sq k j
        have hb1 := mul_pow_bound hM1 hC0 hdJ_ik hs_k
        have hb2 := mul_pow_bound hM1 hC0 (hJ_sq i k) hds_k
        have hsum := add_pow_bound hM1 (by positivity) (by positivity) hb1 hb2
        have hmax4 : max (3 + 1) (2 + 2) = 4 := by norm_num
        rw [hmax4] at hsum
        refine hsum.trans_eq ?_
        ring
      have habs := Finset.abs_sum_le_sum_abs (fun k : Fin d ↦ fderiv ℝ
        (fun w ↦ rescaledScoreJacobian pData τ w i k * rescaledScore pData τ w k) z
        (EuclideanSpace.single j 1)) Finset.univ
      have hsum_le : |∑ k : Fin d, fderiv ℝ (fun w ↦ rescaledScoreJacobian pData τ w i k *
          rescaledScore pData τ w k) z (EuclideanSpace.single j 1)| ≤
          (d : ℝ) * (C ^ 2 + C ^ 2) * (posteriorQuarticMoment pData τ z) ^ 4 := by
        calc _ ≤ ∑ _k : Fin d, (C ^ 2 + C ^ 2) * (posteriorQuarticMoment pData τ z) ^ 4 :=
              habs.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
          _ = (d : ℝ) * (C ^ 2 + C ^ 2) * (posteriorQuarticMoment pData τ z) ^ 4 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [abs_mul, abs_of_nonneg zero_le_two]
      linarith
    have hsum3 : |∑ k : Fin d,
        coordDeriv j (coordDeriv k (coordDeriv k (fun w ↦ rescaledScore pData τ w i))) z| ≤
        (d : ℝ) * C * (posteriorQuarticMoment pData τ z) ^ 4 := by
      calc _ ≤ ∑ k : Fin d,
            |coordDeriv j (coordDeriv k (coordDeriv k (fun w ↦ rescaledScore pData τ w i))) z| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin d, C * (posteriorQuarticMoment pData τ z) ^ 4 :=
          Finset.sum_le_sum fun k _ ↦ hcd3 i k k j
        _ = (d : ℝ) * C * (posteriorQuarticMoment pData τ z) ^ 4 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [deriv_rescaledScoreJacobian_eq pData hτ_pos z i j, abs_mul,
      abs_of_pos (Real.exp_pos (2 * τ))]
    have hexp : Real.exp (2 * τ) ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr (by linarith [hτ.2])
    have hsum_b : |∑ k : Fin d, coordDeriv j (coordDeriv k
        (coordDeriv k (fun w ↦ rescaledScore pData τ w i))) z +
        coordDeriv j (coordDeriv i (fun w ↦ ‖rescaledScore pData τ w‖ ^ 2)) z| ≤
        ((d : ℝ) * C + 2 * (d : ℝ) * C ^ 2 + 2 * (d : ℝ) * C ^ 2) *
          (posteriorQuarticMoment pData τ z) ^ 4 :=
      (abs_add_le _ _).trans (by linarith)
    exact (mul_le_mul hexp hsum_b (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by
      simp only [C_dtJ]; ring)
  have hΦ_meas : ∀ τ ∈ Ioo a b,
      AEStronglyMeasurable (fun z ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) volume :=
    fun τ hτ ↦ ((continuous_rescaledScoreJacobian_local pData
      (lt_trans ha hτ.1)).norm.pow 2).aestronglyMeasurable
  have hΦ_diff : ∀ τ ∈ Ioo a b, ∀ z,
      DifferentiableAt ℝ (fun s ↦ ‖rescaledScoreJacobian pData s z‖ ^ 2) τ := fun τ hτ z ↦ by
    have heq : (fun s ↦ ‖rescaledScoreJacobian pData s z‖ ^ 2) =
        fun s ↦ ∑ i : Fin d, ∑ j : Fin d, (rescaledScoreJacobian pData s z i j) ^ 2 :=
      funext fun s ↦ frob_norm_sq_eq_sum_sq _
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_rescaledScoreJacobian_time pData (lt_trans ha hτ.1) z i j).pow 2
  have hderiv_Φ_eq : ∀ τ ∈ Ioo a b, ∀ z,
      deriv (fun s ↦ ‖rescaledScoreJacobian pData s z‖ ^ 2) τ =
        2 * ∑ i : Fin d, ∑ j : Fin d,
          rescaledScoreJacobian pData τ z i j *
            deriv (fun s ↦ rescaledScoreJacobian pData s z i j) τ := fun τ hτ z ↦ by
    have hτ_pos : 0 < τ := lt_trans ha hτ.1
    have heq : (fun s ↦ ‖rescaledScoreJacobian pData s z‖ ^ 2) =
        fun s ↦ ∑ i : Fin d, ∑ j : Fin d, (rescaledScoreJacobian pData s z i j) ^ 2 :=
      funext fun s ↦ frob_norm_sq_eq_sum_sq _
    have hd_ij : ∀ i j : Fin d, HasDerivAt (fun s ↦ (rescaledScoreJacobian pData s z i j) ^ 2)
        (2 * rescaledScoreJacobian pData τ z i j *
          deriv (fun s ↦ rescaledScoreJacobian pData s z i j) τ) τ := fun i j ↦ by
      have hd := (differentiableAt_rescaledScoreJacobian_time pData hτ_pos z i j).hasDerivAt
      refine ((hasDerivAt_pow 2 (rescaledScoreJacobian pData τ z i j)).comp τ hd).congr_deriv ?_
      ring
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hd_ij i j
    rw [heq, hsum.deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hΦ'_meas : AEStronglyMeasurable
      (fun z ↦ deriv (fun τ ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) t) volume := by
    have heq : (fun z ↦ deriv (fun τ ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) t) =
        fun z ↦ 2 * ∑ i : Fin d, ∑ j : Fin d, rescaledScoreJacobian pData t z i j *
          (Real.exp (2 * t) * (∑ k : Fin d, coordDeriv j (coordDeriv k (coordDeriv k
            (fun w ↦ rescaledScore pData t w i))) z +
            coordDeriv j (coordDeriv i (fun w ↦ ‖rescaledScore pData t w‖ ^ 2)) z)) := by
      ext z
      rw [hderiv_Φ_eq t ⟨hat, htb⟩ z]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [deriv_rescaledScoreJacobian_eq pData ht z i j]
    rw [heq]
    have hcont : Continuous fun z ↦ 2 * ∑ i : Fin d, ∑ j : Fin d,
        rescaledScoreJacobian pData t z i j *
          (Real.exp (2 * t) * (∑ k : Fin d, coordDeriv j (coordDeriv k (coordDeriv k
            (fun w ↦ rescaledScore pData t w i))) z +
            coordDeriv j (coordDeriv i (fun w ↦ ‖rescaledScore pData t w‖ ^ 2)) z)) := by
      refine continuous_const.mul (continuous_finset_sum_local Finset.univ fun i _ ↦
        continuous_finset_sum_local Finset.univ fun j _ ↦ ?_)
      have hJij : Continuous (fun z ↦ rescaledScoreJacobian pData t z i j) := by
        simp_rw [rescaledScoreJacobian_apply]
        exact (contDiff_coordDeriv_of_contDiff
          (contDiff_rescaledScore_coord pData ht i) j).continuous
      have hs3 := continuous_finset_sum_local Finset.univ fun k (_ : k ∈ Finset.univ) ↦
        continuous_coordDeriv_three_rescaledScore pData ht i k k j
      exact hJij.mul (continuous_const.mul (hs3.add (continuous_coordDeriv_norm_sq pData ht i j)))
    exact hcont.aestronglyMeasurable
  have hΦ_bdd : ∀ z, ‖rescaledDensity pData t z * ‖rescaledScoreJacobian pData t z‖ ^ 2‖ ≤
      M * convGaussPDF pData (2 * rescaledVariance b) z := fun z ↦ by
    have hq0 := rescaledDensity_nonneg pData t z
    have hM1 := one_le_posteriorQuarticMoment pData ht z
    have hMz : rescaledDensity pData t z * (posteriorQuarticMoment pData t z) ^ 6 ≤
        M₀ * convGaussPDF pData (2 * rescaledVariance b) z := by
      simpa [posteriorQuarticMoment_def] using hM₀ t ⟨hat.le, htb.le⟩ z
    have hJ2 : ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
        C ^ 2 * (posteriorQuarticMoment pData t z) ^ 6 := by
      have h1 := (hC t ⟨hat.le, htb.le⟩ z).2.1
      have hpow4 : (posteriorQuarticMoment pData t z) ^ 4 ≤
          (posteriorQuarticMoment pData t z) ^ 6 := pow_le_pow_right₀ hM1 (by omega)
      calc ‖rescaledScoreJacobian pData t z‖ ^ 2
          ≤ (C * (posteriorQuarticMoment pData t z) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * (posteriorQuarticMoment pData t z) ^ 4 := by ring
        _ ≤ C ^ 2 * (posteriorQuarticMoment pData t z) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow4 (sq_nonneg C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sq_nonneg _)]
    have hM_le := mul_le_mul_of_nonneg_right
      (le_max_left (C ^ 2 * M₀) ((C ^ 3 + 2 * (d : ℝ) ^ 2 * C * C_dtJ) * M₀)) (hconv_nn z)
    nlinarith [mul_le_mul_of_nonneg_left hJ2 hq0, mul_le_mul_of_nonneg_left hMz (sq_nonneg C)]
  have hΦ'_bdd : ∀ τ ∈ Ioo a b, ∀ z,
      ‖deriv (fun s ↦ rescaledDensity pData s z) τ * ‖rescaledScoreJacobian pData τ z‖ ^ 2 +
        rescaledDensity pData τ z *
          deriv (fun s ↦ ‖rescaledScoreJacobian pData s z‖ ^ 2) τ‖ ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z := by
    intro τ hτ z
    have hτ_icc : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.le⟩
    have hτ_pos : 0 < τ := lt_trans ha hτ.1
    have hq_pos := rescaledDensity_pos pData hτ_pos z
    have hM1 := one_le_posteriorQuarticMoment pData hτ_pos z
    obtain ⟨_, hjac, _, _, _, _, hdq⟩ := hC τ hτ_icc z
    have h1 : |deriv (fun s ↦ rescaledDensity pData s z) τ / rescaledDensity pData τ z *
        ‖rescaledScoreJacobian pData τ z‖ ^ 2| ≤
        C ^ 3 * (posteriorQuarticMoment pData τ z) ^ 6 := by
      have hJ2 : |‖rescaledScoreJacobian pData τ z‖ ^ 2| ≤
          C ^ 2 * (posteriorQuarticMoment pData τ z) ^ 4 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        calc ‖rescaledScoreJacobian pData τ z‖ ^ 2
            ≤ (C * (posteriorQuarticMoment pData τ z) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hjac 2
          _ = C ^ 2 * (posteriorQuarticMoment pData τ z) ^ 4 := by ring
      have hdq' : |deriv (fun s ↦ rescaledDensity pData s z) τ / rescaledDensity pData τ z| ≤
          C * (posteriorQuarticMoment pData τ z) ^ 1 := by
        rwa [pow_one]
      have hm := mul_pow_bound hM1 hC0 hdq' hJ2
      rw [show (1 : ℕ) + 4 = 5 by norm_num] at hm
      have hpow : (posteriorQuarticMoment pData τ z) ^ 5 ≤
          (posteriorQuarticMoment pData τ z) ^ 6 := pow_le_pow_right₀ hM1 (by omega)
      calc _ ≤ C ^ 3 * (posteriorQuarticMoment pData τ z) ^ 5 := by
            nlinarith [hm, show C * C ^ 2 = C ^ 3 by ring]
        _ ≤ C ^ 3 * (posteriorQuarticMoment pData τ z) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : |deriv (fun s ↦ ‖rescaledScoreJacobian pData s z‖ ^ 2) τ| ≤
        (2 * (d : ℝ) ^ 2 * C * C_dtJ) * (posteriorQuarticMoment pData τ z) ^ 6 := by
      rw [hderiv_Φ_eq τ hτ z, abs_mul, abs_of_nonneg zero_le_two]
      have hJ_sq : ∀ i j, |rescaledScoreJacobian pData τ z i j| ≤
          C * (posteriorQuarticMoment pData τ z) ^ 2 := fun i j ↦ by
        have hsq : |rescaledScoreJacobian pData τ z i j| ^ 2 ≤
            ‖rescaledScoreJacobian pData τ z‖ ^ 2 := by
          rw [frob_norm_sq_eq_sum_sq, sq_abs]
          exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i))
        have hle : |rescaledScoreJacobian pData τ z i j| ≤ ‖rescaledScoreJacobian pData τ z‖ := by
          nlinarith [abs_nonneg (rescaledScoreJacobian pData τ z i j),
            norm_nonneg (rescaledScoreJacobian pData τ z)]
        exact hle.trans hjac
      have hterm : ∀ i j : Fin d,
          |rescaledScoreJacobian pData τ z i j *
              deriv (fun s ↦ rescaledScoreJacobian pData s z i j) τ| ≤
            (C * C_dtJ) * (posteriorQuarticMoment pData τ z) ^ 6 := fun i j ↦
        mul_pow_bound hM1 hC0 (hJ_sq i j) (hderiv_J_bound τ hτ_icc z i j)
      have hsum : |∑ i : Fin d, ∑ j : Fin d, rescaledScoreJacobian pData τ z i j *
          deriv (fun s ↦ rescaledScoreJacobian pData s z i j) τ| ≤
          (d : ℝ) ^ 2 * (C * C_dtJ) * (posteriorQuarticMoment pData τ z) ^ 6 := by
        calc _ ≤ ∑ i : Fin d, |∑ j : Fin d, rescaledScoreJacobian pData τ z i j *
                deriv (fun s ↦ rescaledScoreJacobian pData s z i j) τ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, ∑ j : Fin d, |rescaledScoreJacobian pData τ z i j *
                deriv (fun s ↦ rescaledScoreJacobian pData s z i j) τ| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (C * C_dtJ) * (posteriorQuarticMoment pData τ z) ^ 6 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = (d : ℝ) ^ 2 * (C * C_dtJ) * (posteriorQuarticMoment pData τ z) ^ 6 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    have hfac : deriv (fun s ↦ rescaledDensity pData s z) τ *
          ‖rescaledScoreJacobian pData τ z‖ ^ 2 +
        rescaledDensity pData τ z * deriv (fun s ↦ ‖rescaledScoreJacobian pData s z‖ ^ 2) τ =
        rescaledDensity pData τ z *
          (deriv (fun s ↦ rescaledDensity pData s z) τ / rescaledDensity pData τ z *
            ‖rescaledScoreJacobian pData τ z‖ ^ 2 +
          deriv (fun s ↦ ‖rescaledScoreJacobian pData s z‖ ^ 2) τ) := by
      field_simp [hq_pos.ne']
    have hMz : rescaledDensity pData τ z * (posteriorQuarticMoment pData τ z) ^ 6 ≤
        M₀ * convGaussPDF pData (2 * rescaledVariance b) z := by
      simpa [posteriorQuarticMoment_def] using hM₀ τ hτ_icc z
    rw [hfac, Real.norm_eq_abs, abs_mul, abs_of_pos hq_pos]
    have hsum12 := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hM_le := mul_le_mul_of_nonneg_right
      (le_max_right (C ^ 2 * M₀) ((C ^ 3 + 2 * (d : ℝ) ^ 2 * C * C_dtJ) * M₀)) (hconv_nn z)
    nlinarith [mul_le_mul_of_nonneg_left hsum12 hq_pos.le,
      mul_le_mul_of_nonneg_left hMz (by positivity : 0 ≤ C ^ 3 + 2 * (d : ℝ) ^ 2 * C * C_dtJ)]
  have hleib := hasDerivAt_integral_rescaledDensity_mul pData ha hat htb
    hΦ_meas hΦ'_meas hΦ_diff hΦ_bdd hΦ'_bdd
  -- Integration by parts on `u j z = ∑ i, q_t(z) * J_{ij}(z) * (a_i(z) + b_i(z))`.
  let q := rescaledDensity pData t
  let s := rescaledScore pData t
  let J := fun i j z ↦ rescaledScoreJacobian pData t z i j
  let aV := vecLaplacian (rescaledScore pData t)
  let bV := gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2)
  let u : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j z ↦
    ∑ i : Fin d, q z * J i j z * (aV z i + bV z i)
  have ht_icc : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hq_diff : Differentiable ℝ q := (contDiff_rescaledDensity pData ht).differentiable (by simp)
  have hs_diff : ∀ i : Fin d, Differentiable ℝ (fun w ↦ s w i) := fun i ↦
    (contDiff_rescaledScore_coord pData ht i).differentiable (by simp)
  have hJ_diff : ∀ i j : Fin d, Differentiable ℝ (J i j) := fun i j ↦ by
    dsimp [J]; simp_rw [rescaledScoreJacobian_apply]
    exact (contDiff_coordDeriv_of_contDiff
      (contDiff_rescaledScore_coord pData ht i) j).differentiable (by simp)
  have haV_diff : ∀ i : Fin d, Differentiable ℝ (fun w ↦ aV w i) := fun i ↦ by
    simp_rw [aV, vecLaplacian_apply, scalarLaplacian_def]
    exact Differentiable.fun_sum fun k _ ↦ (contDiff_coordDeriv_of_contDiff
      (contDiff_coordDeriv_of_contDiff
        (contDiff_rescaledScore_coord pData ht i) k) k).differentiable (by simp)
  have hbV_diff : ∀ i : Fin d, Differentiable ℝ (fun w ↦ bV w i) := fun i ↦ by
    have heq : (fun w ↦ bV w i) = coordDeriv i (fun y ↦ ‖s y‖ ^ 2) := funext fun w ↦ by
      dsimp [bV]
      rw [gradient_norm_rescaledScore_sq pData ht w, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_apply_eq, coordDeriv_norm_rescaledScore_sq pData ht i w]
    have hnsq : ContDiff ℝ ∞ (fun y ↦ ‖s y‖ ^ 2) := by
      rw [show (fun y ↦ ‖s y‖ ^ 2) = fun y ↦ ∑ m : Fin d, (s y m) ^ 2 from
        funext fun y ↦ norm_sq_eq_sum_sq _]
      exact ContDiff.sum fun m _ ↦ (contDiff_rescaledScore_coord pData ht m).pow 2
    rw [heq]
    exact (contDiff_coordDeriv_of_contDiff hnsq i).differentiable (by simp)
  have hu_diff : ∀ j : Fin d, Differentiable ℝ (u j) := fun j ↦
    Differentiable.fun_sum fun i _ ↦
      ((hq_diff.mul (hJ_diff i j)).mul ((haV_diff i).add (hbV_diff i)))
  have hcd_bV : ∀ i j w, coordDeriv j (fun y ↦ bV y i) w =
      coordDeriv j (coordDeriv i (fun y ↦ ‖s y‖ ^ 2)) w := fun i j w ↦ by
    have heq : (fun y ↦ bV y i) = coordDeriv i (fun y ↦ ‖s y‖ ^ 2) := funext fun y ↦ by
      dsimp [bV]
      rw [gradient_norm_rescaledScore_sq pData ht y, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_apply_eq, coordDeriv_norm_rescaledScore_sq pData ht i y]
    rw [heq]
  have hcd_u_eq : ∀ j z, coordDeriv j (u j) z = ∑ i : Fin d,
      (q z * s z j * J i j z * (aV z i + bV z i) +
       q z * coordDeriv j (fun w ↦ J i j w) z * (aV z i + bV z i) +
       q z * J i j z * (coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z)) :=
      fun j z ↦ by
    have hcd_sum : coordDeriv j (u j) z = ∑ i : Fin d,
        coordDeriv j (fun w ↦ q w * J i j w * (aV w i + bV w i)) z := by
      have hfd_sum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (((hq_diff z).fun_mul (hJ_diff i j z)).fun_mul
          ((haV_diff i z).fun_add (hbV_diff i z))).hasFDerivAt
      rw [coordDeriv_def, hfd_sum.fderiv, sum_apply]
      simp only [← coordDeriv_def]
    rw [hcd_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcd_ab : coordDeriv j (fun w ↦ aV w i + bV w i) z =
        coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z := by
      rw [coordDeriv_def,
        ((haV_diff i z).hasFDerivAt.fun_add (hbV_diff i z).hasFDerivAt).fderiv,
        add_apply, ← coordDeriv_def, ← coordDeriv_def]
    rw [coordDeriv_mul j ((hq_diff z).fun_mul (hJ_diff i j z))
        ((haV_diff i z).fun_add (hbV_diff i z)),
      coordDeriv_mul j (hq_diff z) (hJ_diff i j z), coordDeriv_rescaledDensity pData ht j z,
      hcd_ab]
    change (q z * s z j * J i j z + q z * coordDeriv j (fun w ↦ J i j w) z) *
        (aV z i + bV z i) +
      q z * J i j z * (coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z) = _
    ring
  have hs_e : ∀ z m, |s z m| ≤ C * (posteriorQuarticMoment pData t z) ^ 1 := fun z m ↦ by
    rw [pow_one]
    exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (s z) m :
      |s z m| ≤ ‖s z‖).trans (hC t ht_icc z).1
  have hJ_e : ∀ z a' b', |J a' b' z| ≤ C * (posteriorQuarticMoment pData t z) ^ 2 :=
      fun z a' b' ↦ by
    have hsq : |J a' b' z| ^ 2 ≤ ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
      dsimp only [J]
      rw [frob_norm_sq_eq_sum_sq, sq_abs]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b')).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ a'))
    have hle : |J a' b' z| ≤ ‖rescaledScoreJacobian pData t z‖ := by
      nlinarith [abs_nonneg (J a' b' z), norm_nonneg (rescaledScoreJacobian pData t z)]
    exact hle.trans (hC t ht_icc z).2.1
  have ha_e : ∀ z i, |aV z i| ≤ C * (posteriorQuarticMoment pData t z) ^ 3 := fun z i ↦
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (aV z) i : |aV z i| ≤ ‖aV z‖).trans
      (hC t ht_icc z).2.2.2.2.1
  have hb_e : ∀ z i, |bV z i| ≤ C * (posteriorQuarticMoment pData t z) ^ 3 := fun z i ↦
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (bV z) i : |bV z i| ≤ ‖bV z‖).trans
      (hC t ht_icc z).2.2.2.2.2.1
  have hu_int : ∀ j : Fin d, Integrable (u j) volume := fun j ↦ by
    refine integrable_volume_of_density_mul_quartic_bound pData ht
      (hu_diff j).continuous.aestronglyMeasurable
      (C := (d : ℝ) * (C * (C + C))) (k := 5) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hM1 := one_le_posteriorQuarticMoment pData ht z
    have hterm : ∀ i : Fin d, |J i j z * (aV z i + bV z i)| ≤
        (C * (C + C)) * (posteriorQuarticMoment pData t z) ^ 5 := fun i ↦
      mul_pow_bound hM1 hC0 (hJ_e z i j)
        (add_pow_bound hM1 hC0 hC0 (ha_e z i) (hb_e z i))
    have hsum : |∑ i : Fin d, J i j z * (aV z i + bV z i)| ≤
        (d : ℝ) * (C * (C + C)) * (posteriorQuarticMoment pData t z) ^ 5 := by
      calc _ ≤ ∑ i : Fin d, |J i j z * (aV z i + bV z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (C * (C + C)) * (posteriorQuarticMoment pData t z) ^ 5 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hu_fac : u j z = q z * ∑ i : Fin d, J i j z * (aV z i + bV z i) := by
      simp only [u, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hu_fac, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left hsum hq0]
  have hdu_int : ∀ j : Fin d, Integrable (coordDeriv j (u j)) volume := fun j ↦ by
    have hcont : Continuous (coordDeriv j (u j)) := by
      have heq : coordDeriv j (u j) = fun z ↦
          ∑ i : Fin d, (q z * s z j * J i j z * (aV z i + bV z i) +
            q z * coordDeriv j (fun w ↦ J i j w) z * (aV z i + bV z i) +
            q z * J i j z * (coordDeriv j (fun w ↦ aV w i) z +
              coordDeriv j (fun w ↦ bV w i) z)) := funext (hcd_u_eq j)
      rw [heq]
      refine continuous_finset_sum_local Finset.univ fun i _ ↦ ?_
      have hc_ab : Continuous (fun w ↦ aV w i + bV w i) :=
        ((haV_diff i).continuous.add (hbV_diff i).continuous)
      have hc_J : Continuous (J i j) := (hJ_diff i j).continuous
      have hc_dJ : Continuous (coordDeriv j (fun w ↦ J i j w)) := by
        dsimp [J]; simp_rw [rescaledScoreJacobian_apply]
        exact (contDiff_coordDeriv_of_contDiff (contDiff_coordDeriv_of_contDiff
          (contDiff_rescaledScore_coord pData ht i) j) j).continuous
      have hc_da : Continuous (coordDeriv j (fun w ↦ aV w i)) := by
        have heq_a : (fun w ↦ aV w i) = fun w ↦
            ∑ k : Fin d, coordDeriv k (coordDeriv k (fun y ↦ s y i)) w := funext fun w ↦ by
          dsimp [aV]; rw [vecLaplacian_apply, scalarLaplacian_def]
        have hda_eq : coordDeriv j (fun w ↦ aV w i) = fun z ↦ ∑ k : Fin d,
            coordDeriv j (coordDeriv k (coordDeriv k (fun y ↦ s y i))) z := funext fun z ↦ by
          have h := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
            ((contDiff_coordDeriv_of_contDiff (contDiff_coordDeriv_of_contDiff
              (contDiff_rescaledScore_coord pData ht i) k) k).differentiable
                (by simp) z).hasFDerivAt
          rw [heq_a, coordDeriv_def, h.fderiv, sum_apply]
          simp only [← coordDeriv_def, s]
        rw [hda_eq]
        exact continuous_finset_sum_local Finset.univ fun k _ ↦
          continuous_coordDeriv_three_rescaledScore pData ht i k k j
      have hc_db : Continuous (coordDeriv j (fun w ↦ bV w i)) := by
        rw [show coordDeriv j (fun w ↦ bV w i) = fun z ↦
            coordDeriv j (coordDeriv i (fun y ↦ ‖s y‖ ^ 2)) z from funext (hcd_bV i j)]
        exact continuous_coordDeriv_norm_sq pData ht i j
      exact (((hq_diff.continuous.mul (hs_diff j).continuous).mul hc_J).mul hc_ab).add
        ((hq_diff.continuous.mul hc_dJ).mul hc_ab) |>.add
        ((hq_diff.continuous.mul hc_J).mul (hc_da.add hc_db))
    let Cdu : ℝ := (d : ℝ) * (C ^ 2 * (C + C) + C * (C + C) + C * Real.exp (-2 * t) * C_dtJ)
    refine integrable_volume_of_density_mul_quartic_bound pData ht hcont.aestronglyMeasurable
      (C := Cdu) (k := 6) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hM1 := one_le_posteriorQuarticMoment pData ht z
    have hterm : ∀ i : Fin d,
        |s z j * J i j z * (aV z i + bV z i) +
          coordDeriv j (fun w ↦ J i j w) z * (aV z i + bV z i) +
          J i j z * (coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z)| ≤
        (C ^ 2 * (C + C) + C * (C + C) + C * Real.exp (-2 * t) * C_dtJ) *
          (posteriorQuarticMoment pData t z) ^ 6 := fun i ↦ by
      have ht1 := mul_pow_bound hM1 (by positivity)
        (mul_pow_bound hM1 hC0 (hs_e z j) (hJ_e z i j))
        (add_pow_bound hM1 hC0 hC0 (ha_e z i) (hb_e z i))
      have hdJ : |coordDeriv j (fun w ↦ J i j w) z| ≤ C * (posteriorQuarticMoment pData t z) ^ 3 :=
          by
        dsimp [J]; simp_rw [rescaledScoreJacobian_apply]
        exact (hC t ht_icc z).2.2.1 i j j
      have ht2 := mul_pow_bound hM1 hC0 hdJ
        (add_pow_bound hM1 hC0 hC0 (ha_e z i) (hb_e z i))
      have hdab_eq : coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z =
          Real.exp (-2 * t) * deriv (fun τ ↦ rescaledScoreJacobian pData τ z i j) t := by
        have hda : coordDeriv j (fun w ↦ aV w i) z = ∑ k : Fin d,
            coordDeriv j (coordDeriv k (coordDeriv k (fun y ↦ s y i))) z := by
          have heq_a : (fun w ↦ aV w i) = fun w ↦
              ∑ k : Fin d, coordDeriv k (coordDeriv k (fun y ↦ s y i)) w := funext fun w ↦ by
            dsimp [aV]; rw [vecLaplacian_apply, scalarLaplacian_def]
          rw [heq_a, coordDeriv_def, (HasFDerivAt.fun_sum fun k _ ↦
            ((contDiff_coordDeriv_of_contDiff (contDiff_coordDeriv_of_contDiff
              (contDiff_rescaledScore_coord pData ht i) k) k).differentiable
                (by simp) z).hasFDerivAt).fderiv, sum_apply]
          simp only [← coordDeriv_def, s]
        rw [hda, hcd_bV i j z, deriv_rescaledScoreJacobian_eq pData ht z i j, ← mul_assoc,
          ← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul]
      have hdab : |coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z| ≤
          (Real.exp (-2 * t) * C_dtJ) * (posteriorQuarticMoment pData t z) ^ 4 := by
        rw [hdab_eq, abs_mul, abs_of_pos (Real.exp_pos (-2 * t))]
        exact (mul_le_mul_of_nonneg_left (hderiv_J_bound t ht_icc z i j)
          (Real.exp_pos (-2 * t)).le).trans_eq (by ring)
      have ht3 := mul_pow_bound hM1 hC0 (hJ_e z i j) hdab
      have hs12 := add_pow_bound hM1 (by positivity) (by positivity) ht1 ht2
      have hs123 := add_pow_bound hM1 (by positivity) (by positivity) hs12 ht3
      have hmax6 : max (max ((1 + 2) + max 3 3) (3 + max 3 3)) (2 + 4) = 6 := by norm_num
      rw [hmax6] at hs123
      refine hs123.trans_eq ?_
      ring
    have hfac : coordDeriv j (u j) z = q z * ∑ i : Fin d,
        (s z j * J i j z * (aV z i + bV z i) +
          coordDeriv j (fun w ↦ J i j w) z * (aV z i + bV z i) +
          J i j z * (coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z)) := by
      rw [hcd_u_eq j z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    have habs : |∑ i : Fin d, (s z j * J i j z * (aV z i + bV z i) +
        coordDeriv j (fun w ↦ J i j w) z * (aV z i + bV z i) +
        J i j z * (coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z))| ≤
        Cdu * (posteriorQuarticMoment pData t z) ^ 6 := by
      calc _ ≤ ∑ i : Fin d, |s z j * J i j z * (aV z i + bV z i) +
              coordDeriv j (fun w ↦ J i j w) z * (aV z i + bV z i) +
              J i j z * (coordDeriv j (fun w ↦ aV w i) z +
                coordDeriv j (fun w ↦ bV w i) z)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (C ^ 2 * (C + C) + C * (C + C) +
              C * Real.exp (-2 * t) * C_dtJ) * (posteriorQuarticMoment pData t z) ^ 6 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = Cdu * (posteriorQuarticMoment pData t z) ^ 6 := by
            simp only [Cdu, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    linarith [mul_le_mul_of_nonneg_left habs hq0]
  -- Pointwise identity connecting `deriv ‖∇ s_r‖_F^2` to `∑ j, coordDeriv j (u j)`.
  have hpt_id : ∀ z,
      deriv (fun τ ↦ rescaledDensity pData τ z) t * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
        q z * deriv (fun τ ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) t =
      Real.exp (2 * t) *
        (scalarLaplacian q z * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
          2 * ∑ j : Fin d, coordDeriv j (u j) z -
          2 * (q z * ‖aV z‖ ^ 2) - 3 * (q z * ⟪aV z, bV z⟫) - (q z * ‖bV z‖ ^ 2)) := by
    intro z
    have hsum_j_ab : (∑ j : Fin d, ∑ i : Fin d, q z * s z j * J i j z * (aV z i + bV z i)) =
        2⁻¹ * (q z * ⟪aV z, bV z⟫ + q z * ‖bV z‖ ^ 2) := by
      have hcomm : (∑ j : Fin d, ∑ i : Fin d, q z * s z j * J i j z * (aV z i + bV z i)) =
          ∑ i : Fin d, q z * (∑ j : Fin d, J i j z * s z j) * (aV z i + bV z i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hb_eq : ∀ i : Fin d, (∑ j : Fin d, J i j z * s z j) = 2⁻¹ * bV z i := fun i ↦ by
        dsimp [bV, J, s]
        rw [gradient_norm_rescaledScore_sq pData ht z, PiLp.smul_apply, smul_eq_mul,
          toEuclideanLin_apply_eq]
        ring
      simp_rw [hcomm, hb_eq]
      have hinner : ⟪aV z, bV z⟫ = ∑ i : Fin d, aV z i * bV z i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [hinner, norm_sq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_a : (∑ j : Fin d, ∑ i : Fin d,
        q z * coordDeriv j (fun w ↦ J i j w) z * (aV z i + bV z i)) =
        q z * ‖aV z‖ ^ 2 + q z * ⟪aV z, bV z⟫ := by
      rw [Finset.sum_comm]
      have hda_eq : ∀ i : Fin d, (∑ j : Fin d, coordDeriv j (fun w ↦ J i j w) z) = aV z i :=
          fun i ↦ by
        simp_rw [J, rescaledScoreJacobian_apply, aV, vecLaplacian_apply, scalarLaplacian_def]
      have hterm : ∀ i : Fin d, (∑ j : Fin d,
          q z * coordDeriv j (fun w ↦ J i j w) z * (aV z i + bV z i)) =
          q z * aV z i * (aV z i + bV z i) := fun i ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hda_eq i]
      simp_rw [hterm]
      have hinner : ⟪aV z, bV z⟫ = ∑ i : Fin d, aV z i * bV z i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [hinner, norm_sq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_dt : (∑ j : Fin d, ∑ i : Fin d,
        q z * J i j z * (coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z)) =
        2⁻¹ * Real.exp (-2 * t) *
          (q z * deriv (fun τ ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) t) := by
      have hpt : ∀ j i : Fin d,
          coordDeriv j (fun w ↦ aV w i) z + coordDeriv j (fun w ↦ bV w i) z =
          Real.exp (-2 * t) * deriv (fun τ ↦ rescaledScoreJacobian pData τ z i j) t :=
          fun j i ↦ by
        have hda : coordDeriv j (fun w ↦ aV w i) z = ∑ k : Fin d,
            coordDeriv j (coordDeriv k (coordDeriv k (fun y ↦ s y i))) z := by
          have heq_a : (fun w ↦ aV w i) = fun w ↦
              ∑ k : Fin d, coordDeriv k (coordDeriv k (fun y ↦ s y i)) w := funext fun w ↦ by
            dsimp [aV]; rw [vecLaplacian_apply, scalarLaplacian_def]
          rw [heq_a, coordDeriv_def, (HasFDerivAt.fun_sum fun k _ ↦
            ((contDiff_coordDeriv_of_contDiff (contDiff_coordDeriv_of_contDiff
              (contDiff_rescaledScore_coord pData ht i) k) k).differentiable
                (by simp) z).hasFDerivAt).fderiv, sum_apply]
          simp only [← coordDeriv_def, s]
        rw [hda, hcd_bV i j z, deriv_rescaledScoreJacobian_eq pData ht z i j, ← mul_assoc,
          ← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul]
      simp_rw [hpt]
      rw [Finset.sum_comm, hderiv_Φ_eq t ⟨hat, htb⟩ z, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [J]; ring
    have hdiv_u : (∑ j : Fin d, coordDeriv j (u j) z) =
        2⁻¹ * (q z * ⟪aV z, bV z⟫ + q z * ‖bV z‖ ^ 2) +
        (q z * ‖aV z‖ ^ 2 + q z * ⟪aV z, bV z⟫) +
        2⁻¹ * Real.exp (-2 * t) *
          (q z * deriv (fun τ ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) t) := by
      simp_rw [hcd_u_eq, Finset.sum_add_distrib]
      rw [hsum_j_ab, hsum_a, hsum_dt]
    have hdt_q := deriv_rescaledDensity_eq_exp_mul_scalarLaplacian pData ht z
    have hexp_prod : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
      rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
    rw [hdt_q, hdiv_u]
    calc Real.exp (2 * t) * scalarLaplacian q z * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
          q z * deriv (fun τ ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) t
        = Real.exp (2 * t) * scalarLaplacian q z * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
            (Real.exp (2 * t) * Real.exp (-2 * t)) *
              (q z * deriv (fun τ ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) t) := by
          rw [hexp_prod, one_mul]
      _ = _ := by ring
  -- Integrate the pointwise identity and drop the zero-integral divergence term.
  have hT0_int : Integrable
      (fun z ↦ scalarLaplacian q z * ‖rescaledScoreJacobian pData t z‖ ^ 2) volume :=
    integrable_scalarLaplacian_rescaledDensity_mul_jacobian_sq pData ht
  have hsum_du_int : Integrable (fun z ↦ ∑ j : Fin d, coordDeriv j (u j) z) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦ hdu_int j
  have ha_marg : Integrable (fun z ↦ ‖aV z‖ ^ 2) (rescaledMarginal pData t) :=
    (integrable_rescaledScoreMaterialDeriv_terms pData ht).1
  have hab_marg : Integrable (fun z ↦ ⟪aV z, bV z⟫) (rescaledMarginal pData t) :=
    integrable_vecLaplacian_inner_grad_norm_sq pData ht
  have hb_marg : Integrable (fun z ↦ ‖bV z‖ ^ 2) (rescaledMarginal pData t) := by
    have h4 := integrable_norm_rescaledScore_rpow_mul_gradient_norm_sq pData (m := 4)
      (by norm_num) ht
    exact h4.congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [sub_self, Real.rpow_zero, one_mul])
  have to_vol_int : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable f (rescaledMarginal pData t) → Integrable (fun z ↦ q z * f z) volume :=
    fun f hf ↦ by
      have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (q z)) :=
        ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
      rw [rescaledMarginal_eq_withDensity pData ht,
        integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hf
      exact hf.congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z), smul_eq_mul])
  have ha_vol : Integrable (fun z ↦ q z * ‖aV z‖ ^ 2) volume := to_vol_int _ ha_marg
  have hab_vol : Integrable (fun z ↦ q z * ⟪aV z, bV z⟫) volume := to_vol_int _ hab_marg
  have hb_vol : Integrable (fun z ↦ q z * ‖bV z‖ ^ 2) volume := to_vol_int _ hb_marg
  have hsum_du_zero : (∫ z, ∑ j : Fin d, coordDeriv j (u j) z) = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ hdu_int j]
    exact Finset.sum_eq_zero fun j _ ↦ integral_coordDeriv_eq_zero j (hu_diff j) (hu_int j)
      (hdu_int j)
  refine hleib.congr_deriv ?_
  rw [show (fun z ↦ deriv (fun τ ↦ rescaledDensity pData τ z) t *
        ‖rescaledScoreJacobian pData t z‖ ^ 2 +
        rescaledDensity pData t z * deriv (fun τ ↦ ‖rescaledScoreJacobian pData τ z‖ ^ 2) t) =
      fun z ↦ Real.exp (2 * t) *
        (scalarLaplacian q z * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
          2 * ∑ j : Fin d, coordDeriv j (u j) z -
          2 * (q z * ‖aV z‖ ^ 2) - 3 * (q z * ⟪aV z, bV z⟫) - (q z * ‖bV z‖ ^ 2)) from
      funext hpt_id]
  have h2sum_int : Integrable (fun z ↦ 2 * ∑ j : Fin d, coordDeriv j (u j) z) volume :=
    hsum_du_int.const_mul 2
  have ha2_int : Integrable (fun z ↦ 2 * (q z * ‖aV z‖ ^ 2)) volume := ha_vol.const_mul 2
  have hab3_int : Integrable (fun z ↦ 3 * (q z * ⟪aV z, bV z⟫)) volume := hab_vol.const_mul 3
  have hpart1 : Integrable (fun z ↦
      scalarLaplacian q z * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
        2 * ∑ j : Fin d, coordDeriv j (u j) z) volume := hT0_int.add h2sum_int
  have hpart2 : Integrable (fun z ↦
      scalarLaplacian q z * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
        2 * ∑ j : Fin d, coordDeriv j (u j) z - 2 * (q z * ‖aV z‖ ^ 2)) volume :=
    hpart1.sub ha2_int
  have hpart3 : Integrable (fun z ↦
      scalarLaplacian q z * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
        2 * ∑ j : Fin d, coordDeriv j (u j) z - 2 * (q z * ‖aV z‖ ^ 2) -
        3 * (q z * ⟪aV z, bV z⟫)) volume := hpart2.sub hab3_int
  rw [integral_const_mul, integral_sub hpart3 hb_vol, integral_sub hpart2 hab3_int,
    integral_sub hpart1 ha2_int, integral_add hT0_int h2sum_int, integral_const_mul,
    hsum_du_zero, mul_zero, add_zero, integral_const_mul, integral_const_mul,
    ← integral_rescaledMarginal_eq pData ht (fun z ↦ ‖aV z‖ ^ 2),
    ← integral_rescaledMarginal_eq pData ht (fun z ↦ ⟪aV z, bV z⟫),
    ← integral_rescaledMarginal_eq pData ht (fun z ↦ ‖bV z‖ ^ 2)]

end Papers.arxiv_2508_16306
