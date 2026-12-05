module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On a necessary condition
   of convergence of spectral expansions corresponding to the Dirac operators",
   arXiv:2506.17102, https://arxiv.org/abs/2506.17102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2506_17102.FundamentalMatrix

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Counterexamples to the Unweighted $W_1^1[0, \pi]$ Bounds in `(3)` and `(3*)`

This module provides explicit, machine-checked counterexamples showing that the unweighted
$W_1^1[0, \pi]$ remainder bounds asserted in equations `(3)` and `(3*)` of
`arXiv:2506.17102v1` (lines 213–238 of `Makin_arXiv-25.tex`) cannot hold in general for
arbitrary $P, Q \in L_1(0, \pi)$:

* For $P \equiv 0$ (`errataPotP`) and the continuous lacunary series
  $Q(t) = \sum_{k=0}^\infty 2^{-(k+1)} e^{-2i \cdot 4^{k+1} t}$ (`errataPotQ`), any solution
  matrix of the asymptotic form `(2)` on $\Omega_+$ (`omegaPlus`) with $o(1)$ remainders satisfies
  $\sup_{\lambda \in \Omega_+} \|b_{+, 21}(\cdot, \lambda)\|_{W_1^1[0, \pi]} = \infty$
  (`errata_unweighted_w11_bound_false`, `errata_unweighted_w11_bound_false_fundMat`).
* Swapping $(Q, P)$ on $\Omega_-$ (`omegaMinus`) gives the analogous disproof for $Y_-$
  (`errata_unweighted_w11_bound_false_omegaMinus`), and conjugating to `(star ∘ Q, star ∘ P)`
  gives the disproof of `(3*)` for both $Z_-$ on $\Omega_+$ and $Z_+$ on $\Omega_-$
  (`errata_unweighted_w11_adjoint_bound_false`).
* By contrast, `exists_errata_fundMats` and `DiracAsymptoticFundMat.rem_weighted_w11Norm_lt`
  confirm that $Y_\pm$ and $Z_\mp$ genuinely exist for these $L_1(0, \pi)$ potentials and satisfy
  the sharp weighted bound with $(1 + |\lambda|)^{-1}$ in front of $\|b'\|_{L_1}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2506_17102

/-! ### Counterexample potentials $P, Q \in C(\mathbb{R}) \subset L_1(0, \pi)$ -/

/-- Zero potential $P(t) = 0$ used in the counterexample to `(3)` and `(3*)`. -/
@[expose] def errataPotP : ℝ → ℂ := fun _ ↦ 0

/-- Unapplied definitional equality for `errataPotP`. -/
theorem errataPotP_def : errataPotP = fun _ ↦ 0 := rfl

/-- Pointwise evaluation of `errataPotP`. -/
@[simp] theorem errataPotP_apply (t : ℝ) : errataPotP t = 0 := rfl

/-- Lacunary potential $Q(t) = \sum_{k=0}^{\infty} 2^{-(k+1)} e^{-2i \cdot 4^{k+1} t}$ in
$C(\mathbb{R}) \subset L_1(0, \pi)$. -/
@[expose] def errataPotQ (t : ℝ) : ℂ :=
  ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
    Complex.exp (-2 * Complex.I * ((4 ^ (k + 1) : ℕ) : ℂ) * (t : ℂ))

/-- Unapplied definitional equality for `errataPotQ`. -/
theorem errataPotQ_def :
    errataPotQ = fun t : ℝ ↦ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
      Complex.exp (-2 * Complex.I * ((4 ^ (k + 1) : ℕ) : ℂ) * (t : ℂ)) := rfl

/-- Pointwise evaluation of `errataPotQ`. -/
theorem errataPotQ_apply (t : ℝ) :
    errataPotQ t = ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
      Complex.exp (-2 * Complex.I * ((4 ^ (k + 1) : ℕ) : ℂ) * (t : ℂ)) := rfl

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have h : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_succ']
  rw [h, summable_geometric_two.tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma norm_exp_real_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I r

private lemma norm_half_pow_succ (k : ℕ) :
    ‖((1 / 2 : ℝ) ^ (k + 1) : ℂ)‖ = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_errataPotQTerm (k : ℕ) (t : ℝ) :
    ‖((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
        Complex.exp (-2 * Complex.I * ((4 ^ (k + 1) : ℕ) : ℂ) * (t : ℂ))‖ =
      (1 / 2 : ℝ) ^ (k + 1) := by
  have hexp : -2 * Complex.I * ((4 ^ (k + 1) : ℕ) : ℂ) * (t : ℂ) =
      (((-2 * ((4 ^ (k + 1) : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, hexp, norm_exp_real_mul_I, mul_one, norm_half_pow_succ]

/-- Uniform pointwise bound $|Q(t)| \le 1$ for all $t \in \mathbb{R}$. -/
theorem norm_errataPotQ_le_one (t : ℝ) : ‖errataPotQ t‖ ≤ 1 := by
  rw [errataPotQ_apply]
  have hsum : Summable (fun k : ℕ ↦
      ‖((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
        Complex.exp (-2 * Complex.I * ((4 ^ (k + 1) : ℕ) : ℂ) * (t : ℂ))‖) := by
    simp_rw [norm_errataPotQTerm]; exact summable_half_pow_succ
  calc ‖∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
          Complex.exp (-2 * Complex.I * ((4 ^ (k + 1) : ℕ) : ℂ) * (t : ℂ))‖
    _ ≤ ∑' k : ℕ, ‖((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
          Complex.exp (-2 * Complex.I * ((4 ^ (k + 1) : ℕ) : ℂ) * (t : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsum
    _ = ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := tsum_congr fun k ↦ norm_errataPotQTerm k t
    _ = 1 := tsum_half_pow_succ

/-- Global continuity of the lacunary potential `errataPotQ` on $\mathbb{R}$. -/
theorem continuous_errataPotQ : Continuous errataPotQ := by
  rw [errataPotQ_def]
  exact continuous_tsum (fun k ↦ by fun_prop) summable_half_pow_succ fun k t ↦
    (norm_errataPotQTerm k t).le

/-- Integrability of `errataPotP` on $(0, \pi)$. -/
theorem integrableOn_errataPotP : IntegrableOn errataPotP (Ioo 0 Real.pi) := by
  rw [errataPotP_def]; exact integrableOn_zero

/-- Integrability of `errataPotQ` on $(0, \pi)$. -/
theorem integrableOn_errataPotQ : IntegrableOn errataPotQ (Ioo 0 Real.pi) :=
  continuous_errataPotQ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-! ### Exact ODE and integral formulas for column 0 under `(errataPotP, errataPotQ)` -/

private lemma ae_hasDerivAt_dirac {u : ℝ → ℂ} (hu : AbsolutelyContinuousOnInterval u 0 Real.pi) :
    ∀ᵐ x ∂diracMeasure, HasDerivAt u (deriv u x) x := by
  filter_upwards [ae_restrict_of_ae hu.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
    ae_restrict_mem measurableSet_Ioo] with x hdiff hx
  exact (hdiff (by rw [uIcc_of_le Real.pi_pos.le]; exact Ioo_subset_Icc_self hx)).hasDerivAt

private lemma ac_cexp_const_mul (c : ℂ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) 0 Real.pi :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.contDiffOn.absolutelyContinuousOnInterval

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
    (hasDerivAt_id x).ofReal_comp.const_mul c
  simpa [mul_comm] using h1.cexp

/-- Since $P \equiv 0$, the $(0, 0)$ remainder of any column-0 solution of `(1)` of form `(2)` is
constant on $[0, \pi]$. -/
theorem rem00_eq_const_of_sol {lam : ℂ} (u : Fin 2 → ℝ → ℂ) {r00 : ℝ → ℂ}
    (h00 : ∀ x, u 0 x = (1 + r00 x) * Complex.exp (Complex.I * lam * (x : ℂ)))
    (hr00 : AbsolutelyContinuousOnInterval r00 0 Real.pi)
    (hsol : IsDiracACSolution errataPotP errataPotQ lam u) :
    ∀ x ∈ Icc 0 Real.pi, 1 + r00 x = 1 + r00 0 := by
  have hzero : ∀ᵐ x, x ∈ uIcc 0 Real.pi → HasDerivAt r00 0 x := by
    rw [← ae_restrict_iff' measurableSet_uIcc, uIcc_of_le Real.pi_pos.le,
      ← diracMeasure_eq_restrict_Icc]
    filter_upwards [hsol.2, ae_hasDerivAt_dirac hr00] with x ⟨hx0, _⟩ hdr00
    have hu0_d : HasDerivAt (u 0)
        (deriv r00 x * Complex.exp (Complex.I * lam * (x : ℂ)) +
          (1 + r00 x) * (Complex.I * lam * Complex.exp (Complex.I * lam * (x : ℂ)))) x := by
      rw [show u 0 = fun t ↦ (1 + r00 t) * Complex.exp (Complex.I * lam * (t : ℂ)) from funext h00]
      exact (hdr00.const_add 1).mul (hasDerivAt_cexp_const_mul (Complex.I * lam) x)
    rw [hu0_d.deriv, h00 x, errataPotP_apply, zero_mul, add_zero] at hx0
    have hmul : deriv r00 x * Complex.exp (Complex.I * lam * (x : ℂ)) = 0 := by
      have h' := congrArg (Complex.I * ·) hx0
      have h1 : Complex.I * (-Complex.I *
          (deriv r00 x * Complex.exp (Complex.I * lam * (x : ℂ)) +
            (1 + r00 x) * (Complex.I * lam * Complex.exp (Complex.I * lam * (x : ℂ))))) =
          deriv r00 x * Complex.exp (Complex.I * lam * (x : ℂ)) +
            (1 + r00 x) * (Complex.I * lam * Complex.exp (Complex.I * lam * (x : ℂ))) := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      rw [h1] at h'; linear_combination h'
    exact ((mul_eq_zero.mp hmul).resolve_right (Complex.exp_ne_zero _)) ▸ hdr00
  obtain ⟨C, hC⟩ := hr00.const_of_ae_hasDerivAt_zero hzero
  intro x hx
  rw [hC x (by rwa [uIcc_of_le Real.pi_pos.le]), hC 0 left_mem_uIcc]

/-- Almost-everywhere derivative formula for $b_{21}(\cdot, \lambda)$ on $(0, \pi)$. -/
theorem rem10_ae_deriv_of_sol {lam : ℂ} (u : Fin 2 → ℝ → ℂ) {r00 r10 : ℝ → ℂ}
    (h00 : ∀ x, u 0 x = (1 + r00 x) * Complex.exp (Complex.I * lam * (x : ℂ)))
    (h10 : ∀ x, u 1 x = r10 x * Complex.exp (Complex.I * lam * (x : ℂ)))
    (hr00 : AbsolutelyContinuousOnInterval r00 0 Real.pi)
    (hr10 : AbsolutelyContinuousOnInterval r10 0 Real.pi)
    (hsol : IsDiracACSolution errataPotP errataPotQ lam u) :
    ∀ᵐ x ∂diracMeasure,
      HasDerivAt r10 (-2 * Complex.I * lam * r10 x +
        Complex.I * (1 + r00 0) * errataPotQ x) x := by
  have hconst := rem00_eq_const_of_sol u h00 hr00 hsol
  filter_upwards [hsol.2, ae_hasDerivAt_dirac hr10,
    ae_restrict_mem measurableSet_Ioo] with x ⟨_, hx1⟩ hdr10 hx_mem
  have hu1_d : HasDerivAt (u 1)
      (deriv r10 x * Complex.exp (Complex.I * lam * (x : ℂ)) +
        r10 x * (Complex.I * lam * Complex.exp (Complex.I * lam * (x : ℂ)))) x := by
    rw [show u 1 = fun t ↦ r10 t * Complex.exp (Complex.I * lam * (t : ℂ)) from funext h10]
    exact hdr10.mul (hasDerivAt_cexp_const_mul (Complex.I * lam) x)
  rw [hu1_d.deriv, h00 x, h10 x, hconst x (Ioo_subset_Icc_self hx_mem)] at hx1
  have hmul : (deriv r10 x -
      (-2 * Complex.I * lam * r10 x + Complex.I * (1 + r00 0) * errataPotQ x)) *
      Complex.exp (Complex.I * lam * (x : ℂ)) = 0 := by
    have h' := congrArg ((-Complex.I) * ·) hx1
    have h1 : -Complex.I * (Complex.I *
          (deriv r10 x * Complex.exp (Complex.I * lam * (x : ℂ)) +
            r10 x * (Complex.I * lam * Complex.exp (Complex.I * lam * (x : ℂ)))) +
          errataPotQ x * ((1 + r00 0) * Complex.exp (Complex.I * lam * (x : ℂ)))) =
        deriv r10 x * Complex.exp (Complex.I * lam * (x : ℂ)) +
          r10 x * (Complex.I * lam * Complex.exp (Complex.I * lam * (x : ℂ))) -
          Complex.I * errataPotQ x * ((1 + r00 0) * Complex.exp (Complex.I * lam * (x : ℂ))) := by
      rw [mul_add, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]; ring
    rw [h1] at h'; linear_combination h'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (Complex.exp_ne_zero _))) ▸ hdr10

/-- Integrating-factor representation for $e^{2i\lambda x} b_{21}(x, \lambda)$ on $[0, \pi]$. -/
theorem exp_mul_rem10_eq_integral_of_sol {lam : ℂ} (u : Fin 2 → ℝ → ℂ) {r00 r10 : ℝ → ℂ}
    (h00 : ∀ x, u 0 x = (1 + r00 x) * Complex.exp (Complex.I * lam * (x : ℂ)))
    (h10 : ∀ x, u 1 x = r10 x * Complex.exp (Complex.I * lam * (x : ℂ)))
    (hr00 : AbsolutelyContinuousOnInterval r00 0 Real.pi)
    (hr10 : AbsolutelyContinuousOnInterval r10 0 Real.pi)
    (hsol : IsDiracACSolution errataPotP errataPotQ lam u) :
    ∀ x ∈ Icc 0 Real.pi,
      Complex.exp (2 * Complex.I * lam * (x : ℂ)) * r10 x =
        r10 0 + Complex.I * (1 + r00 0) *
          ∫ t in (0 : ℝ)..x, errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ)) := by
  have hd := rem10_ae_deriv_of_sol u h00 h10 hr00 hr10 hsol
  let E : ℝ → ℂ := fun t ↦ Complex.exp (2 * Complex.I * lam * (t : ℂ))
  have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ E t * r10 t) 0 Real.pi :=
    (ac_cexp_const_mul (2 * Complex.I * lam)).smul hr10
  have hprod_d : ∀ᵐ t ∂volume.restrict (Ioc 0 Real.pi),
      HasDerivAt (fun s ↦ E s * r10 s)
        (Complex.I * (1 + r00 0) * (errataPotQ t * E t)) t := by
    rw [← diracMeasure_eq_restrict_Ioc]
    filter_upwards [hd] with t hdt
    refine ((hasDerivAt_cexp_const_mul (2 * Complex.I * lam) t).mul hdt).congr_deriv ?_
    ring
  intro x hx
  have hsub : uIcc 0 x ⊆ uIcc 0 Real.pi := by
    rw [uIcc_of_le hx.1, uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_right hx.2
  have hsub_ioc : uIoc 0 x ⊆ Ioc 0 Real.pi := by
    rw [uIoc_of_le hx.1]; exact Ioc_subset_Ioc_right hx.2
  have hftc := (hprod_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt
    (ae_restrict_iff' measurableSet_uIoc |>.mp
      (ae_restrict_of_ae_restrict_of_subset hsub_ioc hprod_d))
  rw [intervalIntegral.integral_const_mul] at hftc
  have hE0 : E 0 = 1 := by simp [E]
  change E x * r10 x = _
  linear_combination -hftc + r10 0 * hE0

/-- Exact Volterra representation for $b_{21}(x, \lambda)$ on $[0, \pi]$. -/
theorem rem10_integral_formula_of_sol {lam : ℂ} (u : Fin 2 → ℝ → ℂ) {r00 r10 : ℝ → ℂ}
    (h00 : ∀ x, u 0 x = (1 + r00 x) * Complex.exp (Complex.I * lam * (x : ℂ)))
    (h10 : ∀ x, u 1 x = r10 x * Complex.exp (Complex.I * lam * (x : ℂ)))
    (hr00 : AbsolutelyContinuousOnInterval r00 0 Real.pi)
    (hr10 : AbsolutelyContinuousOnInterval r10 0 Real.pi)
    (hsol : IsDiracACSolution errataPotP errataPotQ lam u) :
    ∀ x ∈ Icc 0 Real.pi,
      r10 x = r10 0 * Complex.exp (-2 * Complex.I * lam * (x : ℂ)) +
        Complex.I * (1 + r00 0) * ∫ t in (0 : ℝ)..x,
          errataPotQ t * Complex.exp (-2 * Complex.I * lam * ((x - t : ℝ) : ℂ)) := by
  intro x hx
  have h := congrArg (fun z ↦ Complex.exp (-2 * Complex.I * lam * (x : ℂ)) * z)
    (exp_mul_rem10_eq_integral_of_sol u h00 h10 hr00 hr10 hsol x hx)
  have hexp1 : Complex.exp (-2 * Complex.I * lam * (x : ℂ)) *
      (Complex.exp (2 * Complex.I * lam * (x : ℂ)) * r10 x) = r10 x := by
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  have hint : Complex.exp (-2 * Complex.I * lam * (x : ℂ)) *
      ∫ t in (0 : ℝ)..x, errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ)) =
      ∫ t in (0 : ℝ)..x, errataPotQ t * Complex.exp (-2 * Complex.I * lam * ((x - t : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    calc Complex.exp (-2 * Complex.I * lam * (x : ℂ)) *
          (errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ)))
      _ = errataPotQ t * (Complex.exp (-2 * Complex.I * lam * (x : ℂ)) *
          Complex.exp (2 * Complex.I * lam * (t : ℂ))) := by ring
      _ = errataPotQ t * Complex.exp (-2 * Complex.I * lam * ((x - t : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hexp1] at h
  rw [h, ← hint]
  ring

/-! ### Resonant frequency estimate at $\lambda_m = 4^{m+1}$ and affine pairing bound -/

private lemma affine_pairing_norm_integral_ge (A B : ℂ) :
    (2 * Real.pi ^ 2 / 9) * ‖A‖ ≤ ∫ x in (0 : ℝ)..Real.pi, ‖A * (x : ℂ) + B‖ := by
  let f : ℝ → ℝ := fun x ↦ ‖A * (x : ℂ) + B‖
  have hf_cont : Continuous f := by fun_prop
  have hpair : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 3),
      (2 * Real.pi / 3) * ‖A‖ ≤ f x + f (x + 2 * Real.pi / 3) := by
    intro x _
    have hdiff : A * ((2 * Real.pi / 3 : ℝ) : ℂ) =
        (A * ((x + 2 * Real.pi / 3 : ℝ) : ℂ) + B) - (A * (x : ℂ) + B) := by
      push_cast; ring
    have hnorm : ‖A * ((2 * Real.pi / 3 : ℝ) : ℂ)‖ = (2 * Real.pi / 3) * ‖A‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    calc (2 * Real.pi / 3) * ‖A‖
      _ = ‖(A * ((x + 2 * Real.pi / 3 : ℝ) : ℂ) + B) - (A * (x : ℂ) + B)‖ := by
          rw [← hdiff, hnorm]
      _ ≤ f (x + 2 * Real.pi / 3) + f x := norm_sub_le _ _
      _ = f x + f (x + 2 * Real.pi / 3) := add_comm _ _
  have hint_const : ∫ _ in (0 : ℝ)..(Real.pi / 3), (2 * Real.pi / 3) * ‖A‖ =
      (2 * Real.pi ^ 2 / 9) * ‖A‖ := by
    simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hi1 : IntervalIntegrable f volume 0 (Real.pi / 3) := hf_cont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ f (x + 2 * Real.pi / 3)) volume 0 (Real.pi / 3) :=
    (hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hint_mono : (2 * Real.pi ^ 2 / 9) * ‖A‖ ≤
      (∫ x in (0 : ℝ)..(Real.pi / 3), f x) +
        ∫ x in (0 : ℝ)..(Real.pi / 3), f (x + 2 * Real.pi / 3) := by
    rw [← hint_const, ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      (hi1.add hi2) hpair
  have hshift : ∫ x in (0 : ℝ)..(Real.pi / 3), f (x + 2 * Real.pi / 3) =
      ∫ y in (2 * Real.pi / 3)..Real.pi, f y := by
    rw [intervalIntegral.integral_comp_add_right f (2 * Real.pi / 3)]
    congr 1 <;> ring
  have hmid : 0 ≤ ∫ x in (Real.pi / 3)..(2 * Real.pi / 3), f x :=
    intervalIntegral.integral_nonneg (μ := volume) (by linarith [Real.pi_pos])
      fun x _ ↦ norm_nonneg _
  have hsplit1 : (∫ x in (0 : ℝ)..(Real.pi / 3), f x) +
      (∫ x in (Real.pi / 3)..(2 * Real.pi / 3), f x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi / 3), f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
  have hsplit2 : (∫ x in (0 : ℝ)..(2 * Real.pi / 3), f x) +
      (∫ x in (2 * Real.pi / 3)..Real.pi, f x) =
      ∫ x in (0 : ℝ)..Real.pi, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
  rw [hshift] at hint_mono
  change _ ≤ ∫ x in (0 : ℝ)..Real.pi, f x
  linarith

private lemma norm_integral_cexp_ofReal_mul_le {ω x : ℝ} (hω : ω ≠ 0) :
    ‖∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤ 2 / |ω| := by
  let c : ℂ := Complex.I * (ω : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)) / c)
      (Complex.exp (c * (t : ℂ))) t := fun t ↦ by
    simpa [mul_div_cancel_left₀ _ hc] using (hasDerivAt_cexp_const_mul c t).div_const c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ))).intervalIntegrable 0 x)
  have hexp_norm (r : ℝ) : ‖Complex.exp (c * (r : ℂ))‖ = 1 := by
    have heq : c * (r : ℂ) = (((ω * r : ℝ) : ℂ) * Complex.I) := by dsimp [c]; push_cast; ring
    rw [heq, norm_exp_real_mul_I]
  have hc_norm : ‖c‖ = |ω| := by simp [c, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  rw [show (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) from rfl, hftc, ← sub_div, norm_div, hc_norm]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  calc ‖Complex.exp (c * (x : ℂ)) - Complex.exp (c * ((0 : ℝ) : ℂ))‖
    _ ≤ ‖Complex.exp (c * (x : ℂ))‖ + ‖Complex.exp (c * ((0 : ℝ) : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [hexp_norm x, hexp_norm 0]; norm_num

private lemma four_pow_ratio_le {m k : ℕ} (hmk : k ≠ m) :
    2 * ((4 ^ (m + 1) : ℕ) : ℝ) /
        |((4 ^ (m + 1) : ℕ) : ℝ) - ((4 ^ (k + 1) : ℕ) : ℝ)| ≤ 8 / 3 := by
  have ha_pos : (0 : ℝ) < (4 ^ (m + 1) : ℕ) := by positivity
  rcases Nat.lt_or_gt_of_ne hmk with hkm | hmk_lt
  · have h4 : 4 ^ (k + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
    have h4r : 4 * ((4 ^ (k + 1) : ℕ) : ℝ) ≤ ((4 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (calc 4 * 4 ^ (k + 1) ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 h4
        _ = 4 ^ (m + 1) := (pow_succ' 4 m).symm)
    have habs : |((4 ^ (m + 1) : ℕ) : ℝ) - ((4 ^ (k + 1) : ℕ) : ℝ)| =
        ((4 ^ (m + 1) : ℕ) : ℝ) - ((4 ^ (k + 1) : ℕ) : ℝ) := abs_of_pos (by linarith)
    rw [habs, div_le_iff₀ (by linarith)]; linarith
  · have h4 : 4 ^ (m + 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hmk_lt
    have h4r : 4 * ((4 ^ (m + 1) : ℕ) : ℝ) ≤ ((4 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (calc 4 * 4 ^ (m + 1) ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 h4
        _ = 4 ^ (k + 1) := (pow_succ' 4 k).symm)
    have habs : |((4 ^ (m + 1) : ℕ) : ℝ) - ((4 ^ (k + 1) : ℕ) : ℝ)| =
        ((4 ^ (k + 1) : ℕ) : ℝ) - ((4 ^ (m + 1) : ℕ) : ℝ) := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
    rw [habs, div_le_iff₀ (by linarith)]; linarith

private lemma resonant_integral_decomp (m : ℕ) (c : ℂ) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    ∃ err : ℂ, ‖err‖ ≤ (8 / 3 : ℝ) * ‖c‖ ∧
      2 * ((4 ^ (m + 1) : ℕ) : ℂ) * c *
        ∫ t in (0 : ℝ)..x,
          errataPotQ t * Complex.exp (2 * Complex.I * ((4 ^ (m + 1) : ℕ) : ℂ) * (t : ℂ)) =
        ((2 : ℝ) ^ (m + 2) : ℂ) * c * (x : ℂ) + err := by
  let lam : ℂ := ((4 ^ (m + 1) : ℕ) : ℂ)
  let F : ℕ → ℝ → ℂ := fun k t ↦ ((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
    Complex.exp (2 * Complex.I * (((4 ^ (m + 1) : ℕ) : ℂ) - ((4 ^ (k + 1) : ℕ) : ℂ)) * (t : ℂ))
  have hF_norm (k : ℕ) (t : ℝ) : ‖F k t‖ = (1 / 2 : ℝ) ^ (k + 1) := by
    have hcexp : Complex.exp (2 * Complex.I *
        (((4 ^ (m + 1) : ℕ) : ℂ) - ((4 ^ (k + 1) : ℕ) : ℂ)) * (t : ℂ)) =
        Complex.exp ((((2 * (((4 ^ (m + 1) : ℕ) : ℝ) - ((4 ^ (k + 1) : ℕ) : ℝ)) * t) : ℝ) : ℂ) *
          Complex.I) := by congr 1; push_cast; ring
    dsimp [F]; rw [norm_mul, hcexp, norm_exp_real_mul_I, mul_one, norm_half_pow_succ]
  have hF_eq (t : ℝ) : errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ)) =
      ∑' k : ℕ, F k t := by
    rw [errataPotQ_apply, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp [F, lam]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hF_cont (k : ℕ) : Continuous (F k) := by dsimp [F]; fun_prop
  have hnorm_int (k : ℕ) : ∫ t in Ioc 0 x, ‖F k t‖ = x * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hF_norm k t]
    simp [Measure.real, Real.volume_Ioc, hx.1, smul_eq_mul]
  have htsum_int : (∫ t in (0 : ℝ)..x,
      errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ))) =
      ∑' k : ℕ, ∫ t in (0 : ℝ)..x, F k t := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hF_eq t, intervalIntegral.integral_of_le hx.1,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm
        (fun k ↦ (hF_cont k).integrableOn_Ioc)
        (by simpa [hnorm_int] using summable_half_pow_succ.mul_left x)]
    exact tsum_congr fun k ↦ (intervalIntegral.integral_of_le hx.1).symm
  let term : ℕ → ℂ := fun k ↦ 2 * lam * c * ∫ t in (0 : ℝ)..x, F k t
  let err_fn : ℕ → ℂ := fun k ↦ if k = m then 0 else term k
  have herr_fn_norm (k : ℕ) : ‖err_fn k‖ ≤ (8 / 3 : ℝ) * ‖c‖ * (1 / 2 : ℝ) ^ (k + 1) := by
    by_cases hkm : k = m
    · simp only [err_fn, hkm, ↓reduceIte, norm_zero]; positivity
    · simp only [err_fn, hkm, ↓reduceIte]
      let ω : ℝ := 2 * (((4 ^ (m + 1) : ℕ) : ℝ) - ((4 ^ (k + 1) : ℕ) : ℝ))
      have hω : ω ≠ 0 := by
        have hne : ((4 ^ (m + 1) : ℕ) : ℝ) ≠ ((4 ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pow_right_injective (by norm_num : 1 < 4)).ne
            (Nat.succ_ne_succ_iff.mpr (Ne.symm hkm))
        exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
      have hF_int_eq : (∫ t in (0 : ℝ)..x, F k t) = ((1 / 2 : ℝ) ^ (k + 1) : ℂ) *
          ∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
        dsimp [F]; rw [intervalIntegral.integral_const_mul]; congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        congr 1; dsimp [ω]; push_cast; ring
      have hbound_exp := norm_integral_cexp_ofReal_mul_le (x := x) hω
      have hlam_norm : ‖lam‖ = (4 ^ (m + 1) : ℕ) := by simp [lam]
      dsimp [term]
      rw [hF_int_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hlam_norm,
        norm_half_pow_succ]
      have hfrac : 2 / |ω| = 1 / |((4 ^ (m + 1) : ℕ) : ℝ) - ((4 ^ (k + 1) : ℕ) : ℝ)| := by
        dsimp [ω]; rw [abs_mul, abs_of_pos zero_lt_two]; ring
      calc 2 * ((4 ^ (m + 1) : ℕ) : ℝ) * ‖c‖ * ((1 / 2 : ℝ) ^ (k + 1) *
              ‖∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖)
        _ ≤ 2 * ((4 ^ (m + 1) : ℕ) : ℝ) * ‖c‖ * ((1 / 2 : ℝ) ^ (k + 1) * (2 / |ω|)) := by gcongr
        _ = (2 * ((4 ^ (m + 1) : ℕ) : ℝ) /
              |((4 ^ (m + 1) : ℕ) : ℝ) - ((4 ^ (k + 1) : ℕ) : ℝ)|) * ‖c‖ *
              (1 / 2 : ℝ) ^ (k + 1) := by rw [hfrac]; ring
        _ ≤ (8 / 3 : ℝ) * ‖c‖ * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (four_pow_ratio_le hkm) (norm_nonneg _)) (by positivity)
  have herr_sum_norm : Summable (fun k ↦ ‖err_fn k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) herr_fn_norm
      (summable_half_pow_succ.mul_left _)
  refine ⟨∑' k : ℕ, err_fn k, ?_, ?_⟩
  · calc ‖∑' k : ℕ, err_fn k‖
      _ ≤ ∑' k : ℕ, ‖err_fn k‖ := norm_tsum_le_tsum_norm herr_sum_norm
      _ ≤ ∑' k : ℕ, (8 / 3 : ℝ) * ‖c‖ * (1 / 2 : ℝ) ^ (k + 1) :=
          herr_sum_norm.tsum_le_tsum herr_fn_norm (summable_half_pow_succ.mul_left _)
      _ = (8 / 3 : ℝ) * ‖c‖ := by
          rw [summable_half_pow_succ.tsum_mul_left _, tsum_half_pow_succ, mul_one]
  · have hsplit : term = fun k ↦ (if k = m then term m else 0) + err_fn k := by
      ext k; dsimp [err_fn]; split_ifs with hkm <;> simp [hkm]
    have htsum_split : ∑' k : ℕ, term k = term m + ∑' k : ℕ, err_fn k := by
      rw [congrArg tsum hsplit,
        (hasSum_ite_eq m (term m)).summable.tsum_add herr_sum_norm.of_norm, tsum_ite_eq]
    have hFm : ∫ t in (0 : ℝ)..x, F m t = (x : ℂ) * ((1 / 2 : ℝ) ^ (m + 1) : ℂ) := by
      rw [show (fun t : ℝ ↦ F m t) = fun _ ↦ ((1 / 2 : ℝ) ^ (m + 1) : ℂ) from by ext t; simp [F],
        intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    have hterm_m : term m = ((2 : ℝ) ^ (m + 2) : ℂ) * c * (x : ℂ) := by
      dsimp [term, lam]; rw [hFm]
      have hpow : (2 : ℂ) * ((4 ^ (m + 1) : ℕ) : ℂ) * ((1 / 2 : ℝ) ^ (m + 1) : ℂ) =
          ((2 : ℝ) ^ (m + 2) : ℂ) := by
        push_cast
        have h2 : (4 : ℂ) ^ (m + 1) * (1 / 2 : ℂ) ^ (m + 1) = (2 : ℂ) ^ (m + 1) := by
          rw [← mul_pow]; norm_num
        rw [mul_assoc, h2, ← pow_succ']
      calc 2 * ((4 ^ (m + 1) : ℕ) : ℂ) * c * ((x : ℂ) * ((1 / 2 : ℝ) ^ (m + 1) : ℂ))
        _ = (2 * ((4 ^ (m + 1) : ℕ) : ℂ) * ((1 / 2 : ℝ) ^ (m + 1) : ℂ)) * (c * (x : ℂ)) := by ring
        _ = ((2 : ℝ) ^ (m + 2) : ℂ) * c * (x : ℂ) := by rw [hpow]; ring
    rw [htsum_int, ← tsum_mul_left]
    exact htsum_split.trans (congrArg (· + ∑' k : ℕ, err_fn k) hterm_m)

/-! ### Quantitative $W_1^1[0, \pi]$ blow-up and disproofs of `(3)` and `(3*)` -/

/-- Explicit exponential lower bound on `w11Norm r10` at the resonant parameter
$\lambda_m = 4^{m+1}$ whenever `(1 + r00, r10) * e^{i \lambda_m x}` solves `(1)` for
`(errataPotP, errataPotQ)` and `|r00 0| \le 1/2`. -/
theorem w11Norm_rem10_ge_of_sol (m : ℕ) (hm : 2 ≤ m) (u : Fin 2 → ℝ → ℂ) {r00 r10 : ℝ → ℂ}
    (h00 : ∀ x, u 0 x = (1 + r00 x) * Complex.exp (Complex.I * ((4 ^ (m + 1) : ℕ) : ℂ) * (x : ℂ)))
    (h10 : ∀ x, u 1 x = r10 x * Complex.exp (Complex.I * ((4 ^ (m + 1) : ℕ) : ℂ) * (x : ℂ)))
    (hr00 : AbsolutelyContinuousOnInterval r00 0 Real.pi)
    (hr10 : AbsolutelyContinuousOnInterval r10 0 Real.pi)
    (hsol : IsDiracACSolution errataPotP errataPotQ ((4 ^ (m + 1) : ℕ) : ℂ) u)
    (hr00_0 : ‖r00 0‖ ≤ 1 / 2) :
    (Real.pi ^ 2 / 9) * (2 : ℝ) ^ (m + 2) - 11 * Real.pi / 6 ≤ w11Norm r10 := by
  let lam : ℂ := ((4 ^ (m + 1) : ℕ) : ℂ)
  let c : ℂ := 1 + r00 0
  have hc_lb : 1 / 2 ≤ ‖c‖ := by
    have h1 : (1 : ℝ) = ‖c - r00 0‖ := by simp [c]
    linarith [norm_sub_le c (r00 0)]
  let A : ℂ := ((2 : ℝ) ^ (m + 2) : ℂ) * c
  let B : ℂ := -2 * Complex.I * lam * r10 0
  have hA_norm : ‖A‖ = (2 : ℝ) ^ (m + 2) * ‖c‖ := by
    dsimp [A]; rw [norm_mul, norm_pow, Complex.norm_ofNat]
  have hd_ae := rem10_ae_deriv_of_sol u h00 h10 hr00 hr10 hsol
  have hint_eq := exp_mul_rem10_eq_integral_of_sol u h00 h10 hr00 hr10 hsol
  have hae_bound : ∀ᵐ (x : ℝ) ∂volume.restrict (Icc 0 Real.pi),
      ‖A * (x : ℂ) + B‖ - (11 / 3 : ℝ) * ‖c‖ ≤ ‖deriv r10 x‖ := by
    rw [← diracMeasure_eq_restrict_Icc]
    filter_upwards [hd_ae, ae_restrict_mem measurableSet_Ioo] with x hx_d hx_mem
    have hx_Icc : x ∈ Icc 0 Real.pi := Ioo_subset_Icc_self hx_mem
    obtain ⟨err, herr_norm, herr_eq⟩ := resonant_integral_decomp m c hx_Icc
    have hexp_norm : ‖Complex.exp (2 * Complex.I * lam * (x : ℂ))‖ = 1 := by
      have heq : 2 * Complex.I * lam * (x : ℂ) =
          (((2 * ((4 ^ (m + 1) : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
        dsimp [lam]; push_cast; ring
      rw [heq, norm_exp_real_mul_I]
    have hprod_eq : Complex.exp (2 * Complex.I * lam * (x : ℂ)) *
        (-2 * Complex.I * lam * r10 x) = A * (x : ℂ) + B + err := by
      have hmul := congrArg (-2 * Complex.I * lam * ·) (hint_eq x hx_Icc)
      have hI2 : -2 * Complex.I * lam * (Complex.I * c) = 2 * lam * c := by
        linear_combination (-2 * lam * c) * Complex.I_mul_I
      have hIc : -2 * Complex.I * lam * (Complex.I * c *
            ∫ t in (0 : ℝ)..x, errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ))) =
          2 * lam * c *
            ∫ t in (0 : ℝ)..x, errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ)) := by
        linear_combination (∫ t in (0 : ℝ)..x,
          errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ))) * hI2
      calc Complex.exp (2 * Complex.I * lam * (x : ℂ)) * (-2 * Complex.I * lam * r10 x)
        _ = -2 * Complex.I * lam * (Complex.exp (2 * Complex.I * lam * (x : ℂ)) * r10 x) := by ring
        _ = -2 * Complex.I * lam * r10 0 + -2 * Complex.I * lam * (Complex.I * c *
              ∫ t in (0 : ℝ)..x, errataPotQ t * Complex.exp (2 * Complex.I * lam * (t : ℂ))) := by
            rw [hmul]; ring
        _ = B + (A * (x : ℂ) + err) := by rw [hIc, ← herr_eq]
        _ = A * (x : ℂ) + B + err := by ring
    have hnorm_ab : ‖A * (x : ℂ) + B‖ ≤ ‖-2 * Complex.I * lam * r10 x‖ + ‖err‖ := by
      calc ‖A * (x : ℂ) + B‖
        _ = ‖Complex.exp (2 * Complex.I * lam * (x : ℂ)) *
              (-2 * Complex.I * lam * r10 x) - err‖ := by rw [hprod_eq]; ring_nf
        _ ≤ ‖Complex.exp (2 * Complex.I * lam * (x : ℂ)) * (-2 * Complex.I * lam * r10 x)‖ +
              ‖err‖ := norm_sub_le _ _
        _ = ‖-2 * Complex.I * lam * r10 x‖ + ‖err‖ := by rw [norm_mul, hexp_norm, one_mul]
    have hnorm_deriv : ‖-2 * Complex.I * lam * r10 x‖ ≤ ‖deriv r10 x‖ + ‖c‖ := by
      have hsub : -2 * Complex.I * lam * r10 x = deriv r10 x - Complex.I * c * errataPotQ x := by
        rw [hx_d.deriv]; ring
      have hQ_le : ‖Complex.I * c * errataPotQ x‖ ≤ ‖c‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_errataPotQ_le_one x)
      calc ‖-2 * Complex.I * lam * r10 x‖
        _ = ‖deriv r10 x - Complex.I * c * errataPotQ x‖ := by rw [hsub]
        _ ≤ ‖deriv r10 x‖ + ‖Complex.I * c * errataPotQ x‖ := norm_sub_le _ _
        _ ≤ ‖deriv r10 x‖ + ‖c‖ := add_le_add le_rfl hQ_le
    linarith
  have hi_lhs : IntervalIntegrable (fun x : ℝ ↦ ‖A * (x : ℂ) + B‖ - (11 / 3 : ℝ) * ‖c‖)
      volume 0 Real.pi :=
    ((by fun_prop : Continuous fun x : ℝ ↦ ‖A * (x : ℂ) + B‖).sub
      continuous_const).intervalIntegrable _ _
  have hint_mono := intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le hi_lhs
    hr10.intervalIntegrable_deriv_of_finiteDimensional.norm hae_bound
  have hint_lhs : ∫ x in (0 : ℝ)..Real.pi, (‖A * (x : ℂ) + B‖ - (11 / 3 : ℝ) * ‖c‖) =
      (∫ x in (0 : ℝ)..Real.pi, ‖A * (x : ℂ) + B‖) - (11 * Real.pi / 3) * ‖c‖ := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ ‖A * (x : ℂ) + B‖).intervalIntegrable _ _)
      intervalIntegrable_const]
    simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hint_lhs] at hint_mono
  have hpair := affine_pairing_norm_integral_ge A B
  rw [hA_norm] at hpair
  have h2pow : (16 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
    exact_mod_cast (show 2 ^ 4 ≤ 2 ^ (m + 2) from Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpi3 := Real.pi_gt_three; have hpi4 := Real.pi_lt_four
  have hcoeff_pos : 0 ≤ (2 * Real.pi ^ 2 / 9) * (2 : ℝ) ^ (m + 2) - 11 * Real.pi / 3 := by nlinarith
  have hhalf : (Real.pi ^ 2 / 9) * (2 : ℝ) ^ (m + 2) - 11 * Real.pi / 6 ≤
      ((2 * Real.pi ^ 2 / 9) * (2 : ℝ) ^ (m + 2) - 11 * Real.pi / 3) * ‖c‖ := by
    have hmul := mul_le_mul_of_nonneg_left hc_lb hcoeff_pos; linarith
  have hl1_nn : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, ‖r10 x‖ :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ norm_nonneg _
  rw [w11Norm_def]; linarith

private lemma exists_pow_four_gt (R c₀ : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ R < ((4 ^ (m + 1) : ℕ) : ℝ) ∧
      c₀ ≤ (Real.pi ^ 2 / 9) * (2 : ℝ) ^ (m + 2) - 11 * Real.pi / 6 := by
  let N : ℕ := Nat.ceil (max R (max c₀ 0 + 8)) + 2
  have hceil : max R (max c₀ 0 + 8) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith)
  have hlt_pow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
  refine ⟨N, Nat.le_add_left 2 _, ?_, ?_⟩
  · have hR_le : R ≤ (N : ℝ) := (le_max_left _ _).trans hceil
    have hpow_le : (2 : ℝ) ^ N ≤ ((4 ^ (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (calc 2 ^ N ≤ 2 ^ (2 * (N + 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (N + 1) := by rw [pow_mul]; norm_num)
    linarith
  · have hc0_le : c₀ + 8 ≤ (N : ℝ) := by
      linarith [le_max_left c₀ 0, le_max_right R (max c₀ 0 + 8)]
    have hpow_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right N 2)
    have hpi3 := Real.pi_gt_three; have hpi4 := Real.pi_lt_four
    have hmul : (2 : ℝ) ^ (N + 2) ≤ (Real.pi ^ 2 / 9) * (2 : ℝ) ^ (N + 2) :=
      le_mul_of_one_le_left (by positivity) (by nlinarith)
    linarith

private lemma w11Norm_neg (f : ℝ → ℂ) : w11Norm (fun x ↦ -f x) = w11Norm f := by
  rw [w11Norm_def, w11Norm_def]
  simp_rw [show (fun x ↦ -f x) = -f from rfl, deriv.neg, norm_neg]

private lemma w11Norm_star (f : ℝ → ℂ) : w11Norm (fun x ↦ star (f x)) = w11Norm f := by
  rw [w11Norm_def, w11Norm_def]
  simp_rw [deriv.star, norm_star]

private lemma exists_resonant_m {r : ℝ} (hr : 0 < r) (lam0 c₀ R : ℝ) (hR_ge : R ≥ lam0) :
    ∃ m : ℕ, 2 ≤ m ∧ R < ‖((4 ^ (m + 1) : ℕ) : ℂ)‖ ∧
      ((4 ^ (m + 1) : ℕ) : ℂ) ∈ omegaPlus r lam0 ∧
      ((4 ^ (m + 1) : ℕ) : ℂ) ∈ omegaMinus r lam0 ∧
      c₀ ≤ (Real.pi ^ 2 / 9) * (2 : ℝ) ^ (m + 2) - 11 * Real.pi / 6 := by
  obtain ⟨m, hm2, hmR, hmc₀⟩ := exists_pow_four_gt R c₀
  have hnorm : ‖((4 ^ (m + 1) : ℕ) : ℂ)‖ = ((4 ^ (m + 1) : ℕ) : ℝ) := by simp
  refine ⟨m, hm2, by rwa [hnorm], ?_, ?_, hmc₀⟩
  · rw [mem_omegaPlus_iff, hnorm]
    exact ⟨by simp only [Complex.natCast_im]; linarith, hR_ge.trans_lt hmR⟩
  · rw [mem_omegaMinus_iff, hnorm]
    exact ⟨by simp only [Complex.natCast_im]; exact hr, hR_ge.trans_lt hmR⟩

/-- **Disproof of the unweighted $W_1^1[0, \pi]$ bound in `(3)` on $\Omega_+$.**
For any $r > 0$, $\lambda_0, c_0 \in \mathbb{R}$, and ANY matrix `(mat, rem)` of the asymptotic
form `(2)` whose remainders are AC on $[0, \pi]$, tend uniformly to $0$ as $|\lambda| \to \infty$
in $\Omega_+$, and whose $0$-th column solves `(1)` for `(errataPotP, errataPotQ)`, there exists
$\lambda \in \Omega_+$ with $c_0 \le \|b_{21}(\cdot, \lambda)\|_{W_1^1[0, \pi]}$. -/
theorem errata_unweighted_w11_bound_false {r : ℝ} (hr : 0 < r) (lam0 c₀ : ℝ)
    (mat rem : ℂ → Fin 2 → Fin 2 → ℝ → ℂ)
    (h00 : ∀ lam x, mat lam 0 0 x = (1 + rem lam 0 0 x) * Complex.exp (Complex.I * lam * (x : ℂ)))
    (h10 : ∀ lam x, mat lam 1 0 x = rem lam 1 0 x * Complex.exp (Complex.I * lam * (x : ℂ)))
    (hac : ∀ lam ∈ omegaPlus r lam0, ∀ j k,
      AbsolutelyContinuousOnInterval (rem lam j k) 0 Real.pi)
    (htend : ∀ ε > 0, ∃ R ≥ lam0, ∀ lam ∈ omegaPlus r lam0, R < ‖lam‖ →
      ∀ j k, ∀ x ∈ Icc 0 Real.pi, ‖rem lam j k x‖ < ε)
    (hsol : ∀ lam ∈ omegaPlus r lam0,
      IsDiracACSolution errataPotP errataPotQ lam (fun j x ↦ mat lam j 0 x)) :
    ∃ lam ∈ omegaPlus r lam0, c₀ ≤ w11Norm (rem lam 1 0) := by
  obtain ⟨R, hR_ge, hR⟩ := htend (1 / 2) (by norm_num)
  obtain ⟨m, hm2, hmR, hlam_mem, _, hmc₀⟩ := exists_resonant_m hr lam0 c₀ R hR_ge
  let lam : ℂ := ((4 ^ (m + 1) : ℕ) : ℂ)
  have hr00_0 : ‖rem lam 0 0 0‖ ≤ 1 / 2 :=
    (hR lam hlam_mem hmR 0 0 0 (left_mem_Icc.mpr Real.pi_pos.le)).le
  refine ⟨lam, hlam_mem, hmc₀.trans ?_⟩
  exact w11Norm_rem10_ge_of_sol m hm2 (fun j x ↦ mat lam j 0 x) (h00 lam) (h10 lam)
    (hac lam hlam_mem 0 0) (hac lam hlam_mem 1 0) (hsol lam hlam_mem) hr00_0

/-- **Specialization of `errata_unweighted_w11_bound_false` to `DiracAsymptoticFundMat`.**
No fundamental solution matrix $Y_+ \in \mathrm{DiracAsymptoticFundMat}(P, Q, r, \lambda_0,
\mathrm{true})$ for `(errataPotP, errataPotQ)` satisfies the uniform unweighted bound `(3)`. -/
theorem errata_unweighted_w11_bound_false_fundMat {r : ℝ} (hr : 0 < r) (lam0 c₀ : ℝ)
    (Y : DiracAsymptoticFundMat errataPotP errataPotQ r lam0 true) :
    ¬ (∀ lam ∈ omegaPlus r lam0, ∀ j k, w11Norm (Y.rem lam j k) < c₀) := by
  intro hbound
  obtain ⟨lam, hlam, hge⟩ := errata_unweighted_w11_bound_false hr lam0 c₀ Y.mat Y.rem
    Y.mat_eq_zero_zero Y.mat_eq_one_zero Y.rem_ac Y.rem_tendsto_zero
    (fun lam hlam ↦ Y.col_isDiracACSolution lam hlam 0)
  exact not_lt_of_ge hge (hbound lam hlam 1 0)

/-- **Disproof of the unweighted $W_1^1[0, \pi]$ bound in `(3)` on $\Omega_-$ for
`(errataPotQ, errataPotP)`.** Evaluates column 1 at $-\lambda_m = -4^{m+1} \in \Omega_-$. -/
theorem errata_unweighted_w11_bound_false_omegaMinus {r : ℝ} (hr : 0 < r) (lam0 c₀ : ℝ)
    (Y : DiracAsymptoticFundMat errataPotQ errataPotP r lam0 false) :
    ¬ (∀ lam ∈ omegaMinus r lam0, ∀ j k, w11Norm (Y.rem lam j k) < c₀) := by
  intro hbound
  obtain ⟨R, hR_ge, hR⟩ := Y.rem_tendsto_zero (1 / 2) (by norm_num)
  obtain ⟨m, hm2, hmR, hlamPos_mem, _, hmc₀⟩ := exists_resonant_m hr lam0 c₀ R hR_ge
  let lamPos : ℂ := ((4 ^ (m + 1) : ℕ) : ℂ)
  let lam : ℂ := -lamPos
  have hlam_mem : lam ∈ omegaMinus r lam0 :=
    neg_mem_omegaPlus_iff.mp ((neg_neg lamPos).symm ▸ hlamPos_mem)
  have hlam_norm : R < ‖lam‖ := by rw [norm_neg]; exact hmR
  let u : Fin 2 → ℝ → ℂ := fun j x ↦ match j with | 0 => Y.mat lam 1 1 x | 1 => -Y.mat lam 0 1 x
  let r00 : ℝ → ℂ := fun x ↦ Y.rem lam 1 1 x
  let r10 : ℝ → ℂ := fun x ↦ -Y.rem lam 0 1 x
  have hu0 : ∀ x, u 0 x = (1 + r00 x) * Complex.exp (Complex.I * lamPos * (x : ℂ)) := fun x ↦ by
    dsimp [u, r00]; rw [Y.mat_eq_one_one lam x]; congr 2; simp [lam]
  have hu1 : ∀ x, u 1 x = r10 x * Complex.exp (Complex.I * lamPos * (x : ℂ)) := fun x ↦ by
    dsimp [u, r10]; rw [Y.mat_eq_zero_one lam x, neg_mul]; simp [lam]
  have hsol : IsDiracACSolution errataPotP errataPotQ lamPos u := by
    have hv := Y.col_isDiracACSolution lam hlam_mem 1
    refine ⟨fun i ↦ by fin_cases i; exacts [hv.1 1, (hv.1 0).neg], ?_⟩
    filter_upwards [hv.2] with x ⟨h0, h1⟩
    change -Complex.I * deriv (u 0) x + errataPotP x * u 1 x = lamPos * u 0 x ∧
      Complex.I * deriv (u 1) x + errataPotQ x * u 0 x = lamPos * u 1 x
    rw [show u 0 = fun t ↦ Y.mat lam 1 1 t from rfl,
      show u 1 = -(fun t ↦ Y.mat lam 0 1 t) from rfl, deriv.neg, Pi.neg_apply, errataPotP_apply]
    rw [errataPotP_apply] at h1
    have hlam_eq : lam = -lamPos := rfl
    rw [hlam_eq] at h0 h1
    exact ⟨by linear_combination -h1, by linear_combination h0⟩
  have hr00_0 : ‖r00 0‖ ≤ 1 / 2 :=
    (hR lam hlam_mem hlam_norm 1 1 0 (left_mem_Icc.mpr Real.pi_pos.le)).le
  have hge : c₀ ≤ w11Norm (Y.rem lam 0 1) := by
    rw [← w11Norm_neg (Y.rem lam 0 1)]
    exact hmc₀.trans (w11Norm_rem10_ge_of_sol m hm2 u hu0 hu1 (Y.rem_ac lam hlam_mem 1 1)
      ((Y.rem_ac lam hlam_mem 0 1).neg) hsol hr00_0)
  exact not_lt_of_ge hge (hbound lam hlam_mem 0 1)

/-- **Disproof of the unweighted $W_1^1[0, \pi]$ bound in `(3)` on $\Omega_-$ for
`(errataPotP, errataPotQ)`.** Since real resonant frequencies $4^{m+1}$ also lie in $\Omega_-$,
column 0 already violates `(3)`. -/
theorem errata_unweighted_w11_bound_false_fundMat_minus {r : ℝ} (hr : 0 < r) (lam0 c₀ : ℝ)
    (Y : DiracAsymptoticFundMat errataPotP errataPotQ r lam0 false) :
    ¬ (∀ lam ∈ omegaMinus r lam0, ∀ j k, w11Norm (Y.rem lam j k) < c₀) := by
  intro hbound
  obtain ⟨R, hR_ge, hR⟩ := Y.rem_tendsto_zero (1 / 2) (by norm_num)
  obtain ⟨m, hm2, hmR, _, hlam_mem, hmc₀⟩ := exists_resonant_m hr lam0 c₀ R hR_ge
  let lam : ℂ := ((4 ^ (m + 1) : ℕ) : ℂ)
  have hr00_0 : ‖Y.rem lam 0 0 0‖ ≤ 1 / 2 :=
    (hR lam hlam_mem hmR 0 0 0 (left_mem_Icc.mpr Real.pi_pos.le)).le
  have hge : c₀ ≤ w11Norm (Y.rem lam 1 0) :=
    hmc₀.trans (w11Norm_rem10_ge_of_sol m hm2 (fun j x ↦ Y.mat lam j 0 x)
      (Y.mat_eq_zero_zero lam) (Y.mat_eq_one_zero lam) (Y.rem_ac lam hlam_mem 0 0)
      (Y.rem_ac lam hlam_mem 1 0) (Y.col_isDiracACSolution lam hlam_mem 0) hr00_0)
  exact not_lt_of_ge hge (hbound lam hlam_mem 1 0)

/-- **Disproof of the unweighted $W_1^1[0, \pi]$ bound in `(3*)` for both $Z_-$ on $\Omega_+$
(`isPlus = true`) and $Z_+$ on $\Omega_-$ (`isPlus = false`).** -/
theorem errata_unweighted_w11_adjoint_bound_false {r : ℝ} (hr : 0 < r) (lam0 c₀ : ℝ)
    (isPlus : Bool)
    (Z : DiracAsymptoticFundMat (star ∘ errataPotQ) (star ∘ errataPotP) r lam0 (!isPlus)) :
    ¬ (∀ lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0),
      ∀ j k, w11Norm (Z.rem (star lam) j k) < c₀) := by
  intro hbound
  obtain ⟨R, hR_ge, hR⟩ := Z.rem_tendsto_zero (1 / 2) (by norm_num)
  obtain ⟨m, hm2, hmR, hlam_pos, hlam_neg, hmc₀⟩ := exists_resonant_m hr lam0 c₀ R hR_ge
  let lam : ℂ := ((4 ^ (m + 1) : ℕ) : ℂ)
  have hstar_lam : star lam = lam := Complex.conj_natCast (4 ^ (m + 1))
  have hlam_mem : lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0) := by
    cases isPlus <;> assumption
  have hlam_adj : lam ∈ (if !isPlus then omegaPlus r lam0 else omegaMinus r lam0) := by
    cases isPlus <;> assumption
  let u : Fin 2 → ℝ → ℂ := fun j x ↦ star (Z.mat lam (1 - j) 1 x)
  let r00 : ℝ → ℂ := fun x ↦ star (Z.rem lam 1 1 x)
  let r10 : ℝ → ℂ := fun x ↦ star (Z.rem lam 0 1 x)
  have hexp_star (x : ℝ) :
      star (Complex.exp (-Complex.I * lam * (x : ℂ))) =
        Complex.exp (Complex.I * lam * (x : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.star_def, hstar_lam]; ring
  have hu0 : ∀ x, u 0 x = (1 + r00 x) * Complex.exp (Complex.I * lam * (x : ℂ)) := fun x ↦ by
    change star (Z.mat lam 1 1 x) =
      (1 + star (Z.rem lam 1 1 x)) * Complex.exp (Complex.I * lam * (x : ℂ))
    rw [Z.mat_eq_one_one lam x, star_mul', star_add, star_one, hexp_star]
  have hu1 : ∀ x, u 1 x = r10 x * Complex.exp (Complex.I * lam * (x : ℂ)) := fun x ↦ by
    change star (Z.mat lam 0 1 x) = star (Z.rem lam 0 1 x) * Complex.exp (Complex.I * lam * (x : ℂ))
    rw [Z.mat_eq_zero_one lam x, star_mul', hexp_star]
  have hstar_lip : LipschitzWith 1 (star : ℂ → ℂ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm, ← map_sub]
  have hsol : IsDiracACSolution errataPotP errataPotQ lam u := by
    have hadj : IsDiracACSolution (star ∘ errataPotQ) (star ∘ errataPotP) lam
        (fun j x ↦ Z.mat lam j 1 x) := by
      have h0 : IsDiracACSolution (star ∘ errataPotQ) (star ∘ errataPotP) (star lam)
          (fun j x ↦ Z.mat (star lam) j 1 x) :=
        Z.col_isAdjointDiracACSolution (P := errataPotP) (Q := errataPotQ) hlam_mem 1
      rwa [hstar_lam] at h0
    refine ⟨fun i ↦ hstar_lip.comp_absolutelyContinuousOnInterval (hadj.1 (1 - i)), ?_⟩
    filter_upwards [hadj.2] with x ⟨hw0, hw1⟩
    change -Complex.I * deriv (fun t ↦ star (Z.mat lam 1 1 t)) x +
        errataPotP x * star (Z.mat lam 0 1 x) = lam * star (Z.mat lam 1 1 x) ∧
      Complex.I * deriv (fun t ↦ star (Z.mat lam 0 1 t)) x +
        errataPotQ x * star (Z.mat lam 1 1 x) = lam * star (Z.mat lam 0 1 x)
    rw [deriv.star, deriv.star]
    have h1 := congrArg star hw1
    have h0 := congrArg star hw0
    simp only [Function.comp_apply, star_add, star_mul', star_neg, Complex.star_def,
      Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1 h0
    have hlam_c : (starRingEnd ℂ) lam = lam := hstar_lam
    rw [hlam_c] at h1 h0
    simp only [Complex.star_def]
    exact ⟨by linear_combination h1, by linear_combination h0⟩
  have hr00_0 : ‖r00 0‖ ≤ 1 / 2 := by
    change ‖star (Z.rem lam 1 1 0)‖ ≤ 1 / 2
    rw [norm_star]
    exact (hR lam hlam_adj hmR 1 1 0 (left_mem_Icc.mpr Real.pi_pos.le)).le
  have hge : c₀ ≤ w11Norm (Z.rem (star lam) 0 1) := by
    rw [hstar_lam, ← w11Norm_star (Z.rem lam 0 1)]
    exact hmc₀.trans (w11Norm_rem10_ge_of_sol m hm2 u hu0 hu1
      (hstar_lip.comp_absolutelyContinuousOnInterval (Z.rem_ac lam hlam_adj 1 1))
      (hstar_lip.comp_absolutelyContinuousOnInterval (Z.rem_ac lam hlam_adj 0 1)) hsol hr00_0)
  exact not_lt_of_ge hge (hbound lam hlam_mem 0 1)

/-- **Non-vacuity and contrast with the sharp weighted bound.**
For every $r > 0$, genuine `DiracAsymptoticFundMat` witnesses exist for `(errataPotP, errataPotQ)`
on $\Omega_+$, `(errataPotQ, errataPotP)` on $\Omega_-$, and the adjoint matrices $Z_\mp$ on
$\Omega_\pm$; by `DiracAsymptoticFundMat.rem_weighted_w11Norm_lt` they satisfy the sharp
$(1 + |\lambda|)^{-1}$-weighted $W_1^1[0, \pi]$ bound while refuting the unweighted claims
in `(3)` and `(3*)`. -/
theorem exists_errata_fundMats {r : ℝ} (hr : 0 < r) :
    (∃ lam0 > 0, Nonempty (DiracAsymptoticFundMat errataPotP errataPotQ r lam0 true)) ∧
    (∃ lam0 > 0, Nonempty (DiracAsymptoticFundMat errataPotQ errataPotP r lam0 false)) ∧
    (∀ isPlus : Bool, ∃ lam0 > 0,
      Nonempty (DiracAsymptoticFundMat (star ∘ errataPotQ) (star ∘ errataPotP) r lam0
        (!isPlus))) := by
  refine ⟨exists_diracAsymptoticFundMat_plus integrableOn_errataPotP integrableOn_errataPotQ hr,
    exists_diracAsymptoticFundMat_minus integrableOn_errataPotQ integrableOn_errataPotP hr,
    fun isPlus ↦ ?_⟩
  cases isPlus
  · exact exists_adjointDiracAsymptoticFundMat_minus integrableOn_errataPotP integrableOn_errataPotQ
      hr
  · exact exists_adjointDiracAsymptoticFundMat_plus integrableOn_errataPotP integrableOn_errataPotQ
      hr

end Papers.arxiv_2506_17102
