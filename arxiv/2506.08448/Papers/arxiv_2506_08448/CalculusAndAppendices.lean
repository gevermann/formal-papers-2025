/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyakka Nakada, Shu Tanaka, "Systematic and
   Efficient Construction of Quadratic Unconstrained Binary Optimization Forms for High-order
   and Dense Interactions", arXiv:2506.08448, https://arxiv.org/abs/2506.08448, DOI:
   https://doi.org/10.7566/JPSJ.94.094801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08448.ReLUExpansion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytical ReLU Expansion, Non-Integer Binarization, Bit-Width Bounds, and Kernels
(Appendices A–D, Eqs. (20)–(22))

Formalization of Appendices A, B, C, and D of `arXiv:2506.08448` (`main.tex:467-515`).

## Main definitions

- `Papers.arxiv_2506_08448.c2ReluQuadrature`: right Riemann sum quadrature of
  `∫_{α_0}^{α_M} R(q - z) f''(z) dz` (Eq. (21)).
- `Papers.arxiv_2506_08448.nonIntScale` and `Papers.arxiv_2506_08448.nonIntGridVal`:
  step size and quantized grid of Eq. (22) (Appendix B).
- `Papers.arxiv_2506_08448.rbfKernel` and `Papers.arxiv_2506_08448.rationalQuadraticKernel`:
  RBF and rational quadratic kernels as functions of `r = |x - x_k|^2` (Appendix D).

## Main results

- `Papers.arxiv_2506_08448.c2_relu_integral_repr` and
  `Papers.arxiv_2506_08448.c2_relu_integral_repr_of_contDiff`: exact `C^2` ReLU integral
  representation (Eq. (20), Appendix A).
- `Papers.arxiv_2506_08448.tendsto_c2ReluQuadrature` and
  `Papers.arxiv_2506_08448.tendsto_c2_relu_expansion`: convergence of the explicit `C^2`
  ReLU expansion via `TauCeti.intervalIntegral.tendsto_riemannSum` (Eq. (21), Appendix A).
- `Papers.arxiv_2506_08448.exists_nonIntGridVal_near`,
  `Papers.arxiv_2506_08448.relu_nonIntGridVal_eq_msb_mul`,
  `Papers.arxiv_2506_08448.abs_relu_sub_msb_mul_le`, and
  `Papers.arxiv_2506_08448.tendsto_nonIntScale_zero`: domain coverage, exact sign extraction on
  the quantized grid, approximation error `≤ Δ/2`, and exponential convergence for Eq. (22)
  (Appendix B).
- `Papers.arxiv_2506_08448.kr_logb_max_le_logb`,
  `Papers.arxiv_2506_08448.kr_clog_bitWidth_le`, and
  `Papers.arxiv_2506_08448.kr_nat_bitWidth_gt_logb_counterexample`: bit-width upper bounds for
  kernel regressors (Appendix C).
- `Papers.arxiv_2506_08448.convexOn_rbfKernel` and
  `Papers.arxiv_2506_08448.convexOn_rationalQuadraticKernel`: `C^2` regularity and strict
  convexity (`f'' > 0`) of both the RBF and rational quadratic kernels (Appendix D).
-/

public section

namespace Papers.arxiv_2506_08448

open Cslib.BitString

/-! ### Appendix A: Explicit ReLU-expansion for `C^2` functions (Eqs. (20)–(21)) -/

/-- Exact integration-by-parts identity from Eq. (20) (first equality, `main.tex:474`):
`f(q) = f(α_0) + (q - α_0) f'(α_0) + ∫_{α_0}^q (q - z) f''(z) dz`. -/
theorem c2_taylor_integral_repr {f f' f'' : ℝ → ℝ} {α₀ αM q : ℝ}
    (hαq : α₀ ≤ q) (hqM : q ≤ αM)
    (hf' : ∀ z ∈ Set.Icc α₀ αM, HasDerivWithinAt f (f' z) (Set.Icc α₀ αM) z)
    (hf'' : ∀ z ∈ Set.Icc α₀ αM, HasDerivWithinAt f' (f'' z) (Set.Icc α₀ αM) z)
    (hf''c : ContinuousOn f'' (Set.Icc α₀ αM)) :
    f q = f α₀ + (q - α₀) * f' α₀ + ∫ z in α₀..q, (q - z) * f'' z := by
  have hsub : Set.uIcc α₀ q ⊆ Set.Icc α₀ αM := by
    rw [Set.uIcc_of_le hαq]
    exact Set.Icc_subset_Icc le_rfl hqM
  have hu : ∀ z ∈ Set.uIcc α₀ q, HasDerivWithinAt (fun t ↦ q - t) (-1) (Set.uIcc α₀ q) z :=
    fun z _ ↦ ((hasDerivAt_id' z).const_sub q).hasDerivWithinAt
  have hv : ∀ z ∈ Set.uIcc α₀ q, HasDerivWithinAt f' (f'' z) (Set.uIcc α₀ q) z :=
    fun z hz ↦ (hf'' z (hsub hz)).mono hsub
  have hu' : IntervalIntegrable (fun _ : ℝ ↦ (-1 : ℝ)) MeasureTheory.volume α₀ q :=
    intervalIntegrable_const
  have hv' : IntervalIntegrable f'' MeasureTheory.volume α₀ q :=
    (hf''c.mono hsub).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu' hv'
  have hf_cont : ContinuousOn f (Set.Icc α₀ q) := fun z hz ↦
    ((hf' z (Set.Icc_subset_Icc le_rfl hqM hz)).mono
      (Set.Icc_subset_Icc le_rfl hqM)).continuousWithinAt
  have hf_deriv : ∀ z ∈ Set.Ioo α₀ q, HasDerivAt f (f' z) z := by
    intro z hz
    have hmem : z ∈ Set.Icc α₀ αM := ⟨hz.1.le, hz.2.le.trans hqM⟩
    have hnhds : Set.Icc α₀ αM ∈ nhds z := Icc_mem_nhds hz.1 (lt_of_lt_of_le hz.2 hqM)
    exact (hf' z hmem).hasDerivAt hnhds
  have hf'_cont : ContinuousOn f' (Set.uIcc α₀ q) :=
    fun z hz ↦ (hv z hz).continuousWithinAt
  have hf_int : IntervalIntegrable f' MeasureTheory.volume α₀ q := hf'_cont.intervalIntegrable
  have hftc : ∫ z in α₀..q, f' z = f q - f α₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαq hf_cont hf_deriv hf_int
  have hneg : ∫ z in α₀..q, (-1 : ℝ) * f' z = -(∫ z in α₀..q, f' z) := by
    simp only [neg_one_mul, intervalIntegral.integral_neg]
  rw [hneg, hftc] at hibp
  linarith

/-- Exact ReLU integral representation from Eq. (20) (both equalities, `main.tex:472-476`):
`f(q) = f(α_0) + (q - α_0) f'(α_0) + ∫_{α_0}^{α_M} R(q - z) f''(z) dz`. -/
theorem c2_relu_integral_repr {f f' f'' : ℝ → ℝ} {α₀ αM q : ℝ}
    (hαq : α₀ ≤ q) (hqM : q ≤ αM)
    (hf' : ∀ z ∈ Set.Icc α₀ αM, HasDerivWithinAt f (f' z) (Set.Icc α₀ αM) z)
    (hf'' : ∀ z ∈ Set.Icc α₀ αM, HasDerivWithinAt f' (f'' z) (Set.Icc α₀ αM) z)
    (hf''c : ContinuousOn f'' (Set.Icc α₀ αM)) :
    f q = f α₀ + (q - α₀) * f' α₀ + ∫ z in α₀..αM, relu (q - z) * f'' z := by
  rw [c2_taylor_integral_repr hαq hqM hf' hf'' hf''c]
  congr 1
  have hcont : ContinuousOn (fun z ↦ relu (q - z) * f'' z) (Set.Icc α₀ αM) := by
    refine ContinuousOn.mul ?_ hf''c
    exact (continuous_relu.comp (continuous_const.sub continuous_id)).continuousOn
  have hi1 : IntervalIntegrable (fun z ↦ relu (q - z) * f'' z) MeasureTheory.volume α₀ q := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hαq]
    exact Set.Icc_subset_Icc le_rfl hqM
  have hi2 : IntervalIntegrable (fun z ↦ relu (q - z) * f'' z) MeasureTheory.volume q αM := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hqM]
    exact Set.Icc_subset_Icc hαq le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ z in α₀..q, (q - z) * f'' z = ∫ z in α₀..q, relu (q - z) * f'' z := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hαq] at hz
    rw [relu_of_nonneg (by linarith [hz.2])]
  have hright : ∫ z in q..αM, relu (q - z) * f'' z = 0 := by
    have h0 : ∫ z in q..αM, relu (q - z) * f'' z = ∫ _ in q..αM, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hqM] at hz
      rw [relu_of_nonpos (by linarith [hz.1]), zero_mul]
    rw [h0, intervalIntegral.integral_zero]
  rw [hleft, hright, add_zero]

/-- Specialization of Eq. (20) to globally `C^2` functions (`ContDiff ℝ 2 f`), using standard
`deriv f` and `iteratedDeriv 2 f`. -/
theorem c2_relu_integral_repr_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {α₀ αM q : ℝ} (hαq : α₀ ≤ q) (hqM : q ≤ αM) :
    f q = f α₀ + (q - α₀) * deriv f α₀ +
      ∫ z in α₀..αM, relu (q - z) * iteratedDeriv 2 f z := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hd2 : Differentiable ℝ (deriv f) := hf1.differentiable (by decide)
  have hc2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  refine c2_relu_integral_repr hαq hqM
    (fun z _ ↦ (hd1 z).hasDerivAt.hasDerivWithinAt)
    (fun z _ ↦ ?_)
    hc2.continuousOn
  have heq : deriv (deriv f) z = iteratedDeriv 2 f z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← heq]
  exact (hd2 z).hasDerivAt.hasDerivWithinAt

/-- Right-endpoint Riemann quadrature sum from Eq. (21) (`main.tex:478-483`):
`δ ∑_{m=1}^M f''(α_0 + δ m) R(q - α_0 - δ m)` with `δ = (α_M - α_0) / M`. -/
noncomputable def c2ReluQuadrature (f'' : ℝ → ℝ) (α₀ αM q : ℝ) (M : ℕ) : ℝ :=
  let δ := (αM - α₀) / (M : ℝ)
  δ * ∑ m ∈ Finset.Icc 1 M, f'' (α₀ + δ * (m : ℝ)) * relu (q - α₀ - δ * (m : ℝ))

/-- Convergence of the piecewise quadrature sum (Eq. (21), `main.tex:478-483`) to the ReLU
integral, proved via `TauCeti.intervalIntegral.tendsto_riemannSum`. -/
theorem tendsto_c2ReluQuadrature {f'' : ℝ → ℝ} {α₀ αM q : ℝ}
    (hα : α₀ ≤ αM) (hf''c : ContinuousOn f'' (Set.Icc α₀ αM)) :
    Filter.Tendsto (c2ReluQuadrature f'' α₀ αM q) Filter.atTop
      (nhds (∫ z in α₀..αM, relu (q - z) * f'' z)) := by
  let g : ℝ → ℝ := fun z ↦ relu (q - z) * f'' z
  have hg : ContinuousOn g (Set.uIcc α₀ αM) := by
    rw [Set.uIcc_of_le hα]
    exact (continuous_relu.comp (continuous_const.sub continuous_id)).continuousOn.mul hf''c
  have hleft := TauCeti.intervalIntegral.tendsto_riemannSum hg
  have hzero : Filter.Tendsto
      (fun N : ℕ ↦ ((αM - α₀) / ((N + 1 : ℕ) : ℝ)) * (g αM - g α₀))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (αM - α₀) / ((N + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    simpa using hinv.mul_const (g αM - g α₀)
  have hadd := hleft.add hzero
  rw [add_zero] at hadd
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine hadd.congr fun N ↦ ?_
  dsimp only [c2ReluQuadrature]
  set δ : ℝ := (αM - α₀) / ((N + 1 : ℕ) : ℝ)
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hline : ∀ k : ℕ,
      AffineMap.lineMap α₀ αM ((k : ℝ) / ((N : ℝ) + 1)) = α₀ + δ * (k : ℝ) := by
    intro k
    have hcast : ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul, δ]
    field_simp [hN0]
    ring
  have hleft_rew :
      ((αM - α₀) / ((N : ℝ) + 1)) •
        ∑ k ∈ Finset.range (N + 1),
          g (AffineMap.lineMap α₀ αM ((k : ℝ) / ((N : ℝ) + 1))) =
      δ * ∑ k ∈ Finset.range (N + 1), g (α₀ + δ * (k : ℝ)) := by
    have hcast : ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [smul_eq_mul, hcast]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hcast, hline k]
  have hright_rew :
      ∑ m ∈ Finset.Icc 1 (N + 1),
        f'' (α₀ + δ * (m : ℝ)) * relu (q - α₀ - δ * (m : ℝ)) =
      ∑ k ∈ Finset.range (N + 1), g (α₀ + δ * ((k + 1 : ℕ) : ℝ)) := by
    have hmap : Finset.Icc 1 (N + 1) =
        (Finset.range (N + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, g, Nat.succ_eq_add_one]
    have hsub : q - (α₀ + δ * ((k + 1 : ℕ) : ℝ)) = q - α₀ - δ * ((k + 1 : ℕ) : ℝ) := by ring
    rw [hsub, mul_comm]
  have htele :
      ∑ k ∈ Finset.range (N + 1), g (α₀ + δ * ((k + 1 : ℕ) : ℝ)) -
        ∑ k ∈ Finset.range (N + 1), g (α₀ + δ * (k : ℝ)) = g αM - g α₀ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k : ℕ ↦ g (α₀ + δ * (k : ℝ)))]
    have hend : α₀ + δ * ((N + 1 : ℕ) : ℝ) = αM := by
      simp only [δ]
      field_simp [hN0]
      ring
    have hstart : α₀ + δ * ((0 : ℕ) : ℝ) = α₀ := by simp
    rw [hend, hstart]
  rw [hleft_rew, hright_rew]
  linarith [congrArg (δ * ·) htele]

/-- Convergence of the analytical `C^2` ReLU expansion to `f(q)` as `M → ∞`
(Appendix A, `main.tex:485`). -/
theorem tendsto_c2_relu_expansion {f f' f'' : ℝ → ℝ} {α₀ αM q : ℝ}
    (hαq : α₀ ≤ q) (hqM : q ≤ αM)
    (hf' : ∀ z ∈ Set.Icc α₀ αM, HasDerivWithinAt f (f' z) (Set.Icc α₀ αM) z)
    (hf'' : ∀ z ∈ Set.Icc α₀ αM, HasDerivWithinAt f' (f'' z) (Set.Icc α₀ αM) z)
    (hf''c : ContinuousOn f'' (Set.Icc α₀ αM)) :
    Filter.Tendsto
      (fun M : ℕ ↦ f α₀ + (q - α₀) * f' α₀ + c2ReluQuadrature f'' α₀ αM q M)
      Filter.atTop (nhds (f q)) := by
  have hlim := (tendsto_c2ReluQuadrature (q := q) (hαq.trans hqM) hf''c).const_add
    (f α₀ + (q - α₀) * f' α₀)
  rwa [← c2_relu_integral_repr hαq hqM hf' hf'' hf''c] at hlim

/-- Nonnegativity of analytical ReLU coefficients `δ f''(α_0 + δ m)` when `f'' ≥ 0` on
`[α_0, α_M]` (Appendix A, `main.tex:486`). -/
theorem c2_relu_coeff_nonneg {f'' : ℝ → ℝ} {α₀ αM : ℝ} (hα : α₀ ≤ αM)
    (hconv : ∀ z ∈ Set.Icc α₀ αM, 0 ≤ f'' z) {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    let δ := (αM - α₀) / (M : ℝ)
    0 ≤ δ * f'' (α₀ + δ * (m : ℝ)) := by
  intro δ
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_pos (hm1.trans hmM))
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hα) hMpos.le
  have hmem : α₀ + δ * (m : ℝ) ∈ Set.Icc α₀ αM := by
    constructor
    · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith [hm0, hδ0]
    · have hmLe : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
      have hmul : δ * (m : ℝ) ≤ δ * (M : ℝ) := mul_le_mul_of_nonneg_left hmLe hδ0
      have hδM : δ * (M : ℝ) = αM - α₀ := div_mul_cancel₀ (αM - α₀) hMpos.ne'
      linarith
  exact mul_nonneg hδ0 (hconv _ hmem)

/-! ### Appendix B: Non-integer binarization (Eq. (22), `main.tex:488-499`) -/

/-- Step size `Δ = max(|q_max| / 2^D, |q_min| / (2^D - 1))` from Eq. (22) (`main.tex:494`). -/
noncomputable def nonIntScale (qMin qMax : ℝ) (D : ℕ) : ℝ :=
  max (|qMax| / (2 : ℝ) ^ D) (|qMin| / ((2 : ℝ) ^ D - 1))

/-- Quantized grid point from Eq. (22) (`main.tex:494`):
`Δ * (1 - 2^D + ∑_{j=0}^D 2^j z_j)`. -/
noncomputable def nonIntGridVal (qMin qMax : ℝ) (D : ℕ) (z : Fin (D + 1) → Bool) : ℝ :=
  nonIntScale qMin qMax D * (signedBinaryVal D z : ℝ)

/-- Formula for `nonIntGridVal` as step size times `signedBinaryVal`. -/
theorem nonIntGridVal_eq (qMin qMax : ℝ) (D : ℕ) (z : Fin (D + 1) → Bool) :
    nonIntGridVal qMin qMax D z = nonIntScale qMin qMax D * (signedBinaryVal D z : ℝ) := by rfl

private theorem signedBinaryVal_all_true (D : ℕ) :
    signedBinaryVal D (fun _ ↦ true) = (2 : ℤ) ^ D := by
  have hsum : ∀ m : ℕ, ∑ j : Fin m, (2 : ℤ) ^ j.1 * bitVal ℤ true = (2 : ℤ) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, bitVal_true, mul_one] at ih ⊢
      rw [ih]
      ring
  rw [signedBinaryVal_eq, hsum (D + 1)]
  ring

/-- Positivity of the non-integer grid step size `Δ` for `q_min < 0 < q_max` and `1 ≤ D`. -/
theorem nonIntScale_pos {qMin qMax : ℝ} {D : ℕ}
    (hmax : 0 < qMax) :
    0 < nonIntScale qMin qMax D := by
  unfold nonIntScale
  refine lt_max_of_lt_left ?_
  have hpow : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  exact div_pos (abs_pos.mpr hmax.ne') hpow

/-- Minimum grid value covers `q_min`: `nonIntGridVal qMin qMax D (fun _ ↦ false) ≤ q_min`. -/
theorem nonIntGridVal_min_le {qMin qMax : ℝ} {D : ℕ}
    (hmin : qMin < 0) (hD : 1 ≤ D) :
    nonIntGridVal qMin qMax D (fun _ ↦ false) ≤ qMin := by
  unfold nonIntGridVal nonIntScale
  rw [signedBinaryVal_eq]
  have hzero : (∑ j : Fin (D + 1), (2 : ℤ) ^ j.1 * bitVal ℤ false) = 0 := by
    simp [bitVal]
  rw [hzero, add_zero]
  have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ D := by
    have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hD
    exact_mod_cast this
  have hdenom : 0 < (2 : ℝ) ^ D - 1 := by linarith
  have hscale : |qMin| / ((2 : ℝ) ^ D - 1) ≤
      max (|qMax| / (2 : ℝ) ^ D) (|qMin| / ((2 : ℝ) ^ D - 1)) := le_max_right _ _
  have hmul : |qMin| ≤ max (|qMax| / (2 : ℝ) ^ D) (|qMin| / ((2 : ℝ) ^ D - 1)) *
      ((2 : ℝ) ^ D - 1) := by
    rwa [div_le_iff₀ hdenom] at hscale
  have habs : |qMin| = -qMin := abs_of_neg hmin
  push_cast
  linarith

/-- Maximum grid value covers `q_max`: `q_max ≤ nonIntGridVal qMin qMax D (fun _ ↦ true)`. -/
theorem le_nonIntGridVal_max {qMin qMax : ℝ} {D : ℕ} (hmax : 0 < qMax) :
    qMax ≤ nonIntGridVal qMin qMax D (fun _ ↦ true) := by
  unfold nonIntGridVal nonIntScale
  rw [signedBinaryVal_all_true]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hscale : |qMax| / (2 : ℝ) ^ D ≤
      max (|qMax| / (2 : ℝ) ^ D) (|qMin| / ((2 : ℝ) ^ D - 1)) := le_max_left _ _
  have hmul : |qMax| ≤ max (|qMax| / (2 : ℝ) ^ D) (|qMin| / ((2 : ℝ) ^ D - 1)) *
      (2 : ℝ) ^ D := by
    rwa [div_le_iff₀ hpow] at hscale
  have habs : |qMax| = qMax := abs_of_pos hmax
  push_cast
  linarith

/-- Every `q ∈ [q_min, q_max]` is approximated to within half a grid step `Δ / 2` by Eq. (22)
(Appendix B, `main.tex:494`). -/
theorem exists_nonIntGridVal_near {qMin qMax q : ℝ} {D : ℕ}
    (hmin : qMin < 0) (hmax : 0 < qMax) (hD : 1 ≤ D) (hq : q ∈ Set.Icc qMin qMax) :
    ∃ z : Fin (D + 1) → Bool,
      |q - nonIntGridVal qMin qMax D z| ≤ nonIntScale qMin qMax D / 2 := by
  set Δ := nonIntScale qMin qMax D
  have hΔ : 0 < Δ := nonIntScale_pos hmax
  have hmin_le : Δ * (1 - (2 : ℝ) ^ D) ≤ qMin := by
    have h := nonIntGridVal_min_le (qMax := qMax) hmin hD
    unfold nonIntGridVal at h
    rw [signedBinaryVal_eq] at h
    have hzero : (∑ j : Fin (D + 1), (2 : ℤ) ^ j.1 * bitVal ℤ false) = 0 := by simp [bitVal]
    rw [hzero, add_zero] at h
    simpa [Δ] using h
  have hmax_ge : qMax ≤ Δ * (2 : ℝ) ^ D := by
    have h := le_nonIntGridVal_max (qMin := qMin) (D := D) hmax
    unfold nonIntGridVal at h
    rw [signedBinaryVal_all_true] at h
    simpa [Δ] using h
  have hdiv_lo : ((1 - (2 : ℤ) ^ D : ℤ) : ℝ) ≤ q / Δ := by
    rw [le_div_iff₀ hΔ]
    push_cast
    linarith [hq.1]
  have hdiv_hi : q / Δ ≤ (((2 : ℤ) ^ D : ℤ) : ℝ) := by
    rw [div_le_iff₀ hΔ]
    push_cast
    linarith [hq.2]
  let k : ℤ := round (q / Δ)
  have hround : |q / Δ - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (q / Δ)
  have hrb := abs_le.mp hround
  have hk_lo : 1 - (2 : ℤ) ^ D ≤ k := by
    have hlt : ((1 - (2 : ℤ) ^ D - 1 : ℤ) : ℝ) < (k : ℝ) := by
      push_cast at hdiv_lo ⊢
      linarith [hrb.2]
    have hlt_int : 1 - (2 : ℤ) ^ D - 1 < k := by exact_mod_cast hlt
    omega
  have hk_hi : k ≤ (2 : ℤ) ^ D := by
    have hlt : (k : ℝ) < (((2 : ℤ) ^ D + 1 : ℤ) : ℝ) := by
      push_cast at hdiv_hi ⊢
      linarith [hrb.1]
    have hlt_int : k < (2 : ℤ) ^ D + 1 := by exact_mod_cast hlt
    omega
  obtain ⟨z, hz, _⟩ := existsUnique_signedBinaryVal D hk_lo hk_hi
  refine ⟨z, ?_⟩
  unfold nonIntGridVal
  rw [hz]
  have hrew : q - Δ * (k : ℝ) = Δ * (q / Δ - (k : ℝ)) := by
    field_simp [hΔ.ne']
  rw [hrew, abs_mul, abs_of_pos hΔ]
  linarith [mul_le_mul_of_nonneg_left hround hΔ.le]

/-- Exact sign extraction of Eq. (22) on the quantized grid (`main.tex:496-497`):
`R(q̂(z)) = z_D * q̂(z)` for every `z : Fin (D + 1) → Bool`. -/
theorem relu_nonIntGridVal_eq_msb_mul {qMin qMax : ℝ} {D : ℕ}
    (hmax : 0 < qMax) (z : Fin (D + 1) → Bool) :
    relu (nonIntGridVal qMin qMax D z) =
      bitVal ℝ (z (Fin.last D)) * nonIntGridVal qMin qMax D z := by
  have hΔ : 0 < nonIntScale qMin qMax D := nonIntScale_pos hmax
  unfold nonIntGridVal
  cases hmsb : z (Fin.last D)
  · have hle : signedBinaryVal D z ≤ 0 := signedBinaryVal_le_zero_of_msb_false hmsb
    have hleR : (signedBinaryVal D z : ℝ) ≤ 0 := by exact_mod_cast hle
    have hnp : nonIntScale qMin qMax D * (signedBinaryVal D z : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hΔ.le hleR
    simp [relu_of_nonpos hnp, bitVal]
  · have hge : 1 ≤ signedBinaryVal D z := one_le_signedBinaryVal_of_msb_true hmsb
    have hgeR : (0 : ℝ) ≤ (signedBinaryVal D z : ℝ) := by
      have : (0 : ℤ) ≤ signedBinaryVal D z := by omega
      exact_mod_cast this
    have hnn : 0 ≤ nonIntScale qMin qMax D * (signedBinaryVal D z : ℝ) :=
      mul_nonneg hΔ.le hgeR
    simp [relu_of_nonneg hnn, bitVal]

/-- Quantitative accuracy of sign extraction Eq. (13) under non-integer binarization Eq. (22):
if `|q - q̂(z)| ≤ Δ / 2`, then `|R(q) - z_D * q| ≤ Δ / 2`, with exact equality whenever `q ≤ 0` or
`q > Δ / 2`. -/
theorem abs_relu_sub_msb_mul_le {qMin qMax q : ℝ} {D : ℕ}
    (hmax : 0 < qMax)
    {z : Fin (D + 1) → Bool}
    (hnear : |q - nonIntGridVal qMin qMax D z| ≤ nonIntScale qMin qMax D / 2) :
    |relu q - bitVal ℝ (z (Fin.last D)) * q| ≤ nonIntScale qMin qMax D / 2 := by
  set Δ := nonIntScale qMin qMax D
  have hΔ : 0 < Δ := nonIntScale_pos hmax
  have hlo : q - nonIntGridVal qMin qMax D z ≤ Δ / 2 := (abs_le.mp hnear).2
  have hhi : -(Δ / 2) ≤ q - nonIntGridVal qMin qMax D z := (abs_le.mp hnear).1
  cases hmsb : z (Fin.last D)
  · have hgrid : nonIntGridVal qMin qMax D z ≤ 0 := by
      have hle : (signedBinaryVal D z : ℝ) ≤ 0 := by
        exact_mod_cast signedBinaryVal_le_zero_of_msb_false hmsb
      exact mul_nonpos_of_nonneg_of_nonpos hΔ.le hle
    simp only [bitVal_false, zero_mul, sub_zero, abs_of_nonneg (relu_nonneg q)]
    by_cases hq : 0 ≤ q
    · rw [relu_of_nonneg hq]; linarith
    · rw [relu_of_nonpos (le_of_not_ge hq)]; linarith
  · have hgrid : Δ ≤ nonIntGridVal qMin qMax D z := by
      have hge : (1 : ℝ) ≤ (signedBinaryVal D z : ℝ) := by
        exact_mod_cast one_le_signedBinaryVal_of_msb_true hmsb
      unfold nonIntGridVal
      nlinarith
    have hqpos : 0 ≤ q := by linarith
    simp [relu_of_nonneg hqpos, bitVal]
    linarith

/-- Exponential convergence of the non-integer grid step `nonIntScale qMin qMax D → 0` as
`D → ∞`. -/
theorem tendsto_nonIntScale_zero (qMin qMax : ℝ) :
    Filter.Tendsto (nonIntScale qMin qMax) Filter.atTop (nhds 0) := by
  unfold nonIntScale
  have hpow : Filter.Tendsto (fun D : ℕ ↦ (2 : ℝ) ^ D) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have h1 : Filter.Tendsto (fun D : ℕ ↦ |qMax| / (2 : ℝ) ^ D) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have h2 : Filter.Tendsto (fun D : ℕ ↦ |qMin| / ((2 : ℝ) ^ D - 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hpow.atTop_add tendsto_const_nhds)
  simpa [max_self] using h1.max h2

/-- Trivial linearity of ReLU when `q` does not change sign (`main.tex:498-499`):
if `q ≤ 0` everywhere, `R(q(x)) = 0`; if `0 ≤ q` everywhere, `R(q(x)) = q(x)`. -/
theorem relu_trivial_of_constant_sign {α : Type*} (q : α → ℝ) :
    ((∀ x, q x ≤ 0) → ∀ x, relu (q x) = 0) ∧
    ((∀ x, 0 ≤ q x) → ∀ x, relu (q x) = q x) :=
  ⟨fun h x ↦ relu_of_nonpos (h x), fun h x ↦ relu_of_nonneg (h x)⟩

/-! ### Appendix C: Upper bound on bit width for Kernel Regressors (`main.tex:501-506`) -/

/-- Bounds on the two bit-width arguments `N - ⌊α⌋` and `1 + ⌊α⌋` when `0 < α < N`
(Appendix C, `main.tex:504-506`). -/
theorem kr_bitWidth_args_le {N : ℕ} {α : ℝ} (h0 : 0 < α) (hN : α < (N : ℝ)) :
    1 ≤ (N : ℤ) - ⌊α⌋ ∧ 1 ≤ 1 + ⌊α⌋ ∧ max ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) ≤ (N : ℤ) := by
  have hfl0 : 0 ≤ ⌊α⌋ := Int.floor_nonneg.mpr h0.le
  have hflN : ⌊α⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hN)
  refine ⟨by omega, by omega, max_le (by omega) (by omega)⟩

/-- Real logarithmic upper bound from Appendix C (`main.tex:504-506`): for `0 < α < N`, both
the repaired `max` formula and the literal `min` formula are bounded above by `log₂ N`. -/
theorem kr_logb_le_logb {N : ℕ} {α : ℝ} (h0 : 0 < α) (hN : α < (N : ℝ)) :
    Real.logb 2 ((max ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) : ℤ) : ℝ) ≤ Real.logb 2 (N : ℝ) ∧
    Real.logb 2 ((min ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) : ℤ) : ℝ) ≤ Real.logb 2 (N : ℝ) := by
  obtain ⟨h1, h2, hmax⟩ := kr_bitWidth_args_le h0 hN
  have hmaxPos : (0 : ℝ) < ((max ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) : ℤ) : ℝ) := by
    have : (0 : ℤ) < max ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) := lt_of_lt_of_le (by omega) (le_max_left _ _)
    exact_mod_cast this
  have hminPos : (0 : ℝ) < ((min ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) : ℤ) : ℝ) := by
    have : (0 : ℤ) < min ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) := lt_min (by omega) (by omega)
    exact_mod_cast this
  have hmaxR : ((max ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) : ℤ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hmax
  have hminR : ((min ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) : ℤ) : ℝ) ≤ (N : ℝ) := by
    have : min ((N : ℤ) - ⌊α⌋) (1 + ⌊α⌋) ≤ (N : ℤ) := le_trans (min_le_left _ _) (by omega)
    exact_mod_cast this
  exact ⟨Real.logb_le_logb_of_le (by norm_num) hmaxPos hmaxR,
    Real.logb_le_logb_of_le (by norm_num) hminPos hminR⟩

/-- Sharp natural-number bit-width bound for KR: `D = Nat.clog 2 N` covers the entire domain
`q_int ∈ [0, N]` for every threshold `0 < α < N`, and satisfies `D ≤ Nat.clog 2 N`
(Appendix C, `main.tex:504-506`). -/
theorem kr_clog_covers {N : ℕ} {α : ℝ} (h0 : 0 < α) (hN : α < (N : ℝ)) :
    1 - (2 : ℤ) ^ (Nat.clog 2 N) ≤ 0 - ⌊α⌋ ∧ (N : ℤ) - ⌊α⌋ ≤ (2 : ℤ) ^ (Nat.clog 2 N) := by
  rw [bitWidth_cover_iff]
  have hmax := (kr_bitWidth_args_le h0 hN).2.2
  have hclog : (N : ℤ) ≤ (2 : ℤ) ^ (Nat.clog 2 N) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  simpa using hmax.trans hclog

/-- Counterexample showing that for non-power-of-two `N` (e.g. `N = 3, α = 1/2`), every integer
bit width `D` covering `[0 - ⌊α⌋, N - ⌊α⌋]` satisfies `D ≥ 2 > log₂ 3` (so `D ≤ ⌈log₂ N⌉`
is the sharp integer bound in Appendix C, `main.tex:506`). -/
theorem kr_nat_bitWidth_gt_logb_counterexample :
    ∀ D : ℕ,
      (1 - (2 : ℤ) ^ D ≤ 0 - ⌊(1 / 2 : ℝ)⌋ ∧ (3 : ℤ) - ⌊(1 / 2 : ℝ)⌋ ≤ (2 : ℤ) ^ D) →
      Real.logb 2 (3 : ℝ) < (D : ℝ) := by
  intro D hcov
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hfl, sub_zero] at hcov
  have hDge2 : 2 ≤ D := by
    by_contra hlt
    have hle1 : D ≤ 1 := by omega
    have hpow : (2 : ℤ) ^ D ≤ 2 ^ 1 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle1
    omega
  have hlt : Real.logb 2 (3 : ℝ) < (2 : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hDge2R : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDge2
  linarith

/-! ### Appendix D: RBF and rational quadratic kernels are `C^2` and convex (`main.tex:508-515`) -/

/-- Radial Basis Function (RBF) kernel as a function of squared distance `r = |x - x_k|^2`:
`k_RBF(r) = exp(-r / (2 σ^2))` (Section 4.2 & Appendix D). -/
noncomputable def rbfKernel (σ r : ℝ) : ℝ :=
  Real.exp (-r / (2 * σ ^ 2))

/-- The RBF kernel is `C^∞` (in particular `C^2`) on `ℝ`. -/
theorem contDiff_rbfKernel (σ : ℝ) : ContDiff ℝ 2 (rbfKernel σ) := by
  unfold rbfKernel
  fun_prop

/-- First derivative of the RBF kernel: `k'_RBF(r) = -(1 / (2 σ^2)) * exp(-r / (2 σ^2))`. -/
theorem hasDerivAt_rbfKernel (σ r : ℝ) :
    HasDerivAt (rbfKernel σ) (-(1 / (2 * σ ^ 2)) * Real.exp (-r / (2 * σ ^ 2))) r := by
  unfold rbfKernel
  have hlin : HasDerivAt (fun t : ℝ ↦ -t / (2 * σ ^ 2)) (-(1 / (2 * σ ^ 2))) r := by
    have h1 := ((hasDerivAt_id' r).neg).div_const (2 * σ ^ 2)
    have hval : (-1 : ℝ) / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) := by ring
    rwa [hval] at h1
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / (2 * σ ^ 2)))
      (Real.exp (-r / (2 * σ ^ 2)) * -(1 / (2 * σ ^ 2))) r :=
    (Real.hasDerivAt_exp _).comp r hlin
  convert hcomp using 1
  ring

/-- Second derivative of the RBF kernel:
`k''_RBF(r) = (1 / (2 σ^2))^2 * exp(-r / (2 σ^2))`. -/
theorem iteratedDeriv_two_rbfKernel (σ r : ℝ) :
    iteratedDeriv 2 (rbfKernel σ) r =
      (1 / (2 * σ ^ 2)) ^ 2 * Real.exp (-r / (2 * σ ^ 2)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (rbfKernel σ) =
      fun t ↦ -(1 / (2 * σ ^ 2)) * Real.exp (-t / (2 * σ ^ 2)) := by
    ext t
    exact (hasDerivAt_rbfKernel σ t).deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun t ↦ -(1 / (2 * σ ^ 2)) * Real.exp (-t / (2 * σ ^ 2)))
      (-(1 / (2 * σ ^ 2)) * (-(1 / (2 * σ ^ 2)) * Real.exp (-r / (2 * σ ^ 2)))) r :=
    (hasDerivAt_rbfKernel σ r).const_mul (-(1 / (2 * σ ^ 2)))
  rw [hd2.deriv]
  ring

/-- Strict positivity of the second derivative of the RBF kernel for `σ ≠ 0`. -/
theorem iteratedDeriv_two_rbfKernel_pos {σ : ℝ} (hσ : σ ≠ 0) (r : ℝ) :
    0 < iteratedDeriv 2 (rbfKernel σ) r := by
  rw [iteratedDeriv_two_rbfKernel]
  positivity

/-- Convexity (`f'' ≥ 0`) of the RBF kernel with respect to `r = |x - x_k|^2` on `ℝ`
(Appendix D, `main.tex:511`). -/
theorem convexOn_rbfKernel (σ : ℝ) : ConvexOn ℝ Set.univ (rbfKernel σ) := by
  have hd1_eq : deriv (rbfKernel σ) =
      fun t ↦ -(1 / (2 * σ ^ 2)) * Real.exp (-t / (2 * σ ^ 2)) := by
    ext t
    exact (hasDerivAt_rbfKernel σ t).deriv
  refine convexOn_of_deriv2_nonneg convex_univ
    (contDiff_rbfKernel σ).continuous.continuousOn
    (fun x _ ↦ (hasDerivAt_rbfKernel σ x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ by
      rw [hd1_eq]
      exact ((hasDerivAt_rbfKernel σ x).const_mul _).differentiableAt.differentiableWithinAt) ?_
  intro x _
  change 0 ≤ deriv (deriv (rbfKernel σ)) x
  have h2 : deriv (deriv (rbfKernel σ)) x = iteratedDeriv 2 (rbfKernel σ) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, iteratedDeriv_two_rbfKernel]
  positivity

/-- Rational quadratic kernel (Rasmussen & Williams 2005) as a function of squared distance
`r = |x - x_k|^2`: `k_RQ(r) = (1 + r / (2 α ℓ^2)) ^ (-α)` (Appendix D, `main.tex:511`). -/
noncomputable def rationalQuadraticKernel (α ℓ r : ℝ) : ℝ :=
  (1 + r / (2 * α * ℓ ^ 2)) ^ (-α)

private theorem rq_base_pos {α ℓ r : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) (hr : 0 ≤ r) :
    0 < 1 + r / (2 * α * ℓ ^ 2) := by
  have hdenom : 0 < 2 * α * ℓ ^ 2 := by positivity
  have hdiv : 0 ≤ r / (2 * α * ℓ ^ 2) := div_nonneg hr hdenom.le
  linarith

/-- First derivative of the rational quadratic kernel for `α > 0`, `ℓ > 0`, `r ≥ 0`. -/
theorem hasDerivAt_rationalQuadraticKernel {α ℓ r : ℝ}
    (hα : 0 < α) (hℓ : 0 < ℓ) (hr : 0 ≤ r) :
    HasDerivAt (rationalQuadraticKernel α ℓ)
      (-α * (1 / (2 * α * ℓ ^ 2)) * (1 + r / (2 * α * ℓ ^ 2)) ^ (-α - 1)) r := by
  unfold rationalQuadraticKernel
  have hbase : 0 < 1 + r / (2 * α * ℓ ^ 2) := rq_base_pos hα hℓ hr
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / (2 * α * ℓ ^ 2)) (1 / (2 * α * ℓ ^ 2)) r :=
    ((hasDerivAt_id' r).div_const (2 * α * ℓ ^ 2)).const_add 1
  have hrpow := hlin.rpow_const (p := -α) (Or.inl hbase.ne')
  convert hrpow using 1
  ring

/-- Second derivative of the rational quadratic kernel on `Set.Ici 0` for `α > 0`, `ℓ > 0`:
`k''_RQ(r) = α (α + 1) / (2 α ℓ^2)^2 * (1 + r / (2 α ℓ^2))^(-α - 2) > 0`. -/
theorem hasDerivAt_deriv_rationalQuadraticKernel {α ℓ r : ℝ}
    (hα : 0 < α) (hℓ : 0 < ℓ) (hr : 0 < r) :
    HasDerivAt (deriv (rationalQuadraticKernel α ℓ))
      (α * (α + 1) * (1 / (2 * α * ℓ ^ 2)) ^ 2 *
        (1 + r / (2 * α * ℓ ^ 2)) ^ (-α - 2)) r := by
  have hbase : 0 < 1 + r / (2 * α * ℓ ^ 2) := rq_base_pos hα hℓ hr.le
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / (2 * α * ℓ ^ 2)) (1 / (2 * α * ℓ ^ 2)) r :=
    ((hasDerivAt_id' r).div_const (2 * α * ℓ ^ 2)).const_add 1
  have hrpow := hlin.rpow_const (p := -α - 1) (Or.inl hbase.ne')
  have hmul := hrpow.const_mul (-α * (1 / (2 * α * ℓ ^ 2)))
  have hev : deriv (rationalQuadraticKernel α ℓ) =ᶠ[nhds r]
      fun t ↦ -α * (1 / (2 * α * ℓ ^ 2)) * (1 + t / (2 * α * ℓ ^ 2)) ^ (-α - 1) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (hasDerivAt_rationalQuadraticKernel hα hℓ ht.le).deriv
  have hd := hmul.congr_of_eventuallyEq hev
  convert hd using 1
  have hexp : -α - 1 - 1 = -α - 2 := by ring
  rw [hexp]
  ring

/-- The rational quadratic kernel is `C^2` on `[0, ∞)` for `α > 0`, `ℓ > 0`
(Appendix D, `main.tex:511`). -/
theorem contDiffOn_rationalQuadraticKernel {α ℓ : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) :
    ContDiffOn ℝ 2 (rationalQuadraticKernel α ℓ) (Set.Ici 0) := by
  unfold rationalQuadraticKernel
  have hlin : ContDiffOn ℝ 2 (fun t : ℝ ↦ 1 + t / (2 * α * ℓ ^ 2)) (Set.Ici 0) :=
    (contDiff_const.add (contDiff_id.div_const (2 * α * ℓ ^ 2))).contDiffOn
  exact hlin.rpow_const_of_ne (fun r hr ↦ (rq_base_pos hα hℓ hr).ne')

/-- Strict positivity of the second derivative of the rational quadratic kernel on `(0, ∞)`
(Appendix D, `main.tex:511`). -/
theorem iteratedDeriv_two_rationalQuadraticKernel_pos {α ℓ r : ℝ}
    (hα : 0 < α) (hℓ : 0 < ℓ) (hr : 0 < r) :
    0 < iteratedDeriv 2 (rationalQuadraticKernel α ℓ) r := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_rationalQuadraticKernel hα hℓ hr).deriv]
  have hbase : 0 < (1 + r / (2 * α * ℓ ^ 2)) ^ (-α - 2) :=
    Real.rpow_pos_of_pos (rq_base_pos hα hℓ hr.le) _
  exact mul_pos (by positivity) hbase

/-- Convexity (`f'' > 0`) of the rational quadratic kernel on `[0, ∞)` with respect to
`r = |x - x_k|^2` (Appendix D, `main.tex:511`). -/
theorem convexOn_rationalQuadraticKernel {α ℓ : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) :
    ConvexOn ℝ (Set.Ici 0) (rationalQuadraticKernel α ℓ) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 0)
    (contDiffOn_rationalQuadraticKernel hα hℓ).continuousOn ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_rationalQuadraticKernel hα hℓ hx.le).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_deriv_rationalQuadraticKernel hα hℓ
      hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 0 ≤ deriv (deriv (rationalQuadraticKernel α ℓ)) x
    rw [(hasDerivAt_deriv_rationalQuadraticKernel hα hℓ hx).deriv]
    exact (mul_pos (by positivity) (Real.rpow_pos_of_pos (rq_base_pos hα hℓ hx.le) _)).le

end Papers.arxiv_2506_08448
