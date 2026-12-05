module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2501_17103.ExtrapolationAccuracy

import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Nonlinear Lax Error Propagation and Global Upwind Accuracy with Boundary Order Drop

Formalization under standard Lean axioms of nonlinear scheme error propagation via the integral
mean value theorem, the ordered non-commutative Duhamel matrix product formula, the Lax
convergence bound, discrete `L^1` order-`r` preservation under `O(1)` boundary order-drop nodes,
the negative-binomial series lemma via Pascal's recurrence, nilpotent upwind shift propagation,
and global `ℓ^∞` `O(h)` convergence of the inflow upwind scheme from Antonio Baeza, Pep Mulet,
and David Zorío, *High order boundary extrapolation technique for finite difference methods on
complex domains with Cartesian meshes* (`arXiv:2501.17103v1`,
`BMZ16a.tex`).

## Main declarations

* `schemeRollout`, `globalError`, `localTruncationError`, `secantJacobianMatrix`,
  `globalError_schemeRollout_succ`, `transitionMatrixProd`, `duhamel_transitionMatrixProd`,
  `duhamel_transitionMatrixProd_entry`.
* `lax_convergence_norm_le`, `discreteL1Norm`, `matrixL1Norm`, `discreteL1Norm_local_order_le`,
  `discreteL1Norm_global_order_le`.
* `negBinomTerm`, `negBinomSeries`, `summable_negBinomTerm`, `negBinomSeries_pascal_eq`,
  `negBinomSeries_succ`, `tsum_choose_one_sub_pow`, `mul_pow_sum_Ico_choose_one_sub_pow_le`.
* `subdiagShiftMatrix`, `upwindMatrix`, `upwindBoundaryStep`,
  `secantJacobianMatrix_upwindBoundaryStep`, `upwindMatrix_pow_apply`,
  `upwind_global_error_entry_eq`, `upwind_linfty_error_entry_le`, `upwind_linfty_error_norm_le`,
  `upwind_smooth_advection_linfty_error_le`, `upwind_quadratic_advection_linfty_error_le`.

## Source correspondence

`BMZ16a.tex` (`arXiv:2501.17103v1`, Appendix C `\label{ap:accuracy}`,
lines 1749–1925):
* Lines 1753–1786, 1814–1816 (`\eqref{eq:ap1}`–`\eqref{eq:ap4}`, `\eqref{eleg}`):
  `schemeRollout`, `globalError`, `localTruncationError`,
  `exact_eq_step_add_localTruncationError`, `secantJacobianMatrix`,
  `sub_eq_secantJacobianMatrix_mulVec`, `globalError_schemeRollout_succ`, `transitionMatrixProd`,
  `duhamel_transitionMatrixProd`, `duhamel_transitionMatrixProd_zero`,
  `duhamel_transitionMatrixProd_entry`, `transitionMatrixProd_const`.
* Lines 1787–1808 (`\eqref{eq:ap33}`): `lax_convergence_norm_le`, `discreteL1Norm`,
  `matrixL1Norm`, `discreteL1Norm_mulVec_le_of_colSum`, `discreteL1Norm_local_order_le`,
  `discreteL1Norm_global_order_le`.
* Lines 1889–1925 (Appendix C Lemma): `negBinomTerm`, `negBinomSeries`, `summable_negBinomTerm`,
  `negBinomSeries_zero`, `negBinomSeries_pascal_eq`, `negBinomSeries_succ`,
  `tsum_choose_one_sub_pow`, `tsum_choose_add_one_sub_pow`,
  `mul_pow_sum_Ico_choose_one_sub_pow_le`.
* Lines 1818–1887: `subdiagShiftMatrix`, `subdiagShiftMatrix_pow_apply`,
  `isNilpotent_subdiagShiftMatrix`, `upwindMatrix`, `upwindBoundaryStep`,
  `contDiff_upwindBoundaryStep`, `secantJacobianMatrix_upwindBoundaryStep`,
  `upwindAdvectionRollout`, `upwind_error_recurrence`, `upwindMatrix_pow_apply`,
  `upwind_global_error_entry_eq`, `upwind_global_error_entry_const_eq`, `cellCenter`,
  `advectionExactTrace`, `advectionBoundaryData`, `advection_localTruncationError_zero_le`,
  `advection_localTruncationError_pos_le`, `upwind_linfty_error_entry_le`,
  `upwind_linfty_error_norm_le`, `upwind_linfty_error_norm_unit_le`,
  `upwind_smooth_advection_linfty_error_le`, `upwind_quadratic_advection_linfty_error_le`.

## Formalization Notes

None.
-/

public section
open scoped ContDiff Topology NNReal

namespace Papers.arxiv_2501_17103.ExtrapolationAccuracy

/-! ### 1. Nonlinear Scheme Error Propagation, Integral MVT, and Duhamel Formula -/

/-- Autonomous discrete time-stepping rollout `u^{n+1} = H(u^n)` from initial state `u₀`. -/
def schemeRollout {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ)) (u₀ : Fin M → ℝ) : ℕ → (Fin M → ℝ)
  | 0 => u₀
  | n + 1 => H (schemeRollout H u₀ n)

@[simp, grind =] theorem schemeRollout_zero {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (u₀ : Fin M → ℝ) : schemeRollout H u₀ 0 = u₀ := by unfold schemeRollout; rfl

@[simp, grind =] theorem schemeRollout_succ {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (u₀ : Fin M → ℝ) (n : ℕ) :
    schemeRollout H u₀ (n + 1) = H (schemeRollout H u₀ n) := by
  conv_lhs => unfold schemeRollout

theorem schemeRollout_def {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ)) (u₀ : Fin M → ℝ) :
    schemeRollout H u₀ = fun n ↦ H^[n] u₀ := by
  funext n; induction n with
  | zero => simp
  | succ n ih => rw [schemeRollout_succ, ih, Function.iterate_succ_apply']

/-- Discrete global error `e^n = v^n - u^n` between exact trace `v` and numerical state `u`. -/
def globalError {M : ℕ} (v u : ℕ → (Fin M → ℝ)) (n : ℕ) : Fin M → ℝ := v n - u n
theorem globalError_def {M : ℕ} (v u : ℕ → (Fin M → ℝ)) :
    globalError v u = fun n ↦ v n - u n := by unfold globalError; rfl
@[simp, grind =] theorem globalError_apply {M : ℕ} (v u : ℕ → (Fin M → ℝ)) (n : ℕ) :
    globalError v u n = v n - u n := by unfold globalError; rfl
theorem globalError_coord {M : ℕ} (v u : ℕ → (Fin M → ℝ)) (n : ℕ) (j : Fin M) :
    globalError v u n j = v n j - u n j := by unfold globalError; rfl

/-- One-step local truncation error `f^n = v^{n+1} - H(v^n)` of operator `H` along `v`. -/
def localTruncationError {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (v : ℕ → (Fin M → ℝ)) (n : ℕ) : Fin M → ℝ := v (n + 1) - H (v n)
theorem localTruncationError_def {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (v : ℕ → (Fin M → ℝ)) : localTruncationError H v = fun n ↦ v (n + 1) - H (v n) := by
  unfold localTruncationError; rfl
@[simp, grind =] theorem localTruncationError_apply {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (v : ℕ → (Fin M → ℝ)) (n : ℕ) : localTruncationError H v n = v (n + 1) - H (v n) := by
  unfold localTruncationError; rfl
theorem localTruncationError_coord {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (v : ℕ → (Fin M → ℝ)) (n : ℕ) (j : Fin M) :
    localTruncationError H v n j = v (n + 1) j - H (v n) j := by
  unfold localTruncationError; rfl

/-- Exact trace decomposition `v^{n+1} = H(v^n) + f^n`. -/
theorem exact_eq_step_add_localTruncationError {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (v : ℕ → (Fin M → ℝ)) (n : ℕ) :
    v (n + 1) = H (v n) + localTruncationError H v n := by simp [add_sub_cancel]

/-- Averaged secant Jacobian matrix `B_n = ∫_0^1 H'(u_n + s • (v_n - u_n)) ds` along the segment
joining `u_n` to `v_n`. -/
noncomputable def secantJacobianMatrix {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (u_n v_n : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    ∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ H w i) (u_n + s • (v_n - u_n)) (Pi.single j 1)

theorem secantJacobianMatrix_def {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (u_n v_n : Fin M → ℝ) :
    secantJacobianMatrix H u_n v_n = Matrix.of fun i j ↦
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ H w i) (u_n + s • (v_n - u_n)) (Pi.single j 1) := by
  unfold secantJacobianMatrix; rfl

@[simp, grind =] theorem secantJacobianMatrix_apply {M : ℕ} (H : (Fin M → ℝ) → (Fin M → ℝ))
    (u_n v_n : Fin M → ℝ) (i j : Fin M) :
    secantJacobianMatrix H u_n v_n i j =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ H w i) (u_n + s • (v_n - u_n)) (Pi.single j 1) := by
  unfold secantJacobianMatrix; rfl

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ j ∈ S, IntervalIntegrable (f j) MeasureTheory.volume a b) :
    IntervalIntegrable (fun s ↦ ∑ j ∈ S, f j s) MeasureTheory.volume a b ∧
      (∫ s in a..b, ∑ j ∈ S, f j s) = ∑ j ∈ S, ∫ s in a..b, f j s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j₀ S hj₀ ih =>
    obtain ⟨hintS, hsumS⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hint0 := hf j₀ (Finset.mem_insert_self j₀ S)
    simp_rw [Finset.sum_insert hj₀]
    exact ⟨hint0.add hintS, by rw [intervalIntegral.integral_add hint0 hintS, hsumS]⟩

/-- Vector-valued integral mean value identity `H(v_n) - H(u_n) = B_n *ᵥ (v_n - u_n)` for `C^1`
scheme operators `H : ℝ^M → ℝ^M`. -/
theorem sub_eq_secantJacobianMatrix_mulVec {M : ℕ} {H : (Fin M → ℝ) → (Fin M → ℝ)}
    (hH : ContDiff ℝ 1 H) (u_n v_n : Fin M → ℝ) :
    H v_n - H u_n = (secantJacobianMatrix H u_n v_n).mulVec (v_n - u_n) := by
  ext i
  let e : Fin M → ℝ := v_n - u_n
  let γ : ℝ → (Fin M → ℝ) := fun s ↦ u_n + s • e
  let H_i : (Fin M → ℝ) → ℝ := (ContinuousLinearMap.proj i : (Fin M → ℝ) →L[ℝ] ℝ) ∘ H
  have hHi : ContDiff ℝ 1 H_i :=
    (ContinuousLinearMap.proj i : (Fin M → ℝ) →L[ℝ] ℝ).contDiff.comp hH
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ e s := fun s ↦
    (((hasDerivAt_id s).smul_const e).const_add u_n).congr_deriv (one_smul ℝ e)
  have hHi_diff : Differentiable ℝ H_i := hHi.differentiable one_ne_zero
  have hcomp_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ H_i (γ t)) (fderiv ℝ H_i (γ s) e) s := fun s _ ↦
    (hHi_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hcont_entry : ∀ j : Fin M,
      Continuous (fun s : ℝ ↦ fderiv ℝ H_i (γ s) (Pi.single j (1 : ℝ))) :=
    fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin M → ℝ)).continuous.comp
      ((hHi.continuous_fderiv one_ne_zero).comp hγ_cont)
  have hint_entry : ∀ j : Fin M,
      IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ H_i (γ s) (Pi.single j (1 : ℝ)) * e j)
        MeasureTheory.volume 0 1 :=
    fun j ↦ ((hcont_entry j).mul continuous_const).intervalIntegrable 0 1
  have he_decomp : e = ∑ j : Fin M, e j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hsum_eq : ∀ s : ℝ,
      fderiv ℝ H_i (γ s) e = ∑ j : Fin M, fderiv ℝ H_i (γ s) (Pi.single j (1 : ℝ)) * e j :=
    fun s ↦ by
      conv_lhs => rw [he_decomp]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨hint_sum, hsum_int⟩ := intervalIntegral_finset_sum Finset.univ
    (fun j s ↦ fderiv ℝ H_i (γ s) (Pi.single j (1 : ℝ)) * e j) fun j _ ↦ hint_entry j
  have hint_total : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ H_i (γ s) e)
      MeasureTheory.volume 0 1 := by simp_rw [hsum_eq]; exact hint_sum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint_total
  have hγ1 : H_i (γ 1) = H v_n i := by simp [H_i, γ, e]
  have hγ0 : H_i (γ 0) = H u_n i := by simp [H_i, γ]
  rw [hγ1, hγ0] at hftc
  rw [Pi.sub_apply, ← hftc]
  simp_rw [hsum_eq]
  rw [hsum_int]
  simp only [Matrix.mulVec, dotProduct, secantJacobianMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]; rfl

/-- Integral-MVT nonlinear global error recurrence `e^{n+1} = B_n e^n + f^n`. -/
theorem globalError_schemeRollout_succ {M : ℕ} {H : (Fin M → ℝ) → (Fin M → ℝ)}
    (hH : ContDiff ℝ 1 H) (v : ℕ → (Fin M → ℝ)) (u₀ : Fin M → ℝ) (n : ℕ) :
    globalError v (schemeRollout H u₀) (n + 1) =
      (secantJacobianMatrix H (schemeRollout H u₀ n) (v n)).mulVec
        (globalError v (schemeRollout H u₀) n) +
      localTruncationError H v n := by
  rw [globalError_apply, schemeRollout_succ, localTruncationError_apply, globalError_apply,
    ← sub_eq_secantJacobianMatrix_mulVec hH (schemeRollout H u₀ n) (v n)]
  abel

/-- Ordered left-multiplied matrix transition product `∏_{m=a}^{b-1} B_m` (`B_{b-1} ⋯ B_a`),
equal to the identity matrix when `b ≤ a`. -/
def transitionMatrixProd {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ) (a : ℕ) :
    ℕ → Matrix (Fin M) (Fin M) ℝ
  | 0 => 1
  | n + 1 => if a ≤ n then B n * transitionMatrixProd B a n else 1

@[simp, grind =] theorem transitionMatrixProd_zero {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (a : ℕ) : transitionMatrixProd B a 0 = 1 := by unfold transitionMatrixProd; rfl

@[simp, grind =] theorem transitionMatrixProd_succ {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (a n : ℕ) : transitionMatrixProd B a (n + 1) =
      if a ≤ n then B n * transitionMatrixProd B a n else 1 := by
  conv_lhs => unfold transitionMatrixProd

theorem transitionMatrixProd_def {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ) (a : ℕ) :
    transitionMatrixProd B a 0 = 1 ∧
      ∀ n : ℕ, transitionMatrixProd B a (n + 1) =
        if a ≤ n then B n * transitionMatrixProd B a n else 1 :=
  ⟨transitionMatrixProd_zero B a, transitionMatrixProd_succ B a⟩

theorem transitionMatrixProd_of_le {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ) {a b : ℕ}
    (hab : b ≤ a) : transitionMatrixProd B a b = 1 := by
  cases b with
  | zero => simp
  | succ n => rw [transitionMatrixProd_succ, ite_eq_right_iff.mpr (by omega)]

theorem transitionMatrixProd_self {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ) (a : ℕ) :
    transitionMatrixProd B a a = 1 :=
  transitionMatrixProd_of_le B le_rfl

/-- Constant-matrix specialization: when `B_m = A` for `a ≤ m < b`, the ordered transition product
reduces to the matrix power `A ^ (b - a)`. -/
theorem transitionMatrixProd_const_of_Ico {M : ℕ} {B : ℕ → Matrix (Fin M) (Fin M) ℝ}
    {A : Matrix (Fin M) (Fin M) ℝ} {a b : ℕ} (hB : ∀ m ∈ Finset.Ico a b, B m = A) :
    transitionMatrixProd B a b = A ^ (b - a) := by
  induction b with
  | zero => simp
  | succ n ih =>
    by_cases han : a ≤ n
    · have hsub : n + 1 - a = n - a + 1 := by omega
      rw [transitionMatrixProd_succ]
      simp only [han, ↓reduceIte]
      rw [hB n (Finset.mem_Ico.mpr ⟨han, Nat.lt_succ_self n⟩),
        ih fun m hm ↦ hB m (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.trans (Nat.lt_succ_self n)⟩),
        hsub, pow_succ']
    · have hsub : n + 1 - a = 0 := by omega
      rw [transitionMatrixProd_succ, ite_eq_right_iff.mpr (by omega), hsub, pow_zero]

theorem transitionMatrixProd_const {M : ℕ} {B : ℕ → Matrix (Fin M) (Fin M) ℝ}
    {A : Matrix (Fin M) (Fin M) ℝ} (hB : ∀ m, B m = A) (a b : ℕ) :
    transitionMatrixProd B a b = A ^ (b - a) :=
  transitionMatrixProd_const_of_Ico fun m _ ↦ hB m

/-- Bounded-horizon non-commutative discrete Duhamel formula for `e^{k+1} = B_k e^k + f^k`. -/
theorem duhamel_transitionMatrixProd_of_lt {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (e f : ℕ → (Fin M → ℝ)) {n : ℕ}
    (hrec : ∀ k < n, e (k + 1) = (B k).mulVec (e k) + f k) :
    e n = (transitionMatrixProd B 0 n).mulVec (e 0) +
      ∑ k ∈ Finset.range n, (transitionMatrixProd B (k + 1) n).mulVec (f k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hrec m (Nat.lt_succ_self m), ih fun k hk ↦ hrec k (hk.trans (Nat.lt_succ_self m)),
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Finset.sum_range_succ, transitionMatrixProd_self,
      Matrix.one_mulVec, transitionMatrixProd_succ]
    simp only [Nat.zero_le, ↓reduceIte]; rw [add_assoc]; congr 1; rw [Matrix.mulVec_sum]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
    rw [transitionMatrixProd_succ, ite_eq_left_iff.mpr (by omega), Matrix.mulVec_mulVec]

/-- Global non-commutative discrete Duhamel formula for all `n : ℕ`. -/
theorem duhamel_transitionMatrixProd {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (e f : ℕ → (Fin M → ℝ)) (hrec : ∀ n, e (n + 1) = (B n).mulVec (e n) + f n) (n : ℕ) :
    e n = (transitionMatrixProd B 0 n).mulVec (e 0) +
      ∑ k ∈ Finset.range n, (transitionMatrixProd B (k + 1) n).mulVec (f k) :=
  duhamel_transitionMatrixProd_of_lt B e f fun k _ ↦ hrec k

/-- Homogeneous-initial-error specialization `e^n = ∑_{k=0}^{n-1} (∏_{m=k+1}^{n-1} B_m) f^k`. -/
theorem duhamel_transitionMatrixProd_zero {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (e f : ℕ → (Fin M → ℝ)) {n : ℕ} (he0 : e 0 = 0)
    (hrec : ∀ k < n, e (k + 1) = (B k).mulVec (e k) + f k) :
    e n = ∑ k ∈ Finset.range n, (transitionMatrixProd B (k + 1) n).mulVec (f k) := by
  rw [duhamel_transitionMatrixProd_of_lt B e f hrec, he0, Matrix.mulVec_zero, zero_add]

/-- Entrywise expansion `e_p^n = ∑_{k=0}^{n-1} ∑_{q=1}^M (∏_{m=k+1}^{n-1} B_m)_{pq} f_q^k`
for zero initial error `e 0 = 0`. -/
theorem duhamel_transitionMatrixProd_entry {M : ℕ} (B : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (e f : ℕ → (Fin M → ℝ)) {n : ℕ} (he0 : e 0 = 0)
    (hrec : ∀ k < n, e (k + 1) = (B k).mulVec (e k) + f k) (p : Fin M) :
    e n p = ∑ k ∈ Finset.range n, ∑ q : Fin M, transitionMatrixProd B (k + 1) n p q * f k q := by
  rw [duhamel_transitionMatrixProd_zero B e f he0 hrec, Finset.sum_apply]; rfl

/-- Nonlinear scheme Duhamel formula combining the integral-MVT secant Jacobian with `e 0 = 0`. -/
theorem globalError_schemeRollout_eq_duhamel {M : ℕ} {H : (Fin M → ℝ) → (Fin M → ℝ)}
    (hH : ContDiff ℝ 1 H) (v : ℕ → (Fin M → ℝ)) (n : ℕ) :
    globalError v (schemeRollout H (v 0)) n =
      ∑ k ∈ Finset.range n,
        (transitionMatrixProd
          (fun m ↦ secantJacobianMatrix H (schemeRollout H (v 0) m) (v m)) (k + 1) n).mulVec
          (localTruncationError H v k) :=
  duhamel_transitionMatrixProd_zero _ _ _ (by simp) fun k _ ↦
    globalError_schemeRollout_succ hH v (v 0) k

/-! ### 2. Lax Convergence Theorem and Discrete `L^1` Order-`r` Preservation -/

private lemma scalar_lax_recurrence_bound {α : ℕ → ℝ} {n : ℕ} {h D δ : ℝ}
    (hα0 : α 0 ≤ 0) (hα_nonneg : ∀ k < n, 0 ≤ α k) (hh : 0 ≤ h) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hstep : ∀ k < n, α (k + 1) ≤ (1 + D * h) * α k + δ) :
    α n ≤ (n : ℝ) * Real.exp ((n : ℝ) * (D * h)) * δ := by
  have hDh : 0 ≤ D * h := mul_nonneg hD hh
  have hbnd : ∀ k ≤ n, α k ≤ (k : ℝ) * Real.exp ((k : ℝ) * (D * h)) * δ := by
    intro k hk; induction k with
    | zero => simpa using hα0
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hk
      have hexp1 : 1 + D * h ≤ Real.exp (D * h) := by linarith [Real.add_one_le_exp (D * h)]
      have h1 : α (m + 1) ≤ Real.exp (D * h) * α m + δ := by
        linarith [hstep m hm_lt, mul_le_mul_of_nonneg_right hexp1 (hα_nonneg m hm_lt)]
      have h2 : Real.exp (D * h) * α m ≤
          (m : ℝ) * Real.exp (((m : ℝ) + 1) * (D * h)) * δ := by
        calc Real.exp (D * h) * α m
            ≤ Real.exp (D * h) * ((m : ℝ) * Real.exp ((m : ℝ) * (D * h)) * δ) :=
              mul_le_mul_of_nonneg_left (ih hm_lt.le) (Real.exp_pos _).le
          _ = (m : ℝ) * (Real.exp (D * h) * Real.exp ((m : ℝ) * (D * h))) * δ := by ring
          _ = (m : ℝ) * Real.exp (((m : ℝ) + 1) * (D * h)) * δ := by
              rw [← Real.exp_add,
                show D * h + (m : ℝ) * (D * h) = ((m : ℝ) + 1) * (D * h) by ring]
      have h3 : δ ≤ Real.exp (((m : ℝ) + 1) * (D * h)) * δ :=
        le_mul_of_one_le_left hδ (Real.one_le_exp (mul_nonneg (by positivity) hDh))
      calc α (m + 1)
          ≤ (m : ℝ) * Real.exp (((m : ℝ) + 1) * (D * h)) * δ +
              Real.exp (((m : ℝ) + 1) * (D * h)) * δ := by linarith
        _ = ((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * (D * h)) * δ := by push_cast; ring
  exact hbnd n le_rfl

private lemma lax_horizon_factor_bound {n r : ℕ} {lam h D A T : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hD : 0 ≤ D) (hA : 0 ≤ A) (hnT : (n : ℝ) * (lam * h) ≤ T) :
    (n : ℝ) * Real.exp ((n : ℝ) * (D * h)) * (A * h ^ (r + 1)) ≤
      (T / lam * Real.exp (D * T / lam) * A) * h ^ r := by
  have hnh : (n : ℝ) * h ≤ T / lam := (le_div_iff₀ hlam).mpr (by linarith)
  have hT_nonneg : 0 ≤ T / lam := le_trans (mul_nonneg (Nat.cast_nonneg n) hh.le) hnh
  have hexp : Real.exp ((n : ℝ) * (D * h)) ≤ Real.exp (D * T / lam) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hnh hD
    linarith [show D * (T / lam) = D * T / lam by ring,
      show (n : ℝ) * (D * h) = D * ((n : ℝ) * h) by ring]
  have hprod : ((n : ℝ) * h) * Real.exp ((n : ℝ) * (D * h)) ≤
      (T / lam) * Real.exp (D * T / lam) := mul_le_mul hnh hexp (Real.exp_pos _).le hT_nonneg
  calc (n : ℝ) * Real.exp ((n : ℝ) * (D * h)) * (A * h ^ (r + 1))
      = (((n : ℝ) * h) * Real.exp ((n : ℝ) * (D * h))) * (A * h ^ r) := by rw [pow_succ]; ring
    _ ≤ ((T / lam) * Real.exp (D * T / lam)) * (A * h ^ r) :=
          mul_le_mul_of_nonneg_right hprod (mul_nonneg hA (pow_nonneg hh.le r))
    _ = (T / lam * Real.exp (D * T / lam) * A) * h ^ r := by ring

/-- Classical normed-space Lax convergence bound from `O(h^{r+1})` consistency and `1 + D h`
operator-norm stability on `n (λ h) ≤ T`. -/
theorem lax_convergence_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : ℕ → V →L[ℝ] V) (e f : ℕ → V) {n r : ℕ} {lam h D A T : ℝ}
    (he0 : e 0 = 0) (hrec : ∀ k < n, e (k + 1) = B k (e k) + f k)
    (hlam : 0 < lam) (hh : 0 < h) (hD : 0 ≤ D) (hA : 0 ≤ A) (hnT : (n : ℝ) * (lam * h) ≤ T)
    (hB : ∀ m < n, ‖B m‖ ≤ 1 + D * h) (hf : ∀ k < n, ‖f k‖ ≤ A * h ^ (r + 1)) :
    ‖e n‖ ≤ (T / lam * Real.exp (D * T / lam) * A) * h ^ r := by
  have hrec_norm : ∀ k < n, ‖e (k + 1)‖ ≤ (1 + D * h) * ‖e k‖ + A * h ^ (r + 1) := fun k hk ↦ by
    calc ‖e (k + 1)‖
        = ‖B k (e k) + f k‖ := by rw [hrec k hk]
      _ ≤ ‖B k (e k)‖ + ‖f k‖ := norm_add_le _ _
      _ ≤ ‖B k‖ * ‖e k‖ + ‖f k‖ := by linarith [ContinuousLinearMap.le_opNorm (B k) (e k)]
      _ ≤ (1 + D * h) * ‖e k‖ + A * h ^ (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (hB k hk) (norm_nonneg _)) (hf k hk)
  exact (scalar_lax_recurrence_bound (by simp [he0]) (fun _ _ ↦ norm_nonneg _) hh.le hD
    (mul_nonneg hA (pow_nonneg hh.le (r + 1))) hrec_norm).trans
    (lax_horizon_factor_bound hlam hh hD hA hnT)

/-- Scaled discrete `L^1` grid norm `‖w‖_1 = h ∑_{j=1}^M |w_j|`. -/
def discreteL1Norm {M : ℕ} (h : ℝ) (w : Fin M → ℝ) : ℝ := h * ∑ j : Fin M, |w j|
theorem discreteL1Norm_def {M : ℕ} (h : ℝ) :
    discreteL1Norm (M := M) h = fun w ↦ h * ∑ j : Fin M, |w j| := by unfold discreteL1Norm; rfl
@[simp, grind =] theorem discreteL1Norm_apply {M : ℕ} (h : ℝ) (w : Fin M → ℝ) :
    discreteL1Norm h w = h * ∑ j : Fin M, |w j| := by unfold discreteL1Norm; rfl

theorem discreteL1Norm_zero {M : ℕ} (h : ℝ) : discreteL1Norm h (0 : Fin M → ℝ) = 0 := by simp

theorem discreteL1Norm_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (w : Fin M → ℝ) :
    0 ≤ discreteL1Norm h w := mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem discreteL1Norm_add_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u v : Fin M → ℝ) :
    discreteL1Norm h (u + v) ≤ discreteL1Norm h u + discreteL1Norm h v := by
  simp only [discreteL1Norm_apply, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ abs_add_le (u j) (v j)) hh

/-- Induced `ℓ^1` matrix operator norm `max_{q} ∑_{p} |B_{pq}|` (`0` when `M = 0`). -/
noncomputable def matrixL1Norm {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  (((Finset.univ.sup fun q : Fin M ↦ ∑ p : Fin M, ‖B p q‖₊) : ℝ≥0) : ℝ)

theorem matrixL1Norm_def {M : ℕ} :
    matrixL1Norm (M := M) =
      fun B ↦ (((Finset.univ.sup fun q : Fin M ↦ ∑ p : Fin M, ‖B p q‖₊) : ℝ≥0) : ℝ) := by
  unfold matrixL1Norm; rfl

@[simp, grind =] theorem matrixL1Norm_apply {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) :
    matrixL1Norm B = (((Finset.univ.sup fun q : Fin M ↦ ∑ p : Fin M, ‖B p q‖₊) : ℝ≥0) : ℝ) := by
  unfold matrixL1Norm; rfl

theorem matrixL1Norm_nonneg {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ matrixL1Norm B := by
  rw [matrixL1Norm_apply]; exact NNReal.coe_nonneg _

theorem col_abs_sum_le_matrixL1Norm {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (q : Fin M) :
    ∑ p : Fin M, |B p q| ≤ matrixL1Norm B := by
  have hcol : ∑ p : Fin M, |B p q| = ((∑ p : Fin M, ‖B p q‖₊ : ℝ≥0) : ℝ) := by push_cast; rfl
  rw [hcol, matrixL1Norm_apply]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun r : Fin M ↦ ∑ p : Fin M, ‖B p r‖₊) (Finset.mem_univ q))

theorem matrixL1Norm_le_iff {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    matrixL1Norm B ≤ C ↔ ∀ q : Fin M, ∑ p : Fin M, |B p q| ≤ C := by
  lift C to ℝ≥0 using hC
  have hcol (q : Fin M) : ∑ p : Fin M, |B p q| = ((∑ p : Fin M, ‖B p q‖₊ : ℝ≥0) : ℝ) := by
    push_cast; rfl
  rw [matrixL1Norm_apply, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h q ↦ ?_, fun h q _ ↦ ?_⟩
  · rw [hcol q, NNReal.coe_le_coe]; exact h q (Finset.mem_univ q)
  · have hq := h q; rwa [hcol q, NNReal.coe_le_coe] at hq

/-- Column-sum bound `∀ q, ∑_p |B_{pq}| ≤ C` implies `‖B w‖_1 ≤ C ‖w‖_1` for `0 ≤ h`. -/
theorem discreteL1Norm_mulVec_le_of_colSum {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} {C h : ℝ}
    (hh : 0 ≤ h) (hB : ∀ q : Fin M, ∑ p : Fin M, |B p q| ≤ C) (w : Fin M → ℝ) :
    discreteL1Norm h (B.mulVec w) ≤ C * discreteL1Norm h w := by
  have hsum : ∑ p : Fin M, |B.mulVec w p| ≤ C * ∑ q : Fin M, |w q| := by
    calc ∑ p : Fin M, |B.mulVec w p|
        = ∑ p : Fin M, |∑ q : Fin M, B p q * w q| := rfl
      _ ≤ ∑ p : Fin M, ∑ q : Fin M, |B p q| * |w q| :=
          Finset.sum_le_sum fun p _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun q _ ↦ abs_mul (B p q) (w q))
      _ = ∑ q : Fin M, (∑ p : Fin M, |B p q|) * |w q| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ q : Fin M, C * |w q| :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hB q) (abs_nonneg _)
      _ = C * ∑ q : Fin M, |w q| := (Finset.mul_sum _ _ _).symm
  calc discreteL1Norm h (B.mulVec w)
      = h * ∑ p : Fin M, |B.mulVec w p| := by rw [discreteL1Norm_apply]
    _ ≤ h * (C * ∑ q : Fin M, |w q|) := mul_le_mul_of_nonneg_left hsum hh
    _ = C * discreteL1Norm h w := by rw [discreteL1Norm_apply]; ring

theorem discreteL1Norm_mulVec_le_matrixL1Norm {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) {h : ℝ}
    (hh : 0 ≤ h) (w : Fin M → ℝ) :
    discreteL1Norm h (B.mulVec w) ≤ matrixL1Norm B * discreteL1Norm h w :=
  discreteL1Norm_mulVec_le_of_colSum hh (col_abs_sum_le_matrixL1Norm B) w

/-- Discrete `L^1` consistency preservation: `O(h^r)` local truncation error at `≤ K` boundary
nodes and `O(h^{r+1})` elsewhere on `M h ≤ L` yields `‖f^k‖_1 = O(h^{r+1})`. -/
theorem discreteL1Norm_local_order_le {M K r : ℕ} {S_bdry : Finset (Fin M)} {w : Fin M → ℝ}
    {h L A_bdry A_int : ℝ} (hh : 0 < h) (hA_bdry : 0 ≤ A_bdry) (hA_int : 0 ≤ A_int)
    (hMh : (M : ℝ) * h ≤ L) (hcard : S_bdry.card ≤ K)
    (hbdry : ∀ j ∈ S_bdry, |w j| ≤ A_bdry * h ^ r)
    (hint : ∀ j, j ∉ S_bdry → |w j| ≤ A_int * h ^ (r + 1)) :
    discreteL1Norm h w ≤ ((K : ℝ) * A_bdry + L * A_int) * h ^ (r + 1) := by
  have hsplit : ∑ j : Fin M, |w j| =
      (∑ j ∈ Finset.univ \ S_bdry, |w j|) + ∑ j ∈ S_bdry, |w j| :=
    (Finset.sum_sdiff (Finset.subset_univ S_bdry)).symm
  have hs_bdry : ∑ j ∈ S_bdry, |w j| ≤ (K : ℝ) * (A_bdry * h ^ r) := by
    calc ∑ j ∈ S_bdry, |w j|
        ≤ ∑ _j ∈ S_bdry, A_bdry * h ^ r := Finset.sum_le_sum hbdry
      _ = (S_bdry.card : ℝ) * (A_bdry * h ^ r) := by simp
      _ ≤ (K : ℝ) * (A_bdry * h ^ r) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
            (mul_nonneg hA_bdry (pow_nonneg hh.le r))
  have hs_int : ∑ j ∈ Finset.univ \ S_bdry, |w j| ≤ (M : ℝ) * (A_int * h ^ (r + 1)) := by
    have hcard_int : (Finset.univ \ S_bdry).card ≤ M :=
      (Finset.card_le_card (Finset.sdiff_subset)).trans_eq (Fintype.card_fin M)
    calc ∑ j ∈ Finset.univ \ S_bdry, |w j|
        ≤ ∑ _j ∈ Finset.univ \ S_bdry, A_int * h ^ (r + 1) :=
          Finset.sum_le_sum fun j hj ↦ hint j (Finset.mem_sdiff.mp hj).2
      _ = ((Finset.univ \ S_bdry).card : ℝ) * (A_int * h ^ (r + 1)) := by simp
      _ ≤ (M : ℝ) * (A_int * h ^ (r + 1)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_int)
            (mul_nonneg hA_int (pow_nonneg hh.le (r + 1)))
  calc discreteL1Norm h w
      = h * ((∑ j ∈ Finset.univ \ S_bdry, |w j|) + ∑ j ∈ S_bdry, |w j|) := by
          rw [discreteL1Norm_apply, hsplit]
    _ ≤ h * ((M : ℝ) * (A_int * h ^ (r + 1)) + (K : ℝ) * (A_bdry * h ^ r)) :=
          mul_le_mul_of_nonneg_left (add_le_add hs_int hs_bdry) hh.le
    _ = (K : ℝ) * A_bdry * h ^ (r + 1) + ((M : ℝ) * h) * (A_int * h ^ (r + 1)) := by
          rw [pow_succ]; ring
    _ ≤ (K : ℝ) * A_bdry * h ^ (r + 1) + L * (A_int * h ^ (r + 1)) := by
          linarith [mul_le_mul_of_nonneg_right hMh (mul_nonneg hA_int (pow_nonneg hh.le (r + 1)))]
    _ = ((K : ℝ) * A_bdry + L * A_int) * h ^ (r + 1) := by ring

/-- Discrete `L^1` order-`r` global convergence when at most `K` boundary nodes drop to local
order `r` while interior nodes have local order `r + 1`. -/
theorem discreteL1Norm_global_order_le {M K n r : ℕ} {S_bdry : Finset (Fin M)}
    (B : ℕ → Matrix (Fin M) (Fin M) ℝ) (e f : ℕ → (Fin M → ℝ))
    {lam h D L T A_bdry A_int : ℝ}
    (he0 : e 0 = 0) (hrec : ∀ k < n, e (k + 1) = (B k).mulVec (e k) + f k)
    (hlam : 0 < lam) (hh : 0 < h) (hD : 0 ≤ D) (hA_bdry : 0 ≤ A_bdry) (hA_int : 0 ≤ A_int)
    (hMh : (M : ℝ) * h ≤ L) (hnT : (n : ℝ) * (lam * h) ≤ T) (hcard : S_bdry.card ≤ K)
    (hB : ∀ m < n, ∀ q : Fin M, ∑ p : Fin M, |B m p q| ≤ 1 + D * h)
    (hf_bdry : ∀ k < n, ∀ j ∈ S_bdry, |f k j| ≤ A_bdry * h ^ r)
    (hf_int : ∀ k < n, ∀ j, j ∉ S_bdry → |f k j| ≤ A_int * h ^ (r + 1)) :
    discreteL1Norm h (e n) ≤
      (T / lam * Real.exp (D * T / lam) * ((K : ℝ) * A_bdry + L * A_int)) * h ^ r := by
  have hL_nonneg : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg M) hh.le) hMh
  have hA_tot : 0 ≤ (K : ℝ) * A_bdry + L * A_int :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg K) hA_bdry) (mul_nonneg hL_nonneg hA_int)
  have hstep : ∀ k < n, discreteL1Norm h (e (k + 1)) ≤
      (1 + D * h) * discreteL1Norm h (e k) + ((K : ℝ) * A_bdry + L * A_int) * h ^ (r + 1) :=
    fun k hk ↦ by
      rw [hrec k hk]
      exact (discreteL1Norm_add_le hh.le _ _).trans (add_le_add
        (discreteL1Norm_mulVec_le_of_colSum hh.le (hB k hk) (e k))
        (discreteL1Norm_local_order_le hh hA_bdry hA_int hMh hcard (hf_bdry k hk) (hf_int k hk)))
  exact (scalar_lax_recurrence_bound (by simp [he0]) (fun _ _ ↦ discreteL1Norm_nonneg hh.le _)
    hh.le hD (mul_nonneg hA_tot (pow_nonneg hh.le (r + 1))) hstep).trans
    (lax_horizon_factor_bound hlam hh hD hA_tot hnT)

/-! ### 3. Appendix C Negative-Binomial Series Lemma via Pascal's Recurrence -/

/-- General `k`-th summand `C(k, s) (1 - λ)^{k - s}` of the negative-binomial series (`0` for
`k < s`). -/
def negBinomTerm (lam : ℝ) (s k : ℕ) : ℝ := (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s)
theorem negBinomTerm_def (lam : ℝ) (s : ℕ) :
    negBinomTerm lam s = fun k ↦ (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s) := by
  unfold negBinomTerm; rfl
@[simp, grind =] theorem negBinomTerm_apply (lam : ℝ) (s k : ℕ) :
    negBinomTerm lam s k = (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s) := by
  unfold negBinomTerm; rfl

theorem negBinomTerm_of_lt (lam : ℝ) {s k : ℕ} (hks : k < s) : negBinomTerm lam s k = 0 := by
  simp [Nat.choose_eq_zero_of_lt hks]

theorem negBinomTerm_nonneg {lam : ℝ} (hlam : lam ≤ 1) (s k : ℕ) :
    0 ≤ negBinomTerm lam s k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hlam) _)

private lemma negBinomTerm_succ_zero (lam : ℝ) (s : ℕ) : negBinomTerm lam (s + 1) 0 = 0 := by simp

private lemma negBinomTerm_pascal_step (lam : ℝ) (s m : ℕ) :
    negBinomTerm lam (s + 1) (m + 1) =
      (1 - lam) * negBinomTerm lam (s + 1) m + negBinomTerm lam s m := by
  rcases lt_trichotomy m s with hlt | rfl | hgt
  · have h1 : m + 1 < s + 1 := Nat.succ_lt_succ hlt
    have h2 : m < s + 1 := Nat.lt_succ_of_lt hlt
    simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.choose_eq_zero_of_lt hlt]
  · simp [Nat.choose_self]
  · have hpow : m - s = (m - (s + 1)) + 1 := by omega
    simp only [negBinomTerm_apply, Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
    rw [hpow, pow_succ']; ring

/-- Infinite series `A_s(λ) = ∑'_{k=0}^∞ C(k, s) (1 - λ)^{k - s}`. -/
noncomputable def negBinomSeries (lam : ℝ) (s : ℕ) : ℝ := ∑' k : ℕ, negBinomTerm lam s k
theorem negBinomSeries_def (lam : ℝ) :
    negBinomSeries lam = fun s ↦ ∑' k : ℕ, negBinomTerm lam s k := by unfold negBinomSeries; rfl
@[simp, grind =] theorem negBinomSeries_apply (lam : ℝ) (s : ℕ) :
    negBinomSeries lam s = ∑' k : ℕ, negBinomTerm lam s k := by unfold negBinomSeries; rfl

/-- Explicit summability guard for `k ↦ C(k, s) (1 - λ)^{k - s}` when `λ ∈ (0, 1)`. -/
theorem summable_negBinomTerm {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    Summable (negBinomTerm lam s) := by
  have h1lam_nonneg : 0 ≤ 1 - lam := by linarith [hlam.2]
  have h1lam_lt : 1 - lam < 1 := by linarith [hlam.1]
  induction s with
  | zero =>
    have heq : negBinomTerm lam 0 = fun k ↦ (1 - lam) ^ k := by ext k; simp
    rw [heq]; exact summable_geometric_of_lt_one h1lam_nonneg h1lam_lt
  | succ s ih =>
    refine summable_of_sum_range_le (fun k ↦ negBinomTerm_nonneg hlam.2.le (s + 1) k)
      (c := lam⁻¹ * negBinomSeries lam s) fun N ↦ ?_
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (inv_nonneg.mpr hlam.1.le)
        (tsum_nonneg fun k ↦ negBinomTerm_nonneg hlam.2.le s k)
    | succ M =>
      have hsum_step : ∑ k ∈ Finset.range (M + 1), negBinomTerm lam (s + 1) k =
          (1 - lam) * (∑ m ∈ Finset.range M, negBinomTerm lam (s + 1) m) +
            ∑ m ∈ Finset.range M, negBinomTerm lam s m := by
        rw [Finset.sum_range_succ', negBinomTerm_succ_zero, add_zero]
        simp_rw [negBinomTerm_pascal_step]; rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hmono : ∑ m ∈ Finset.range M, negBinomTerm lam (s + 1) m ≤
          ∑ k ∈ Finset.range (M + 1), negBinomTerm lam (s + 1) k := by
        rw [Finset.sum_range_succ]; linarith [negBinomTerm_nonneg hlam.2.le (s + 1) M]
      have hle_tsum : ∑ m ∈ Finset.range M, negBinomTerm lam s m ≤ negBinomSeries lam s := by
        rw [negBinomSeries_apply]
        exact ih.sum_le_tsum (Finset.range M) fun k _ ↦ negBinomTerm_nonneg hlam.2.le s k
      have hlin : lam * ∑ k ∈ Finset.range (M + 1), negBinomTerm lam (s + 1) k ≤
          negBinomSeries lam s := by nlinarith
      calc ∑ k ∈ Finset.range (M + 1), negBinomTerm lam (s + 1) k
          = lam⁻¹ * (lam * ∑ k ∈ Finset.range (M + 1), negBinomTerm lam (s + 1) k) := by
              rw [← mul_assoc, inv_mul_cancel₀ hlam.1.ne', one_mul]
        _ ≤ lam⁻¹ * negBinomSeries lam s :=
              mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hlam.1.le)

/-- Base geometric evaluation `A_0(λ) = ∑_{k=0}^∞ (1 - λ)^k = λ⁻¹` for `λ ∈ (0, 1)`. -/
theorem negBinomSeries_zero {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    negBinomSeries lam 0 = lam⁻¹ := by
  have heq : (fun k : ℕ ↦ negBinomTerm lam 0 k) = fun k ↦ (1 - lam) ^ k := by ext k; simp
  rw [negBinomSeries_apply, heq,
    tsum_geometric_of_lt_one (by linarith [hlam.2]) (by linarith [hlam.1]), sub_sub_cancel]

/-- Pascal functional identity `A_{s+1} = (1 - λ) A_{s+1} + A_s` for `λ ∈ (0, 1)`. -/
theorem negBinomSeries_pascal_eq {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    negBinomSeries lam (s + 1) =
      (1 - lam) * negBinomSeries lam (s + 1) + negBinomSeries lam s := by
  have hs1 := summable_negBinomTerm hlam (s + 1)
  have hs0 := summable_negBinomTerm hlam s
  calc negBinomSeries lam (s + 1)
      = negBinomTerm lam (s + 1) 0 + ∑' m : ℕ, negBinomTerm lam (s + 1) (m + 1) := by
          rw [negBinomSeries_apply, hs1.tsum_eq_zero_add]
    _ = ∑' m : ℕ, ((1 - lam) * negBinomTerm lam (s + 1) m + negBinomTerm lam s m) := by
          rw [negBinomTerm_succ_zero, zero_add]; simp_rw [negBinomTerm_pascal_step]
    _ = (1 - lam) * negBinomSeries lam (s + 1) + negBinomSeries lam s := by
          rw [(hs1.mul_left (1 - lam)).tsum_add hs0, tsum_mul_left, ← negBinomSeries_apply,
            ← negBinomSeries_apply]

/-- Recurrence `A_{s+1} = λ⁻¹ A_s` deduced from Pascal's functional identity. -/
theorem negBinomSeries_succ {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    negBinomSeries lam (s + 1) = lam⁻¹ * negBinomSeries lam s := by
  have hmul : lam * negBinomSeries lam (s + 1) = negBinomSeries lam s := by
    linarith [negBinomSeries_pascal_eq hlam s]
  calc negBinomSeries lam (s + 1)
      = lam⁻¹ * (lam * negBinomSeries lam (s + 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlam.1.ne', one_mul]
    _ = lam⁻¹ * negBinomSeries lam s := by rw [hmul]

theorem negBinomSeries_eq {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    negBinomSeries lam s = (lam ^ (s + 1))⁻¹ := by
  induction s with
  | zero => rw [negBinomSeries_zero hlam, pow_one]
  | succ s ih => rw [negBinomSeries_succ hlam s, ih, pow_succ' lam (s + 1), mul_inv]

/-- Closed-form negative-binomial evaluation `∑'_{k=0}^∞ C(k, s) (1 - λ)^{k - s} = (λ^{s+1})⁻¹`
for `λ ∈ (0, 1)` and `s : ℕ`. -/
theorem tsum_choose_one_sub_pow {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    (∑' k : ℕ, (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s)) = (lam ^ (s + 1))⁻¹ := by
  simpa only [negBinomSeries_apply, negBinomTerm_apply] using negBinomSeries_eq hlam s

/-- Summability guard for the index-shifted series `m ↦ C(m + s, s) (1 - λ)^m`. -/
theorem summable_choose_add_one_sub_pow {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    Summable (fun m : ℕ ↦ (Nat.choose (m + s) s : ℝ) * (1 - lam) ^ m) := by
  simpa only [negBinomTerm_apply, Nat.add_sub_cancel] using
    (summable_nat_add_iff s).mpr (summable_negBinomTerm hlam s)

/-- Shifted negative-binomial identity `∑'_{m=0}^∞ C(m + s, s) (1 - λ)^m = (λ^{s+1})⁻¹`. -/
theorem tsum_choose_add_one_sub_pow {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    (∑' m : ℕ, (Nat.choose (m + s) s : ℝ) * (1 - lam) ^ m) = (lam ^ (s + 1))⁻¹ := by
  have hsplit := (summable_negBinomTerm hlam s).sum_add_tsum_nat_add s
  have hzero : ∑ k ∈ Finset.range s, negBinomTerm lam s k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ negBinomTerm_of_lt lam (Finset.mem_range.mp hk)
  rw [hzero, zero_add] at hsplit
  simpa only [negBinomTerm_apply, Nat.add_sub_cancel, tsum_choose_one_sub_pow hlam s] using hsplit

/-- Scaled identity `λ^s A_s(λ) = λ⁻¹` for `λ ∈ (0, 1)`. -/
theorem mul_pow_negBinomSeries {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    lam ^ s * negBinomSeries lam s = lam⁻¹ := by
  rw [negBinomSeries_eq hlam s, pow_succ, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero s hlam.1.ne'), one_mul]

/-- Partial-sum bound `λ^s ∑_{k=s}^{n-1} C(k, s) (1 - λ)^{k - s} ≤ λ⁻¹` for all `n : ℕ` and
`λ ∈ (0, 1)`. -/
theorem mul_pow_sum_Ico_choose_one_sub_pow_le {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (s n : ℕ) :
    lam ^ s * (∑ k ∈ Finset.Ico s n, (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s)) ≤ lam⁻¹ := by
  rw [← mul_pow_negBinomSeries hlam s]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam.1.le s)
  rw [negBinomSeries_apply]
  exact (summable_negBinomTerm hlam s).sum_le_tsum (Finset.Ico s n)
    fun k _ ↦ negBinomTerm_nonneg hlam.2.le s k

/-! ### 4. Upwind Nilpotent Shift Matrix, Truncation Bounds, and `ℓ^∞` `O(h)` Convergence -/

/-- Subdiagonal shift matrix `(N_M)_{p,q} = δ_{p-q, 1}` (`1` when `p = q + 1`, `0` otherwise). -/
def subdiagShiftMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun p q ↦ if p.val = q.val + 1 then 1 else 0

theorem subdiagShiftMatrix_def (M : ℕ) :
    subdiagShiftMatrix M = Matrix.of fun p q ↦ if p.val = q.val + 1 then 1 else 0 := by
  unfold subdiagShiftMatrix; rfl

@[simp, grind =] theorem subdiagShiftMatrix_apply (M : ℕ) (p q : Fin M) :
    subdiagShiftMatrix M p q = if p.val = q.val + 1 then 1 else 0 := by
  unfold subdiagShiftMatrix; rfl

/-- Exact entry formula `(N_M^j)_{p,q} = δ_{p-q, j}` (`1` when `p = q + j`, `0` otherwise). -/
theorem subdiagShiftMatrix_pow_apply (M j : ℕ) (p q : Fin M) :
    (subdiagShiftMatrix M ^ j) p q = if p.val = q.val + j then 1 else 0 := by
  induction j generalizing p q with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hv : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h); simp [hpq, hv]
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, subdiagShiftMatrix_apply]
    by_cases hpq : p.val = q.val + (j + 1)
    · let r₀ : Fin M := ⟨q.val + 1, by omega⟩
      simp only [hpq, ↓reduceIte]; rw [Finset.sum_eq_single r₀]
      · have hr₀ : q.val + (j + 1) = (q.val + 1) + j := by omega
        simp [r₀, hr₀]
      · intro r _ hne; have hne_val : r.val ≠ q.val + 1 := fun hv ↦ hne (Fin.ext hv); simp [hne_val]
      · intro habs; exact False.elim (habs (Finset.mem_univ r₀))
    · simp only [hpq, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : r.val = q.val + 1
      · have hpr : p.val ≠ (q.val + 1) + j := by omega
        simp [hr, hpr]
      · simp [hr]

theorem subdiagShiftMatrix_pow_eq_zero_of_le {M j : ℕ} (hj : M ≤ j) :
    subdiagShiftMatrix M ^ j = 0 := by
  ext p q; rw [subdiagShiftMatrix_pow_apply, Matrix.zero_apply, ite_eq_right_iff]; omega

theorem subdiagShiftMatrix_pow_self (M : ℕ) : subdiagShiftMatrix M ^ M = 0 :=
  subdiagShiftMatrix_pow_eq_zero_of_le le_rfl

/-- Nilpotency `N_M^M = 0` of the subdiagonal shift matrix `subdiagShiftMatrix M`. -/
theorem isNilpotent_subdiagShiftMatrix (M : ℕ) : IsNilpotent (subdiagShiftMatrix M) :=
  ⟨M, subdiagShiftMatrix_pow_self M⟩

/-- Linear upwind propagation matrix `(1 - λ) I_M + λ N_M`. -/
def upwindMatrix (M : ℕ) (lam : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (1 - lam) • (1 : Matrix (Fin M) (Fin M) ℝ) + lam • subdiagShiftMatrix M

theorem upwindMatrix_def (M : ℕ) (lam : ℝ) :
    upwindMatrix M lam =
      (1 - lam) • (1 : Matrix (Fin M) (Fin M) ℝ) + lam • subdiagShiftMatrix M := by
  unfold upwindMatrix; rfl

@[simp, grind =] theorem upwindMatrix_apply (M : ℕ) (lam : ℝ) (p q : Fin M) :
    upwindMatrix M lam p q =
      (1 - lam) * (if p = q then 1 else 0) + lam * (if p.val = q.val + 1 then 1 else 0) := by
  unfold upwindMatrix; simp [Matrix.one_apply]

/-- One time step of the inflow upwind scheme `u_i^{n+1} = (1 - λ) u_i^n + λ u_{i-1}^n` with
prescribed inflow boundary value `u_0^n = g_n` at `i = 0` (`x_1`). -/
def upwindBoundaryStep {M : ℕ} (lam g_n : ℝ) (u_n : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦
    if hi : i.val = 0 then (1 - lam) * u_n i + lam * g_n
    else (1 - lam) * u_n i + lam * u_n ⟨i.val - 1, by omega⟩

theorem upwindBoundaryStep_def {M : ℕ} (lam g_n : ℝ) :
    upwindBoundaryStep (M := M) lam g_n = fun u_n i ↦
      if hi : i.val = 0 then (1 - lam) * u_n i + lam * g_n
      else (1 - lam) * u_n i + lam * u_n ⟨i.val - 1, by omega⟩ := by
  unfold upwindBoundaryStep; rfl

@[simp, grind =] theorem upwindBoundaryStep_apply {M : ℕ} (lam g_n : ℝ) (u_n : Fin M → ℝ)
    (i : Fin M) :
    upwindBoundaryStep lam g_n u_n i =
      if hi : i.val = 0 then (1 - lam) * u_n i + lam * g_n
      else (1 - lam) * u_n i + lam * u_n ⟨i.val - 1, by omega⟩ := by
  unfold upwindBoundaryStep; rfl

/-- Non-autonomous inflow upwind rollout `u^{n+1} = upwindBoundaryStep λ g_n u^n` for time-varying
boundary data `g : ℕ → ℝ`. -/
def upwindAdvectionRollout {M : ℕ} (lam : ℝ) (g : ℕ → ℝ) (u₀ : Fin M → ℝ) : ℕ → (Fin M → ℝ)
  | 0 => u₀
  | n + 1 => upwindBoundaryStep lam (g n) (upwindAdvectionRollout lam g u₀ n)

@[simp, grind =] theorem upwindAdvectionRollout_zero {M : ℕ} (lam : ℝ) (g : ℕ → ℝ)
    (u₀ : Fin M → ℝ) : upwindAdvectionRollout lam g u₀ 0 = u₀ := by
  unfold upwindAdvectionRollout; rfl

@[simp, grind =] theorem upwindAdvectionRollout_succ {M : ℕ} (lam : ℝ) (g : ℕ → ℝ)
    (u₀ : Fin M → ℝ) (n : ℕ) :
    upwindAdvectionRollout lam g u₀ (n + 1) =
      upwindBoundaryStep lam (g n) (upwindAdvectionRollout lam g u₀ n) := by
  conv_lhs => unfold upwindAdvectionRollout

theorem upwindAdvectionRollout_def {M : ℕ} (lam : ℝ) (g : ℕ → ℝ) (u₀ : Fin M → ℝ) :
    upwindAdvectionRollout lam g u₀ 0 = u₀ ∧
      ∀ n : ℕ, upwindAdvectionRollout lam g u₀ (n + 1) =
        upwindBoundaryStep lam (g n) (upwindAdvectionRollout lam g u₀ n) :=
  ⟨upwindAdvectionRollout_zero lam g u₀, upwindAdvectionRollout_succ lam g u₀⟩

theorem upwindAdvectionRollout_const_eq_schemeRollout {M : ℕ} (lam g₀ : ℝ) (u₀ : Fin M → ℝ)
    (n : ℕ) :
    upwindAdvectionRollout lam (fun _ ↦ g₀) u₀ n =
      schemeRollout (upwindBoundaryStep lam g₀) u₀ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Exact linearity of differences of `upwindBoundaryStep`: the inhomogeneous boundary datum `g_n`
cancels and leaves `(upwindMatrix M lam).mulVec (v_n - u_n)`. -/
theorem upwindBoundaryStep_sub_eq_mulVec {M : ℕ} (lam g_n : ℝ) (v_n u_n : Fin M → ℝ) :
    upwindBoundaryStep lam g_n v_n - upwindBoundaryStep lam g_n u_n =
      (upwindMatrix M lam).mulVec (v_n - u_n) := by
  ext i
  rw [Pi.sub_apply, upwindBoundaryStep_apply, upwindBoundaryStep_apply, upwindMatrix_def,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul]
  have hmv : (subdiagShiftMatrix M).mulVec (v_n - u_n) i =
      ∑ q : Fin M, (if i.val = q.val + 1 then (1 : ℝ) else 0) * (v_n q - u_n q) := rfl
  rw [hmv]
  by_cases hi : i.val = 0
  · have hsum : ∑ q : Fin M, (if i.val = q.val + 1 then (1 : ℝ) else 0) * (v_n q - u_n q) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by simp [hi]
    rw [hsum]; simp only [hi, ↓reduceDIte]; ring
  · let q₀ : Fin M := ⟨i.val - 1, by omega⟩
    have hsum : ∑ q : Fin M, (if i.val = q.val + 1 then (1 : ℝ) else 0) * (v_n q - u_n q) =
        v_n q₀ - u_n q₀ := by
      rw [Finset.sum_eq_single q₀]
      · have hq₀ : i.val = q₀.val + 1 := by change i.val = (i.val - 1) + 1; omega
        simp [hq₀]
      · intro q _ hne
        have hne_val : i.val ≠ q.val + 1 :=
          fun hv ↦ hne (Fin.ext (by change q.val = i.val - 1; omega))
        simp [hne_val]
      · intro habs; exact False.elim (habs (Finset.mem_univ q₀))
    rw [hsum]; simp only [hi, ↓reduceDIte, q₀]; ring

private lemma upwindBoundaryStep_coord_eq_add_clm {M : ℕ} (lam g_n : ℝ) (i : Fin M) :
    (fun w : Fin M → ℝ ↦ upwindBoundaryStep lam g_n w i) =
      fun w ↦ upwindBoundaryStep lam g_n 0 i +
        (∑ q : Fin M, upwindMatrix M lam i q •
          (ContinuousLinearMap.proj q : (Fin M → ℝ) →L[ℝ] ℝ)) w := by
  ext w
  have hsub := congr_fun (upwindBoundaryStep_sub_eq_mulVec lam g_n w 0) i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, sub_zero] at hsub
  have hLi : (∑ q : Fin M, upwindMatrix M lam i q •
      (ContinuousLinearMap.proj q : (Fin M → ℝ) →L[ℝ] ℝ)) w =
      ∑ q : Fin M, upwindMatrix M lam i q * w q := by simp [smul_eq_mul]
  linarith

/-- Smoothness of the affine inflow upwind step `upwindBoundaryStep lam g_n`. -/
theorem contDiff_upwindBoundaryStep {M : ℕ} (lam g_n : ℝ) (k : ℕ∞ω) :
    ContDiff ℝ k (upwindBoundaryStep (M := M) lam g_n) := by
  rw [contDiff_pi]; intro i; rw [upwindBoundaryStep_coord_eq_add_clm lam g_n i]
  exact contDiff_const.add
    (∑ q : Fin M, upwindMatrix M lam i q •
      (ContinuousLinearMap.proj q : (Fin M → ℝ) →L[ℝ] ℝ)).contDiff

/-- For the affine upwind operator `upwindBoundaryStep lam g_n`, every secant Jacobian matrix
`B_n = ∫_0^1 H'(u_n + s(v_n - u_n)) ds` equals `(1 - λ) I_M + λ N_M`. -/
theorem secantJacobianMatrix_upwindBoundaryStep {M : ℕ} (lam g_n : ℝ) (u_n v_n : Fin M → ℝ) :
    secantJacobianMatrix (upwindBoundaryStep lam g_n) u_n v_n = upwindMatrix M lam := by
  ext i j
  let L_i : (Fin M → ℝ) →L[ℝ] ℝ :=
    ∑ q : Fin M, upwindMatrix M lam i q • ContinuousLinearMap.proj q
  have hfderiv : ∀ x : Fin M → ℝ,
      fderiv ℝ (fun w ↦ upwindBoundaryStep lam g_n w i) x (Pi.single j (1 : ℝ)) =
        upwindMatrix M lam i j := fun x ↦ by
    rw [upwindBoundaryStep_coord_eq_add_clm lam g_n i,
      ((L_i.hasFDerivAt).const_add (upwindBoundaryStep lam g_n 0 i)).fderiv]
    simp [L_i, Pi.single_apply, smul_eq_mul]
  rw [secantJacobianMatrix_apply]; simp_rw [hfderiv]; simp

/-- Exact linear upwind global error recurrence `e^{n+1} = ((1 - λ) I_M + λ N_M) e^n + f^n`. -/
theorem upwind_error_recurrence {M : ℕ} (lam : ℝ) (g : ℕ → ℝ) (v : ℕ → (Fin M → ℝ))
    (u₀ : Fin M → ℝ) (n : ℕ) :
    globalError v (upwindAdvectionRollout lam g u₀) (n + 1) =
      (upwindMatrix M lam).mulVec (globalError v (upwindAdvectionRollout lam g u₀) n) +
      localTruncationError (upwindBoundaryStep lam (g n)) v n := by
  rw [globalError_apply, upwindAdvectionRollout_succ, localTruncationError_apply,
    globalError_apply, ← upwindBoundaryStep_sub_eq_mulVec lam (g n) (v n)]
  abel

/-- Binomial matrix-power entry formula for `(upwindMatrix M lam ^ m)_{p,q}`. -/
theorem upwindMatrix_pow_apply (M : ℕ) (lam : ℝ) (m : ℕ) (p q : Fin M) :
    (upwindMatrix M lam ^ m) p q =
      if q ≤ p then
        lam ^ (p.val - q.val) * (Nat.choose m (p.val - q.val) : ℝ) *
          (1 - lam) ^ (m - (p.val - q.val))
      else 0 := by
  have hcomm : Commute (lam • subdiagShiftMatrix M)
      ((1 - lam) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
    rw [Commute, SemiconjBy, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul]
  have hpow : upwindMatrix M lam ^ m =
      (lam • subdiagShiftMatrix M + (1 - lam) • (1 : Matrix (Fin M) (Fin M) ℝ)) ^ m := by
    rw [upwindMatrix_def, add_comm]
  rw [hpow, hcomm.add_pow, Matrix.sum_apply]
  have hterm : ∀ j : ℕ,
      ((lam • subdiagShiftMatrix M) ^ j *
        ((1 - lam) • (1 : Matrix (Fin M) (Fin M) ℝ)) ^ (m - j) *
        (m.choose j : Matrix (Fin M) (Fin M) ℝ)) p q =
      lam ^ j * (Nat.choose m j : ℝ) * (1 - lam) ^ (m - j) *
        (if p.val = q.val + j then 1 else 0) := fun j ↦ by
    have hcast : (m.choose j : Matrix (Fin M) (Fin M) ℝ) =
        (m.choose j : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
      ext r s; rw [Matrix.natCast_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hrs : r = s <;> simp [hrs]
    rw [smul_pow, smul_pow, one_pow, hcast]
    simp only [Algebra.mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul,
      subdiagShiftMatrix_pow_apply]; ring
  simp_rw [hterm]
  by_cases hqp : q ≤ p
  · simp only [hqp, ↓reduceIte]
    have hqp_val : q.val ≤ p.val := hqp
    by_cases hjm : p.val - q.val ≤ m
    · rw [Finset.sum_eq_single (p.val - q.val)]
      · have hpq : p.val = q.val + (p.val - q.val) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpq), mul_one]
      · intro j _ hjne; have hpq : p.val ≠ q.val + j := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpq h), mul_zero]
      · intro habs; exact False.elim (habs (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)))
    · have hlt : m < p.val - q.val := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpq : p.val ≠ q.val + j := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpq h), mul_zero]
  · simp only [hqp, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hlt : p.val < q.val := not_le.mp hqp
    have hpq : p.val ≠ q.val + j := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpq h), mul_zero]

/-- Exact entrywise global error formula for the linear upwind recurrence with `e 0 = 0`. -/
theorem upwind_global_error_entry_eq {M : ℕ} {lam : ℝ} {e f : ℕ → (Fin M → ℝ)} {n : ℕ}
    (he0 : e 0 = 0) (hrec : ∀ k < n, e (k + 1) = (upwindMatrix M lam).mulVec (e k) + f k)
    (p : Fin M) :
    e n p = ∑ q ∈ Finset.Iic p, ∑ k ∈ Finset.Ico (p.val - q.val) n,
      lam ^ (p.val - q.val) * (Nat.choose k (p.val - q.val) : ℝ) *
        (1 - lam) ^ (k - (p.val - q.val)) * f (n - 1 - k) q := by
  rw [duhamel_transitionMatrixProd_entry (fun _ ↦ upwindMatrix M lam) e f he0 hrec p]
  have hpow : ∀ k ∈ Finset.range n,
      (∑ q : Fin M, transitionMatrixProd (fun _ ↦ upwindMatrix M lam) (k + 1) n p q * f k q) =
        ∑ q : Fin M, (upwindMatrix M lam ^ (n - 1 - k)) p q * f k q := fun k _ ↦ by
    have hsub : n - (k + 1) = n - 1 - k := by omega
    rw [transitionMatrixProd_const (fun _ ↦ rfl) (k + 1) n, hsub]
  rw [Finset.sum_congr rfl hpow, ← Finset.sum_range_reflect]
  have hreflect : ∀ k ∈ Finset.range n,
      (∑ q : Fin M, (upwindMatrix M lam ^ (n - 1 - (n - 1 - k))) p q * f (n - 1 - k) q) =
        ∑ q : Fin M, (upwindMatrix M lam ^ k) p q * f (n - 1 - k) q := fun k hk ↦ by
    have hlt : k < n := Finset.mem_range.mp hk
    have hkk : n - 1 - (n - 1 - k) = k := by omega
    rw [hkk]
  rw [Finset.sum_congr rfl hreflect, Finset.sum_comm]
  have hIic : (Finset.univ : Finset (Fin M)) =
      Finset.Iic p ∪ (Finset.univ \ Finset.Iic p) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  rw [hIic, Finset.sum_union (Finset.disjoint_sdiff)]
  have hzero_above : ∑ q ∈ Finset.univ \ Finset.Iic p,
      ∑ k ∈ Finset.range n, (upwindMatrix M lam ^ k) p q * f (n - 1 - k) q = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬ (q ≤ p) := by simpa [Finset.mem_Iic] using (Finset.mem_sdiff.mp hq).2
    rw [upwindMatrix_pow_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_mul]
  rw [hzero_above, add_zero]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqp : q ≤ p := Finset.mem_Iic.mp hq
  have hterm_qp : ∀ k : ℕ, (upwindMatrix M lam ^ k) p q =
      lam ^ (p.val - q.val) * (Nat.choose k (p.val - q.val) : ℝ) *
        (1 - lam) ^ (k - (p.val - q.val)) := fun k ↦ by
    rw [upwindMatrix_pow_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hqp)]
  simp_rw [hterm_qp]
  by_cases hsn : p.val - q.val ≤ n
  · have hrange : Finset.range n =
        Finset.range (p.val - q.val) ∪ Finset.Ico (p.val - q.val) n := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact absurd (Finset.mem_Ico.mp hk2).1 (not_le.mpr (Finset.mem_range.mp hk1)))]
    have hlow : ∑ k ∈ Finset.range (p.val - q.val),
        lam ^ (p.val - q.val) * (Nat.choose k (p.val - q.val) : ℝ) *
          (1 - lam) ^ (k - (p.val - q.val)) * f (n - 1 - k) q = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
    rw [hlow, zero_add]
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : k < p.val - q.val := (Finset.mem_range.mp hk).trans (not_le.mp hsn)
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Constant-in-time local error specialization factoring `f₀ q` out of the `k`-sum. -/
theorem upwind_global_error_entry_const_eq {M : ℕ} {lam : ℝ} {e f : ℕ → (Fin M → ℝ)}
    {f₀ : Fin M → ℝ} {n : ℕ} (he0 : e 0 = 0)
    (hrec : ∀ k < n, e (k + 1) = (upwindMatrix M lam).mulVec (e k) + f k)
    (hf₀ : ∀ m < n, f m = f₀) (p : Fin M) :
    e n p = ∑ q ∈ Finset.Iic p,
      (lam ^ (p.val - q.val) * ∑ k ∈ Finset.Ico (p.val - q.val) n,
        (Nat.choose k (p.val - q.val) : ℝ) * (1 - lam) ^ (k - (p.val - q.val))) * f₀ q := by
  rw [upwind_global_error_entry_eq he0 hrec p]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : n - 1 - k < n := by have hklt : k < n := (Finset.mem_Ico.mp hk).2; omega
  rw [hf₀ (n - 1 - k) hlt]; ring

/-- Cell-center spatial coordinate `x_j = (j + 1/2) h` (`j = 0, ..., M - 1`, matching 1-indexed
`x_1 = h/2, ..., x_M = (M - 1/2) h`). -/
noncomputable def cellCenter {M : ℕ} (h : ℝ) (j : Fin M) : ℝ := ((j.val : ℝ) + 1 / 2) * h
theorem cellCenter_def {M : ℕ} (h : ℝ) :
    cellCenter (M := M) h = fun j ↦ ((j.val : ℝ) + 1 / 2) * h := by unfold cellCenter; rfl
@[simp, grind =] theorem cellCenter_apply {M : ℕ} (h : ℝ) (j : Fin M) :
    cellCenter h j = ((j.val : ℝ) + 1 / 2) * h := by unfold cellCenter; rfl

/-- Exact smooth trace `v_j^n = φ(x_j - t_n)` for `u_t + u_x = 0` (`u(x, t) = φ(x - t)`). -/
noncomputable def advectionExactTrace {M : ℕ} (φ : ℝ → ℝ) (lam h : ℝ) (n : ℕ) (j : Fin M) : ℝ :=
  φ (cellCenter h j - (n : ℝ) * (lam * h))

theorem advectionExactTrace_def {M : ℕ} (φ : ℝ → ℝ) (lam h : ℝ) :
    advectionExactTrace (M := M) φ lam h =
      fun (n : ℕ) (j : Fin M) ↦ φ (cellCenter h j - (n : ℝ) * (lam * h)) := by
  unfold advectionExactTrace; rfl

@[simp, grind =] theorem advectionExactTrace_apply {M : ℕ} (φ : ℝ → ℝ) (lam h : ℝ) (n : ℕ)
    (j : Fin M) :
    advectionExactTrace φ lam h n j = φ (cellCenter h j - (n : ℝ) * (lam * h)) := by
  unfold advectionExactTrace; rfl

/-- Prescribed inflow boundary datum `g(t_n) = u(0, t_n) = φ(-t_n)` at `x = 0`. -/
def advectionBoundaryData (φ : ℝ → ℝ) (lam h : ℝ) (n : ℕ) : ℝ := φ (-((n : ℝ) * (lam * h)))
theorem advectionBoundaryData_def (φ : ℝ → ℝ) (lam h : ℝ) :
    advectionBoundaryData φ lam h = fun (n : ℕ) ↦ φ (-((n : ℝ) * (lam * h))) := by
  unfold advectionBoundaryData; rfl
@[simp, grind =] theorem advectionBoundaryData_apply (φ : ℝ → ℝ) (lam h : ℝ) (n : ℕ) :
    advectionBoundaryData φ lam h n = φ (-((n : ℝ) * (lam * h))) := by
  unfold advectionBoundaryData; rfl

private lemma abs_sub_linear_le_half_second_deriv {φ : ℝ → ℝ} {a b x y B₂ : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (_hB₂_nonneg : 0 ≤ B₂)
    (hB₂ : ∀ ζ ∈ Set.Icc a b, |iteratedDeriv 2 φ ζ| ≤ B₂) :
    |φ y - φ x - (y - x) * deriv φ x| ≤ (1 / 2) * B₂ * (y - x) ^ 2 := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv φ) := by
    have hcd1 : ContDiff ℝ 1 (deriv φ) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hφ; exact hφ.2.2
    exact hcd1.differentiable one_ne_zero
  let seg : ℝ → ℝ := fun s ↦ x + s * (y - x)
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ Set.Icc a b := fun s hs ↦ by
    refine ⟨?_, ?_⟩ <;> dsimp [seg] <;> nlinarith [hx.1, hx.2, hy.1, hy.2, hs.1, hs.2]
  have hftc1 : ∫ s in (0 : ℝ)..1,
      (deriv φ (seg s) - deriv φ x) * (y - x) = φ y - φ x - (y - x) * deriv φ x := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ φ (seg t) - t * ((y - x) * deriv φ x))
          ((deriv φ (seg s) - deriv φ x) * (y - x)) s := fun s _ ↦ by
      have hs1 : HasDerivAt seg (y - x) s :=
        (((hasDerivAt_id s).mul_const (y - x)).const_add x).congr_deriv (one_mul _)
      have hs2 : HasDerivAt (fun t ↦ φ (seg t)) (deriv φ (seg s) * (y - x)) s :=
        (hd1 (seg s)).hasDerivAt.comp s hs1
      have hs3 : HasDerivAt (fun t ↦ t * ((y - x) * deriv φ x)) ((y - x) * deriv φ x) s :=
        ((hasDerivAt_id s).mul_const ((y - x) * deriv φ x)).congr_deriv (one_mul _)
      exact (hs2.sub hs3).congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun s ↦ (deriv φ (seg s) - deriv φ x) * (y - x)) MeasureTheory.volume 0 1 :=
      (((hd2.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
        continuous_const).mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [seg, one_mul, zero_mul, add_zero]
    ring
  have hpnt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |(deriv φ (seg s) - deriv φ x) * (y - x)| ≤ B₂ * (y - x) ^ 2 * s := fun s hs ↦ by
    have hmvt : ‖deriv φ (seg s) - deriv φ x‖ ≤ B₂ * ‖seg s - x‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (fun ζ _ ↦ hd2 ζ)
        (fun ζ hζ ↦ ?_) (convex_Icc a b) hx (hseg_mem s hs)
      have h2 : deriv (deriv φ) = iteratedDeriv 2 φ := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [Real.norm_eq_abs, h2]; exact hB₂ ζ hζ
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hseg_diff : |seg s - x| = s * |y - x| := by
      dsimp [seg]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
    rw [abs_mul]
    calc |deriv φ (seg s) - deriv φ x| * |y - x|
        ≤ (B₂ * (s * |y - x|)) * |y - x| := by
            rw [← hseg_diff]; exact mul_le_mul_of_nonneg_right hmvt (abs_nonneg _)
      _ = B₂ * (|y - x| ^ 2) * s := by ring
      _ = B₂ * (y - x) ^ 2 * s := by rw [sq_abs]
  rw [← hftc1, ← Real.norm_eq_abs]
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ B₂ * (y - x) ^ 2 * s)
      MeasureTheory.volume 0 1 := (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hle_int := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hpnt s ⟨hs.1.le, hs.2⟩) hint_rhs
  have hint_eval : ∫ s in (0 : ℝ)..1, B₂ * (y - x) ^ 2 * s = (1 / 2) * B₂ * (y - x) ^ 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (1 / 2) * B₂ * (y - x) ^ 2 * t ^ 2)
          (B₂ * (y - x) ^ 2 * s) s := fun s _ ↦
      ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * B₂ * (y - x) ^ 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_rhs]; ring
  linarith [hle_int, hint_eval]

/-- First-order `O(h)` local truncation bound at the inflow boundary node `j = 0` (`x_1 = h/2`). -/
theorem advection_localTruncationError_zero_le {M : ℕ} {φ : ℝ → ℝ} {lam h T L B₁ : ℝ} {n k : ℕ}
    {j : Fin M} (hφ : ContDiff ℝ 1 φ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h)
    (hMh : (M : ℝ) * h ≤ L) (hnT : (n : ℝ) * (lam * h) ≤ T) (hkn : k < n) (hj : j.val = 0)
    (hB₁ : ∀ ζ ∈ Set.Icc (-T) L, |deriv φ ζ| ≤ B₁) :
    |localTruncationError (upwindBoundaryStep lam (advectionBoundaryData φ lam h k))
        (advectionExactTrace φ lam h) k j| ≤ ((3 / 2) * B₁) * h := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hL_nonneg : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg M) hh.le) hMh
  have htk_nn : 0 ≤ (k : ℝ) * (lam * h) := mul_nonneg (Nat.cast_nonneg k) (mul_pos hlam.1 hh).le
  have htk1_le : ((k + 1 : ℕ) : ℝ) * (lam * h) ≤ T := by
    have hkn1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkn
    exact (mul_le_mul_of_nonneg_right hkn1 (mul_pos hlam.1 hh).le).trans hnT
  have htk1_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (lam * h) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_pos hlam.1 hh).le
  have hhL : h ≤ L := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.pos
    nlinarith
  let ξ : ℝ := (1 / 2) * h - (k : ℝ) * (lam * h)
  let ξ₁ : ℝ := (1 / 2) * h - ((k + 1 : ℕ) : ℝ) * (lam * h)
  let ξ₀ : ℝ := -((k : ℝ) * (lam * h))
  have hξ_mem : ξ ∈ Set.Icc (-T) L := by
    refine ⟨?_, ?_⟩ <;> dsimp [ξ] <;> push_cast at htk1_le <;>
      linarith [mul_pos hlam.1 hh, htk_nn, hhL, hh]
  have hξ₁_mem : ξ₁ ∈ Set.Icc (-T) L := by
    refine ⟨?_, ?_⟩ <;> dsimp [ξ₁] <;> linarith [htk1_le, htk1_nn, hhL, hh]
  have hξ₀_mem : ξ₀ ∈ Set.Icc (-T) L := by
    refine ⟨?_, ?_⟩ <;> dsimp [ξ₀] <;> push_cast at htk1_le <;>
      linarith [mul_pos hlam.1 hh, htk_nn, hL_nonneg]
  have hB₁_nonneg : 0 ≤ B₁ := le_trans (abs_nonneg _) (hB₁ ξ hξ_mem)
  have hmvt1 : |φ ξ₁ - φ ξ| ≤ B₁ * |ξ₁ - ξ| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (fun ζ _ ↦ hd1 ζ)
        (fun ζ hζ ↦ by rw [Real.norm_eq_abs]; exact hB₁ ζ hζ) (convex_Icc (-T) L) hξ_mem hξ₁_mem
  have hmvt2 : |φ ξ₀ - φ ξ| ≤ B₁ * |ξ₀ - ξ| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (fun ζ _ ↦ hd1 ζ)
        (fun ζ hζ ↦ by rw [Real.norm_eq_abs]; exact hB₁ ζ hζ) (convex_Icc (-T) L) hξ_mem hξ₀_mem
  have hdiff1 : |ξ₁ - ξ| = lam * h := by
    have heq : ξ₁ - ξ = -(lam * h) := by dsimp [ξ₁, ξ]; push_cast; ring
    rw [heq, abs_neg, abs_of_pos (mul_pos hlam.1 hh)]
  have hdiff2 : |ξ₀ - ξ| = (1 / 2) * h := by
    have heq : ξ₀ - ξ = -((1 / 2) * h) := by dsimp [ξ₀, ξ]; ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
  have hval : localTruncationError (upwindBoundaryStep lam (advectionBoundaryData φ lam h k))
      (advectionExactTrace φ lam h) k j = (φ ξ₁ - φ ξ) - lam * (φ ξ₀ - φ ξ) := by
    simp only [localTruncationError_apply, Pi.sub_apply, advectionExactTrace_apply,
      upwindBoundaryStep_apply, advectionBoundaryData_apply, cellCenter_apply, hj, ↓reduceDIte,
      CharP.cast_eq_zero, zero_add]
    dsimp [ξ, ξ₁, ξ₀]; ring
  rw [hval]
  calc |(φ ξ₁ - φ ξ) - lam * (φ ξ₀ - φ ξ)|
      ≤ |φ ξ₁ - φ ξ| + |lam * (φ ξ₀ - φ ξ)| := abs_sub _ _
    _ = |φ ξ₁ - φ ξ| + lam * |φ ξ₀ - φ ξ| := by rw [abs_mul, abs_of_pos hlam.1]
    _ ≤ B₁ * (lam * h) + lam * (B₁ * ((1 / 2) * h)) := by
          rw [← hdiff1, ← hdiff2]
          exact add_le_add hmvt1 (mul_le_mul_of_nonneg_left hmvt2 hlam.1.le)
    _ = lam * ((3 / 2) * B₁ * h) := by ring
    _ ≤ 1 * ((3 / 2) * B₁ * h) := mul_le_mul_of_nonneg_right hlam.2.le (by positivity)
    _ = ((3 / 2) * B₁) * h := by ring

/-- Second-order `O(h^2)` local truncation bound at interior nodes `j ≥ 1` (`x_2, ..., x_M`). -/
theorem advection_localTruncationError_pos_le {M : ℕ} {φ : ℝ → ℝ} {lam h T L B₂ : ℝ} {n k : ℕ}
    {j : Fin M} (hφ : ContDiff ℝ 2 φ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h)
    (hMh : (M : ℝ) * h ≤ L) (hnT : (n : ℝ) * (lam * h) ≤ T) (hkn : k < n) (hj : 1 ≤ j.val)
    (hB₂ : ∀ ζ ∈ Set.Icc (-T) L, |iteratedDeriv 2 φ ζ| ≤ B₂) :
    |localTruncationError (upwindBoundaryStep lam (advectionBoundaryData φ lam h k))
        (advectionExactTrace φ lam h) k j| ≤ B₂ * h ^ 2 := by
  have htk_nn : 0 ≤ (k : ℝ) * (lam * h) := mul_nonneg (Nat.cast_nonneg k) (mul_pos hlam.1 hh).le
  have htk1_le : ((k + 1 : ℕ) : ℝ) * (lam * h) ≤ T := by
    have hkn1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkn
    exact (mul_le_mul_of_nonneg_right hkn1 (mul_pos hlam.1 hh).le).trans hnT
  have htk1_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (lam * h) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_pos hlam.1 hh).le
  have hjhL : ((j.val : ℝ) + 1 / 2) * h ≤ L := by
    have hjlt : (j.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    nlinarith
  have hj1 : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj
  have hjpos : 0 ≤ ((j.val : ℝ) + 1 / 2) * h := by nlinarith
  have hjpred_lt : j.val - 1 < M := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
  have hjm1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) hj)
  let ξ : ℝ := cellCenter h j - (k : ℝ) * (lam * h)
  let ξ₁ : ℝ := cellCenter h j - ((k + 1 : ℕ) : ℝ) * (lam * h)
  let ξ_prev : ℝ := cellCenter h ⟨j.val - 1, hjpred_lt⟩ - (k : ℝ) * (lam * h)
  have hξ_mem : ξ ∈ Set.Icc (-T) L := by
    refine ⟨?_, ?_⟩ <;> dsimp [ξ] <;> rw [cellCenter_apply] <;> push_cast at htk1_le <;>
      linarith [mul_pos hlam.1 hh, htk_nn, hjhL, hjpos]
  have hξ₁_mem : ξ₁ ∈ Set.Icc (-T) L := by
    refine ⟨?_, ?_⟩ <;> dsimp [ξ₁] <;> rw [cellCenter_apply] <;>
      linarith [htk1_le, htk1_nn, hjhL, hjpos]
  have hξ_prev_mem : ξ_prev ∈ Set.Icc (-T) L := by
    have hjprev_pos : 0 ≤ ((j.val : ℝ) - 1 + 1 / 2) * h := by nlinarith
    have hjprev_le : ((j.val : ℝ) - 1 + 1 / 2) * h ≤ L := by linarith
    refine ⟨?_, ?_⟩ <;> dsimp [ξ_prev] <;> rw [cellCenter_apply, hjm1] <;> push_cast at htk1_le <;>
      linarith [mul_pos hlam.1 hh, htk_nn, hjprev_pos, hjprev_le]
  have hB₂_nonneg : 0 ≤ B₂ := le_trans (abs_nonneg _) (hB₂ ξ hξ_mem)
  have hstep1 : ξ₁ - ξ = -(lam * h) := by dsimp [ξ₁, ξ]; push_cast; ring
  have hstep2 : ξ_prev - ξ = -h := by
    dsimp [ξ_prev, ξ]; rw [cellCenter_apply, cellCenter_apply, hjm1]; ring
  have ht1 := abs_sub_linear_le_half_second_deriv hφ hξ_mem hξ₁_mem hB₂_nonneg hB₂
  have ht2 := abs_sub_linear_le_half_second_deriv hφ hξ_mem hξ_prev_mem hB₂_nonneg hB₂
  rw [hstep1] at ht1; rw [hstep2] at ht2
  have hjne : j.val ≠ 0 := by omega
  have hval : localTruncationError (upwindBoundaryStep lam (advectionBoundaryData φ lam h k))
      (advectionExactTrace φ lam h) k j =
        (φ ξ₁ - φ ξ - (-(lam * h)) * deriv φ ξ) -
          lam * (φ ξ_prev - φ ξ - (-h) * deriv φ ξ) := by
    simp only [localTruncationError_apply, Pi.sub_apply, advectionExactTrace_apply,
      upwindBoundaryStep_apply, hjne, ↓reduceDIte]
    dsimp [ξ, ξ₁, ξ_prev]; ring
  rw [hval]
  calc |(φ ξ₁ - φ ξ - -(lam * h) * deriv φ ξ) - lam * (φ ξ_prev - φ ξ - -h * deriv φ ξ)|
      ≤ |φ ξ₁ - φ ξ - -(lam * h) * deriv φ ξ| + |lam * (φ ξ_prev - φ ξ - -h * deriv φ ξ)| :=
          abs_sub _ _
    _ = |φ ξ₁ - φ ξ - -(lam * h) * deriv φ ξ| + lam * |φ ξ_prev - φ ξ - -h * deriv φ ξ| := by
          rw [abs_mul, abs_of_pos hlam.1]
    _ ≤ (1 / 2) * B₂ * (-(lam * h)) ^ 2 + lam * ((1 / 2) * B₂ * (-h) ^ 2) :=
          add_le_add ht1 (mul_le_mul_of_nonneg_left ht2 hlam.1.le)
    _ = ((1 / 2) * lam * (1 + lam)) * (B₂ * h ^ 2) := by ring
    _ ≤ 1 * (B₂ * h ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB₂_nonneg (sq_nonneg h))
          nlinarith [hlam.1, hlam.2]
    _ = B₂ * h ^ 2 := one_mul _

/-- Entrywise `ℓ^∞` `O(h)` global upwind error bound (`|e_p^n| ≤ (A_1 h + p A h^2) / λ ≤
(A_1 h + M A h^2) / λ`) when node `0` has `O(h)` local error and nodes `q ≥ 1` have `O(h^2)`
local error. -/
theorem upwind_linfty_error_entry_le {M n : ℕ} {lam h A₁ A : ℝ} {e f : ℕ → (Fin M → ℝ)}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h) (hA₁ : 0 ≤ A₁) (hA : 0 ≤ A)
    (he0 : e 0 = 0) (hrec : ∀ k < n, e (k + 1) = (upwindMatrix M lam).mulVec (e k) + f k)
    (hf : ∀ k < n, ∀ q : Fin M, (q.val = 0 → |f k q| ≤ A₁ * h) ∧
      (1 ≤ q.val → |f k q| ≤ A * h ^ 2))
    (p : Fin M) :
    |e n p| ≤ (A₁ * h + (p.val : ℝ) * A * h ^ 2) / lam ∧
      (A₁ * h + (p.val : ℝ) * A * h ^ 2) / lam ≤ (A₁ * h + (M : ℝ) * A * h ^ 2) / lam := by
  have hsecond : (A₁ * h + (p.val : ℝ) * A * h ^ 2) / lam ≤
      (A₁ * h + (M : ℝ) * A * h ^ 2) / lam := by
    refine div_le_div_of_nonneg_right ?_ hlam.1.le
    have hpM : (p.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast p.isLt.le
    nlinarith [mul_nonneg hA (sq_nonneg h)]
  refine ⟨?_, hsecond⟩; rw [upwind_global_error_entry_eq he0 hrec p]
  let Bq : Fin M → ℝ := fun q ↦ if q.val = 0 then A₁ * h else A * h ^ 2
  have hBq_nonneg : ∀ q : Fin M, 0 ≤ Bq q := fun q ↦ by dsimp [Bq]; split_ifs <;> positivity
  have hinner : ∀ q ∈ Finset.Iic p,
      |∑ k ∈ Finset.Ico (p.val - q.val) n,
        lam ^ (p.val - q.val) * (Nat.choose k (p.val - q.val) : ℝ) *
          (1 - lam) ^ (k - (p.val - q.val)) * f (n - 1 - k) q| ≤ lam⁻¹ * Bq q := fun q _ ↦ by
    let s : ℕ := p.val - q.val
    calc |∑ k ∈ Finset.Ico s n,
            lam ^ s * (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s) * f (n - 1 - k) q|
        ≤ ∑ k ∈ Finset.Ico s n,
            |lam ^ s * (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s) * f (n - 1 - k) q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico s n,
            (lam ^ s * ((Nat.choose k s : ℝ) * (1 - lam) ^ (k - s))) * Bq q := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hw_nonneg : 0 ≤ lam ^ s * ((Nat.choose k s : ℝ) * (1 - lam) ^ (k - s)) :=
            mul_nonneg (pow_nonneg hlam.1.le s)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hlam.2]) _))
          have hlt : n - 1 - k < n := by have hklt : k < n := (Finset.mem_Ico.mp hk).2; omega
          have hfbnd : |f (n - 1 - k) q| ≤ Bq q := by
            dsimp [Bq]; split_ifs with hq0
            · exact (hf (n - 1 - k) hlt q).1 hq0
            · exact (hf (n - 1 - k) hlt q).2 (by omega)
          rw [show lam ^ s * (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s) * f (n - 1 - k) q =
              (lam ^ s * ((Nat.choose k s : ℝ) * (1 - lam) ^ (k - s))) * f (n - 1 - k) q by ring,
            abs_mul, abs_of_nonneg hw_nonneg]
          exact mul_le_mul_of_nonneg_left hfbnd hw_nonneg
      _ = (lam ^ s * ∑ k ∈ Finset.Ico s n, (Nat.choose k s : ℝ) * (1 - lam) ^ (k - s)) * Bq q := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ lam⁻¹ * Bq q :=
          mul_le_mul_of_nonneg_right (mul_pow_sum_Ico_choose_one_sub_pow_le hlam s n)
            (hBq_nonneg q)
  let q₀ : Fin M := ⟨0, p.pos⟩
  have hq₀_mem : q₀ ∈ Finset.Iic p := Finset.mem_Iic.mpr (show (0 : ℕ) ≤ p.val from Nat.zero_le _)
  have hsum_Bq : ∑ q ∈ Finset.Iic p, Bq q = A₁ * h + (p.val : ℝ) * A * h ^ 2 := by
    rw [← Finset.add_sum_erase _ _ hq₀_mem]
    have hq₀_val : Bq q₀ = A₁ * h := by simp [Bq, q₀]
    have herase : ∀ q ∈ (Finset.Iic p).erase q₀, Bq q = A * h ^ 2 := fun q hq ↦ by
      have hval_ne : q.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hq).1 (Fin.ext hv)
      simp [Bq, hval_ne]
    have hcard_Iic : (Finset.Iic p).card = p.val + 1 := by
      have heq : Finset.Iic p = Finset.univ.filter (fun q : Fin M ↦ q.val ≤ p.val) := by
        ext q; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      have hbij : (Finset.univ.filter (fun q : Fin M ↦ q.val ≤ p.val)).card =
          (Finset.range (p.val + 1)).card := by
        refine Finset.card_bij (fun q _ ↦ q.val)
          (fun q hq ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2))
          (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
        have hmlt : m < M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans_lt p.isLt
        exact ⟨⟨m, hmlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩, rfl⟩
      rw [heq, hbij, Finset.card_range]
    have hcard_erase : ((Finset.Iic p).erase q₀).card = p.val := by
      rw [Finset.card_erase_of_mem hq₀_mem, hcard_Iic, Nat.add_sub_cancel]
    rw [hq₀_val, Finset.sum_congr rfl herase, Finset.sum_const, hcard_erase, nsmul_eq_mul]; ring
  calc |∑ q ∈ Finset.Iic p, ∑ k ∈ Finset.Ico (p.val - q.val) n,
          lam ^ (p.val - q.val) * (Nat.choose k (p.val - q.val) : ℝ) *
            (1 - lam) ^ (k - (p.val - q.val)) * f (n - 1 - k) q|
      ≤ ∑ q ∈ Finset.Iic p, |∑ k ∈ Finset.Ico (p.val - q.val) n,
          lam ^ (p.val - q.val) * (Nat.choose k (p.val - q.val) : ℝ) *
            (1 - lam) ^ (k - (p.val - q.val)) * f (n - 1 - k) q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Iic p, lam⁻¹ * Bq q := Finset.sum_le_sum hinner
    _ = lam⁻¹ * ∑ q ∈ Finset.Iic p, Bq q := (Finset.mul_sum _ _ _).symm
    _ = (A₁ * h + (p.val : ℝ) * A * h ^ 2) / lam := by rw [hsum_Bq, div_eq_inv_mul]

/-- Uniform `ℓ^∞` `O(h)` global upwind convergence bound `‖e^n‖ ≤ ((A_1 + L A) / λ) h` on `[0, L]`
(`M h ≤ L`). -/
theorem upwind_linfty_error_norm_le {M n : ℕ} {lam h L A₁ A : ℝ} {e f : ℕ → (Fin M → ℝ)}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h) (hA₁ : 0 ≤ A₁) (hA : 0 ≤ A)
    (hMh : (M : ℝ) * h ≤ L) (he0 : e 0 = 0)
    (hrec : ∀ k < n, e (k + 1) = (upwindMatrix M lam).mulVec (e k) + f k)
    (hf : ∀ k < n, ∀ q : Fin M, (q.val = 0 → |f k q| ≤ A₁ * h) ∧
      (1 ≤ q.val → |f k q| ≤ A * h ^ 2)) :
    ‖e n‖ ≤ ((A₁ + L * A) / lam) * h := by
  have hL_nonneg : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg M) hh.le) hMh
  have hrhs_nonneg : 0 ≤ ((A₁ + L * A) / lam) * h :=
    mul_nonneg (div_nonneg (by positivity) hlam.1.le) hh.le
  refine (pi_norm_le_iff_of_nonneg hrhs_nonneg).mpr fun p ↦ ?_
  rw [Real.norm_eq_abs]
  have hp := upwind_linfty_error_entry_le hlam hh hA₁ hA he0 hrec hf p
  refine (hp.1.trans hp.2).trans ?_
  calc (A₁ * h + (M : ℝ) * A * h ^ 2) / lam
      = ((A₁ + ((M : ℝ) * h) * A) / lam) * h := by ring
    _ ≤ ((A₁ + L * A) / lam) * h :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_right hMh hA]) hlam.1.le) hh.le

/-- Unit-interval specialization (`M h ≤ 1`): `‖e^n‖ ≤ ((A_1 + A) / λ) h`. -/
theorem upwind_linfty_error_norm_unit_le {M n : ℕ} {lam h A₁ A : ℝ} {e f : ℕ → (Fin M → ℝ)}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h) (hA₁ : 0 ≤ A₁) (hA : 0 ≤ A)
    (hMh : (M : ℝ) * h ≤ 1) (he0 : e 0 = 0)
    (hrec : ∀ k < n, e (k + 1) = (upwindMatrix M lam).mulVec (e k) + f k)
    (hf : ∀ k < n, ∀ q : Fin M, (q.val = 0 → |f k q| ≤ A₁ * h) ∧
      (1 ≤ q.val → |f k q| ≤ A * h ^ 2)) :
    ‖e n‖ ≤ ((A₁ + A) / lam) * h := by
  simpa only [one_mul] using upwind_linfty_error_norm_le hlam hh hA₁ hA hMh he0 hrec hf

/-- End-to-end `ℓ^∞` `O(h)` convergence of the inflow upwind scheme for `C^2` solutions
`u(x, t) = φ(x - t)` of `u_t + u_x = 0` with `u(0, t) = φ(-t)` on `[0, L] × [0, T]`. -/
theorem upwind_smooth_advection_linfty_error_le {M n : ℕ} {φ : ℝ → ℝ} {lam h T L B₁ B₂ : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h)
    (hB₁_nonneg : 0 ≤ B₁) (hB₂_nonneg : 0 ≤ B₂)
    (hMh : (M : ℝ) * h ≤ L) (hnT : (n : ℝ) * (lam * h) ≤ T)
    (hB₁ : ∀ ζ ∈ Set.Icc (-T) L, |deriv φ ζ| ≤ B₁)
    (hB₂ : ∀ ζ ∈ Set.Icc (-T) L, |iteratedDeriv 2 φ ζ| ≤ B₂) :
    ‖globalError (advectionExactTrace (M := M) φ lam h)
        (upwindAdvectionRollout lam (advectionBoundaryData φ lam h)
          (advectionExactTrace φ lam h 0)) n‖ ≤
      (((3 / 2) * B₁ + L * B₂) / lam) * h := by
  refine upwind_linfty_error_norm_le hlam hh (by positivity) hB₂_nonneg hMh (by simp)
    (fun k _ ↦ upwind_error_recurrence lam (advectionBoundaryData φ lam h)
      (advectionExactTrace φ lam h) (advectionExactTrace φ lam h 0) k)
    fun k hkn q ↦ ⟨fun hq0 ↦ advection_localTruncationError_zero_le
      (hφ.of_le (by decide)) hlam hh hMh hnT hkn hq0 hB₁,
      fun hq1 ↦ advection_localTruncationError_pos_le hφ hlam hh hMh hnT hkn hq1 hB₂⟩

/-- Concrete non-degenerate quadratic smooth advection corollary (`φ(ξ) = ξ^2`) on `[0, 1] × [0, T]`
together with explicit non-vanishing interior local truncation error `-λ (1 - λ) h^2`. -/
theorem upwind_quadratic_advection_linfty_error_le {M n : ℕ} {lam h T : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hh : 0 < h)
    (hMh : (M : ℝ) * h ≤ 1) (hnT : (n : ℝ) * (lam * h) ≤ T) :
    let φ : ℝ → ℝ := fun ξ ↦ ξ ^ 2
    ‖globalError (advectionExactTrace (M := M) φ lam h)
        (upwindAdvectionRollout lam (advectionBoundaryData φ lam h)
          (advectionExactTrace φ lam h 0)) n‖ ≤
      ((3 * max T 1 + 2) / lam) * h ∧
      localTruncationError (upwindBoundaryStep lam (advectionBoundaryData φ lam h 0))
        (advectionExactTrace (M := 2) φ lam h) 0 1 = -lam * (1 - lam) * h ^ 2 := by
  intro φ
  have hφ_smooth : ContDiff ℝ 2 φ := contDiff_id.pow 2
  have hd1 : ∀ ζ : ℝ, deriv φ ζ = 2 * ζ := fun ζ ↦ by
    change deriv (fun ξ : ℝ ↦ ξ ^ 2) ζ = 2 * ζ; rw [(hasDerivAt_pow 2 ζ).deriv]; ring
  have hd2 : ∀ ζ : ℝ, iteratedDeriv 2 φ ζ = 2 := fun ζ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (funext hd1 : deriv φ = fun ξ : ℝ ↦ 2 * ξ)]
    exact (((hasDerivAt_id ζ).const_mul (2 : ℝ)).congr_deriv (mul_one 2)).deriv
  have hB₁ : ∀ ζ ∈ Set.Icc (-T) (1 : ℝ), |deriv φ ζ| ≤ 2 * max T 1 := fun ζ hζ ↦ by
    rw [hd1 ζ, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hζ.1, le_max_left T 1], by linarith [hζ.2, le_max_right T 1]⟩)
      two_pos.le
  have hB₂ : ∀ ζ ∈ Set.Icc (-T) (1 : ℝ), |iteratedDeriv 2 φ ζ| ≤ 2 := fun ζ _ ↦ by
    rw [hd2 ζ, abs_of_pos two_pos]
  have hmain := upwind_smooth_advection_linfty_error_le (M := M) (n := n)
    (B₁ := 2 * max T 1) (B₂ := 2) hφ_smooth hlam hh (by positivity) zero_le_two hMh hnT hB₁ hB₂
  rw [show (((3 / 2) * (2 * max T 1) + 1 * 2) / lam) * h = ((3 * max T 1 + 2) / lam) * h by ring]
    at hmain
  refine ⟨hmain, ?_⟩
  simp only [localTruncationError_apply, Pi.sub_apply, advectionExactTrace_apply,
    upwindBoundaryStep_apply, advectionBoundaryData_apply, cellCenter_apply, Fin.val_one,
    one_ne_zero, ↓reduceDIte, Nat.sub_self, CharP.cast_eq_zero, zero_mul, sub_zero, Nat.cast_one,
    φ]
  ring

end Papers.arxiv_2501_17103.ExtrapolationAccuracy
