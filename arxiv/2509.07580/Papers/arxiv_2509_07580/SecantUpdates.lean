module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Sadok Jerad, Karl Welzel,
   "On Global Rates for Regularization Methods based on Secant Derivative Approximations",
   arXiv:2509.07580, https://arxiv.org/abs/2509.07580. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2509_07580.Defs

import Mathlib.Analysis.Matrix.PosDef

/-!
# Finite-Difference Refresh Operators and High-Order Secant Updates (`arXiv:2509.07580`)
Finite-difference refresh tensors, higher-order secant updates (HOSU), PSB sequences, and
bounded-conditioning DFP weight matrices and sequences (`arXiv:2509.07580`).

## Main declarations
- `fdStepSize`, `fdRawTensor`, `fdSymTensor`, `norm_fdSymTensor_fdStepSize_sub_le`.
- `secantStepUpdate`, `secantLiftTensor`, `weightedOpNorm_secantStepUpdate_sub_le`,
  `tensorFrobNorm_weighted_secantStepUpdate_le_and_unique`, `twoTensorMatrix_secantStepUpdate_one`.
- `IsPSBLazyTensorSeq`, `IsPSBFDTensorSeq`, `isTensorApproxStep_of_isPSBLazyTensorSeq`,
  `isTensorApproxStep_of_isPSBFDTensorSeq`.
- `kappaMaxDFP`, `dfpSignedStep`, `dfpWeightMatrix`, `dfpWeightMatrix_posDef_and_cond_le`,
  `IsDFPFDTensorSeq`, `IsDFPLazyTensorSeq`, `isTensorApproxStep_of_isDFPFDTensorSeq`,
  `isTensorApproxStep_of_isDFPLazyTensorSeq`.

## Source correspondence
`lazytensor.tex` L899–1141, L1303–1387 (`\label{hdef}`–`\label{FDOresult}`, `\label{HOSU}`,
`PSBoffo`, `constructWk`, `ARpDFPproof`). Notes: `\label{FDOresult}` requires $h_k > 0$ on refresh
steps; `constructWk` uses signed step $\pm s$ (Appendix C, L1304) and $\mu \le L$.
-/

public section
namespace Papers.arxiv_2509_07580
open Finset Matrix Optimization
open scoped ComplexOrder RealInnerProductSpace

/-! ### Section 1: Finite-Difference Refresh Tensor Operators -/
/-- Adaptive finite-difference step size $h_k = \min(\sum_{i=1}^m \|s_{k-i}\|, 1) / \sqrt{n}$. -/
noncomputable def fdStepSize {n : ℕ} (m : ℕ) (s : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  min (∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) 1 / Real.sqrt n
theorem fdStepSize_def {n : ℕ} (m : ℕ) (s : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : fdStepSize m s
    k = min (∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) 1 / Real.sqrt n := by rfl
/-- `fdStepSize m s k` is nonnegative. -/
theorem fdStepSize_nonneg {n : ℕ} (m : ℕ) (s : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : 0 ≤
    fdStepSize m s k := by
  rw [fdStepSize_def]; exact div_nonneg
    (le_min (sum_nonneg fun _ _ ↦ extStepNorm_nonneg s _) zero_le_one) (Real.sqrt_nonneg n)
/-- At `k = 0` with `1 ≤ m`, all lookback indices are negative, so `fdStepSize m s 0 = 1 / √n`. -/
theorem fdStepSize_zero {n m : ℕ} (hm : 1 ≤ m) (s : ℕ → EuclideanSpace ℝ (Fin n)) : fdStepSize m s
    0 = 1 / Real.sqrt n := by
  rw [fdStepSize_def, sum_congr rfl fun i hi ↦ by
    have := (mem_Icc.mp hi).1; exact extStepNorm_of_neg s (by omega), sum_const,
    Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul, mul_one,
    min_eq_right (by exact_mod_cast hm)]
/-- At `k = 0` with `[NeZero n]` and `1 ≤ m`, `0 < fdStepSize m s 0`. -/
theorem fdStepSize_zero_pos {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m) (s : ℕ → EuclideanSpace ℝ (Fin
    n)) : 0 < fdStepSize m s 0 := by
  rw [fdStepSize_zero hm]
  exact div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
/-- If `fdStepSize m s k ≤ 0` for `[NeZero n]`, `1 ≤ m`, and `1 ≤ k`, then `s (k - 1) = 0`. -/
theorem step_eq_zero_of_fdStepSize_nonpos {n : ℕ} [NeZero n] {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {s
    : ℕ → EuclideanSpace ℝ (Fin n)} (hfd : fdStepSize m s k ≤ 0) : s (k - 1) = 0 := by
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  rw [fdStepSize_def, div_nonpos_iff] at hfd; have hmin := hfd.elim (fun h ↦ by linarith) And.left
  have hsum : ∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ)) ≤ 0 := by
    rcases min_cases (∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) 1 with
      ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hle1 := single_le_sum (f := fun i : ℕ ↦ extStepNorm s ((k : ℤ) - (i : ℤ)))
    (fun _ _ ↦ extStepNorm_nonneg s _) (mem_Icc.mpr ⟨le_rfl, hm⟩)
  rw [show (k : ℤ) - ((1 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) by omega, extStepNorm_natCast] at hle1
  exact norm_le_zero_iff.mp (hle1.trans hsum)
/-- Unsymmetrized finite-difference $p$-tensor $A_k$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fdRawTensor {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (p : ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ)
  | 0, _, _ => 0
  | q + 1, x, h => ∑ i : Fin n, ((h⁻¹ • (iteratedFDeriv ℝ q f
      (x + h • EuclideanSpace.single i (1 : ℝ)) - iteratedFDeriv ℝ q f x)).smulRight
        (EuclideanSpace.proj i)).uncurryRight
@[simp, grind =] theorem fdRawTensor_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x :
    EuclideanSpace ℝ (Fin n)) (h : ℝ) : fdRawTensor f 0 x h = 0 := by rfl
@[simp, grind =] theorem fdRawTensor_succ_apply {n q : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x :
    EuclideanSpace ℝ (Fin n)) (h : ℝ) (v : Fin (q + 1) → EuclideanSpace ℝ (Fin n)) : fdRawTensor f
    (q + 1) x h v = ∑ i : Fin n, ((iteratedFDeriv ℝ q f (x + h • EuclideanSpace.single i (1 : ℝ)) -
    iteratedFDeriv ℝ q f x) (Fin.init v) / h) * (v (Fin.last q)).ofLp i := by
  rw [fdRawTensor, sum_apply]; refine sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousMultilinearMap.uncurryRight_apply, ContinuousMultilinearMap.smulRight_apply,
    smul_apply, smul_apply]; change (h⁻¹ * _) * (v (Fin.last q)).ofLp i = _; rw [div_eq_inv_mul]
/-- Symmetrized finite-difference $p$-tensor $T_k = P_{\mathrm{sym}}(A_k)$. -/
noncomputable def fdSymTensor {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (x :
    EuclideanSpace ℝ (Fin n)) (h : ℝ) : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ :=
  symmetrizeTensor (fdRawTensor f p x h)
theorem fdSymTensor_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (x : EuclideanSpace ℝ
    (Fin n)) (h : ℝ) : fdSymTensor f p x h = symmetrizeTensor (fdRawTensor f p x h) := by rfl
/-- Symmetry of `fdSymTensor f p x h`. -/
theorem isSymmetricTensor_fdSymTensor {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (x :
    EuclideanSpace ℝ (Fin n)) (h : ℝ) : IsSymmetricTensor (fdSymTensor f p x h) := by
  rw [fdSymTensor_def]; exact isSymmetricTensor_symmetrizeTensor _
private lemma sum_abs_ofLp_le_sqrt_mul_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : ∑ i : Fin n,
    |w.ofLp i| ≤ Real.sqrt n * ‖w‖ := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if 0 ≤ w.ofLp i then (1 : ℝ) else -1
  have hu_in : ⟪u, w⟫ = ∑ i : Fin n, |w.ofLp i| := by
    rw [PiLp.inner_apply]; refine sum_congr rfl fun i _ ↦ ?_
    change w.ofLp i * (if 0 ≤ w.ofLp i then (1 : ℝ) else -1) = |w.ofLp i|
    split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (not_le.mp h)]]
  have hsq : ∀ i : Fin n, u.ofLp i ^ 2 = 1 := fun i ↦ by
    change (if 0 ≤ w.ofLp i then (1 : ℝ) else -1) ^ 2 = 1; split_ifs <;> norm_num
  have hu_nm : ‖u‖ = Real.sqrt n := by simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, hsq]
  exact hu_in ▸ hu_nm ▸ real_inner_le_norm u w
/-- Operator-norm error bound for `fdSymTensor` at step `0 < h`. -/
theorem norm_fdSymTensor_sub_le {n p : ℕ} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ} {L_p : ℝ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p) (x : EuclideanSpace ℝ (Fin
    n)) {h : ℝ} (hh : 0 < h) : ‖fdSymTensor f p x h - iteratedFDeriv ℝ p f x‖ ≤ Real.sqrt n * (L_p
    / 2) * h := by
  rw [fdSymTensor_def]
  refine (norm_symmetrizeTensor_sub_le fun σ v ↦ iteratedFDeriv_perm_eq hf.contDiffAt σ v).trans ?_
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hL : 0 ≤ L_p := hlip.nonneg
  refine (fdRawTensor f (q + 1) x h - iteratedFDeriv ℝ (q + 1) f x).opNorm_le_bound
    (by positivity) fun v ↦ ?_
  let m := Fin.init v; let w := v (Fin.last q)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hw_exp : w = ∑ i : Fin n, w.ofLp i • e i := by
    ext i; simp [e, EuclideanSpace.single, Pi.single_apply]
  have hD : iteratedFDeriv ℝ (q + 1) f x v =
      ∑ i : Fin n, (iteratedFDeriv ℝ (q + 1) f x).curryRight m (e i) * w.ofLp i := by
    conv_lhs =>
      rw [(Fin.snoc_init_self v).symm, ← ContinuousMultilinearMap.curryRight_apply]
      change (iteratedFDeriv ℝ (q + 1) f x).curryRight m w; rw [hw_exp]
    rw [map_sum]; refine sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul, mul_comm]
  rw [sub_apply, fdRawTensor_succ_apply, hD, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  let δ : Fin n → ℝ := fun i ↦ (iteratedFDeriv ℝ q f (x + h • e i) - iteratedFDeriv ℝ q f x) m / h -
    (iteratedFDeriv ℝ (q + 1) f x).curryRight m (e i)
  have hterm : ∀ i : Fin n, |δ i * w.ofLp i| ≤ |w.ofLp i| * ((L_p / 2) * h * ∏ j, ‖m j‖) := by
    intro i; have hst := hlip.abs_iteratedFDeriv_pred_sub_curryRight_apply_le hf x (h • e i) m
    rw [show (iteratedFDeriv ℝ q f (x + h • e i) - iteratedFDeriv ℝ q f x) m -
        (iteratedFDeriv ℝ (q + 1) f x).curryRight m (h • e i) = h * δ i by
      simp only [δ, map_smul, smul_eq_mul]; rw [mul_sub, mul_div_cancel₀ _ hh.ne'],
      abs_mul, abs_of_pos hh, norm_smul, Real.norm_of_nonneg hh.le,
      show ‖e i‖ = 1 by simp [e, EuclideanSpace.single], mul_one] at hst
    rw [abs_mul, mul_comm |δ i|]; exact mul_le_mul_of_nonneg_left
      (le_of_mul_le_mul_left (hst.trans_eq (by ring)) hh) (abs_nonneg _)
  calc |∑ i : Fin n, _| ≤ ∑ i : Fin n, |δ i * w.ofLp i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ ↦ by rw [sub_mul])
    _ ≤ (∑ i : Fin n, |w.ofLp i|) * ((L_p / 2) * h * ∏ j : Fin q, ‖m j‖) := by
        rw [sum_mul]; exact sum_le_sum fun i _ ↦ hterm i
    _ ≤ (Real.sqrt n * ‖w‖) * ((L_p / 2) * h * ∏ j : Fin q, ‖m j‖) :=
        mul_le_mul_of_nonneg_right (sum_abs_ofLp_le_sqrt_mul_norm w)
          (mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ norm_nonneg _))
    _ = Real.sqrt n * (L_p / 2) * h * ∏ r : Fin (q + 1), ‖v r‖ := by
        rw [Fin.prod_univ_castSucc]; change _ = _ * ((∏ j, ‖m j‖) * ‖w‖); ring
/-- Finite-difference refresh error bound at `h = fdStepSize m s k` when `0 < fdStepSize m s k`. -/
theorem norm_fdSymTensor_fdStepSize_sub_le {n p m : ℕ} [NeZero n] (hp : 1 ≤ p) {f : EuclideanSpace
    ℝ (Fin n) → ℝ} {L_p : ℝ} (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p) (x :
    EuclideanSpace ℝ (Fin n)) (s : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hh : 0 < fdStepSize m s
    k) : ‖fdSymTensor f p x (fdStepSize m s k) - iteratedFDeriv ℝ p f x‖ ≤ min ((L_p / 2) * ∑ i ∈
    Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) (L_p / 2) := by
  have hsqrt : (Real.sqrt n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  refine (norm_fdSymTensor_sub_le hp hf hlip x hh).trans_eq ?_
  rw [fdStepSize_def, show Real.sqrt n * (L_p / 2) *
      (min (∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) 1 / Real.sqrt n) =
      (L_p / 2) * min (∑ i ∈ Finset.Icc 1 m, extStepNorm s ((k : ℤ) - (i : ℤ))) 1 by
    field_simp [hsqrt], mul_min_of_nonneg _ _ (div_nonneg hlip.nonneg zero_le_two), mul_one]

/-! ### Section 2: HOSU Variational Characterization, Objective-Free Lift, and Contraction -/
/-- Weighted higher-order secant step update of `T_prev` along `(x_prev, s_prev)`. -/
noncomputable def secantStepUpdate {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (T_prev :
    EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (x_prev s_prev :
    EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ :=
  hosuUpdate T_prev (averagedTensor f p x_prev s_prev) W s_prev
theorem secantStepUpdate_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (T_prev :
    EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (x_prev s_prev :
    EuclideanSpace ℝ (Fin n)) : secantStepUpdate f p T_prev W x_prev s_prev = hosuUpdate T_prev
    (averagedTensor f p x_prev s_prev) W s_prev := by rfl
/-- `secantStepUpdate` preserves symmetry whenever `T_prev` is symmetric and `f` is `C^p`. -/
theorem isSymmetricTensor_secantStepUpdate {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf :
    ContDiff ℝ p f) {T_prev : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} (hT : IsSymmetricTensor T_prev)
    (W : Matrix (Fin n) (Fin n) ℝ) (x_prev s_prev : EuclideanSpace ℝ (Fin n)) : IsSymmetricTensor
    (secantStepUpdate f p T_prev W x_prev s_prev) := by
  rw [secantStepUpdate_def]
  exact isSymmetricTensor_hosuUpdate hT (isSymmetricTensor_averagedTensor hf x_prev s_prev) W s_prev
/-- Higher-order secant equation for `secantStepUpdate` when `W.PosDef` and `s_prev ≠ 0`. -/
theorem secantStepUpdate_curryLeft {n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (q
    + 1) f) (T_prev : EuclideanSpace ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (x_prev : EuclideanSpace ℝ (Fin n)) {s_prev : EuclideanSpace ℝ (Fin n)} (hs :
    s_prev ≠ 0) : (secantStepUpdate f (q + 1) T_prev W x_prev s_prev).curryLeft s_prev =
    iteratedFDeriv ℝ q f (x_prev + s_prev) - iteratedFDeriv ℝ q f x_prev := by
  rw [secantStepUpdate_def, hosuUpdate_curryLeft_self _ _ hW hs, averagedTensor_secant hf]
/-- Explicit integral-free `(q + 1)`-tensor lift built purely from `(Δ, W, s)`. -/
noncomputable def secantLiftTensor {n q : ℕ} (Δ : EuclideanSpace ℝ (Fin n) [×q]→L[ℝ] ℝ) (W : Matrix
    (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ
    :=
  let v := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W⁻¹ s
  let P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (W * secantProjMatrix v * W⁻¹)
  let α := (‖v‖ ^ 2)⁻¹ • ((innerSL ℝ v).comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W⁻¹))
  ∑ j : Fin (q + 1), (((α.smulRight Δ).uncurryLeft).domDomCongr
    (Equiv.swap 0 j)).compContinuousLinearMap
      (fun r : Fin (q + 1) ↦ if r.val < j.val then P else ContinuousLinearMap.id ℝ _)
/-- Exact equality `secantLiftTensor (S.curryLeft s) W s = hosuUpdate 0 S W s` for symmetric `S`. -/
theorem secantLiftTensor_curryLeft_eq {n q : ℕ} {S : EuclideanSpace ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ}
    (hS : IsSymmetricTensor S) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (s : EuclideanSpace ℝ
    (Fin n)) : secantLiftTensor (S.curryLeft s) W s = hosuUpdate 0 S W s := by
  ext w; rw [secantLiftTensor, hosuUpdate_def]
  let clm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ); set v := clm W⁻¹ s
  set P := clm (W * secantProjMatrix v * W⁻¹); set α := (‖v‖ ^ 2)⁻¹ • ((innerSL ℝ v).comp (clm W⁻¹))
  have hW_inv : ∀ u : EuclideanSpace ℝ (Fin n), clm W (clm W⁻¹ u) = u := fun u ↦ by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      mul_nonsing_inv W ((isUnit_iff_isUnit_det W).mp hW.isUnit), map_one]; rfl
  have hdecomp : ∀ u : EuclideanSpace ℝ (Fin n), u - P u = α u • s := fun u ↦ by
    rw [show P u = clm W (clm (secantProjMatrix v) (clm W⁻¹ u)) by
      simp only [P, clm, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply],
      secantProjMatrix_toEuclideanCLM_apply, map_sub, map_smul, hW_inv u, hW_inv s, sub_sub_cancel]
    simp [α, clm, div_eq_inv_mul]
  let g : ℕ → Fin (q + 1) → EuclideanSpace ℝ (Fin n) := fun k r ↦ if r.val < k then P (w r) else w r
  have hterm : ∀ j : Fin (q + 1), ((((α.smulRight (S.curryLeft s)).uncurryLeft).domDomCongr
      (Equiv.swap 0 j)).compContinuousLinearMap
        (fun r : Fin (q + 1) ↦ if r.val < j.val then P else ContinuousLinearMap.id ℝ _)) w =
      S (g j.val) - S (g (j.val + 1)) := fun j ↦ by
    have hj_self : g j.val j = w j := by simp [g]
    have hcons : Fin.cons s (Fin.tail (g j.val ∘ Equiv.swap 0 j)) =
        Function.update (g j.val) j s ∘ Equiv.swap 0 j := by
      ext k; refine Fin.cases (by simp) (fun i ↦ ?_) k
      have hne : Equiv.swap (0 : Fin (q + 1)) j i.succ ≠ j := fun h ↦
        Fin.succ_ne_zero i ((Equiv.swap 0 j).injective (h.trans (Equiv.swap_apply_left 0 j).symm))
      simp [Fin.tail, Function.comp_apply, Function.update_of_ne hne]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, show (fun r : Fin (q + 1) ↦
        (if r.val < j.val then P else ContinuousLinearMap.id ℝ _) (w r)) = g j.val by
          ext r; by_cases hr : r.val < j.val <;> simp [g, hr],
      ContinuousMultilinearMap.domDomCongr_apply, ContinuousLinearMap.uncurryLeft_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply]
    change α ((g j.val ∘ Equiv.swap 0 j) 0) *
      (S.curryLeft s) (Fin.tail (g j.val ∘ Equiv.swap 0 j)) = _
    rw [show (g j.val ∘ Equiv.swap 0 j) 0 = w j by simp [hj_self],
      ContinuousMultilinearMap.curryLeft_apply, hcons, hS (Equiv.swap 0 j), ← smul_eq_mul,
      ← S.map_update_smul, ← hdecomp (w j), S.map_update_sub,
      show Function.update (g j.val) j (w j) = g j.val by
        ext r; by_cases hr : r = j <;> simp [hr, hj_self],
      show Function.update (g j.val) j (P (w j)) = g (j.val + 1) by
        ext r; by_cases hr : r = j
        · subst hr; simp [g]
        · have := Fin.val_ne_of_ne hr
          simp [g, hr, show (r.val < j.val + 1) ↔ r.val < j.val by omega]]
  rw [sum_apply, sum_congr rfl fun j _ ↦ hterm j,
    Fin.sum_univ_eq_sum_range (fun k ↦ S (g k) - S (g (k + 1))) (q + 1),
    Finset.sum_range_sub' (fun k ↦ S (g k)) (q + 1), show g 0 = w by ext r; simp [g],
    show g (q + 1) = fun r ↦ clm W (clm (secantProjMatrix v * W⁻¹) (w r)) by
      ext r; simp [g, r.isLt, P, clm, map_mul],
    add_apply, zero_sub, weightedTensor_neg, weightedTensor_neg, neg_apply,
    weightedTensor_apply, weightedTensor_apply, sub_eq_add_neg]
/-- Any symmetric `(q + 1)`-tensor `S` satisfying the secant equation yields `secantStepUpdate`. -/
theorem secantStepUpdate_eq_of_curryLeft_eq {n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf :
    ContDiff ℝ (q + 1) f) (T_prev : EuclideanSpace ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ) {S : EuclideanSpace
    ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ} (hS : IsSymmetricTensor S) {W : Matrix (Fin n) (Fin n) ℝ} (hW :
    W.PosDef) (x_prev s_prev : EuclideanSpace ℝ (Fin n)) (hsec : S.curryLeft s_prev =
    iteratedFDeriv ℝ q f (x_prev + s_prev) - iteratedFDeriv ℝ q f x_prev) : hosuUpdate T_prev S W
    s_prev = secantStepUpdate f (q + 1) T_prev W x_prev s_prev := by
  have hd : ∀ S' : EuclideanSpace ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ, hosuUpdate T_prev S' W s_prev =
      hosuUpdate T_prev 0 W s_prev + hosuUpdate 0 S' W s_prev := fun _ ↦ by
    simp only [hosuUpdate_def, sub_zero, zero_sub, zero_add, weightedTensor_sub, weightedTensor_neg]
    abel
  rw [secantStepUpdate_def, hd S, hd (averagedTensor f (q + 1) x_prev s_prev),
    ← secantLiftTensor_curryLeft_eq hS hW s_prev,
    ← secantLiftTensor_curryLeft_eq (isSymmetricTensor_averagedTensor hf x_prev s_prev) hW s_prev,
    hsec, averagedTensor_secant hf]
/-- Integral-free formula for `secantStepUpdate` via `secantLiftTensor` from `∇_x^q f`. -/
theorem secantStepUpdate_eq_hosuUpdate_secantLiftTensor {n q : ℕ} {f : EuclideanSpace ℝ (Fin n) →
    ℝ} (hf : ContDiff ℝ (q + 1) f) (T_prev : EuclideanSpace ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ) {W :
    Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (x_prev s_prev : EuclideanSpace ℝ (Fin n)) :
    hosuUpdate T_prev (secantLiftTensor (iteratedFDeriv ℝ q f (x_prev + s_prev) - iteratedFDeriv ℝ
    q f x_prev) W s_prev) W s_prev = secantStepUpdate f (q + 1) T_prev W x_prev s_prev := by
  rw [← averagedTensor_secant hf x_prev s_prev,
    secantLiftTensor_curryLeft_eq (isSymmetricTensor_averagedTensor hf x_prev s_prev) hW s_prev]
  by_cases hs : s_prev = 0
  · subst hs; have hz : ∀ S : EuclideanSpace ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ,
        hosuUpdate T_prev S W 0 = T_prev := fun S ↦ by
      rw [hosuUpdate_def, map_zero, secantProjMatrix_zero, Matrix.one_mul,
        weightedTensor_inv_cancel _ hW.isUnit, add_sub_cancel]
    rw [secantStepUpdate_def, hz, hz]
  · refine secantStepUpdate_eq_of_curryLeft_eq hf T_prev (isSymmetricTensor_hosuUpdate
      isSymmetricTensor_zero (isSymmetricTensor_averagedTensor hf x_prev s_prev) W s_prev)
      hW x_prev s_prev ?_
    rw [hosuUpdate_curryLeft_self _ _ hW hs, averagedTensor_secant hf]
/-- Variational optimality and uniqueness of `secantStepUpdate` in weighted Frobenius norm. -/
theorem tensorFrobNorm_weighted_secantStepUpdate_le_and_unique {n q : ℕ} {f : EuclideanSpace ℝ (Fin
    n) → ℝ} (hf : ContDiff ℝ (q + 1) f) {T_prev T : EuclideanSpace ℝ (Fin n) [×(q + 1)]→L[ℝ] ℝ} {W
    : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (x_prev : EuclideanSpace ℝ (Fin n)) {s_prev :
    EuclideanSpace ℝ (Fin n)} (hs : s_prev ≠ 0) (hT_prev : IsSymmetricTensor T_prev) (hT :
    IsSymmetricTensor T) (hsec : T.curryLeft s_prev = iteratedFDeriv ℝ q f (x_prev + s_prev) -
    iteratedFDeriv ℝ q f x_prev) : tensorFrobNorm (weightedTensor (secantStepUpdate f (q + 1)
    T_prev W x_prev s_prev - T_prev) W) ≤ tensorFrobNorm (weightedTensor (T - T_prev) W) ∧
    (tensorFrobNorm (weightedTensor (secantStepUpdate f (q + 1) T_prev W x_prev s_prev - T_prev) W)
    = tensorFrobNorm (weightedTensor (T - T_prev) W) ↔ T = secantStepUpdate f (q + 1) T_prev W
    x_prev s_prev) := by
  rw [secantStepUpdate_def]; exact tensorFrobNorm_weighted_hosuUpdate_le_and_unique hW hs hT_prev
    (isSymmetricTensor_averagedTensor hf x_prev s_prev) hT
    (hsec.trans (averagedTensor_secant hf x_prev s_prev).symm)
/-- Weighted operator-norm non-increase of `secantStepUpdate` for positive definite `W`. -/
theorem weightedOpNorm_secantStepUpdate_sub_le {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (T_prev
    : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (x_prev
    s_prev : EuclideanSpace ℝ (Fin n)) : weightedOpNorm (secantStepUpdate f p T_prev W x_prev
    s_prev - averagedTensor f p x_prev s_prev) W ≤ weightedOpNorm (T_prev - averagedTensor f p
    x_prev s_prev) W := by
  rw [secantStepUpdate_def]
  exact weightedOpNorm_hosuUpdate_sub_le T_prev (averagedTensor f p x_prev s_prev) hW s_prev
/-- Unweighted operator-norm error bound for `secantStepUpdate` via `(λ_max(W) / λ_min(W)) ^ p`. -/
theorem opNorm_secantStepUpdate_sub_le_cond_pow {n p : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n)
    → ℝ) (T_prev : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) {W : Matrix (Fin n) (Fin n) ℝ} (hW :
    W.PosDef) (x_prev s_prev : EuclideanSpace ℝ (Fin n)) : ‖secantStepUpdate f p T_prev W x_prev
    s_prev - averagedTensor f p x_prev s_prev‖ ≤ (hW.isHermitian.maxEigenvalue /
    hW.isHermitian.minEigenvalue) ^ p * ‖T_prev - averagedTensor f p x_prev s_prev‖ := by
  rw [secantStepUpdate_def]
  exact opNorm_hosuUpdate_sub_le_cond_pow T_prev (averagedTensor f p x_prev s_prev) hW s_prev
/-- Classical $p = 2$, $W = 1$ Powell–Symmetric–Broyden matrix specialization. -/
theorem twoTensorMatrix_secantStepUpdate_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {T_prev : EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] ℝ}
    (hT_prev : IsSymmetricTensor T_prev) (x_prev s_prev : EuclideanSpace ℝ (Fin n)) :
    let B₀ := twoTensorMatrix T_prev; let y := gradient f (x_prev + s_prev) - gradient f x_prev
    let r := y - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B₀ s_prev
    twoTensorMatrix (secantStepUpdate f 2 T_prev 1 x_prev s_prev) =
      B₀ + (‖s_prev‖ ^ 2)⁻¹ • (Matrix.vecMulVec r.ofLp s_prev.ofLp +
          Matrix.vecMulVec s_prev.ofLp r.ofLp) -
        (⟪r, s_prev⟫ / ‖s_prev‖ ^ 4) • Matrix.vecMulVec s_prev.ofLp s_prev.ofLp := by
  dsimp only; set B₀ := twoTensorMatrix T_prev
  set y := gradient f (x_prev + s_prev) - gradient f x_prev
  set r := y - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B₀ s_prev
  have hT₀ : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n),
      T_prev ![x₁, x₂] = ⟪x₁, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B₀ x₂⟫ := fun x₁ x₂ ↦ by
    rw [← bilinearTensor_twoTensorMatrix T_prev]; rfl
  have hTl : ∀ x₂ : EuclideanSpace ℝ (Fin n),
      averagedTensor f 2 x_prev s_prev ![s_prev, x₂] = ⟪y, x₂⟫ := fun x₂ ↦ by
    rw [show (![s_prev, x₂] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.cons s_prev fun _ : Fin 1 ↦ x₂
      by ext k; fin_cases k <;> rfl, ← ContinuousMultilinearMap.curryLeft_apply,
      averagedTensor_secant (p := 1) hf x_prev s_prev, sub_apply, iteratedFDeriv_one_apply,
      iteratedFDeriv_one_apply]; simp [y, inner_sub_left, inner_gradient_left]
  have hTr : ∀ x₁ : EuclideanSpace ℝ (Fin n),
      averagedTensor f 2 x_prev s_prev ![x₁, s_prev] = ⟪x₁, y⟫ := fun x₁ ↦ by
    rw [show (![x₁, s_prev] : Fin 2 → EuclideanSpace ℝ (Fin n)) = ![s_prev, x₁] ∘ Equiv.swap 0 1 by
      ext k; fin_cases k <;> rfl, isSymmetricTensor_averagedTensor hf x_prev s_prev
      (Equiv.swap 0 1), hTl x₁, real_inner_comm]
  rw [show secantStepUpdate f 2 T_prev 1 x_prev s_prev = bilinearTensor (B₀ + (‖s_prev‖ ^ 2)⁻¹ •
      (Matrix.vecMulVec r.ofLp s_prev.ofLp + Matrix.vecMulVec s_prev.ofLp r.ofLp) -
        (⟪r, s_prev⟫ / ‖s_prev‖ ^ 4) • Matrix.vecMulVec s_prev.ofLp s_prev.ofLp) from ?_,
    twoTensorMatrix_bilinearTensor]
  ext v; rw [show v = ![v 0, v 1] by ext k; fin_cases k <;> rfl, secantStepUpdate_def,
    hosuUpdate_fin_two_psb (twoTensorMatrix_isSymm hT_prev) T_prev _ s_prev y (v 0) (v 1) hT₀
      hTl hTr, bilinearTensor_apply]; rfl

/-! ### Section 3: PSB Algorithmic Sequences and Validity -/
/-- Tensor sequence rule of the PSB lazy-restart method (`\label{ARpPSBLazy}`). -/
def IsPSBLazyTensorSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ) (x s : ℕ →
    EuclideanSpace ℝ (Fin n)) (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) : Prop :=
  ∀ k : ℕ, if k % m = 0 then T k = iteratedFDeriv ℝ p f (x k)
    else T k = secantStepUpdate f p (T (k - 1)) 1 (x (k - 1)) (s (k - 1))
@[simp, grind =] theorem isPSBLazyTensorSeq_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (x s : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) :
    IsPSBLazyTensorSeq f p m x s T ↔ ∀ k : ℕ, if k % m = 0 then T k = iteratedFDeriv ℝ p f (x k)
      else T k = secantStepUpdate f p (T (k - 1)) 1 (x (k - 1)) (s (k - 1)) := by rfl
/-- Tensor sequence rule of the PSB finite-difference-restart method (`\label{ARpPSB}`). -/
def IsPSBFDTensorSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ) (x s : ℕ → EuclideanSpace
    ℝ (Fin n)) (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) : Prop :=
  ∀ k : ℕ, if k % m = 0 then T k = fdSymTensor f p (x k) (fdStepSize m s k)
    else T k = secantStepUpdate f p (T (k - 1)) 1 (x (k - 1)) (s (k - 1))
@[simp, grind =] theorem isPSBFDTensorSeq_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (x s : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) :
    IsPSBFDTensorSeq f p m x s T ↔ ∀ k : ℕ,
      if k % m = 0 then T k = fdSymTensor f p (x k) (fdStepSize m s k)
      else T k = secantStepUpdate f p (T (k - 1)) 1 (x (k - 1)) (s (k - 1)) := by rfl
/-- `IsPSBLazyTensorSeq` satisfies `IsTensorApproxStep` with `κ_A = 0`, `κ_B = 0`, `κ_C = 1`. -/
theorem isTensorApproxStep_of_isPSBLazyTensorSeq {n p m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x
    s : ℕ → EuclideanSpace ℝ (Fin n)} {T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} (hT :
    IsPSBLazyTensorSeq f p m x s T) (k : ℕ) : IsTensorApproxStep f p m 0 0 1 x s T k := by
  have hk := hT k; by_cases hmod : k % m = 0
  · simp only [hmod, ↓reduceIte] at hk; simp [isTensorApproxStep_of_mod_eq_zero hmod, hk]
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_ne_zero hmod, one_mul, hk]
    simpa only [weightedOpNorm_one] using weightedOpNorm_secantStepUpdate_sub_le f (T (k - 1))
      PosDef.one (x (k - 1)) (s (k - 1))
/-- `IsPSBFDTensorSeq` satisfies `IsTensorApproxStep` when `k % m = 0 → 0 < fdStepSize m s k`. -/
theorem isTensorApproxStep_of_isPSBFDTensorSeq {n p m : ℕ} [NeZero n] (hp : 1 ≤ p) {f :
    EuclideanSpace ℝ (Fin n) → ℝ} {L_p : ℝ} (hf : ContDiff ℝ p f) (hlip :
    HasLipschitzIteratedFDeriv f p L_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)} {T : ℕ →
    EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} (hT : IsPSBFDTensorSeq f p m x s T) {k : ℕ} (hh : k % m =
    0 → 0 < fdStepSize m s k) : IsTensorApproxStep f p m (L_p / 2) (L_p / 2) 1 x s T k := by
  have hk := hT k; by_cases hmod : k % m = 0
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_eq_zero hmod, hk]
    exact norm_fdSymTensor_fdStepSize_sub_le hp hf hlip (x k) s (hh hmod)
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_ne_zero hmod, one_mul, hk]
    simpa only [weightedOpNorm_one] using weightedOpNorm_secantStepUpdate_sub_le f (T (k - 1))
      PosDef.one (x (k - 1)) (s (k - 1))

/-! ### Section 4: Bounded-Conditioning DFP Weight Matrix Construction and DFP Sequences -/
/-- Condition-number upper bound $\kappa_{\max}(L, \mu, \varsigma)$ for the DFP weight matrix. -/
noncomputable def kappaMaxDFP (L μ ς : ℝ) : ℝ := max (Real.sqrt (1 / μ))
  (Real.sqrt (L + (ς + L ^ 2) / μ) * Real.sqrt (max (1 / ς) (max 1 ((ς + L ^ 2) / (μ * ς)))))
theorem kappaMaxDFP_def (L μ ς : ℝ) : kappaMaxDFP L μ ς = max (Real.sqrt (1 / μ)) (Real.sqrt (L +
    (ς + L ^ 2) / μ) * Real.sqrt (max (1 / ς) (max 1 ((ς + L ^ 2) / (μ * ς))))) := by rfl
/-- When `0 < μ`, `μ ≤ L`, and `0 < ς`, `1 ≤ kappaMaxDFP L μ ς`. -/
theorem one_le_kappaMaxDFP {L μ ς : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0 < ς) : 1 ≤ kappaMaxDFP L
    μ ς := by
  rw [kappaMaxDFP_def]; by_cases hμ1 : μ ≤ 1
  · exact (Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt ((one_le_div hμ).mpr hμ1))).trans (le_max_left _ _)
  · push Not at hμ1; have hp : 0 < (ς + L ^ 2) / μ := by positivity
    have h1 : 1 ≤ Real.sqrt (L + (ς + L ^ 2) / μ) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have h2 : 1 ≤ Real.sqrt (max (1 / ς) (max 1 ((ς + L ^ 2) / (μ * ς)))) :=
      Real.sqrt_one.symm.trans_le
        (Real.sqrt_le_sqrt ((le_max_left 1 _).trans (le_max_right (1 / ς) _)))
    exact (by nlinarith : (1 : ℝ) ≤ _ * _).trans (le_max_right _ _)
/-- Any power `kappaMaxDFP L μ ς ^ p` is at least `1` when `0 < μ`, `μ ≤ L`, and `0 < ς`. -/
theorem one_le_kappaMaxDFP_pow {L μ ς : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0 < ς) (p : ℕ) : 1 ≤
    kappaMaxDFP L μ ς ^ p := by exact one_le_pow₀ (one_le_kappaMaxDFP hμ hμL hς)
/-- Signed step vector `s` or `-s` enforcing nonnegative inner product with `y`. -/
noncomputable def dfpSignedStep {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := if 0 ≤ ⟪s, y⟫ then s else -s
theorem dfpSignedStep_def {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) :
    dfpSignedStep s y = if 0 ≤ ⟪s, y⟫ then s else -s := by rfl
@[simp, grind =] theorem dfpSignedStep_of_nonneg {n : ℕ} {s y : EuclideanSpace ℝ (Fin n)} (h : 0 ≤
    ⟪s, y⟫) : dfpSignedStep s y = s := by simp [dfpSignedStep_def, h]
@[simp, grind =] theorem norm_dfpSignedStep {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) :
    ‖dfpSignedStep s y‖ = ‖s‖ := by rw [dfpSignedStep_def]; split_ifs <;> simp
@[simp, grind =] theorem inner_dfpSignedStep_right {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) :
    ⟪dfpSignedStep s y, y⟫ = |⟪s, y⟫| := by
  rw [dfpSignedStep_def]; split_ifs with h
  · exact (abs_of_nonneg h).symm
  · rw [inner_neg_left, abs_of_neg (not_le.mp h)]
private noncomputable def liftTwoByTwo {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) (m₀₀ m₀₁ m₁₁ : ℝ)
    : Matrix (Fin n) (Fin n) ℝ :=
  let E₁₁ := Matrix.vecMulVec u₁.ofLp u₁.ofLp; let E₂₂ := Matrix.vecMulVec u₂.ofLp u₂.ofLp
  (1 - E₁₁ - E₂₂) + m₀₀ • E₁₁ +
    m₀₁ • (Matrix.vecMulVec u₁.ofLp u₂.ofLp + Matrix.vecMulVec u₂.ofLp u₁.ofLp) + m₁₁ • E₂₂
private lemma liftTwoByTwo_isSymm {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) (m₀₀ m₀₁ m₁₁ : ℝ) :
    (liftTwoByTwo u₁ u₂ m₀₀ m₀₁ m₁₁).IsSymm := by
  ext i j; simp only [liftTwoByTwo, transpose_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply, smul_eq_mul, eq_comm]; ring
private lemma liftTwoByTwo_mulVec {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) (m₀₀ m₀₁ m₁₁ : ℝ) (v :
    Fin n → ℝ) : liftTwoByTwo u₁ u₂ m₀₀ m₀₁ m₁₁ *ᵥ v = (v - (u₁.ofLp ⬝ᵥ v) • u₁.ofLp - (u₂.ofLp ⬝ᵥ
    v) • u₂.ofLp) + (m₀₀ * (u₁.ofLp ⬝ᵥ v) + m₀₁ * (u₂.ofLp ⬝ᵥ v)) • u₁.ofLp + (m₀₁ * (u₁.ofLp ⬝ᵥ v)
    + m₁₁ * (u₂.ofLp ⬝ᵥ v)) • u₂.ofLp := by
  ext i; simp only [liftTwoByTwo, add_mulVec, sub_mulVec, one_mulVec,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]; ring
private lemma dotProduct_liftTwoByTwo_mulVec {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) (m₀₀ m₀₁
    m₁₁ : ℝ) (v : Fin n → ℝ) : v ⬝ᵥ (liftTwoByTwo u₁ u₂ m₀₀ m₀₁ m₁₁ *ᵥ v) = (v ⬝ᵥ v - (u₁.ofLp ⬝ᵥ
    v) ^ 2 - (u₂.ofLp ⬝ᵥ v) ^ 2) + m₀₀ * (u₁.ofLp ⬝ᵥ v) ^ 2 + 2 * m₀₁ * (u₁.ofLp ⬝ᵥ v) * (u₂.ofLp
    ⬝ᵥ v) + m₁₁ * (u₂.ofLp ⬝ᵥ v) ^ 2 := by
  rw [liftTwoByTwo_mulVec]; simp only [dotProduct_add, dotProduct_sub, dotProduct_smul,
    dotProduct_comm v u₁.ofLp, dotProduct_comm v u₂.ofLp, smul_eq_mul]; ring
private lemma liftTwoByTwo_mulVec_span {n : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (hu₁ : u₁.ofLp ⬝ᵥ
    u₁.ofLp = 1) (hu₁₂ : u₁.ofLp ⬝ᵥ u₂.ofLp = 0) (m₀₀ m₀₁ m₁₁ x₁ x₂ : ℝ) (hx₂ : u₂.ofLp ⬝ᵥ u₂.ofLp
    = 1 ∨ x₂ = 0) : liftTwoByTwo u₁ u₂ m₀₀ m₀₁ m₁₁ *ᵥ (x₁ • u₁.ofLp + x₂ • u₂.ofLp) = (m₀₀ * x₁ +
    m₀₁ * x₂) • u₁.ofLp + (m₀₁ * x₁ + m₁₁ * x₂) • u₂.ofLp := by
  have hu₂₁ : u₂.ofLp ⬝ᵥ u₁.ofLp = 0 := by rw [dotProduct_comm, hu₁₂]
  have hd₂ : u₂.ofLp ⬝ᵥ (x₁ • u₁.ofLp + x₂ • u₂.ofLp) = x₂ := by
    rcases hx₂ with h1 | rfl <;> simp [dotProduct_add, dotProduct_smul, *]
  rw [liftTwoByTwo_mulVec, hd₂, show u₁.ofLp ⬝ᵥ (x₁ • u₁.ofLp + x₂ • u₂.ofLp) = x₁ by
    simp [dotProduct_add, dotProduct_smul, hu₁, hu₁₂]]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma posDef_and_cond_le_of_rayleigh {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW_symm : W.IsSymm) {m M : ℝ} (hm : 0 < m) (hray : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → m ≤ v ⬝ᵥ (W
    *ᵥ v) ∧ v ⬝ᵥ (W *ᵥ v) ≤ M) : ∃ hW : W.PosDef, hW.isHermitian.maxEigenvalue /
    hW.isHermitian.minEigenvalue ≤ M / m := by
  obtain ⟨v, hv1, hv_min⟩ := exists_unit_dotProduct_eq_minEigenvalue W
  have hW : W.PosDef :=
    (minEigenvalue_pos_iff_posDef hW_symm).mp (hm.trans_le (hv_min ▸ (hray v hv1).1))
  have hmin : m ≤ hW.isHermitian.minEigenvalue := by
    rw [← minEigenvalue_eq_isHermitian_minEigenvalue hW.isHermitian, ← hv_min]
    exact (hray v hv1).1
  obtain ⟨u, hu1, hu_min⟩ := exists_unit_dotProduct_eq_minEigenvalue (-W)
  have hmax : hW.isHermitian.maxEigenvalue ≤ M := by
    have hneg := (minEigenvalue_eq_isHermitian_minEigenvalue hW.isHermitian.neg).trans
      hW.isHermitian.minEigenvalue_neg
    have hd : u ⬝ᵥ ((-W) *ᵥ u) = -(u ⬝ᵥ (W *ᵥ u)) := by simp [neg_mulVec]
    linarith [(hray u hu1).2, hu_min, hneg, hd]
  have hM : 0 < M := (hm.trans_le hmin).trans_le
    (hW.isHermitian.minEigenvalue_le_maxEigenvalue.trans hmax)
  exact ⟨hW, (div_le_div_of_nonneg_right hmax hW.minEigenvalue_pos.le).trans
    (div_le_div_of_nonneg_left hM.le hm hmin)⟩
/-- Explicit symmetric positive definite DFP weight matrix constructed from `(ς, s, y)`. -/
noncomputable def dfpWeightMatrix {n : ℕ} (ς : ℝ) (s y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n)
    (Fin n) ℝ :=
  if s = 0 then 1 else
    let s' := dfpSignedStep s y; let a := ⟪s', y⟫ / ‖s'‖ ^ 2
    let w := y - a • s'; let u₁ := ‖s'‖⁻¹ • s'; let u₂ := ‖w‖⁻¹ • w
    let c := ‖w‖ / ‖s'‖; let b := (ς + c ^ 2) / a
    let τ := a + b + 2 * Real.sqrt ς; let d := Real.sqrt ς * Real.sqrt τ
    liftTwoByTwo u₁ u₂ (d⁻¹ * (b + Real.sqrt ς)) (d⁻¹ * (-c)) (d⁻¹ * (a + Real.sqrt ς))
@[simp, grind =] theorem dfpWeightMatrix_zero {n : ℕ} (ς : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    dfpWeightMatrix ς 0 y = 1 := by simp [dfpWeightMatrix]
/-- `dfpWeightMatrix ς s y` is symmetric. -/
theorem dfpWeightMatrix_isSymm {n : ℕ} (ς : ℝ) (s y : EuclideanSpace ℝ (Fin n)) : (dfpWeightMatrix
    ς s y).IsSymm := by
  dsimp only [dfpWeightMatrix]; split_ifs
  · exact isSymm_one
  · exact liftTwoByTwo_isSymm _ _ _ _ _
private lemma dotProduct_eq_inner {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : x.ofLp ⬝ᵥ y.ofLp = ⟪x,
    y⟫ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma dotProduct_self_nonneg_real {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  exact sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
private lemma norm_inv_smul_dot_self {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : 0 < ‖v‖) : (‖v‖⁻¹
    • v).ofLp ⬝ᵥ (‖v‖⁻¹ • v).ofLp = 1 := by
  rw [dotProduct_eq_inner, real_inner_self_eq_norm_sq, show ‖‖v‖⁻¹ • v‖ = 1 by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne'], one_pow]
private lemma fin_two_dfp_block_bounds {L μ ς a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hς : 0 < ς)
    (hab_det : a * b - c ^ 2 = ς) (ha_high : a ≤ L) (hab_sum : a + b ≤ (ς + L ^ 2) / μ) :
    let τ := a + b + 2 * Real.sqrt ς; let d := Real.sqrt ς * Real.sqrt τ
    ∃ m M : ℝ, 0 < m ∧ M / m ≤ kappaMaxDFP L μ ς ∧ ∀ z₁ z₂ : ℝ, 0 ≤ 1 - (z₁ ^ 2 + z₂ ^ 2) →
      m ≤ (1 - z₁ ^ 2 - z₂ ^ 2) + d⁻¹ * (b + Real.sqrt ς) * z₁ ^ 2 +
        2 * (d⁻¹ * (-c)) * z₁ * z₂ + d⁻¹ * (a + Real.sqrt ς) * z₂ ^ 2 ∧
      (1 - z₁ ^ 2 - z₂ ^ 2) + d⁻¹ * (b + Real.sqrt ς) * z₁ ^ 2 +
        2 * (d⁻¹ * (-c)) * z₁ * z₂ + d⁻¹ * (a + Real.sqrt ς) * z₂ ^ 2 ≤ M := by
  intro τ d; set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![c, b]]
  have hB_herm : B.IsHermitian :=
    isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [B])
  set lam₁ := hB_herm.minEigenvalue; set lam₂ := hB_herm.maxEigenvalue
  have hlam_sum : lam₂ + lam₁ = a + b := by
    simpa only [RCLike.re_to_real, show B.trace = a + b by simp [B, trace_fin_two]]
      using hB_herm.add_eigenvalues_fin_two
  have hdetB : B.det = ς := by simp [B, det_fin_two]; linear_combination hab_det
  have hlam_prod : lam₂ * lam₁ = ς := by
    simpa only [RCLike.re_to_real, hdetB] using hB_herm.mul_eigenvalues_fin_two
  have hlam_le := hB_herm.minEigenvalue_le_maxEigenvalue
  have hlam₁_pos : 0 < lam₁ := by nlinarith
  have hlam₂_pos : 0 < lam₂ := hlam₁_pos.trans_le hlam_le
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![d⁻¹ * (b + Real.sqrt ς), d⁻¹ * (-c)],
    ![d⁻¹ * (-c), d⁻¹ * (a + Real.sqrt ς)]]
  have hS_symm : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_herm : S.IsHermitian := isHermitian_iff_isSymm.mpr hS_symm
  set r₁ := (Real.sqrt lam₁)⁻¹; set r₂ := (Real.sqrt lam₂)⁻¹
  have hr₂_pos : 0 < r₂ := inv_pos.mpr (Real.sqrt_pos.mpr hlam₂_pos)
  have hr_le : r₂ ≤ r₁ := inv_anti₀ (Real.sqrt_pos.mpr hlam₁_pos) (Real.sqrt_le_sqrt hlam_le)
  have hsp : Real.sqrt lam₂ * Real.sqrt lam₁ = Real.sqrt ς := by
    rw [← Real.sqrt_mul hlam₂_pos.le, hlam_prod]
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hst : Real.sqrt τ = Real.sqrt lam₂ + Real.sqrt lam₁ := by
    rw [show τ = (Real.sqrt lam₂ + Real.sqrt lam₁) ^ 2 by
      dsimp only [τ]; rw [← hlam_sum, ← hsp]; nlinarith [Real.sq_sqrt hlam₁_pos.le,
        Real.sq_sqrt hlam₂_pos.le], Real.sqrt_sq (by positivity)]
  have hsq_ς := Real.sq_sqrt hς.le; have hsq_τ := Real.sq_sqrt hτ_pos.le
  have hS_tr : S.trace = r₁ + r₂ := by
    rw [show S.trace = d⁻¹ * τ by simp [S, trace_fin_two, τ]; ring, ← hsq_τ]
    dsimp only [d, r₁, r₂]; rw [← hsp, hst]; field_simp
  have hS_det : S.det = r₁ * r₂ := by
    have hds : (a + Real.sqrt ς) * (b + Real.sqrt ς) - c ^ 2 = Real.sqrt ς * τ := by
      dsimp only [τ]; linear_combination hab_det - hsq_ς
    rw [show S.det = d⁻¹ * (d⁻¹ * ((a + Real.sqrt ς) * (b + Real.sqrt ς) - c ^ 2)) by
      simp [S, det_fin_two]; ring, hds, ← hsq_τ]
    dsimp only [d, r₁, r₂]; rw [← hsp]; field_simp
  have hS_disc : Real.sqrt (S.trace ^ 2 - 4 * S.det) = r₁ - r₂ := by
    rw [hS_tr, hS_det, show (r₁ + r₂) ^ 2 - 4 * (r₁ * r₂) = (r₁ - r₂) ^ 2 by ring,
      Real.sqrt_sq (sub_nonneg.mpr hr_le)]
  have hS_min : hS_herm.minEigenvalue = r₂ := by
    rw [minEigenvalue_fin_two_of_isSymm hS_symm, hS_disc, hS_tr]; ring
  have hS_max : hS_herm.maxEigenvalue = r₁ := by
    rw [maxEigenvalue_fin_two_of_isSymm hS_symm, hS_disc, hS_tr]; ring
  refine ⟨min r₂ 1, max r₁ 1, lt_min hr₂_pos one_pos, ?_, fun z₁ z₂ hperp ↦ ?_⟩
  · have hrat : max r₁ 1 / min r₂ 1 ≤ Real.sqrt (max (1 / lam₁) (max lam₂ (lam₂ / lam₁))) := by
      by_cases hr₂1 : r₂ ≤ 1
      · rw [min_eq_left hr₂1]; by_cases hr₁1 : r₁ ≤ 1
        · rw [max_eq_right hr₁1, one_div, inv_inv]
          exact Real.sqrt_le_sqrt ((le_max_left _ _).trans (le_max_right _ _))
        · push Not at hr₁1; rw [max_eq_left hr₁1.le, show r₁ / r₂ = Real.sqrt (lam₂ / lam₁) by
            dsimp only [r₁, r₂]; rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv,
              ← Real.sqrt_div hlam₂_pos.le]]
          exact Real.sqrt_le_sqrt ((le_max_right _ _).trans (le_max_right _ _))
      · push Not at hr₂1; rw [min_eq_right hr₂1.le, max_eq_left (hr₂1.trans_le hr_le).le, div_one,
          show r₁ = Real.sqrt (1 / lam₁) by
            dsimp only [r₁]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]]
        exact Real.sqrt_le_sqrt (le_max_left _ _)
    have hi : 1 / lam₁ = lam₂ / ς := by
      rw [← hlam_prod, one_div, eq_div_iff (mul_ne_zero hlam₂_pos.ne' hlam₁_pos.ne'),
        mul_comm lam₂ lam₁, inv_mul_cancel_left₀ hlam₁_pos.ne']
    have hmax_eq : max (1 / lam₁) (max lam₂ (lam₂ / lam₁)) =
        lam₂ * max (1 / ς) (max 1 (lam₂ / ς)) := by
      rw [hi, show lam₂ / lam₁ = lam₂ * (lam₂ / ς) by rw [← hi, mul_one_div],
        mul_max_of_nonneg _ _ hlam₂_pos.le, mul_max_of_nonneg _ _ hlam₂_pos.le,
        mul_one_div, mul_one]
    refine hrat.trans ?_; rw [hmax_eq, Real.sqrt_mul hlam₂_pos.le, kappaMaxDFP_def]
    have hlam₂_le : lam₂ ≤ (ς + L ^ 2) / μ := by linarith
    refine le_trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_le_sqrt (max_le_max le_rfl (max_le_max le_rfl ?_)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (le_max_right _ _)
    exact (div_le_div_of_nonneg_right hlam₂_le hς.le).trans_eq (div_div _ _ _)
  · have hz_dot : (![z₁, z₂] : Fin 2 → ℝ) ⬝ᵥ ![z₁, z₂] = z₁ ^ 2 + z₂ ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, sq]
    have hqS : ![z₁, z₂] ⬝ᵥ (S *ᵥ ![z₁, z₂]) = d⁻¹ * (b + Real.sqrt ς) * z₁ ^ 2 +
        2 * (d⁻¹ * (-c)) * z₁ * z₂ + d⁻¹ * (a + Real.sqrt ς) * z₂ ^ 2 := by
      simp only [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        cons_val_zero, cons_val_one]; ring
    have hSl := hS_herm.minEigenvalue_mul_dotProduct_le ![z₁, z₂]
    have hSh := hS_herm.dotProduct_le_maxEigenvalue_mul ![z₁, z₂]
    rw [hS_min, hz_dot, hqS] at hSl; rw [hS_max, hz_dot, hqS] at hSh
    have hz0 : 0 ≤ z₁ ^ 2 + z₂ ^ 2 := by positivity
    exact ⟨by linarith [mul_le_mul_of_nonneg_right (min_le_left r₂ 1) hz0,
        mul_le_mul_of_nonneg_right (min_le_right r₂ 1) hperp],
      by linarith [mul_le_mul_of_nonneg_right (le_max_left r₁ 1) hz0,
        mul_le_mul_of_nonneg_right (le_max_right r₁ 1) hperp]⟩
/-- Constructive DFP weight theorem (signed curvature) with explicit `dfpWeightMatrix`. -/
theorem dfpWeightMatrix_posDef_and_cond_le {n : ℕ} [NeZero n] {L μ ς : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0 < ς) {s y : EuclideanSpace ℝ (Fin n)}
    (hcurv : μ * ‖s‖ ^ 2 ≤ |⟪s, y⟫|) (hsy_le : |⟪s, y⟫| ≤ L * ‖s‖ ^ 2) (hy : ‖y‖ ≤ L * ‖s‖) :
    let W := dfpWeightMatrix ς s y
    (∀ {p : ℕ} (T₀ Ttilde : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ),
      hosuUpdate T₀ Ttilde W (dfpSignedStep s y) = hosuUpdate T₀ Ttilde W s) ∧
      ∃ hW : W.PosDef, ((W⁻¹)ᵀ * W⁻¹) *ᵥ (dfpSignedStep s y).ofLp = y.ofLp ∧
        hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue ≤ kappaMaxDFP L μ ς := by
  dsimp only; set W := dfpWeightMatrix ς s y
  refine ⟨fun T₀ Ttilde ↦ by
    rw [dfpSignedStep_def]; split_ifs <;> [rfl;
      (rw [show -s = (-1 : ℝ) • s by simp]; exact hosuUpdate_smul T₀ Ttilde W s (by norm_num))], ?_⟩
  by_cases hs : s = 0
  · subst hs; have hy0 : y = 0 := norm_le_zero_iff.mp (by simpa using hy); subst hy0
    obtain ⟨hW, hcond⟩ := posDef_and_cond_le_of_rayleigh (W := (1 : Matrix (Fin n) (Fin n) ℝ))
      (M := 1) isSymm_one one_pos (fun v hv ↦ by simp [hv])
    rw [show W = 1 from dfpWeightMatrix_zero ς 0]
    exact ⟨hW, by simp, (hcond.trans_eq (div_one 1)).trans (one_le_kappaMaxDFP hμ hμL hς)⟩
  · set s' := dfpSignedStep s y
    have hs'_pos : 0 < ‖s'‖ := by rw [norm_dfpSignedStep]; exact norm_pos_iff.mpr hs
    have hs'_sq_pos : 0 < ‖s'‖ ^ 2 := sq_pos_of_pos hs'_pos; set a : ℝ := ⟪s', y⟫ / ‖s'‖ ^ 2
    have ha_low : μ ≤ a := by
      rwa [le_div_iff₀ hs'_sq_pos, inner_dfpSignedStep_right, norm_dfpSignedStep]
    have ha_high : a ≤ L := by
      rwa [div_le_iff₀ hs'_sq_pos, inner_dfpSignedStep_right, norm_dfpSignedStep]
    have ha_pos : 0 < a := hμ.trans_le ha_low; set w := y - a • s'
    set u₁ := ‖s'‖⁻¹ • s'; set u₂ := ‖w‖⁻¹ • w
    have hu₁_dot : u₁.ofLp ⬝ᵥ u₁.ofLp = 1 := norm_inv_smul_dot_self hs'_pos
    have hs'_u₁ : s' = ‖s'‖ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ hs'_pos.ne']
    have hsw_orth : ⟪s', w⟫ = 0 := by
      simp [w, inner_sub_right, inner_smul_right, a, div_mul_cancel₀ _ hs'_sq_pos.ne']
    have hu₁₂_dot : u₁.ofLp ⬝ᵥ u₂.ofLp = 0 := by simp [dotProduct_eq_inner, u₁, u₂, hsw_orth]
    set c : ℝ := ‖w‖ / ‖s'‖; set b : ℝ := (ς + c ^ 2) / a
    have hb_pos : 0 < b := div_pos (by positivity) ha_pos
    have hab_det : a * b - c ^ 2 = ς := by dsimp only [b]; rw [mul_div_cancel₀ _ ha_pos.ne']; ring
    have hab_sum_le : a + b ≤ (ς + L ^ 2) / μ := by
      have hpyth : ‖y‖ ^ 2 = a ^ 2 * ‖s'‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [show y = a • s' + w by simp [w], norm_add_sq_real (a • s') w, inner_smul_left,
          hsw_orth, norm_smul, Real.norm_of_nonneg ha_pos.le]; ring
      have hac : a ^ 2 + c ^ 2 ≤ L ^ 2 := by
        rw [show a ^ 2 + c ^ 2 = ‖y‖ ^ 2 / ‖s'‖ ^ 2 by
          dsimp only [c]; rw [hpyth]; field_simp [hs'_pos.ne'], div_le_iff₀ hs'_sq_pos,
          norm_dfpSignedStep]; nlinarith [hy, norm_nonneg y, norm_nonneg s]
      rw [show a + b = (ς + (a ^ 2 + c ^ 2)) / a by dsimp only [b]; field_simp [ha_pos.ne']; ring]
      exact (div_le_div_of_nonneg_right (by linarith) ha_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hμ ha_low)
    set τ : ℝ := a + b + 2 * Real.sqrt ς; have hτ_pos : 0 < τ := by positivity
    set d : ℝ := Real.sqrt ς * Real.sqrt τ; have hd_pos : 0 < d := by positivity
    have hW_eq : W = liftTwoByTwo u₁ u₂ (d⁻¹ * (b + Real.sqrt ς)) (d⁻¹ * (-c))
        (d⁻¹ * (a + Real.sqrt ς)) := ite_eq_right_iff.mpr fun h ↦ absurd h hs
    have hu₂_c : ∀ q : ℝ, (c = 0 → q = 0) → u₂.ofLp ⬝ᵥ u₂.ofLp = 1 ∨ q = 0 := fun q hq ↦ by
      by_cases hw : w = 0 <;> [exact Or.inr (hq (by simp [c, hw]));
        exact Or.inl (norm_inv_smul_dot_self (norm_pos_iff.mpr hw))]
    obtain ⟨m, M, hm_pos, hMm_le, hS_ray⟩ :=
      fin_two_dfp_block_bounds ha_pos hb_pos hς hab_det ha_high hab_sum_le
    have hray : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → m ≤ v ⬝ᵥ (W *ᵥ v) ∧ v ⬝ᵥ (W *ᵥ v) ≤ M := by
      intro v hv1; rw [hW_eq, dotProduct_liftTwoByTwo_mulVec, hv1]
      set z₁ := u₁.ofLp ⬝ᵥ v; set z₂ := u₂.ofLp ⬝ᵥ v
      have hu₂_z : (u₂.ofLp ⬝ᵥ u₂.ofLp) * z₂ ^ 2 = z₂ ^ 2 := by
        by_cases hw : w = 0 <;>
          [simp [z₂, u₂, hw]; rw [norm_inv_smul_dot_self (norm_pos_iff.mpr hw), one_mul]]
      have he : (v - z₁ • u₁.ofLp - z₂ • u₂.ofLp) ⬝ᵥ (v - z₁ • u₁.ofLp - z₂ • u₂.ofLp) =
          1 - (z₁ ^ 2 + z₂ ^ 2) := by
        simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_comm v u₁.ofLp, dotProduct_comm v u₂.ofLp, hv1, hu₁_dot, hu₁₂_dot,
          dotProduct_comm u₂.ofLp u₁.ofLp, smul_eq_mul, z₁, z₂]; linear_combination hu₂_z
      have hnn := dotProduct_self_nonneg_real (v - z₁ • u₁.ofLp - z₂ • u₂.ofLp)
      exact hS_ray z₁ z₂ (by linarith)
    obtain ⟨hW, hcond⟩ := posDef_and_cond_le_of_rayleigh (dfpWeightMatrix_isSymm ς s y) hm_pos hray
    have hy_lp : y.ofLp = (a * ‖s'‖) • u₁.ofLp + (c * ‖s'‖) • u₂.ofLp := congrArg WithLp.ofLp (by
      have hw_u₂ : w = ‖w‖ • u₂ := by
        by_cases hw : w = 0 <;>
          [simp [hw]; simp [u₂, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]]
      calc y = a • (‖s'‖ • u₁) + ‖w‖ • u₂ := by rw [← hs'_u₁, ← hw_u₂]; simp [w]
        _ = (a * ‖s'‖) • u₁ + (c * ‖s'‖) • u₂ := by rw [smul_smul, div_mul_cancel₀ ‖w‖ hs'_pos.ne'])
    have hWWy : W *ᵥ (W *ᵥ y.ofLp) = s'.ofLp := by
      rw [hy_lp, hW_eq, liftTwoByTwo_mulVec_span hu₁_dot hu₁₂_dot _ _ _ _ _
        (hu₂_c _ fun hc ↦ by simp [hc]), liftTwoByTwo_mulVec_span hu₁_dot hu₁₂_dot _ _ _ _ _
        (hu₂_c _ fun hc ↦ by simp [hc])]
      have hsc : ∀ (A B C N : ℝ), A * B - C ^ 2 = ς →
          let T := A + B + 2 * Real.sqrt ς; let D := Real.sqrt ς * Real.sqrt T; 0 < T → 0 < D →
          D⁻¹ * (B + Real.sqrt ς) * (D⁻¹ * (B + Real.sqrt ς) * (A * N) + D⁻¹ * (-C) * (C * N)) +
              D⁻¹ * (-C) * (D⁻¹ * (-C) * (A * N) + D⁻¹ * (A + Real.sqrt ς) * (C * N)) = N ∧
            D⁻¹ * (-C) * (D⁻¹ * (B + Real.sqrt ς) * (A * N) + D⁻¹ * (-C) * (C * N)) +
              D⁻¹ * (A + Real.sqrt ς) * (D⁻¹ * (-C) * (A * N) +
                D⁻¹ * (A + Real.sqrt ς) * (C * N)) = 0 := by
        intro A B C N habT T D hT hD; have hsq_ς := Real.sq_sqrt hς.le
        have hTs := (Real.sqrt_pos.mpr hT).ne'; have hςs := (Real.sqrt_pos.mpr hς).ne'
        refine ⟨by dsimp only [D]; field_simp [hςs, hTs]; rw [Real.sq_sqrt hT.le]; dsimp only [T]
                   linear_combination N * (B + 2 * Real.sqrt ς) * (habT - hsq_ς),
          by field_simp [hD.ne']; linear_combination -(C * N) * (habT - hsq_ς)⟩
      obtain ⟨hc1, hc2⟩ := hsc a b c ‖s'‖ hab_det hτ_pos hd_pos
      rw [hc1, hc2, zero_smul, add_zero]; exact congrArg WithLp.ofLp hs'_u₁.symm
    have hWi : W⁻¹ * W = 1 := nonsing_inv_mul W ((isUnit_iff_isUnit_det W).mp hW.isUnit)
    refine ⟨hW, ?_, hcond.trans hMm_le⟩
    rw [transpose_nonsing_inv, (dfpWeightMatrix_isSymm ς s y).eq, ← hWWy, ← mulVec_mulVec,
      mulVec_mulVec _ W⁻¹ W, hWi, one_mulVec, mulVec_mulVec _ W⁻¹ W, hWi, one_mulVec]
/-- Positive-curvature DFP weight matrix existence (`μ * ‖s‖ ^ 2 ≤ ⟪s, y⟫ ≤ L * ‖s‖ ^ 2`). -/
theorem exists_posDef_dfp_weight_of_pos_curv {n : ℕ} [NeZero n] {L μ ς : ℝ} (hμ : 0 < μ) (hμL : μ ≤
    L) (hς : 0 < ς) {s y : EuclideanSpace ℝ (Fin n)} (hcurv : μ * ‖s‖ ^ 2 ≤ ⟪s, y⟫) (hsy_le : ⟪s,
    y⟫ ≤ L * ‖s‖ ^ 2) (hy : ‖y‖ ≤ L * ‖s‖) : ∃ (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.PosDef),
    ((W⁻¹)ᵀ * W⁻¹) *ᵥ s.ofLp = y.ofLp ∧ hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue
    ≤ kappaMaxDFP L μ ς := by
  have hs_nn : 0 ≤ ⟪s, y⟫ := (mul_nonneg hμ.le (sq_nonneg ‖s‖)).trans hcurv
  obtain ⟨_, hW, hsec, hcond⟩ := dfpWeightMatrix_posDef_and_cond_le hμ hμL hς
    (by rwa [abs_of_nonneg hs_nn]) (by rwa [abs_of_nonneg hs_nn]) hy
  rw [dfpSignedStep_of_nonneg hs_nn] at hsec; exact ⟨dfpWeightMatrix ς s y, hW, hsec, hcond⟩
/-- Signed-curvature DFP weight matrix existence with `hosuUpdate` invariance. -/
theorem exists_posDef_dfp_weight {n : ℕ} [NeZero n] {L μ ς : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0
    < ς) {s y : EuclideanSpace ℝ (Fin n)} (hcurv : μ * ‖s‖ ^ 2 ≤ |⟪s, y⟫|) (hsy_le : |⟪s, y⟫| ≤ L *
    ‖s‖ ^ 2) (hy : ‖y‖ ≤ L * ‖s‖) : ∃ (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.PosDef), ((W⁻¹)ᵀ *
    W⁻¹) *ᵥ (dfpSignedStep s y).ofLp = y.ofLp ∧ hW.isHermitian.maxEigenvalue /
    hW.isHermitian.minEigenvalue ≤ kappaMaxDFP L μ ς ∧ ∀ {p : ℕ} (T₀ Ttilde : EuclideanSpace ℝ (Fin
    n) [×p]→L[ℝ] ℝ), hosuUpdate T₀ Ttilde W (dfpSignedStep s y) = hosuUpdate T₀ Ttilde W s := by
  obtain ⟨hhosu, hW, hsec, hcond⟩ := dfpWeightMatrix_posDef_and_cond_le hμ hμL hς hcurv hsy_le hy
  exact ⟨dfpWeightMatrix ς s y, hW, hsec, hcond, hhosu⟩
/-- Guarded DFP tensor update on off-refresh steps (`\label{HOSUupdateDFP}`). -/
noncomputable def dfpGuardedUpdate {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (L μ ς : ℝ)
    (T_prev : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (x_prev s_prev x_curr : EuclideanSpace ℝ (Fin
    n)) : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ :=
  let y_prev := gradient f x_curr - gradient f x_prev
  if μ * ‖s_prev‖ ^ 2 ≤ |⟪s_prev, y_prev⟫| ∧ ‖y_prev‖ ≤ L * ‖s_prev‖ then
    secantStepUpdate f p T_prev (dfpWeightMatrix ς s_prev y_prev) x_prev s_prev
  else T_prev
theorem dfpGuardedUpdate_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (L μ ς : ℝ)
    (T_prev : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ)
    (x_prev s_prev x_curr : EuclideanSpace ℝ (Fin n)) :
    dfpGuardedUpdate f p L μ ς T_prev x_prev s_prev x_curr =
      let y_prev := gradient f x_curr - gradient f x_prev
      if μ * ‖s_prev‖ ^ 2 ≤ |⟪s_prev, y_prev⟫| ∧ ‖y_prev‖ ≤ L * ‖s_prev‖ then
        secantStepUpdate f p T_prev (dfpWeightMatrix ς s_prev y_prev) x_prev s_prev
      else T_prev := by rfl
/-- Off-refresh operator-norm error bound for `dfpGuardedUpdate`. -/
theorem norm_dfpGuardedUpdate_sub_le {n p : ℕ} [NeZero n] {L μ ς : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hς : 0 < ς) (f : EuclideanSpace ℝ (Fin n) → ℝ) (T_prev : EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ)
    (x_prev s_prev x_curr : EuclideanSpace ℝ (Fin n)) : ‖dfpGuardedUpdate f p L μ ς T_prev x_prev
    s_prev x_curr - averagedTensor f p x_prev s_prev‖ ≤ kappaMaxDFP L μ ς ^ p * ‖T_prev -
    averagedTensor f p x_prev s_prev‖ := by
  rw [dfpGuardedUpdate_def]; set y_prev := gradient f x_curr - gradient f x_prev
  by_cases hg : μ * ‖s_prev‖ ^ 2 ≤ |⟪s_prev, y_prev⟫| ∧ ‖y_prev‖ ≤ L * ‖s_prev‖
  · simp only [hg, and_self, ↓reduceIte]
    have hsy_le : |⟪s_prev, y_prev⟫| ≤ L * ‖s_prev‖ ^ 2 :=
      (abs_real_inner_le_norm s_prev y_prev).trans
        ((mul_le_mul_of_nonneg_left hg.2 (norm_nonneg _)).trans_eq (by ring))
    obtain ⟨_, hW, _, hcond⟩ := dfpWeightMatrix_posDef_and_cond_le hμ hμL hς hg.1 hsy_le hg.2
    have hnn := div_nonneg
      (hW.minEigenvalue_pos.le.trans hW.isHermitian.minEigenvalue_le_maxEigenvalue)
      hW.minEigenvalue_pos.le
    exact (opNorm_secantStepUpdate_sub_le_cond_pow f T_prev hW x_prev s_prev).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hcond p) (norm_nonneg _))
  · simp only [hg, ↓reduceIte]; simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_kappaMaxDFP_pow hμ hμL hς p) (norm_nonneg (T_prev - averagedTensor f p x_prev s_prev))
/-- Tensor sequence rule of the DFP finite-difference-restart method (`\label{ARpDFP}`). -/
def IsDFPFDTensorSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ) (L μ ς : ℝ) (x s : ℕ →
    EuclideanSpace ℝ (Fin n)) (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) : Prop :=
  ∀ k : ℕ, if k % m = 0 then T k = fdSymTensor f p (x k) (fdStepSize m s k)
    else T k = dfpGuardedUpdate f p L μ ς (T (k - 1)) (x (k - 1)) (s (k - 1)) (x k)
@[simp, grind =] theorem isDFPFDTensorSeq_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (L μ ς : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) : IsDFPFDTensorSeq f p m L μ ς x s T ↔ ∀ k : ℕ,
      if k % m = 0 then T k = fdSymTensor f p (x k) (fdStepSize m s k)
      else T k = dfpGuardedUpdate f p L μ ς (T (k - 1)) (x (k - 1)) (s (k - 1)) (x k) := by rfl
/-- Tensor sequence rule of the DFP lazy-restart method. -/
def IsDFPLazyTensorSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ) (L μ ς : ℝ) (x s : ℕ →
    EuclideanSpace ℝ (Fin n)) (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) : Prop :=
  ∀ k : ℕ, if k % m = 0 then T k = iteratedFDeriv ℝ p f (x k)
    else T k = dfpGuardedUpdate f p L μ ς (T (k - 1)) (x (k - 1)) (s (k - 1)) (x k)
@[simp, grind =] theorem isDFPLazyTensorSeq_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (L μ ς : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n))
    (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) : IsDFPLazyTensorSeq f p m L μ ς x s T ↔ ∀ k : ℕ,
      if k % m = 0 then T k = iteratedFDeriv ℝ p f (x k)
      else T k = dfpGuardedUpdate f p L μ ς (T (k - 1)) (x (k - 1)) (s (k - 1)) (x k) := by rfl
/-- `IsDFPFDTensorSeq` satisfies `IsTensorApproxStep` when `k % m = 0 → 0 < fdStepSize m s k`. -/
theorem isTensorApproxStep_of_isDFPFDTensorSeq {n p m : ℕ} [NeZero n] (hp : 1 ≤ p) {L μ ς L_p : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0 < ς) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ p
    f) (hlip : HasLipschitzIteratedFDeriv f p L_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)} {T : ℕ →
    EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} (hT : IsDFPFDTensorSeq f p m L μ ς x s T) {k : ℕ} (hh : k
    % m = 0 → 0 < fdStepSize m s k) : IsTensorApproxStep f p m (L_p / 2) (L_p / 2) (kappaMaxDFP L μ
    ς ^ p) x s T k := by
  have hk := hT k; by_cases hmod : k % m = 0
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_eq_zero hmod, hk]
    exact norm_fdSymTensor_fdStepSize_sub_le hp hf hlip (x k) s (hh hmod)
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_ne_zero hmod, hk]
    exact norm_dfpGuardedUpdate_sub_le hμ hμL hς f (T (k - 1)) (x (k - 1)) (s (k - 1)) (x k)
/-- `IsDFPLazyTensorSeq` satisfies `IsTensorApproxStep` unconditionally at every iteration `k`. -/
theorem isTensorApproxStep_of_isDFPLazyTensorSeq {n p m : ℕ} [NeZero n] {L μ ς : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hς : 0 < ς) {f : EuclideanSpace ℝ (Fin n) → ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin
    n)} {T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} (hT : IsDFPLazyTensorSeq f p m L μ ς x s T)
    (k : ℕ) : IsTensorApproxStep f p m 0 0 (kappaMaxDFP L μ ς ^ p) x s T k := by
  have hk := hT k; by_cases hmod : k % m = 0
  · simp only [hmod, ↓reduceIte] at hk; simp [isTensorApproxStep_of_mod_eq_zero hmod, hk]
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_ne_zero hmod, hk]
    exact norm_dfpGuardedUpdate_sub_le hμ hμL hς f (T (k - 1)) (x (k - 1)) (s (k - 1)) (x k)

end Papers.arxiv_2509_07580
