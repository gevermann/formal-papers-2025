module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuancheng Luo, Dmitriy Yamkovoy, Guillermo
   Garcia, "Constraint Optimized Multichannel Mixer-limiter Design", arXiv:2507.06769 (v3),
   https://arxiv.org/abs/2507.06769, DOI: https://doi.org/10.1109/ICASSP55912.2026.11462289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_06769.QpMixerLimiter
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Channel-Mixture Distortion Objective and Spectral PSD Characterization

Formalizes Section III (`\label{SEC:OBJ}`) of Luo, Yamkovoy, and Garcia (`arXiv:2507.06769v3`):
the logarithmic decibel channel-mixture distortion objective, its equivalent product-of-powers
formulation `g(x)`, gradient and Hessian at arbitrary positive gain vectors and at unity `1`,
second-order Taylor surrogate in standard QP form, Sherman-Morrison inverse and unconstrained
critical point, and the secular-equation spectral characterization showing that the Hessian-negated
QP matrix `Q = diag(w) - w wᵀ` is positive semi-definite if and only if `∑ n, w n ≤ 1`.

## Main declarations

- `dbDistortion`, `productGain`: weighted decibel distortion and product gain
  (`\eqref{EQ:OBJ:LOUD}`).
- `dbDistortion_eq_logb_productGain`, `dbDistortion_le_iff_productGain_le`: logarithmic identity
  and order equivalence on the positive orthant.
- `gradProductGain`, `hessProductGain`, `hasFDerivAt_productGain`: exact
  gradient, Hessian, and
  Fréchet derivative of `productGain`
  (`\eqref{EQ:OBJ:LOUD_APPX_GRAD}`–`\eqref{EQ:OBJ:LOUD_APPX_HESS}`).
- `productGain_one`, `gradProductGain_one`, `hessProductGain_one`: evaluations at unity
  (`\eqref{EQ:OBJ:LOUD_APPX_QUAD}`).
- `taylorSurrogate`, `distortionQpMatrix`, `distortionQpLinear`,
  `distortionQpConst`,

  `qpObjective_distortion_eq_one_sub_taylorSurrogate`: standard QP formulation of
  `1 - h(x)`
  (`\eqref{EQ:OBJ:LOUD_APPX}`, `\eqref{EQ:OBJ:LOUD_OBJ}`).
- `shermanMorrisonInv`, `distortionQpMatrix_mul_shermanMorrisonInv`,
  `unconstrainedCriticalPoint`, `unconstrainedCriticalPoint_ge_one_iff`: Sherman-Morrison inverse
  and critical point condition `x_* ≥ 1 ↔ ∑ n, w n < 1` (`\eqref{EQ:OBJ:LOUD_OBJ_CRIT}`–
  `\eqref{EQ:OBJ:LOUD_OBJ_RATE_BND}`).
- `secularFunction`, `secularFunction_eq`, `eigenvalue_secularFunction_eq_zero`,
  `secularFunction_eq_zero_eigenvalue`, `distortionQpMatrix_posSemidef_iff`,
  `exists_neg_and_interlaced_secular_roots`: secular equation identity and
  necessary and sufficient
  rate-sum bound `Q.PosSemidef ↔ ∑ n, w n ≤ 1`
  (`\eqref{EQ:OBJ:SECULAR}`–`\eqref{EQ:OBJ:PSD_SUFF}`).

## Source correspondence

- `\label{EQ:OBJ:LOUD}`–`\label{EQ:OBJ:LOUD_APPX_QUAD}` (`flexlim_icassp_v3.tex:410-452`)
- `\label{EQ:OBJ:LOUD_OBJ}`–`\label{EQ:OBJ:LOUD_OBJ_RATE_BND}`
  (`flexlim_icassp_v3.tex:454-483`)
- `\label{EQ:OBJ:SECULAR}`–`\label{EQ:OBJ:PSD_SUFF}` (`flexlim_icassp_v3.tex:487-519`)
-/

public section

namespace Papers.arxiv_2507_06769

open scoped BigOperators Matrix

section DistortionSurrogate

/-- Weighted decibel gain-reduction distortion `∑_{n=1}^N w_n · 20 log₁₀(x_n)`
(`\eqref{EQ:OBJ:LOUD}`). -/
noncomputable def dbDistortion {N : ℕ} (w x : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, w n * (20 * Real.logb 10 (x n))

/-- Product-of-powers gain objective `g(x) = ∏_{n=1}^N x_n^{w_n}` (`\eqref{EQ:OBJ:LOUD}`). -/
noncomputable def productGain {N : ℕ} (w x : Fin N → ℝ) : ℝ :=
  ∏ n : Fin N, (x n) ^ (w n)

/-- On the positive orthant `x > 0`, `dbDistortion w x = 20 log₁₀(productGain w x)`
(`\eqref{EQ:OBJ:LOUD}`). -/
theorem dbDistortion_eq_logb_productGain {N : ℕ} (w : Fin N → ℝ) {x : Fin N → ℝ}
    (hx : ∀ n, 0 < x n) :
    dbDistortion w x = 20 * Real.logb 10 (productGain w x) := by
  have hprod_pos : 0 < productGain w x :=
    Finset.prod_pos fun n _ ↦ Real.rpow_pos_of_pos (hx n) (w n)
  dsimp only [dbDistortion, productGain, Real.logb]
  rw [Real.log_prod (fun n _ ↦ ne_of_gt (Real.rpow_pos_of_pos (hx n) (w n)))]
  simp_rw [Real.log_rpow (hx _)]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Maximizing decibel distortion over positive gains is equivalent to maximizing `productGain`
(`\eqref{EQ:OBJ:LOUD}`). -/
theorem dbDistortion_le_iff_productGain_le {N : ℕ} (w : Fin N → ℝ) {x y : Fin N → ℝ}
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) :
    dbDistortion w x ≤ dbDistortion w y ↔ productGain w x ≤ productGain w y := by
  rw [dbDistortion_eq_logb_productGain w hx, dbDistortion_eq_logb_productGain w hy]
  have hgx : 0 < productGain w x := Finset.prod_pos fun n _ ↦ Real.rpow_pos_of_pos (hx n) (w n)
  have hgy : 0 < productGain w y := Finset.prod_pos fun n _ ↦ Real.rpow_pos_of_pos (hy n) (w n)
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  constructor
  · intro h
    dsimp only [Real.logb] at h
    have hlog : Real.log (productGain w x) ≤ Real.log (productGain w y) := by
      have h1 : Real.log (productGain w x) / Real.log 10 ≤
          Real.log (productGain w y) / Real.log 10 := by linarith
      exact (div_le_div_iff_of_pos_right hlog10).mp h1
    exact (Real.log_le_log_iff hgx hgy).mp hlog
  · intro h
    dsimp only [Real.logb]
    have hlog : Real.log (productGain w x) ≤ Real.log (productGain w y) :=
      (Real.log_le_log_iff hgx hgy).mpr h
    have h1 : Real.log (productGain w x) / Real.log 10 ≤
        Real.log (productGain w y) / Real.log 10 :=
      (div_le_div_iff_of_pos_right hlog10).mpr hlog
    linarith

/-- Gradient vector `∇g(x)` of `productGain` (`\eqref{EQ:OBJ:LOUD_APPX_GRAD}`). -/
noncomputable def gradProductGain {N : ℕ} (w x : Fin N → ℝ) (i : Fin N) : ℝ :=
  w i * (x i) ^ (w i - 1) * ∏ n ∈ Finset.univ.erase i, (x n) ^ (w n)

/-- Hessian matrix `H(x)` of `productGain` (`\eqref{EQ:OBJ:LOUD_APPX_HESS}`). -/
noncomputable def hessProductGain {N : ℕ} (w x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      w i * (w i - 1) * (x i) ^ (w i - 2) * ∏ n ∈ Finset.univ.erase i, (x n) ^ (w n)
    else
      w i * w j * (x i) ^ (w i - 1) * (x j) ^ (w j - 1) *
        ∏ n ∈ (Finset.univ.erase i).erase j, (x n) ^ (w n)

/-- Fréchet differentiability of `productGain w` at every positive gain vector `x > 0` with
derivative given by `gradProductGain w x` (`\eqref{EQ:OBJ:LOUD_APPX_GRAD}`). -/
theorem hasFDerivAt_productGain {N : ℕ} (w : Fin N → ℝ) {x : Fin N → ℝ}
    (hx : ∀ n, 0 < x n) :
    HasFDerivAt (productGain w)
      (∑ i : Fin N,
        (gradProductGain w x i) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ : Fin N ↦ ℝ) i) x := by
  have hterm : ∀ n : Fin N,
      HasFDerivAt (fun y : Fin N → ℝ ↦ (y n) ^ (w n))
        ((w n * (x n) ^ (w n - 1)) •
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ : Fin N ↦ ℝ) n)) x := by
    intro n
    have hproj : HasFDerivAt (fun y : Fin N → ℝ ↦ y n) (ContinuousLinearMap.proj n) x :=
      ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ : Fin N ↦ ℝ) n)
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (w n)) (w n * (x n) ^ (w n - 1)) (x n) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hx n)))
    simpa [Function.comp_def] using hrpow.comp_hasFDerivAt x hproj
  have hprod_s : ∀ s : Finset (Fin N),
      HasFDerivAt (fun y : Fin N → ℝ ↦ ∏ n ∈ s, (y n) ^ (w n))
        (∑ i ∈ s, (w i * (x i) ^ (w i - 1) * ∏ n ∈ s.erase i, (x n) ^ (w n)) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ : Fin N ↦ ℝ) i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (1 : ℝ) x
    | @insert a s has ih =>
      simp only [Finset.prod_insert has, Finset.sum_insert has]
      have hmul := (hterm a).mul ih
      convert hmul using 1
      ext v
      simp only [add_apply, smul_apply,
        sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Finset.erase_insert has]
      have herase : ∀ i ∈ s, (insert a s).erase i = insert a (s.erase i) := fun i hi ↦
        Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi has).symm
      have hsum_eq :
          ∑ i ∈ s, w i * (x i) ^ (w i - 1) * (∏ n ∈ (insert a s).erase i, (x n) ^ (w n)) * v i =
            (x a) ^ (w a) * ∑ i ∈ s,
              w i * (x i) ^ (w i - 1) * (∏ n ∈ s.erase i, (x n) ^ (w n)) * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have ha_not : a ∉ s.erase i := fun hmem ↦ has (Finset.mem_of_mem_erase hmem)
        rw [herase i hi, Finset.prod_insert ha_not]
        ring
      rw [hsum_eq]
      ring
  exact hprod_s Finset.univ

/-- At unity `x = 1`, `productGain w 1 = 1` (`\eqref{EQ:OBJ:LOUD_APPX_QUAD}`). -/
@[simp]
theorem productGain_one {N : ℕ} (w : Fin N → ℝ) :
    productGain w (1 : Fin N → ℝ) = 1 := by
  simp [productGain]

/-- At unity `x = 1`, `∇g(1) = w` (`\eqref{EQ:OBJ:LOUD_APPX_QUAD}`). -/
@[simp]
theorem gradProductGain_one {N : ℕ} (w : Fin N → ℝ) :
    gradProductGain w (1 : Fin N → ℝ) = w := by
  ext i
  simp [gradProductGain]

/-- At unity `x = 1`, `H(1) = w wᵀ - diag(w)` (`\eqref{EQ:OBJ:LOUD_APPX_QUAD}`). -/
@[simp]
theorem hessProductGain_one {N : ℕ} (w : Fin N → ℝ) :
    hessProductGain w (1 : Fin N → ℝ) = Matrix.vecMulVec w w - Matrix.diagonal w := by
  ext i j
  dsimp only [hessProductGain, Matrix.of_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.diagonal_apply]
  simp only [Pi.one_apply, Real.one_rpow, Finset.prod_const_one, mul_one]
  split_ifs with hij
  · subst hij
    ring
  · ring

/-- Second-order Taylor polynomial `h(x)` of `productGain w` at expansion center `a`
(`\eqref{EQ:OBJ:LOUD_APPX}`). -/
noncomputable def taylorSurrogate {N : ℕ} (w a x : Fin N → ℝ) : ℝ :=
  productGain w a + ((x - a) ⬝ᵥ gradProductGain w a) +
    (1 / 2 : ℝ) * ((x - a) ⬝ᵥ (hessProductGain w a *ᵥ (x - a)))

/-- Quadratic matrix `Q = -H(1) = diag(w) - w wᵀ` (`\eqref{EQ:OBJ:LOUD_OBJ}`). -/
def distortionQpMatrix {N : ℕ} (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal w - Matrix.vecMulVec w w

/-- Linear vector `c = -(w + Q 1) = (wᵀ 1 - 2) w` (`\eqref{EQ:OBJ:LOUD_OBJ}`). -/
def distortionQpLinear {N : ℕ} (w : Fin N → ℝ) : Fin N → ℝ :=
  ((∑ n : Fin N, w n) - 2) • w

/-- Constant offset `d = (1 / 2) 1ᵀ Q 1 + wᵀ 1` (`\eqref{EQ:OBJ:LOUD_OBJ}`). -/
noncomputable def distortionQpConst {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 : Fin N → ℝ) ⬝ᵥ (distortionQpMatrix w *ᵥ 1)) + (w ⬝ᵥ 1)

private lemma distortionQpMatrix_isSymm {N : ℕ} (w : Fin N → ℝ) :
    (distortionQpMatrix w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, distortionQpMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, mul_comm]

private lemma distortionQpLinear_eq_neg_add_mulVec_one {N : ℕ} (w : Fin N → ℝ) :
    distortionQpLinear w = -(w + distortionQpMatrix w *ᵥ 1) := by
  ext i
  simp only [distortionQpLinear, distortionQpMatrix, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
    Matrix.vecMulVec_mulVec, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
    Pi.one_apply, smul_eq_mul, dotProduct_one, op_smul_eq_smul, mul_one]
  ring

/-- The standard QP objective `f(x)` parameterized by `(Q, c, d)` equals `1 - h(x)` where `h(x)`
is the second-order Taylor approximation of `g(x)` at `a = 1` (`\eqref{EQ:OBJ:LOUD_OBJ}`). -/
theorem qpObjective_distortion_eq_one_sub_taylorSurrogate {N : ℕ} (w x : Fin N → ℝ) :
    qpObjective (distortionQpMatrix w) (distortionQpLinear w) (distortionQpConst w) x =
      1 - taylorSurrogate w (1 : Fin N → ℝ) x := by
  have hQ_neg : hessProductGain w 1 = -distortionQpMatrix w := by
    rw [hessProductGain_one, distortionQpMatrix, neg_sub]
  have hsymm : (1 : Fin N → ℝ) ⬝ᵥ (distortionQpMatrix w *ᵥ x) =
      x ⬝ᵥ (distortionQpMatrix w *ᵥ 1) := by
    calc
      (1 : Fin N → ℝ) ⬝ᵥ (distortionQpMatrix w *ᵥ x)
        = ((1 : Fin N → ℝ) ᵥ* distortionQpMatrix w) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = ((distortionQpMatrix w)ᵀ *ᵥ 1) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
      _ = (distortionQpMatrix w *ᵥ 1) ⬝ᵥ x := by rw [(distortionQpMatrix_isSymm w).eq]
      _ = x ⬝ᵥ (distortionQpMatrix w *ᵥ 1) := dotProduct_comm _ _
  rw [qpObjective_apply]
  unfold taylorSurrogate distortionQpConst
  rw [productGain_one, gradProductGain_one, hQ_neg, distortionQpLinear_eq_neg_add_mulVec_one]
  simp only [Matrix.neg_mulVec, Matrix.mulVec_sub, neg_dotProduct, dotProduct_neg, sub_dotProduct,
    dotProduct_sub, add_dotProduct, neg_add, hsymm]
  have hw_comm : w ⬝ᵥ (1 : Fin N → ℝ) = (1 : Fin N → ℝ) ⬝ᵥ w := dotProduct_comm _ _
  have hxw_comm : w ⬝ᵥ x = x ⬝ᵥ w := dotProduct_comm _ _
  have hQx_comm : distortionQpMatrix w *ᵥ 1 ⬝ᵥ x = x ⬝ᵥ distortionQpMatrix w *ᵥ 1 :=
    dotProduct_comm _ _
  linarith

end DistortionSurrogate

section ShermanMorrisonAndCriticalPoint

/-- Sherman-Morrison inverse `Q⁻¹ = diag(w)⁻¹ + (1 - 1ᵀ w)⁻¹ 1 1ᵀ`
(`\eqref{EQ:OBJ:LOUD_OBJ_CRIT}`). -/
noncomputable def shermanMorrisonInv {N : ℕ} (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun n ↦ (w n)⁻¹) + ((1 - ∑ n : Fin N, w n)⁻¹) • Matrix.vecMulVec 1 1

/-- Right-inverse identity `Q * Q⁻¹ = I` when `w_n ≠ 0` and `∑ w_n ≠ 1`
(`\eqref{EQ:OBJ:LOUD_OBJ_CRIT}`). -/
theorem distortionQpMatrix_mul_shermanMorrisonInv {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ n, w n ≠ 0) (hsum : ∑ n : Fin N, w n ≠ 1) :
    distortionQpMatrix w * shermanMorrisonInv w = 1 := by
  have hdenom : 1 - ∑ n : Fin N, w n ≠ 0 := sub_ne_zero.mpr (Ne.symm hsum)
  ext i j
  simp only [distortionQpMatrix, shermanMorrisonInv, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Matrix.one_apply]
  simp_rw [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_diag :
      (∑ k : Fin N, (if i = k then w i else 0) * (if k = j then (w k)⁻¹ else 0)) =
        if i = j then w i * (w i)⁻¹ else 0 := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  have hsum_i :
      (∑ k : Fin N, (if i = k then w i else 0) * (1 - ∑ n : Fin N, w n)⁻¹) =
        w i * (1 - ∑ n : Fin N, w n)⁻¹ := by
    simp
  have hsum_j :
      (∑ k : Fin N, w i * w k * (if k = j then (w k)⁻¹ else 0)) =
        w i * w j * (w j)⁻¹ := by
    simp
  have hsum_w :
      (∑ k : Fin N, w i * w k * (1 - ∑ n : Fin N, w n)⁻¹) =
        w i * (∑ k : Fin N, w k) * (1 - ∑ n : Fin N, w n)⁻¹ := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum_diag, hsum_i, hsum_j, hsum_w]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_inv_cancel₀ (hw i)]
    field_simp [hdenom]
    ring
  · simp only [hij, ↓reduceIte, mul_inv_cancel_right₀ (hw j)]
    field_simp [hdenom]
    ring

/-- Left-inverse identity `Q⁻¹ * Q = I` when `w_n ≠ 0` and `∑ w_n ≠ 1`
(`\eqref{EQ:OBJ:LOUD_OBJ_CRIT}`). -/
theorem shermanMorrisonInv_mul_distortionQpMatrix {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ n, w n ≠ 0) (hsum : ∑ n : Fin N, w n ≠ 1) :
    shermanMorrisonInv w * distortionQpMatrix w = 1 := by
  have hsymm_Q : (distortionQpMatrix w)ᵀ = distortionQpMatrix w :=
    (distortionQpMatrix_isSymm w).eq
  have hsymm_inv : (shermanMorrisonInv w)ᵀ = shermanMorrisonInv w := by
    ext i j
    simp only [Matrix.transpose_apply, shermanMorrisonInv, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Pi.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  calc
    shermanMorrisonInv w * distortionQpMatrix w
      = (shermanMorrisonInv w)ᵀ * (distortionQpMatrix w)ᵀ := by rw [hsymm_inv, hsymm_Q]
    _ = (distortionQpMatrix w * shermanMorrisonInv w)ᵀ := by rw [Matrix.transpose_mul]
    _ = (1 : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
        rw [distortionQpMatrix_mul_shermanMorrisonInv hw hsum]
    _ = 1 := Matrix.transpose_one

/-- Unconstrained critical point `x_* = (2 + q) 1` with `q = (1ᵀ w)(1 - 1ᵀ w)⁻¹`
(`\eqref{EQ:OBJ:LOUD_OBJ_CRIT}`). -/
noncomputable def unconstrainedCriticalPoint {N : ℕ} (w : Fin N → ℝ) : Fin N → ℝ :=
  (2 + (∑ n : Fin N, w n) * (1 - ∑ n : Fin N, w n)⁻¹) • (1 : Fin N → ℝ)

/-- Formula `x_* = Q⁻¹ w + 1` (`\eqref{EQ:OBJ:LOUD_OBJ_CRIT}`). -/
theorem unconstrainedCriticalPoint_eq_shermanMorrisonInv {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ n, w n ≠ 0) :
    unconstrainedCriticalPoint w = shermanMorrisonInv w *ᵥ w + 1 := by
  ext i
  simp only [unconstrainedCriticalPoint, shermanMorrisonInv, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_diagonal, Matrix.vecMulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, op_smul_eq_smul,
    inv_mul_cancel₀ (hw i), mul_one]
  dsimp only [dotProduct]
  simp only [Pi.one_apply, one_mul]
  ring

/-- Stationarity equivalence `Q (x - 1) - w = 0 ↔ x = x_*` when `w_n ≠ 0` and `∑ w_n ≠ 1`
(`\eqref{EQ:OBJ:LOUD_OBJ_CRIT}`). -/
theorem distortionQpMatrix_grad_eq_zero_iff {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ n, w n ≠ 0) (hsum : ∑ n : Fin N, w n ≠ 1) (x : Fin N → ℝ) :
    distortionQpMatrix w *ᵥ (x - 1) - w = 0 ↔ x = unconstrainedCriticalPoint w := by
  constructor
  · intro hgrad
    have hQx : distortionQpMatrix w *ᵥ (x - 1) = w := sub_eq_zero.mp hgrad
    have hx1 : x - 1 = shermanMorrisonInv w *ᵥ w := by
      calc
        x - 1 = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ (x - 1) := by rw [Matrix.one_mulVec]
        _ = (shermanMorrisonInv w * distortionQpMatrix w) *ᵥ (x - 1) := by
            rw [shermanMorrisonInv_mul_distortionQpMatrix hw hsum]
        _ = shermanMorrisonInv w *ᵥ (distortionQpMatrix w *ᵥ (x - 1)) := by
            rw [Matrix.mulVec_mulVec]
        _ = shermanMorrisonInv w *ᵥ w := by rw [hQx]
    rw [unconstrainedCriticalPoint_eq_shermanMorrisonInv hw, ← hx1]
    exact (sub_add_cancel x 1).symm
  · rintro rfl
    rw [unconstrainedCriticalPoint_eq_shermanMorrisonInv hw, add_sub_cancel_right,
      Matrix.mulVec_mulVec, distortionQpMatrix_mul_shermanMorrisonInv hw hsum,
      Matrix.one_mulVec, sub_self]

/-- Rate-sum bound equivalence `x_* ≥ 1 ↔ q ≥ -1 ↔ ∑ w_n < 1` for `N ≥ 1`, `w_n > 0`, and
`∑ w_n ≠ 1` (`\eqref{EQ:OBJ:LOUD_OBJ_RATE_BND}`). -/
theorem unconstrainedCriticalPoint_ge_one_iff {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ}
    (hw : ∀ n, 0 < w n) (hsum : ∑ n : Fin N, w n ≠ 1) :
    (∀ n, 1 ≤ unconstrainedCriticalPoint w n) ↔
      -1 ≤ (∑ n : Fin N, w n) * (1 - ∑ n : Fin N, w n)⁻¹ ∧ ∑ n : Fin N, w n < 1 := by
  have hs_pos : 0 < ∑ n : Fin N, w n := by
    let i0 : Fin N := ⟨0, hN⟩
    exact Finset.sum_pos (fun n _ ↦ hw n) ⟨i0, Finset.mem_univ i0⟩
  let q : ℝ := (∑ n : Fin N, w n) * (1 - ∑ n : Fin N, w n)⁻¹
  have h_all_iff : (∀ n, 1 ≤ unconstrainedCriticalPoint w n) ↔ -1 ≤ q := by
    simp only [unconstrainedCriticalPoint, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, q]
    constructor
    · intro h
      have h0 := h ⟨0, hN⟩
      linarith
    · intro hq n
      linarith
  rw [h_all_iff]
  constructor
  · intro hq
    refine ⟨hq, ?_⟩
    by_contra hnot
    push Not at hnot
    have hgt : 1 < ∑ n : Fin N, w n := lt_of_le_of_ne hnot (Ne.symm hsum)
    have hneg : 1 - ∑ n : Fin N, w n < 0 := sub_neg.mpr hgt
    have hq_lt : q < -1 := by
      dsimp only [q]
      rw [← div_eq_mul_inv, div_lt_iff_of_neg hneg]
      linarith
    linarith
  · rintro ⟨hq, _⟩
    exact hq

end ShermanMorrisonAndCriticalPoint

section SecularEquationAndPsd

/-- Secular function `S(λ) = 1 - ∑_{n=1}^N w_n² / (w_n - λ)` of the rank-1 update
`Q = diag(w) - w wᵀ` (`\eqref{EQ:OBJ:SECULAR}`). -/
noncomputable def secularFunction {N : ℕ} (w : Fin N → ℝ) (lam : ℝ) : ℝ :=
  1 - ∑ n : Fin N, (w n) ^ 2 / (w n - lam)

/-- Difference-of-squares algebraic identity for the secular function when `λ ≠ w_n` for all `n`
(`\eqref{EQ:OBJ:SECULAR}`). -/
theorem secularFunction_eq {N : ℕ} (w : Fin N → ℝ) {lam : ℝ} (hlam : ∀ n, lam ≠ w n) :
    secularFunction w lam =
      1 - (∑ n : Fin N, w n) - lam * ∑ n : Fin N, w n / (w n - lam) := by
  dsimp only [secularFunction]
  have hterm : ∀ n : Fin N, (w n) ^ 2 / (w n - lam) = w n + lam * (w n / (w n - lam)) := by
    intro n
    have hne : w n - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm (hlam n))
    field_simp [hne]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Every real eigenvalue `λ ∉ {w_n}` of `Q = diag(w) - w wᵀ` is a root of the secular equation
`S(λ) = 0` (`\eqref{EQ:OBJ:SECULAR}`). -/
theorem eigenvalue_secularFunction_eq_zero {N : ℕ} {w : Fin N → ℝ} {lam : ℝ}
    (hlam : ∀ n, lam ≠ w n) {v : Fin N → ℝ} (hv : v ≠ 0)
    (heig : distortionQpMatrix w *ᵥ v = lam • v) :
    secularFunction w lam = 0 := by
  have hcoord : ∀ n : Fin N, (w n - lam) * v n = w n * (w ⬝ᵥ v) := by
    intro n
    have hrow := congrFun heig n
    simp only [distortionQpMatrix, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
      Matrix.vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      op_smul_eq_smul] at hrow
    linarith
  have hwv_ne : w ⬝ᵥ v ≠ 0 := by
    intro hwv0
    apply hv
    ext n
    have h1 := hcoord n
    rw [hwv0, mul_zero] at h1
    have hne : w n - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm (hlam n))
    exact (mul_eq_zero.mp h1).resolve_left hne
  have hv_eq : ∀ n : Fin N, v n = (w n / (w n - lam)) * (w ⬝ᵥ v) := by
    intro n
    have hne : w n - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm (hlam n))
    have h1 := hcoord n
    field_simp [hne] at h1 ⊢
    linarith
  have hdot :
      w ⬝ᵥ v = (∑ n : Fin N, (w n) ^ 2 / (w n - lam)) * (w ⬝ᵥ v) := by
    calc
      w ⬝ᵥ v = ∑ n : Fin N, w n * v n := rfl
      _ = ∑ n : Fin N, w n * ((w n / (w n - lam)) * (w ⬝ᵥ v)) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [hv_eq n]
      _ = (∑ n : Fin N, (w n) ^ 2 / (w n - lam)) * (w ⬝ᵥ v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hsum_one : ∑ n : Fin N, (w n) ^ 2 / (w n - lam) = 1 :=
    mul_right_cancel₀ hwv_ne (hdot.symm.trans (one_mul _).symm)
  dsimp only [secularFunction]
  linarith

/-- Conversely, every root `λ ∉ {w_n}` of `S(λ) = 0` with `w ≠ 0` is a real eigenvalue of `Q`
with explicit eigenvector `v_n = w_n / (w_n - λ)`. -/
theorem secularFunction_eq_zero_eigenvalue {N : ℕ} {w : Fin N → ℝ} (_hw_ne : w ≠ 0) {lam : ℝ}
    (hlam : ∀ n, lam ≠ w n) (hroot : secularFunction w lam = 0) :
    ∃ v : Fin N → ℝ, v ≠ 0 ∧ distortionQpMatrix w *ᵥ v = lam • v := by
  let v : Fin N → ℝ := fun n ↦ w n / (w n - lam)
  have hsum_one : ∑ n : Fin N, (w n) ^ 2 / (w n - lam) = 1 := by
    dsimp only [secularFunction] at hroot
    linarith
  have hwv : w ⬝ᵥ v = 1 := by
    dsimp only [dotProduct, v]
    convert hsum_one using 2 with n
    have hne : w n - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm (hlam n))
    field_simp [hne]
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    rw [hv0, dotProduct_zero] at hwv
    norm_num at hwv
  · ext n
    simp only [distortionQpMatrix, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
      Matrix.vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      op_smul_eq_smul, hwv]
    dsimp only [v]
    have hne : w n - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm (hlam n))
    field_simp [hne]
    ring

/-- Necessity direction via the secular equation (`\eqref{EQ:OBJ:PSD_NEC}`): when `w_n > 0` and
`∑ w_n ≤ 1`, every real eigenvalue `λ` of `Q` satisfies `λ ≥ 0`. -/
theorem eigenvalue_nonneg_of_sum_le_one {N : ℕ} {w : Fin N → ℝ} (hw : ∀ n, 0 < w n)
    (hsum : ∑ n : Fin N, w n ≤ 1) {lam : ℝ} {v : Fin N → ℝ} (hv : v ≠ 0)
    (heig : distortionQpMatrix w *ᵥ v = lam • v) :
    0 ≤ lam := by
  by_contra hneg
  push Not at hneg
  have hlam_ne : ∀ n, lam ≠ w n := fun n ↦ ne_of_lt (lt_trans hneg (hw n))
  have hsec0 : secularFunction w lam = 0 :=
    eigenvalue_secularFunction_eq_zero hlam_ne hv heig
  rw [secularFunction_eq w hlam_ne] at hsec0
  have hpos_sum : 0 < ∑ n : Fin N, w n / (w n - lam) := by
    have hN : 0 < N := by
      by_contra hN0
      have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN0
      subst hN_eq
      apply hv
      ext i
      exact Fin.elim0 i
    refine Finset.sum_pos (fun n _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact div_pos (hw n) (by linarith [hw n])
  have hneg_prod : lam * ∑ n : Fin N, w n / (w n - lam) < 0 :=
    mul_neg_of_neg_of_pos hneg hpos_sum
  linarith

/-- Contrapositive IVT root-existence theorem (`\eqref{EQ:OBJ:PSD_SUFF}`): when `w_n > 0` and
`∑ w_n > 1`, the secular function `S(λ)` has a strictly negative root `λ₁ < 0` (yielding a
negative eigenvalue of `Q`), and whenever `w_i < w_j` have no weight strictly between them, a
second root `λ₂ ∈ (w_i, w_j)`. -/
theorem exists_neg_and_interlaced_secular_roots {N : ℕ} {w : Fin N → ℝ} (hw : ∀ n, 0 < w n)
    (hsum : 1 < ∑ n : Fin N, w n) :
    (∃ lam₁ : ℝ, lam₁ < 0 ∧ secularFunction w lam₁ = 0 ∧
      ∃ v : Fin N → ℝ, v ≠ 0 ∧ distortionQpMatrix w *ᵥ v = lam₁ • v) ∧
    (∀ i j : Fin N, w i < w j → (∀ k : Fin N, ¬ (w i < w k ∧ w k < w j)) →
      ∃ lam₂ : ℝ, w i < lam₂ ∧ lam₂ < w j ∧ secularFunction w lam₂ = 0) := by
  have hN : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN_eq
    simp at hsum
    linarith
  have hw_ne : w ≠ 0 := by
    intro hw0
    have := hw ⟨0, hN⟩
    rw [hw0] at this
    simp at this
  constructor
  · let M_neg : ℝ := -(∑ n : Fin N, (w n) ^ 2)
    have hsq_pos : 0 < ∑ n : Fin N, (w n) ^ 2 :=
      Finset.sum_pos (fun n _ ↦ sq_pos_of_pos (hw n)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hM_lt : M_neg < 0 := neg_lt_zero.mpr hsq_pos
    have hcont : ContinuousOn (secularFunction w) (Set.Icc M_neg 0) := by
      unfold secularFunction
      refine continuousOn_const.sub ?_
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k s hks ih =>
        simp only [Finset.sum_insert hks]
        refine ContinuousOn.add ?_ ih
        refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun x hx ↦ ?_
        have hx0 : x ≤ 0 := hx.2
        have hwk : 0 < w k := hw k
        linarith
    have hS_M : 0 ≤ secularFunction w M_neg := by
      dsimp only [secularFunction]
      have hterm_le : ∀ n : Fin N,
          (w n) ^ 2 / (w n - M_neg) ≤ (w n) ^ 2 / (∑ k : Fin N, (w k) ^ 2) := by
        intro n
        apply div_le_div_of_nonneg_left (sq_nonneg _) hsq_pos
        dsimp only [M_neg]
        linarith [hw n]
      have hsum_le : ∑ n : Fin N, (w n) ^ 2 / (w n - M_neg) ≤
          ∑ n : Fin N, (w n) ^ 2 / (∑ k : Fin N, (w k) ^ 2) :=
        Finset.sum_le_sum fun n _ ↦ hterm_le n
      rw [← Finset.sum_div, div_self (ne_of_gt hsq_pos)] at hsum_le
      linarith
    have hS_0 : secularFunction w 0 < 0 := by
      dsimp only [secularFunction]
      have hterm0 : ∀ n : Fin N, (w n) ^ 2 / (w n - 0) = w n := by
        intro n
        rw [sub_zero, sq, mul_div_cancel_right₀ _ (ne_of_gt (hw n))]
      simp_rw [hterm0]
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (secularFunction w 0) (secularFunction w M_neg) :=
      ⟨le_of_lt hS_0, hS_M⟩
    rcases intermediate_value_Icc' (le_of_lt hM_lt) hcont hmem with ⟨lam₁, hlam₁_mem, hlam₁_eq⟩
    have hlam₁_neg : lam₁ < 0 := by
      rcases lt_or_eq_of_le hlam₁_mem.2 with hlt | rfl
      · exact hlt
      · linarith
    have hlam₁_ne : ∀ n, lam₁ ≠ w n := fun n ↦ ne_of_lt (lt_trans hlam₁_neg (hw n))
    rcases secularFunction_eq_zero_eigenvalue hw_ne hlam₁_ne hlam₁_eq with ⟨v, hv, heig⟩
    exact ⟨lam₁, hlam₁_neg, hlam₁_eq, v, hv, heig⟩
  · intro i j hij hno_between
    let S_above : Finset (Fin N) := Finset.univ.filter fun k ↦ w j ≤ w k
    let S_below : Finset (Fin N) := Finset.univ.filter fun k ↦ w k ≤ w i
    have hpart : ∀ k : Fin N, k ∈ S_above ∨ k ∈ S_below := by
      intro k
      simp only [S_above, S_below, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjk : w j ≤ w k
      · exact Or.inl hjk
      · push Not at hjk
        have hki : w k ≤ w i := by
          by_contra hnot
          push Not at hnot
          exact hno_between k ⟨hnot, hjk⟩
        exact Or.inr hki
    let B_above : ℝ := ∑ k ∈ S_above, (w k) ^ 2 / (w k - w i)
    let B_below : ℝ := ∑ k ∈ S_below, (w k) ^ 2 / (w j - w k)
    have hB_above_nonneg : 0 ≤ B_above := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      have hjk : w j ≤ w k := (Finset.mem_filter.mp hk).2
      exact div_nonneg (sq_nonneg _) (by linarith)
    have hB_below_nonneg : 0 ≤ B_below := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      have hki : w k ≤ w i := (Finset.mem_filter.mp hk).2
      exact div_nonneg (sq_nonneg _) (by linarith)
    let δ₁ : ℝ := min ((w j - w i) / 3) ((w i) ^ 2 / (2 * (1 + (3 / 2) * B_above)))
    let δ₂ : ℝ := min ((w j - w i) / 3) ((w j) ^ 2 / (2 * (1 + (3 / 2) * B_below)))
    have hδ₁_pos : 0 < δ₁ := by
      refine lt_min (by linarith) (div_pos (sq_pos_of_pos (hw i)) ?_)
      linarith
    have hδ₂_pos : 0 < δ₂ := by
      refine lt_min (by linarith) (div_pos (sq_pos_of_pos (hw j)) ?_)
      linarith
    let a : ℝ := w i + δ₁
    let b : ℝ := w j - δ₂
    have hab : a < b := by
      have h1 : δ₁ ≤ (w j - w i) / 3 := min_le_left _ _
      have h2 : δ₂ ≤ (w j - w i) / 3 := min_le_left _ _
      dsimp only [a, b]
      linarith
    have hcont : ContinuousOn (secularFunction w) (Set.Icc a b) := by
      unfold secularFunction
      refine continuousOn_const.sub ?_
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k s hks ih =>
        simp only [Finset.sum_insert hks]
        refine ContinuousOn.add ?_ ih
        refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun x hx ↦ ?_
        have hxa : a ≤ x := hx.1
        have hxb : x ≤ b := hx.2
        rcases hpart k with hk_ab | hk_be
        · have hjk : w j ≤ w k := (Finset.mem_filter.mp hk_ab).2
          have hb_def : b = w j - δ₂ := rfl
          linarith
        · have hki : w k ≤ w i := (Finset.mem_filter.mp hk_be).2
          have ha_def : a = w i + δ₁ := rfl
          linarith
    have hSa_pos : 0 < secularFunction w a := by
      dsimp only [secularFunction]
      have hsplit : ∑ k : Fin N, (w k) ^ 2 / (w k - a) =
          (∑ k ∈ S_below, (w k) ^ 2 / (w k - a)) + (∑ k ∈ S_above, (w k) ^ 2 / (w k - a)) := by
        rw [← Finset.sum_union]
        · congr 1
          ext k
          simp only [Finset.mem_univ, Finset.mem_union, true_iff]
          exact (hpart k).symm
        · rw [Finset.disjoint_left]
          intro k hk1 hk2
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          linarith
      rw [hsplit]
      have hi_mem : i ∈ S_below := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl _⟩
      have hbelow_le : ∑ k ∈ S_below, (w k) ^ 2 / (w k - a) ≤ (w i) ^ 2 / (w i - a) := by
        rw [← Finset.add_sum_erase _ _ hi_mem]
        have hrest : ∑ k ∈ S_below.erase i, (w k) ^ 2 / (w k - a) ≤ 0 := by
          refine Finset.sum_nonpos fun k hk ↦ ?_
          have hki : w k ≤ w i := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
          apply div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
          dsimp only [a]
          linarith
        linarith
      have habove_le : ∑ k ∈ S_above, (w k) ^ 2 / (w k - a) ≤ (3 / 2) * B_above := by
        dsimp only [B_above]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hjk : w j ≤ w k := (Finset.mem_filter.mp hk).2
        have ha_def : a = w i + δ₁ := rfl
        have hδ₁_le : δ₁ ≤ (w j - w i) / 3 := min_le_left _ _
        have hden1 : 0 < w k - a := by rw [ha_def]; linarith
        have hden2 : 0 < w k - w i := by linarith
        rw [div_le_iff₀ hden1]
        have h2 : (3 / 2 : ℝ) * ((w k) ^ 2 / (w k - w i)) * (w k - a) =
            ((3 / 2 : ℝ) * (w k - a) * (w k) ^ 2) / (w k - w i) := by ring
        rw [h2, le_div_iff₀ hden2]
        have hsub_ge : (2 / 3 : ℝ) * (w k - w i) ≤ w k - a := by rw [ha_def]; linarith
        nlinarith [sq_nonneg (w k)]
      have hi_bound : (w i) ^ 2 / (w i - a) ≤ -(2 * (1 + (3 / 2) * B_above)) := by
        have hwi_sub : w i - a = -δ₁ := by dsimp only [a]; ring
        rw [hwi_sub, div_neg, neg_le_neg_iff]
        have hδ₁_le : δ₁ ≤ (w i) ^ 2 / (2 * (1 + (3 / 2) * B_above)) := min_le_right _ _
        rw [le_div_iff₀ (by linarith)] at hδ₁_le
        rw [le_div_iff₀ hδ₁_pos]
        linarith
      linarith
    have hSb_neg : secularFunction w b < 0 := by
      dsimp only [secularFunction]
      have hsplit : ∑ k : Fin N, (w k) ^ 2 / (w k - b) =
          (∑ k ∈ S_below, (w k) ^ 2 / (w k - b)) + (∑ k ∈ S_above, (w k) ^ 2 / (w k - b)) := by
        rw [← Finset.sum_union]
        · congr 1
          ext k
          simp only [Finset.mem_univ, Finset.mem_union, true_iff]
          exact (hpart k).symm
        · rw [Finset.disjoint_left]
          intro k hk1 hk2
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          linarith
      rw [hsplit]
      have hj_mem : j ∈ S_above := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_refl _⟩
      have habove_ge : (w j) ^ 2 / (w j - b) ≤ ∑ k ∈ S_above, (w k) ^ 2 / (w k - b) := by
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hrest : 0 ≤ ∑ k ∈ S_above.erase j, (w k) ^ 2 / (w k - b) := by
          refine Finset.sum_nonneg fun k hk ↦ ?_
          have hjk : w j ≤ w k := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
          apply div_nonneg (sq_nonneg _)
          dsimp only [b]
          linarith
        linarith
      have hbelow_ge : -((3 / 2) * B_below) ≤ ∑ k ∈ S_below, (w k) ^ 2 / (w k - b) := by
        dsimp only [B_below]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hki : w k ≤ w i := (Finset.mem_filter.mp hk).2
        have hb_def : b = w j - δ₂ := rfl
        have hδ₂_le : δ₂ ≤ (w j - w i) / 3 := min_le_left _ _
        have hden1 : 0 < b - w k := by rw [hb_def]; linarith
        have hden2 : 0 < w j - w k := by linarith
        have h1 : (w k) ^ 2 / (b - w k) ≤ (3 / 2) * ((w k) ^ 2 / (w j - w k)) := by
          rw [div_le_iff₀ hden1]
          have h2 : (3 / 2 : ℝ) * ((w k) ^ 2 / (w j - w k)) * (b - w k) =
              ((3 / 2 : ℝ) * (b - w k) * (w k) ^ 2) / (w j - w k) := by ring
          rw [h2, le_div_iff₀ hden2]
          have hsub_ge : (2 / 3 : ℝ) * (w j - w k) ≤ b - w k := by rw [hb_def]; linarith
          nlinarith [sq_nonneg (w k)]
        have h2 : (w k) ^ 2 / (w k - b) = -((w k) ^ 2 / (b - w k)) := by
          rw [← div_neg]; congr 1; ring
        linarith
      have hj_bound : 2 * (1 + (3 / 2) * B_below) ≤ (w j) ^ 2 / (w j - b) := by
        have hwj_sub : w j - b = δ₂ := by dsimp only [b]; ring
        rw [hwj_sub]
        have hδ₂_le : δ₂ ≤ (w j) ^ 2 / (2 * (1 + (3 / 2) * B_below)) := min_le_right _ _
        rw [le_div_iff₀ (by linarith)] at hδ₂_le
        rw [le_div_iff₀ hδ₂_pos]
        linarith
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (secularFunction w b) (secularFunction w a) :=
      ⟨le_of_lt hSb_neg, le_of_lt hSa_pos⟩
    rcases intermediate_value_Icc' (le_of_lt hab) hcont hmem with ⟨lam₂, hlam₂_mem, hlam₂_eq⟩
    refine ⟨lam₂, ?_, ?_, hlam₂_eq⟩
    · have : a ≤ lam₂ := hlam₂_mem.1
      dsimp only [a] at this
      linarith
    · have : lam₂ ≤ b := hlam₂_mem.2
      dsimp only [b] at this
      linarith

/-- Main spectral characterization of Section III (`\eqref{EQ:OBJ:PSD_NEC}`–
`\eqref{EQ:OBJ:PSD_SUFF}`): for positive attenuation rates `w_n > 0`, the quadratic matrix
`Q = diag(w) - w wᵀ` is positive semi-definite if and only if `∑ n, w n ≤ 1`. -/
theorem distortionQpMatrix_posSemidef_iff {N : ℕ} {w : Fin N → ℝ} (hw : ∀ n, 0 < w n) :
    (distortionQpMatrix w).PosSemidef ↔ ∑ n : Fin N, w n ≤ 1 := by
  constructor
  · intro hpsd
    by_contra hnot
    push Not at hnot
    rcases (exists_neg_and_interlaced_secular_roots hw hnot).1 with
      ⟨lam₁, hlam₁_neg, _, v, hv, heig⟩
    have hv_norm_pos : 0 < v ⬝ᵥ v := by
      by_contra hle
      push Not at hle
      have hnn : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_self_star_nonneg v
      have h0 : v ⬝ᵥ v = 0 := le_antisymm hle hnn
      exact hv (dotProduct_self_eq_zero.mp h0)
    have hquad : v ⬝ᵥ (distortionQpMatrix w *ᵥ v) = lam₁ * (v ⬝ᵥ v) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    have hnonneg : 0 ≤ v ⬝ᵥ (distortionQpMatrix w *ᵥ v) := by
      simpa using hpsd.dotProduct_mulVec_nonneg v
    have hneg_quad : lam₁ * (v ⬝ᵥ v) < 0 := mul_neg_of_neg_of_pos hlam₁_neg hv_norm_pos
    linarith
  · intro hsum
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨distortionQpMatrix_isSymm w, fun x ↦ ?_⟩
    simp only [star_trivial]
    have hquad :
        x ⬝ᵥ (distortionQpMatrix w *ᵥ x) =
          (∑ n : Fin N, w n * (x n) ^ 2) - (∑ n : Fin N, w n * x n) ^ 2 := by
      simp only [distortionQpMatrix, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
        op_smul_eq_smul]
      dsimp only [dotProduct, Pi.smul_apply]
      simp only [Matrix.mulVec_diagonal, smul_eq_mul]
      have h1 : ∑ i : Fin N, x i * (w i * x i) = ∑ n : Fin N, w n * (x n) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i : Fin N, x i * ((∑ j : Fin N, w j * x j) * w i) =
          (∑ n : Fin N, w n * x n) ^ 2 := by
        calc
          ∑ i : Fin N, x i * ((∑ j : Fin N, w j * x j) * w i)
            = (∑ j : Fin N, w j * x j) * ∑ i : Fin N, w i * x i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ n : Fin N, w n * x n) ^ 2 := by ring
      rw [h1, h2]
    rw [hquad]
    have hcs :
        (∑ n : Fin N, w n * x n) ^ 2 ≤
          (∑ n : Fin N, w n) * (∑ n : Fin N, w n * (x n) ^ 2) := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun n ↦ Real.sqrt (w n)) (fun n ↦ Real.sqrt (w n) * x n)
      have hL :
          ∑ n : Fin N, Real.sqrt (w n) * (Real.sqrt (w n) * x n) =
            ∑ n : Fin N, w n * x n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        calc
          Real.sqrt (w n) * (Real.sqrt (w n) * x n)
            = (Real.sqrt (w n) * Real.sqrt (w n)) * x n := by ring
          _ = w n * x n := by rw [Real.mul_self_sqrt (le_of_lt (hw n))]
      have hR1 : ∑ n : Fin N, Real.sqrt (w n) ^ 2 = ∑ n : Fin N, w n :=
        Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (le_of_lt (hw n))
      have hR2 :
          ∑ n : Fin N, (Real.sqrt (w n) * x n) ^ 2 = ∑ n : Fin N, w n * (x n) ^ 2 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        calc
          (Real.sqrt (w n) * x n) ^ 2
            = Real.sqrt (w n) ^ 2 * (x n) ^ 2 := by ring
          _ = w n * (x n) ^ 2 := by rw [Real.sq_sqrt (le_of_lt (hw n))]
      rwa [hL, hR1, hR2] at hcs0
    have hsum_sq_nonneg : 0 ≤ ∑ n : Fin N, w n * (x n) ^ 2 :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (le_of_lt (hw n)) (sq_nonneg _)
    have hle :
        (∑ n : Fin N, w n) * (∑ n : Fin N, w n * (x n) ^ 2) ≤
          1 * (∑ n : Fin N, w n * (x n) ^ 2) :=
      mul_le_mul_of_nonneg_right hsum hsum_sq_nonneg
    linarith

end SecularEquationAndPsd

end Papers.arxiv_2507_06769

end
