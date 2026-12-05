module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Kaijun
   Cao, Chao Xu, Harald Haas, Lajos Hanzo, "Holographic Metasurface-Based Beamforming for
   Multi-Altitude LEO Satellite Networks", arXiv:2501.04164 (v1),
   https://arxiv.org/abs/2501.04164v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2501_04164.SystemModel

/-!
# Digital Receiver Combining Beamforming and Complexity Analysis

This module formalizes the minimum mean square error (MMSE) receiver combining (RC) digital
beamformers under full CSI and statistical CSI, their closed-form SINR and achievable
throughput expressions, the Cauchy–Schwarz SINR optimality of full-CSI MMSE combining, and
the floating-point operation counts of Section III.B and Section III.C of `arXiv:2501.04164v1`.

## Main declarations
- `Papers.arxiv_2501_04164.quadForm`: Hermitian quadratic form
  $\mathbf{v}^{\mathsf{H}}\mathbf{W}\mathbf{v}$.
- `Papers.arxiv_2501_04164.rankOneUpdate`: Rank-one Hermitian update
  $\mathbf{h}\mathbf{h}^{\mathsf{H}} + \mathbf{W}$.
- `Papers.arxiv_2501_04164.mmseCombiningVec`: MMSE receiver combining vector
  $(\mathbf{h}^{(0)}\mathbf{h}^{(0)\mathsf{H}} + \mathbf{W})^{-1}\mathbf{h}^{(0)}$.
- `Papers.arxiv_2501_04164.digitalSinr`, `Papers.arxiv_2501_04164.digitalThroughput`:
  Digital receiver SINR and base-2 logarithmic throughput $P_{\mathrm{S}}\log_2(1 + \gamma_0)$.
- `Papers.arxiv_2501_04164.sherman_morrison_mulVec`: Sherman–Morrison rank-one inverse and
  combining-vector reduction.
- `Papers.arxiv_2501_04164.fullCsiMmse_sinr_eq`,
  `Papers.arxiv_2501_04164.fullCsiMmse_sinr_optimal`: Closed-form full-CSI MMSE SINR
  $\mathbf{h}^{(0)\mathsf{H}}\mathbf{U}^{-1}\mathbf{h}^{(0)}$ and global SINR optimality.
- `Papers.arxiv_2501_04164.statCsiCovMatrix`,
  `Papers.arxiv_2501_04164.statCsiMmse_sinr_eq`: Statistical-CSI covariance matrix and
  closed-form SINR expression.
- `Papers.arxiv_2501_04164.fullCsiTotalMults`, `Papers.arxiv_2501_04164.statCsiTotalMults`,
  `Papers.arxiv_2501_04164.complexity_mult_reduction`: Computational complexity operation
  counts and multiplication reduction $(|\mathcal{A}| - 1)P_{\mathrm{I}}M^2$.

## Source correspondence
- `TAMS.tex` Section III.B (`\label{Beamforming_Design_6}`–`\label{Beamforming_Design_7}`,
  `\label{Beamforming_Design_15}`–`\label{Beamforming_Design_18}`).
- `TAMS.tex` Section III.C.

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2501_04164

open scoped ComplexOrder Matrix

/-! ### Quadratic Forms, Rank-One Updates, and SINR Functionals (`Beamforming_Design_6`–`18`) -/

/-- Hermitian quadratic form $\mathbf{v}^{\mathsf{H}}\mathbf{W}\mathbf{v}$ on $\mathbb{C}^M$. -/
def quadForm {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) : ℂ :=
  star v ⬝ᵥ W.mulVec v

/-- Rank-one Hermitian update $\mathbf{h}\mathbf{h}^{\mathsf{H}} + \mathbf{W}$
on $\mathbb{C}^{M \times M}$. -/
def rankOneUpdate {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) (h : Fin M → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.vecMulVec h (star h) + W

/-- MMSE receiver combining vector
$\mathbf{v} = (\mathbf{h}^{(0)}\mathbf{h}^{(0)\mathsf{H}} + \mathbf{W})^{-1}\mathbf{h}^{(0)}$,
instantiating full-CSI combining $\mathbf{v}_{\mathrm{f}}$ (`Beamforming_Design_15`) for
$\mathbf{W} = \mathbf{U}$ and statistical-CSI combining $\mathbf{v}_{\mathrm{s}}$
(`Beamforming_Design_18`) for
$\mathbf{W} = \mathbf{R}_{\mathrm{I}}' + \frac{\sigma_w^2}{\rho}\mathbf{A}\mathbf{C}
\mathbf{C}^{\mathsf{H}}\mathbf{A}^{\mathsf{H}}$. -/
noncomputable def mmseCombiningVec {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ)
    (h₀ : Fin M → ℂ) : Fin M → ℂ :=
  (rankOneUpdate W h₀)⁻¹.mulVec h₀

/-- Digital receiver SINR
$\gamma_0(\mathbf{v}) = |\mathbf{v}^{\mathsf{H}}\mathbf{h}^{(0)}|^2 /
\mathrm{Re}(\mathbf{v}^{\mathsf{H}}\mathbf{U}\mathbf{v})$
(`Beamforming_Design_6`, `17`, `28`). -/
noncomputable def digitalSinr {M : ℕ} (U : Matrix (Fin M) (Fin M) ℂ)
    (h₀ v : Fin M → ℂ) : ℝ :=
  ‖star v ⬝ᵥ h₀‖ ^ 2 / (quadForm U v).re

/-- Achievable downlink throughput
$R(\mathbf{v}) = P_{\mathrm{S}} \log_2(1 + \gamma_0(\mathbf{v}))$
(`Beamforming_Design_7`, `17`, `28`). -/
noncomputable def digitalThroughput {M : ℕ} (pS : ℝ) (U : Matrix (Fin M) (Fin M) ℂ)
    (h₀ v : Fin M → ℂ) : ℝ :=
  pS * Real.logb 2 (1 + digitalSinr U h₀ v)

lemma quadForm_def {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) :
    quadForm W v = star v ⬝ᵥ W.mulVec v := by rfl

lemma rankOneUpdate_def {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) (h : Fin M → ℂ) :
    rankOneUpdate W h = Matrix.vecMulVec h (star h) + W := by rfl

lemma mmseCombiningVec_def {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) (h₀ : Fin M → ℂ) :
    mmseCombiningVec W h₀ = (rankOneUpdate W h₀)⁻¹.mulVec h₀ := by rfl

lemma digitalSinr_def {M : ℕ} (U : Matrix (Fin M) (Fin M) ℂ) (h₀ v : Fin M → ℂ) :
    digitalSinr U h₀ v = ‖star v ⬝ᵥ h₀‖ ^ 2 / (quadForm U v).re := by rfl

lemma digitalThroughput_def {M : ℕ} (pS : ℝ) (U : Matrix (Fin M) (Fin M) ℂ)
    (h₀ v : Fin M → ℂ) :
    digitalThroughput pS U h₀ v = pS * Real.logb 2 (1 + digitalSinr U h₀ v) := by rfl

@[simp]
lemma quadForm_zero_vec {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) :
    quadForm W 0 = 0 := by
  simp [quadForm_def]

@[simp]
lemma quadForm_zero_mat {M : ℕ} (v : Fin M → ℂ) :
    quadForm 0 v = 0 := by
  simp [quadForm_def]

@[simp]
lemma quadForm_smul {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) (c : ℂ) (v : Fin M → ℂ) :
    quadForm W (c • v) = (star c * c) * quadForm W v := by
  rw [quadForm_def, quadForm_def, star_smul, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma quadForm_conj_eq_self {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.IsHermitian) (v : Fin M → ℂ) :
    star (quadForm W v) = quadForm W v := by
  rw [quadForm_def]
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, star_sum, star_mul', Pi.star_apply,
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : star (W j i) = W i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hW.eq i) j
  rw [hij]
  ring

lemma quadForm_im_eq_zero {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.IsHermitian) (v : Fin M → ℂ) :
    (quadForm W v).im = 0 :=
  Complex.conj_eq_iff_im.mp (quadForm_conj_eq_self hW v)

lemma ofReal_quadForm_re {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.IsHermitian) (v : Fin M → ℂ) :
    ((quadForm W v).re : ℂ) = quadForm W v :=
  Complex.conj_eq_iff_re.mp (quadForm_conj_eq_self hW v)

lemma quadForm_re_nonneg {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) (v : Fin M → ℂ) :
    0 ≤ (quadForm W v).re := by
  rw [quadForm_def]
  exact hW.re_dotProduct_nonneg v

lemma quadForm_re_pos {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosDef) {v : Fin M → ℂ} (hv : v ≠ 0) :
    0 < (quadForm W v).re := by
  rw [quadForm_def]
  exact hW.re_dotProduct_pos hv

lemma quadForm_mulVec_inv {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.IsHermitian) (h₀ : Fin M → ℂ) :
    star (W⁻¹.mulVec h₀) ⬝ᵥ h₀ = quadForm W⁻¹ h₀ := by
  rw [quadForm_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_nonsing_inv, hW.eq]

lemma quadForm_conjugate_mulVec {M : ℕ} {U W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.IsHermitian) (h₀ : Fin M → ℂ) :
    quadForm U (W.mulVec h₀) = quadForm (W * U * W) h₀ := by
  rw [quadForm_def, quadForm_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW.eq, Matrix.mul_assoc]

@[simp]
lemma digitalSinr_smul {M : ℕ} (U : Matrix (Fin M) (Fin M) ℂ) (h₀ : Fin M → ℂ)
    {c : ℂ} (hc : c ≠ 0) (v : Fin M → ℂ) :
    digitalSinr U h₀ (c • v) = digitalSinr U h₀ v := by
  rw [digitalSinr_def, digitalSinr_def, star_smul, smul_dotProduct, smul_eq_mul,
    norm_mul, norm_star, mul_pow, quadForm_smul]
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hcc, Complex.re_ofReal_mul]
  have hn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  exact mul_div_mul_left _ _ hn

lemma posDef_rankOneUpdate {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosDef) (h : Fin M → ℂ) :
    (rankOneUpdate W h).PosDef := by
  rw [rankOneUpdate_def]
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_vecMulVec_self_star h) hW

lemma one_add_quadForm_inv_ne_zero {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosDef) (h : Fin M → ℂ) :
    1 + quadForm W⁻¹ h ≠ 0 := by
  have hnonneg : 0 ≤ (quadForm W⁻¹ h).re := quadForm_re_nonneg hW.inv.posSemidef h
  intro hzero
  have hre := congr_arg Complex.re hzero
  simp at hre
  linarith

/-! ### Sherman–Morrison Rank-One Identity (`Beamforming_Design_15`–`18`) -/

/-- Right-inverse verification for the Sherman–Morrison rank-one update formula:
$(\mathbf{h}_0\mathbf{h}_0^{\mathsf{H}} + \mathbf{W})
(\mathbf{W}^{-1} - (1 + \mathbf{h}_0^{\mathsf{H}}\mathbf{W}^{-1}\mathbf{h}_0)^{-1}
\mathbf{W}^{-1}\mathbf{h}_0\mathbf{h}_0^{\mathsf{H}}\mathbf{W}^{-1}) = \mathbf{I}$. -/
theorem sherman_morrison_right_inv {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    {h₀ : Fin M → ℂ} (hW : IsUnit W.det) (hden : 1 + quadForm W⁻¹ h₀ ≠ 0) :
    rankOneUpdate W h₀ *
      (W⁻¹ - (1 / (1 + quadForm W⁻¹ h₀)) •
        (W⁻¹ * Matrix.vecMulVec h₀ (star h₀) * W⁻¹)) = 1 := by
  set α : ℂ := 1 + quadForm W⁻¹ h₀
  set P : Matrix (Fin M) (Fin M) ℂ := Matrix.vecMulVec h₀ (star h₀)
  have hWW : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW
  have hWPW : W * (W⁻¹ * P * W⁻¹) = P * W⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  have hPP : P * (W⁻¹ * P * W⁻¹) = (quadForm W⁻¹ h₀) • (P * W⁻¹) := by
    calc
      P * (W⁻¹ * P * W⁻¹) = (P * (W⁻¹ * P)) * W⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = (Matrix.vecMulVec h₀ (star h₀) *
            Matrix.vecMulVec (W⁻¹.mulVec h₀) (star h₀)) * W⁻¹ := by
        rw [Matrix.mul_vecMulVec]
      _ = Matrix.vecMulVec h₀ ((quadForm W⁻¹ h₀) • star h₀) * W⁻¹ := by
        rw [Matrix.vecMulVec_mul_vecMulVec, quadForm_def]
      _ = ((quadForm W⁻¹ h₀) • P) * W⁻¹ := by
        rw [Matrix.vecMulVec_smul]
      _ = (quadForm W⁻¹ h₀) • (P * W⁻¹) := by
        rw [Matrix.smul_mul]
  rw [rankOneUpdate_def, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_smul, hWW, hWPW, hPP]
  have hcoeff : (1 : ℂ) - (1 / α) * quadForm W⁻¹ h₀ - (1 / α) = 0 := by
    have h1 : (1 / α) * quadForm W⁻¹ h₀ + (1 / α) = (1 / α) * α := by
      simp only [α]
      ring
    rw [sub_sub, h1, one_div_mul_cancel hden, sub_self]
  calc
    P * W⁻¹ - (1 / α) • ((quadForm W⁻¹ h₀) • (P * W⁻¹)) +
        ((1 : Matrix (Fin M) (Fin M) ℂ) - (1 / α) • (P * W⁻¹))
      = 1 + ((1 : ℂ) - (1 / α) * quadForm W⁻¹ h₀ - (1 / α)) • (P * W⁻¹) := by
          rw [smul_smul, sub_smul, sub_smul, one_smul]
          abel
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- Invertibility of $\mathbf{h}_0\mathbf{h}_0^{\mathsf{H}} + \mathbf{W}$ when
$\mathbf{W}$ is invertible and $1 + \mathbf{h}_0^{\mathsf{H}}\mathbf{W}^{-1}\mathbf{h}_0 \neq 0$. -/
theorem isUnit_det_rankOneUpdate {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    {h₀ : Fin M → ℂ} (hW : IsUnit W.det) (hden : 1 + quadForm W⁻¹ h₀ ≠ 0) :
    IsUnit (rankOneUpdate W h₀).det :=
  Matrix.isUnit_det_of_right_inverse (sherman_morrison_right_inv hW hden)

/-- Closed-form Sherman–Morrison inverse of $\mathbf{h}_0\mathbf{h}_0^{\mathsf{H}} + \mathbf{W}$. -/
theorem rankOneUpdate_inv_eq {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    {h₀ : Fin M → ℂ} (hW : IsUnit W.det) (hden : 1 + quadForm W⁻¹ h₀ ≠ 0) :
    (rankOneUpdate W h₀)⁻¹ =
      W⁻¹ - (1 / (1 + quadForm W⁻¹ h₀)) •
        (W⁻¹ * Matrix.vecMulVec h₀ (star h₀) * W⁻¹) :=
  Matrix.inv_eq_right_inv (sherman_morrison_right_inv hW hden)

/-- Sherman–Morrison rank-one update theorem: under $\det \mathbf{W} \in \mathbb{C}^\times$ and
$1 + \mathbf{h}_0^{\mathsf{H}}\mathbf{W}^{-1}\mathbf{h}_0 \neq 0$, the rank-one update
$\mathbf{h}_0\mathbf{h}_0^{\mathsf{H}} + \mathbf{W}$ is invertible and the MMSE combining vector
simplifies to
$(\mathbf{h}_0\mathbf{h}_0^{\mathsf{H}} + \mathbf{W})^{-1}\mathbf{h}_0 =
\frac{1}{1 + \mathbf{h}_0^{\mathsf{H}}\mathbf{W}^{-1}\mathbf{h}_0}\mathbf{W}^{-1}\mathbf{h}_0$. -/
theorem sherman_morrison_mulVec {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    {h₀ : Fin M → ℂ} (hW : IsUnit W.det) (hden : 1 + quadForm W⁻¹ h₀ ≠ 0) :
    IsUnit (rankOneUpdate W h₀).det ∧
      mmseCombiningVec W h₀ = (1 / (1 + quadForm W⁻¹ h₀)) • W⁻¹.mulVec h₀ := by
  refine ⟨isUnit_det_rankOneUpdate hW hden, ?_⟩
  set α : ℂ := 1 + quadForm W⁻¹ h₀
  rw [mmseCombiningVec_def, rankOneUpdate_inv_eq hW hden,
    Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hterm :
      (W⁻¹ * Matrix.vecMulVec h₀ (star h₀) * W⁻¹).mulVec h₀ =
        (quadForm W⁻¹ h₀) • W⁻¹.mulVec h₀ := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      Matrix.mulVec_smul, quadForm_def]
  rw [hterm, smul_smul]
  have hscalar : (1 : ℂ) - (1 / α) * quadForm W⁻¹ h₀ = 1 / α := by
    have h1 : (1 : ℂ) = (1 / α) * α := (one_div_mul_cancel hden).symm
    calc
      (1 : ℂ) - (1 / α) * quadForm W⁻¹ h₀
        = (1 / α) * α - (1 / α) * quadForm W⁻¹ h₀ := by
            conv_lhs => arg 1; rw [h1]
      _ = (1 / α) * (α - quadForm W⁻¹ h₀) := by ring
      _ = 1 / α := by simp only [α]; ring
  calc
    W⁻¹.mulVec h₀ - ((1 / α) * quadForm W⁻¹ h₀) • W⁻¹.mulVec h₀
      = ((1 : ℂ) - (1 / α) * quadForm W⁻¹ h₀) • W⁻¹.mulVec h₀ := by
          rw [sub_smul, one_smul]
    _ = (1 / α) • W⁻¹.mulVec h₀ := by rw [hscalar]

/-! ### Full-CSI MMSE SINR, Throughput, and Cauchy–Schwarz Optimality (`Beamforming_Design_17`) -/

/-- Closed-form full-CSI MMSE SINR identity (`Beamforming_Design_17`): for $\mathbf{U} \succ 0$
and $\mathbf{h}^{(0)} \neq \mathbf{0}$,
$\gamma_0(\mathbf{v}_{\mathrm{f}}) =
\mathrm{Re}(\mathbf{h}^{(0)\mathsf{H}}\mathbf{U}^{-1}\mathbf{h}^{(0)})$. -/
theorem fullCsiMmse_sinr_eq {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ} {h₀ : Fin M → ℂ}
    (hU : U.PosDef) (hh₀ : h₀ ≠ 0) :
    digitalSinr U h₀ (mmseCombiningVec U h₀) = (quadForm U⁻¹ h₀).re := by
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU.isUnit
  have hden : 1 + quadForm U⁻¹ h₀ ≠ 0 := one_add_quadForm_inv_ne_zero hU h₀
  have hsm := (sherman_morrison_mulVec hUdet hden).2
  have hc : 1 / (1 + quadForm U⁻¹ h₀) ≠ 0 := one_div_ne_zero hden
  rw [hsm, digitalSinr_smul U h₀ hc, digitalSinr_def]
  have hnum : ‖star (U⁻¹.mulVec h₀) ⬝ᵥ h₀‖ ^ 2 = ((quadForm U⁻¹ h₀).re) ^ 2 := by
    rw [quadForm_mulVec_inv hU.isHermitian h₀]
    conv_lhs => rw [← ofReal_quadForm_re hU.inv.isHermitian h₀]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdenom : (quadForm U (U⁻¹.mulVec h₀)).re = (quadForm U⁻¹ h₀).re := by
    have hq : quadForm U (U⁻¹.mulVec h₀) = quadForm U⁻¹ h₀ := by
      rw [quadForm_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hUdet,
        Matrix.one_mulVec, quadForm_mulVec_inv hU.isHermitian h₀]
    rw [hq]
  rw [hnum, hdenom, sq]
  exact mul_div_cancel_right₀ _ (ne_of_gt (quadForm_re_pos hU.inv hh₀))

/-- Closed-form full-CSI MMSE achievable throughput (`Beamforming_Design_17`):
$R(\mathbf{v}_{\mathrm{f}}) = P_{\mathrm{S}} \log_2(1 +
\mathrm{Re}(\mathbf{h}^{(0)\mathsf{H}}\mathbf{U}^{-1}\mathbf{h}^{(0)}))$. -/
theorem fullCsiMmse_throughput_eq {M : ℕ} (pS : ℝ) {U : Matrix (Fin M) (Fin M) ℂ}
    {h₀ : Fin M → ℂ} (hU : U.PosDef) (hh₀ : h₀ ≠ 0) :
    digitalThroughput pS U h₀ (mmseCombiningVec U h₀) =
      pS * Real.logb 2 (1 + (quadForm U⁻¹ h₀).re) := by
  rw [digitalThroughput_def, fullCsiMmse_sinr_eq hU hh₀]

/-- Global SINR optimality of full-CSI MMSE combining (`Beamforming_Design_15`–`17`): for any
$\mathbf{U} \succ 0$ and any nonzero combining vector $\mathbf{v} \in \mathbb{C}^M$,
$\gamma_0(\mathbf{v}) \le
\mathrm{Re}(\mathbf{h}^{(0)\mathsf{H}}\mathbf{U}^{-1}\mathbf{h}^{(0)})$
by the Cauchy–Schwarz inequality in the $\mathbf{U}$-inner product. -/
theorem fullCsiMmse_sinr_optimal {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (h₀ v : Fin M → ℂ) (hU : U.PosDef) (hv : v ≠ 0) :
    digitalSinr U h₀ v ≤ (quadForm U⁻¹ h₀).re := by
  rw [digitalSinr_def, div_le_iff₀ (quadForm_re_pos hU hv)]
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU.isUnit
  have hcs := hU.star_dotProduct_mulVec_mul_le v (U⁻¹.mulVec h₀)
  have hvUh : star v ⬝ᵥ U.mulVec (U⁻¹.mulVec h₀) = star v ⬝ᵥ h₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hUdet, Matrix.one_mulVec]
  have hyUy : star (U⁻¹.mulVec h₀) ⬝ᵥ U.mulVec (U⁻¹.mulVec h₀) = quadForm U⁻¹ h₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hUdet, Matrix.one_mulVec,
      quadForm_mulVec_inv hU.isHermitian h₀]
  rw [hvUh, hyUy, ← quadForm_def] at hcs
  have hcs_re := (Complex.le_def.mp hcs).1
  have hlhs : (star (star v ⬝ᵥ h₀) * (star v ⬝ᵥ h₀)).re = ‖star v ⬝ᵥ h₀‖ ^ 2 := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs : (quadForm U v * quadForm U⁻¹ h₀).re =
      (quadForm U v).re * (quadForm U⁻¹ h₀).re := by
    rw [Complex.mul_re, quadForm_im_eq_zero hU.isHermitian v,
      quadForm_im_eq_zero hU.inv.isHermitian h₀, mul_zero, sub_zero]
  rw [hlhs, hrhs, mul_comm] at hcs_re
  exact hcs_re

/-- Throughput upper bound for any nonzero combining vector $\mathbf{v} \in \mathbb{C}^M$
when $P_{\mathrm{S}} \ge 0$ and $\mathbf{U} \succ 0$. -/
theorem fullCsiMmse_throughput_optimal {M : ℕ} {pS : ℝ} (hpS : 0 ≤ pS)
    {U : Matrix (Fin M) (Fin M) ℂ} (h₀ v : Fin M → ℂ) (hU : U.PosDef) (hv : v ≠ 0) :
    digitalThroughput pS U h₀ v ≤ pS * Real.logb 2 (1 + (quadForm U⁻¹ h₀).re) := by
  rw [digitalThroughput_def]
  refine mul_le_mul_of_nonneg_left ?_ hpS
  refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ?_ ?_
  · have hsinr : 0 ≤ digitalSinr U h₀ v := by
      rw [digitalSinr_def]
      exact div_nonneg (sq_nonneg _) (le_of_lt (quadForm_re_pos hU hv))
    linarith
  · linarith [fullCsiMmse_sinr_optimal h₀ v hU hv]

/-! ### Statistical-CSI MMSE Covariance, SINR, and Throughput (`Beamforming_Design_18`, `28`) -/

/-- Statistical-CSI interference-plus-noise covariance matrix
$\mathbf{W}_{\mathrm{s}} = \mathbf{R}_{\mathrm{I}}' + \frac{\sigma_w^2}{\rho}
\mathbf{A}\mathbf{C}\mathbf{C}^{\mathsf{H}}\mathbf{A}^{\mathsf{H}}$
(`Beamforming_Design_18`, `28`). -/
noncomputable def statCsiCovMatrix {M K : ℕ} (R_I' : Matrix (Fin M) (Fin M) ℂ)
    (sigmaWSq rho : ℝ) (A : Matrix (Fin M) (Fin K) ℂ)
    (C : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  R_I' + (((sigmaWSq / rho : ℝ) : ℂ) • (A * C * Cᴴ * Aᴴ))

lemma statCsiCovMatrix_def {M K : ℕ} (R_I' : Matrix (Fin M) (Fin M) ℂ)
    (sigmaWSq rho : ℝ) (A : Matrix (Fin M) (Fin K) ℂ)
    (C : Matrix (Fin K) (Fin K) ℂ) :
    statCsiCovMatrix R_I' sigmaWSq rho A C =
      R_I' + (((sigmaWSq / rho : ℝ) : ℂ) • (A * C * Cᴴ * Aᴴ)) := by rfl

/-- Positive definiteness of $\mathbf{W}_{\mathrm{s}} = \mathbf{R}_{\mathrm{I}}' +
\frac{\sigma_w^2}{\rho}\mathbf{A}\mathbf{C}\mathbf{C}^{\mathsf{H}}\mathbf{A}^{\mathsf{H}}$
when $\mathbf{R}_{\mathrm{I}}' \succeq 0$, $\sigma_w^2 / \rho > 0$, $\mathbf{A}$ has full row
rank (`Function.Injective A.vecMul`), and $\mathbf{C}$ is invertible. -/
theorem statCsiCovMatrix_posDef {M K : ℕ} {R_I' : Matrix (Fin M) (Fin M) ℂ}
    {sigmaWSq rho : ℝ} {A : Matrix (Fin M) (Fin K) ℂ} {C : Matrix (Fin K) (Fin K) ℂ}
    (hR : R_I'.PosSemidef) (hsnr : 0 < sigmaWSq / rho)
    (hA : Function.Injective A.vecMul) (hC : IsUnit C) :
    (statCsiCovMatrix R_I' sigmaWSq rho A C).PosDef := by
  rw [statCsiCovMatrix_def]
  have hCC : (C * Cᴴ).PosDef :=
    Matrix.PosDef.mul_conjTranspose_self C (Matrix.vecMul_injective_iff_isUnit.mpr hC)
  have hACCA : (A * C * Cᴴ * Aᴴ).PosDef := by
    have hmul : A * C * Cᴴ * Aᴴ = A * (C * Cᴴ) * Aᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hmul]
    exact hCC.mul_mul_conjTranspose_same hA
  have hsnrC : (0 : ℂ) < ((sigmaWSq / rho : ℝ) : ℂ) := by exact_mod_cast hsnr
  exact Matrix.PosDef.posSemidef_add hR (hACCA.smul hsnrC)

/-- Closed-form statistical-CSI MMSE SINR identity (`Beamforming_Design_28`): for
$\mathbf{W}_{\mathrm{s}} \succ 0$,
$\gamma_0(\mathbf{v}_{\mathrm{s}}) =
\frac{(\mathrm{Re}(\mathbf{h}^{(0)\mathsf{H}}\mathbf{W}_{\mathrm{s}}^{-1}\mathbf{h}^{(0)}))^2}
{\mathrm{Re}(\mathbf{h}^{(0)\mathsf{H}}\mathbf{W}_{\mathrm{s}}^{-1}\mathbf{U}
\mathbf{W}_{\mathrm{s}}^{-1}\mathbf{h}^{(0)})}$. -/
theorem statCsiMmse_sinr_eq {M : ℕ} {U Wₛ : Matrix (Fin M) (Fin M) ℂ} {h₀ : Fin M → ℂ}
    (hWₛ : Wₛ.PosDef) :
    digitalSinr U h₀ (mmseCombiningVec Wₛ h₀) =
      ((quadForm Wₛ⁻¹ h₀).re) ^ 2 / (quadForm (Wₛ⁻¹ * U * Wₛ⁻¹) h₀).re := by
  have hWdet : IsUnit Wₛ.det := (Matrix.isUnit_iff_isUnit_det Wₛ).mp hWₛ.isUnit
  have hden : 1 + quadForm Wₛ⁻¹ h₀ ≠ 0 := one_add_quadForm_inv_ne_zero hWₛ h₀
  have hsm := (sherman_morrison_mulVec hWdet hden).2
  have hc : 1 / (1 + quadForm Wₛ⁻¹ h₀) ≠ 0 := one_div_ne_zero hden
  rw [hsm, digitalSinr_smul U h₀ hc, digitalSinr_def]
  have hnum : ‖star (Wₛ⁻¹.mulVec h₀) ⬝ᵥ h₀‖ ^ 2 = ((quadForm Wₛ⁻¹ h₀).re) ^ 2 := by
    rw [quadForm_mulVec_inv hWₛ.isHermitian h₀]
    conv_lhs => rw [← ofReal_quadForm_re hWₛ.inv.isHermitian h₀]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdenom : (quadForm U (Wₛ⁻¹.mulVec h₀)).re = (quadForm (Wₛ⁻¹ * U * Wₛ⁻¹) h₀).re := by
    rw [quadForm_conjugate_mulVec hWₛ.inv.isHermitian h₀]
  rw [hnum, hdenom]

/-- Closed-form statistical-CSI MMSE achievable throughput (`Beamforming_Design_28`):
$R(\mathbf{v}_{\mathrm{s}}) = P_{\mathrm{S}} \log_2\left(1 +
\frac{(\mathrm{Re}(\mathbf{h}^{(0)\mathsf{H}}\mathbf{W}_{\mathrm{s}}^{-1}\mathbf{h}^{(0)}))^2}
{\mathrm{Re}(\mathbf{h}^{(0)\mathsf{H}}\mathbf{W}_{\mathrm{s}}^{-1}\mathbf{U}
\mathbf{W}_{\mathrm{s}}^{-1}\mathbf{h}^{(0)})}\right)$. -/
theorem statCsiMmse_throughput_eq {M : ℕ} (pS : ℝ) {U Wₛ : Matrix (Fin M) (Fin M) ℂ}
    {h₀ : Fin M → ℂ} (hWₛ : Wₛ.PosDef) :
    digitalThroughput pS U h₀ (mmseCombiningVec Wₛ h₀) =
      pS * Real.logb 2
        (1 + ((quadForm Wₛ⁻¹ h₀).re) ^ 2 / (quadForm (Wₛ⁻¹ * U * Wₛ⁻¹) h₀).re) := by
  rw [digitalThroughput_def, statCsiMmse_sinr_eq hWₛ]

/-- Positivity of the statistical-CSI SINR denominator and comparison with the full-CSI MMSE
SINR upper bound when $\mathbf{W}_{\mathrm{s}} \succ 0$, $\mathbf{U} \succ 0$, and
$\mathbf{h}^{(0)} \neq \mathbf{0}$. -/
theorem statCsiMmse_sinr_le_fullCsi {M : ℕ} {U Wₛ : Matrix (Fin M) (Fin M) ℂ}
    {h₀ : Fin M → ℂ} (hWₛ : Wₛ.PosDef) (hU : U.PosDef) (hh₀ : h₀ ≠ 0) :
    0 < (quadForm (Wₛ⁻¹ * U * Wₛ⁻¹) h₀).re ∧
      digitalSinr U h₀ (mmseCombiningVec Wₛ h₀) ≤
        digitalSinr U h₀ (mmseCombiningVec U h₀) := by
  have hWdet : IsUnit Wₛ.det := (Matrix.isUnit_iff_isUnit_det Wₛ).mp hWₛ.isUnit
  have hden : 1 + quadForm Wₛ⁻¹ h₀ ≠ 0 := one_add_quadForm_inv_ne_zero hWₛ h₀
  have hsm := (sherman_morrison_mulVec hWdet hden).2
  have hv_ne : mmseCombiningVec Wₛ h₀ ≠ 0 := by
    rw [hsm]
    refine smul_ne_zero (one_div_ne_zero hden) ?_
    intro hzero
    exact hh₀ ((Matrix.mulVec_injective_of_isUnit hWₛ.inv.isUnit).eq_iff'
      (Matrix.mulVec_zero _) |>.1 hzero)
  have hconj_pd : (Wₛ⁻¹ * U * Wₛ⁻¹).PosDef := by
    have hmul : Wₛ⁻¹ * U * Wₛ⁻¹ = Wₛ⁻¹ᴴ * U * Wₛ⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, hWₛ.isHermitian.eq]
    rw [hmul]
    exact hU.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hWₛ.inv.isUnit)
  refine ⟨quadForm_re_pos hconj_pd hh₀, ?_⟩
  rw [fullCsiMmse_sinr_eq hU hh₀]
  exact fullCsiMmse_sinr_optimal h₀ (mmseCombiningVec Wₛ h₀) hU hv_ne

/-! ### Computational Complexity Operation Counts (`Table_calculation_complexity`, Section III.C) -/

/-- Average number of floating-point multiplications required to compute the full-CSI MMSE
combining vector $\mathbf{v}_{\mathrm{f}}$ (`Table_calculation_complexity`):
$((|\mathcal{A}| - 1)P_{\mathrm{I}} + 2)M^2$. -/
def fullCsiCombiningMults (numSats : ℕ) (pI : ℝ) (M : ℕ) : ℝ :=
  (((numSats : ℝ) - 1) * pI + 2) * (M : ℝ) ^ 2

/-- Average number of floating-point multiplications required to compute the statistical-CSI
MMSE combining vector $\mathbf{v}_{\mathrm{s}}$ (`Table_calculation_complexity`): $2M^2$. -/
def statCsiCombiningMults (M : ℕ) : ℝ :=
  2 * (M : ℝ) ^ 2

/-- Total average floating-point multiplications over a coherence interval of $\tau$ symbols
for full-CSI MMSE combining and recovery (`Table_calculation_complexity`):
$((|\mathcal{A}| - 1)P_{\mathrm{I}} + 2)M^2 + \tau M$. -/
def fullCsiTotalMults (numSats : ℕ) (pI : ℝ) (M τ : ℕ) : ℝ :=
  fullCsiCombiningMults numSats pI M + (τ : ℝ) * (M : ℝ)

/-- Total average floating-point multiplications over a coherence interval of $\tau$ symbols
for statistical-CSI MMSE combining and recovery (`Table_calculation_complexity`):
$2M^2 + \tau M$. -/
def statCsiTotalMults (M τ : ℕ) : ℝ :=
  statCsiCombiningMults M + (τ : ℝ) * (M : ℝ)

/-- Number of floating-point divisions required in combining-vector computation via
$\mathrm{LDL}^{\mathsf{H}}$ decomposition (`Table_calculation_complexity`): $M$ (with $0$
divisions during symbol recovery). -/
def combiningDivisions (M : ℕ) : ℕ :=
  M

lemma fullCsiCombiningMults_def (numSats : ℕ) (pI : ℝ) (M : ℕ) :
    fullCsiCombiningMults numSats pI M = (((numSats : ℝ) - 1) * pI + 2) * (M : ℝ) ^ 2 := by rfl

lemma statCsiCombiningMults_def (M : ℕ) :
    statCsiCombiningMults M = 2 * (M : ℝ) ^ 2 := by rfl

lemma fullCsiTotalMults_def (numSats : ℕ) (pI : ℝ) (M τ : ℕ) :
    fullCsiTotalMults numSats pI M τ =
      fullCsiCombiningMults numSats pI M + (τ : ℝ) * (M : ℝ) := by rfl

lemma statCsiTotalMults_def (M τ : ℕ) :
    statCsiTotalMults M τ = statCsiCombiningMults M + (τ : ℝ) * (M : ℝ) := by rfl

lemma combiningDivisions_def (M : ℕ) :
    combiningDivisions M = M := by rfl

/-- Decomposition of `fullCsiCombiningMults` into outer-product covariance accumulation
$((|\mathcal{A}| - 1)P_{\mathrm{I}} + 1)M^2$ plus $\mathrm{LDL}^{\mathsf{H}}$ solve $M^2$
(`Section III.C`). -/
theorem fullCsiCombiningMults_decomp (numSats : ℕ) (pI : ℝ) (M : ℕ) :
    fullCsiCombiningMults numSats pI M =
      (((numSats : ℝ) - 1) * pI + 1) * (M : ℝ) ^ 2 + (M : ℝ) ^ 2 := by
  rw [fullCsiCombiningMults_def]
  ring

/-- Reduction in total floating-point multiplications per coherence interval achieved by the
statistical-CSI MMSE combining scheme relative to full-CSI MMSE (`Table_calculation_complexity`):
$\Delta_{\mathrm{mult}} = (|\mathcal{A}| - 1)P_{\mathrm{I}}M^2$. -/
theorem complexity_mult_reduction (numSats : ℕ) (pI : ℝ) (M τ : ℕ) :
    fullCsiTotalMults numSats pI M τ - statCsiTotalMults M τ =
      ((numSats : ℝ) - 1) * pI * (M : ℝ) ^ 2 := by
  rw [fullCsiTotalMults_def, statCsiTotalMults_def,
    fullCsiCombiningMults_def, statCsiCombiningMults_def]
  ring

/-- Non-negativity of the multiplication savings when $|\mathcal{A}| \ge 1$ and
$P_{\mathrm{I}} \ge 0$. -/
theorem statCsiTotalMults_le_fullCsiTotalMults {numSats : ℕ} {pI : ℝ}
    (hsats : 1 ≤ numSats) (hpI : 0 ≤ pI) (M τ : ℕ) :
    statCsiTotalMults M τ ≤ fullCsiTotalMults numSats pI M τ := by
  have hsub : 0 ≤ fullCsiTotalMults numSats pI M τ - statCsiTotalMults M τ := by
    rw [complexity_mult_reduction]
    have h1 : (1 : ℝ) ≤ (numSats : ℝ) := Nat.one_le_cast.mpr hsats
    have h2 : 0 ≤ (numSats : ℝ) - 1 := sub_nonneg.mpr h1
    positivity
  linarith

/-! ### Non-Vacuity Sanity Check -/

/-- Non-vacuity check on a $2 \times 2$ positive definite covariance matrix
$\mathbf{U} = \mathbf{I}_2$ and serving channel $\mathbf{h}^{(0)} = (1, 0)^{\mathsf{T}}$:
full-CSI MMSE achieves SINR $1$. -/
theorem fullCsiMmse_nonvacuity_example :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
      (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 ∧
      digitalSinr (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0]
        (mmseCombiningVec (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0]) = 1 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := Matrix.PosDef.one
  have hh : (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp at this
  refine ⟨h1, hh, ?_⟩
  rw [fullCsiMmse_sinr_eq h1 hh, quadForm_def]
  simp [dotProduct, Fin.sum_univ_two]

end Papers.arxiv_2501_04164
