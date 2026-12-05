
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daipeng Xiao, Weijian Liu, Jun Liu, Yuntao
   Wu, Qinglei Du, Xiaoqiang Hua, "Bayesian Rao test for distributed target detection in
   interference and noise with limited training data", arXiv:2504.13235,
   https://arxiv.org/abs/2504.13235v1, DOI: https://doi.org/10.1007/s11432-024-4422-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2504_13235.Projectors

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Bayesian Rao Detector with Interference Rejection (`B-Rao-I`)

Derivation of the conditional Rao test statistic and the Bayesian Rao test statistic with
interference rejection (`B-Rao-I`) under an inverse-Wishart prior
$\mathbf{R} \sim \mathcal{CW}_N^{-1}(\eta, \eta\mathbf{\Sigma})$ (`arXiv:2504.13235v1`, Section 3).

## Main declarations

* `Papers.arxiv_2504_13235.fromBlocks_inv_topLeft_eq_schurComplement_inv`,
  `Papers.arxiv_2504_13235.fimSignalBlockInv_eq_kronecker`: Schur-complement inverse of the
  Fisher information matrix and equivalence with its whitened-projector Kronecker form.
* `Papers.arxiv_2504_13235.condRaoGivenRW`, `Papers.arxiv_2504_13235.condInterferenceMLE`,
  `Papers.arxiv_2504_13235.condRaoGivenR`, `Papers.arxiv_2504_13235.deltaMat`,
  `Papers.arxiv_2504_13235.lambdaMat`: conditional Rao statistics for given $(\mathbf{R},
  \mathbf{W})$ and given $\mathbf{R}$.
* `Papers.arxiv_2504_13235.covMapGivenW`, `Papers.arxiv_2504_13235.interferenceMap`,
  `Papers.arxiv_2504_13235.covMapH0`: maximum a posteriori (MAP) estimators of $\mathbf{W}$
  and $\mathbf{R}$ under $H_0$.
* `Papers.arxiv_2504_13235.covMapH0_inv_eq`,
  `Papers.arxiv_2504_13235.covMapH0_inv_mul_interference`,
  `Papers.arxiv_2504_13235.deltaMat_covMapH0`,
  `Papers.arxiv_2504_13235.lambdaMat_covMapH0_woodbury`: Sherman–Morrison–Woodbury inversion
  of $\hat{\mathbf{R}}_0$ and closed forms for $\mathbf{\Delta}(\hat{\mathbf{R}}_0)$ and
  $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$.
* `Papers.arxiv_2504_13235.bRaoI`, `Papers.arxiv_2504_13235.trace_delta_lambda_covMapH0_eq`,
  `Papers.arxiv_2504_13235.bRaoI_im_eq_zero_and_re_nonneg`: compact forms and real
  nonnegativity of the `B-Rao-I` test statistic.

## Source correspondence

* `SCIS.tex`:
  - Eqs. (4)–(6), (13) (lines 483–539): FIM block Schur complement
    `fromBlocks_inv_topLeft_eq_schurComplement_inv` and `fimSignalBlockInv_eq_kronecker`.
  - Eqs. (14)–(20) (lines 541–572): `condRaoGivenRW`, `condRaoGivenRW_eq_trace`,
    `condInterferenceMLE`, `condRaoGivenR`, `deltaMat`, `lambdaMat`,
    `condRaoGivenR_eq_trace_delta_lambda`.
  - Eqs. (21)–(25) (lines 574–600): `covMapGivenW`, `det_marginal_h0_eq`, `interferenceMap`,
    `covMapH0`.
  - Eqs. (26)–(33) (lines 601–710): `covMapH0_inv_eq`, `covMapH0_inv_mul_interference`,
    `deltaMat_covMapH0`, `lambdaMat_covMapH0`, `lambdaMat_covMapH0_woodbury`, `bRaoI`,
    `trace_delta_lambda_covMapH0_eq`.

## Formalization Notes

* Equation (19) (`SCIS.tex:569`) omits $\mathbf{\Upsilon}^H$ between
  $(\mathbf{\Upsilon}^H \mathbf{R}^{-1} \mathbf{\Upsilon})^{-1}$ and $\mathbf{R}^{-1}\mathbf{Z}$;
  `deltaMat` uses the dimensionally consistent expression
  $\mathbf{\Phi}^H \mathbf{R}^{-1}[\mathbf{Z} - \mathbf{\Upsilon}
  (\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}\mathbf{\Upsilon}^H
  \mathbf{R}^{-1}\mathbf{Z}]$.
* Equations (29) and (29x) (`SCIS.tex:620–663`) write scalar prefactor $\alpha$ rather than
  $\alpha^{-1}$ in front of $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$;
  `lambdaMat_covMapH0` and `lambdaMat_covMapH0_woodbury` use the exact prefactor $\alpha^{-1}$
  coming from inverting $\alpha \cdot [\dots]$.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2504_13235

section Helpers

private lemma injective_posDefInvSqrt_mul {N m : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {X : Matrix (Fin N) (Fin m) ℂ} (hX : Function.Injective X.mulVec) :
    Function.Injective (posDefInvSqrt R * X).mulVec := by
  intro u v huv
  have h1 := congrArg (posDefSqrt R *ᵥ ·) huv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    posDefSqrt_mul_posDefInvSqrt hR, Matrix.one_mul] at h1
  exact hX h1

private lemma injective_posDefInvSqrt_fromCols {N p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    Function.Injective (Matrix.fromCols (posDefInvSqrt R * Φ) (posDefInvSqrt R * Υ)).mulVec := by
  intro u v huv
  have h1 := congrArg (posDefSqrt R *ᵥ ·) huv
  have heq : posDefSqrt R *
      Matrix.fromCols (posDefInvSqrt R * Φ) (posDefInvSqrt R * Υ) = Matrix.fromCols Φ Υ := by
    rw [Matrix.mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      posDefSqrt_mul_posDefInvSqrt hR, Matrix.one_mul, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, heq] at h1
  exact hB h1

private lemma injective_right_fromCols {N p q : ℕ} {Φ : Matrix (Fin N) (Fin p) ℂ}
    {Υ : Matrix (Fin N) (Fin q) ℂ} (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    Function.Injective Υ.mulVec := by
  intro u v huv
  have h1 : (Matrix.fromCols Φ Υ).mulVec (Sum.elim 0 u) =
      (Matrix.fromCols Φ Υ).mulVec (Sum.elim 0 v) := by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, huv]
  exact funext fun j ↦ congrFun (hB h1) (.inr j)

private lemma matrix_inv_smul {n : ℕ} (c : ℂ) (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hA]
  · by_cases hn : n = 0
    · subst hn; ext i; exact Fin.elim0 i
    · have hcA : ¬ IsUnit (c • A).det := by
        simp only [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero,
          mul_eq_zero, pow_eq_zero_iff', hc, false_and, false_or, ne_eq, not_not] at hA ⊢
        exact hA
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
        smul_zero]

end Helpers

/-! ### 1. Block Schur complement and Fisher information matrix inverse -/

section FisherInformation

/-- Block Schur complement formula for the $(1,1)$ block of a partitioned invertible matrix
$\mathbf{F} = \begin{bmatrix} \mathbf{F}_{rr} & \mathbf{F}_{rs} \\ \mathbf{F}_{sr} &
\mathbf{F}_{ss} \end{bmatrix}$:
$$[\mathbf{F}^{-1}]_{rr} =
\left(\mathbf{F}_{rr} - \mathbf{F}_{rs}\mathbf{F}_{ss}^{-1}\mathbf{F}_{sr}\right)^{-1}.$$ -/
theorem fromBlocks_inv_topLeft_eq_schurComplement_inv {m n : ℕ}
    (Frr : Matrix (Fin m) (Fin m) ℂ) (Frs : Matrix (Fin m) (Fin n) ℂ)
    (Fsr : Matrix (Fin n) (Fin m) ℂ) (Fss : Matrix (Fin n) (Fin n) ℂ)
    (hFss : IsUnit Fss) (hSchur : IsUnit (Frr - Frs * Fss⁻¹ * Fsr)) :
    (Matrix.fromBlocks Frr Frs Fsr Fss)⁻¹.toBlocks₁₁ =
      (Frr - Frs * Fss⁻¹ * Fsr)⁻¹ := by
  let _ : Invertible Fss := hFss.invertible
  let _ : Invertible (Frr - Frs * ⅟Fss * Fsr) := by
    simpa [invOf_eq_nonsing_inv] using hSchur.invertible
  let _ : Invertible (Matrix.fromBlocks Frr Frs Fsr Fss) :=
    Matrix.fromBlocks₂₂Invertible Frr Frs Fsr Fss
  rw [← invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₁,
    invOf_eq_nonsing_inv, invOf_eq_nonsing_inv]

/-- Equivalence between the Schur-complement form and the whitened-projector form of the
signal-parameter Fisher information inverse block (Eq. (13)):
$$\left\{\mathbf{I}_K \otimes \left[\mathbf{\Phi}^H \mathbf{R}^{-1}\mathbf{\Phi} -
\mathbf{\Phi}^H \mathbf{R}^{-1}\mathbf{\Upsilon}(\mathbf{\Upsilon}^H \mathbf{R}^{-1}
\mathbf{\Upsilon})^{-1}\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Phi}\right]\right\}^{-1} =
\mathbf{I}_K \otimes \left(\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}}\right)^{-1}.$$ -/
theorem fimSignalBlockInv_eq_kronecker {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    let Φbar := posDefInvSqrt R * Φ
    let Υbar := posDefInvSqrt R * Υ
    ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ
      (Φᴴ * R⁻¹ * Φ - Φᴴ * R⁻¹ * Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Φ))⁻¹ =
      (1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ := by
  intro Φbar Υbar
  have hschur : Φᴴ * R⁻¹ * Φ - Φᴴ * R⁻¹ * Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Φ =
      Φbarᴴ * orthoProjPerp Υbar * Φbar := by
    have hΦΦ : Φᴴ * R⁻¹ * Φ = Φbarᴴ * Φbar := (conjTranspose_posDefInvSqrt_mul hR Φ Φ).symm
    have hΦΥ : Φᴴ * R⁻¹ * Υ = Φbarᴴ * Υbar := (conjTranspose_posDefInvSqrt_mul hR Φ Υ).symm
    have hΥΥ : Υᴴ * R⁻¹ * Υ = Υbarᴴ * Υbar := (conjTranspose_posDefInvSqrt_mul hR Υ Υ).symm
    have hΥΦ : Υᴴ * R⁻¹ * Φ = Υbarᴴ * Φbar := (conjTranspose_posDefInvSqrt_mul hR Υ Φ).symm
    calc Φᴴ * R⁻¹ * Φ - Φᴴ * R⁻¹ * Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Φ
        = Φᴴ * R⁻¹ * Φ - (Φᴴ * R⁻¹ * Υ) * (Υᴴ * R⁻¹ * Υ)⁻¹ * (Υᴴ * R⁻¹ * Φ) := by
          simp only [Matrix.mul_assoc]
      _ = Φbarᴴ * Φbar - (Φbarᴴ * Υbar) * (Υbarᴴ * Υbar)⁻¹ * (Υbarᴴ * Φbar) := by
          rw [hΦΦ, hΦΥ, hΥΥ, hΥΦ]
      _ = Φbarᴴ * (1 - Υbar * (Υbarᴴ * Υbar)⁻¹ * Υbarᴴ) * Φbar := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Φbarᴴ * orthoProjPerp Υbar * Φbar := rfl
  rw [hschur]
  have hBbar := injective_posDefInvSqrt_fromCols hR hB
  have hA_unit : IsUnit (Φbarᴴ * orthoProjPerp Υbar * Φbar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (orthoProjPerp_fromCols_eq_sub hBbar).1.isUnit
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hA_unit]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

end FisherInformation

/-! ### 2. Conditional Rao test for given `(R, W)` and given `R` -/

section ConditionalRao

/-- Conditional Rao test statistic for given covariance $\mathbf{R}$ and interference coordinates
$\mathbf{W}$ (Eq. (14)), with $\mathbf{Z}_0 = \mathbf{Z} - \mathbf{\Upsilon}\mathbf{W}$,
$\bar{\mathbf{\Phi}} = \mathbf{R}^{-1/2}\mathbf{\Phi}$, and
$\bar{\mathbf{\Upsilon}} = \mathbf{R}^{-1/2}\mathbf{\Upsilon}$:
$$t_{\text{Rao}_{\mathbf{R},\mathbf{W}}} =
\mathrm{vec}\!\left((\mathbf{Z}_0^H \mathbf{R}^{-1}\mathbf{\Phi})^T\right) \cdot
\left[\mathbf{I}_K \otimes (\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}})^{-1}\right] \mathrm{vec}(\mathbf{\Phi}^H \mathbf{R}^{-1}
\mathbf{Z}_0).$$ -/
noncomputable def condRaoGivenRW {N K p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) (W : Matrix (Fin q) (Fin K) ℂ) : ℂ :=
  let Z0 := Z - Υ * W
  let Φbar := posDefInvSqrt R * Φ
  let Υbar := posDefInvSqrt R * Υ
  let M := (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹
  (Z0ᴴ * R⁻¹ * Φ)ᵀ.vec ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ M) *ᵥ (Φᴴ * R⁻¹ * Z0).vec)

/-- Trace reduction of the conditional Rao statistic for given $(\mathbf{R}, \mathbf{W})$
(Eq. (14)):
$$t_{\text{Rao}_{\mathbf{R},\mathbf{W}}} =
\mathrm{tr}\!\left[\bar{\mathbf{Z}}_0^H \bar{\mathbf{\Phi}}
(\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}\bar{\mathbf{\Phi}})^{-1}
\bar{\mathbf{\Phi}}^H \bar{\mathbf{Z}}_0\right].$$ -/
theorem condRaoGivenRW_eq_trace {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) (W : Matrix (Fin q) (Fin K) ℂ) :
    let Z0bar := posDefInvSqrt R * (Z - Υ * W)
    let Φbar := posDefInvSqrt R * Φ
    let Υbar := posDefInvSqrt R * Υ
    condRaoGivenRW R Φ Υ Z W =
      (Z0barᴴ * Φbar * (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ * Z0bar).trace := by
  intro Z0bar Φbar Υbar
  let Z0 := Z - Υ * W
  let M := (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹
  have h1 : Φᴴ * R⁻¹ * Z0 = Φbarᴴ * Z0bar :=
    (conjTranspose_posDefInvSqrt_mul hR Φ Z0).symm
  have h2 : (Z0ᴴ * R⁻¹ * Φ)ᵀ = (Z0barᴴ * Φbar)ᵀ := by
    rw [conjTranspose_posDefInvSqrt_mul hR Z0 Φ]
  have h3 : ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ M) *ᵥ (Φbarᴴ * Z0bar).vec =
      (M * (Φbarᴴ * Z0bar)).vec := by
    have hk := Matrix.kronecker_mulVec_vec M (Φbarᴴ * Z0bar) (1 : Matrix (Fin K) (Fin K) ℂ)
    simpa only [Matrix.transpose_one, Matrix.mul_one] using hk
  dsimp only [condRaoGivenRW]
  rw [h1, h2, h3, Matrix.vec_dotProduct_vec, Matrix.transpose_transpose]
  dsimp only [M]
  simp only [Matrix.mul_assoc]

/-- Conditional maximum likelihood estimate of the interference coordinates $\mathbf{W}$ for
given positive-definite covariance $\mathbf{R}$ (Eq. (16)):
$$\hat{\mathbf{W}}(\mathbf{R}) = (\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}
\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{Z} =
(\bar{\mathbf{\Upsilon}}^H \bar{\mathbf{\Upsilon}})^{-1}\bar{\mathbf{\Upsilon}}^H
\bar{\mathbf{Z}}.$$ -/
noncomputable def condInterferenceMLE {N K q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin q) (Fin K) ℂ :=
  (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Z

/-- Whitened form of `condInterferenceMLE` (Eq. (16)):
$\hat{\mathbf{W}}(\mathbf{R}) = (\bar{\mathbf{\Upsilon}}^H \bar{\mathbf{\Upsilon}})^{-1}
\bar{\mathbf{\Upsilon}}^H \bar{\mathbf{Z}}$. -/
theorem condInterferenceMLE_eq_whitened {N K q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let Υbar := posDefInvSqrt R * Υ
    let Zbar := posDefInvSqrt R * Z
    condInterferenceMLE R Υ Z = (Υbarᴴ * Υbar)⁻¹ * Υbarᴴ * Zbar := by
  intro Υbar Zbar
  dsimp only [condInterferenceMLE]
  have h1 : Υᴴ * R⁻¹ * Υ = Υbarᴴ * Υbar := (conjTranspose_posDefInvSqrt_mul hR Υ Υ).symm
  have h2 : Υᴴ * R⁻¹ * Z = Υbarᴴ * Zbar := (conjTranspose_posDefInvSqrt_mul hR Υ Z).symm
  calc (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Z
      = (Υᴴ * R⁻¹ * Υ)⁻¹ * (Υᴴ * R⁻¹ * Z) := by simp only [Matrix.mul_assoc]
    _ = (Υbarᴴ * Υbar)⁻¹ * (Υbarᴴ * Zbar) := by rw [h1, h2]
    _ = (Υbarᴴ * Υbar)⁻¹ * Υbarᴴ * Zbar := by simp only [Matrix.mul_assoc]

/-- Weighted least-squares identity justifying $\hat{\mathbf{W}}(\mathbf{R})$ (Eq. (16)):
$$(\mathbf{Z} - \mathbf{\Upsilon}\mathbf{W})^H \mathbf{R}^{-1}
(\mathbf{Z} - \mathbf{\Upsilon}\mathbf{W}) =
\bar{\mathbf{Z}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}\bar{\mathbf{Z}} +
(\mathbf{W} - \hat{\mathbf{W}}(\mathbf{R}))^H (\mathbf{\Upsilon}^H \mathbf{R}^{-1}
\mathbf{\Upsilon})(\mathbf{W} - \hat{\mathbf{W}}(\mathbf{R})).$$ -/
theorem condInterferenceMLE_residual_identity {N K q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {Υ : Matrix (Fin N) (Fin q) ℂ} (hΥ : Function.Injective Υ.mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) (W : Matrix (Fin q) (Fin K) ℂ) :
    let Υbar := posDefInvSqrt R * Υ
    let Zbar := posDefInvSqrt R * Z
    let What := condInterferenceMLE R Υ Z
    (Z - Υ * W)ᴴ * R⁻¹ * (Z - Υ * W) =
      Zbarᴴ * orthoProjPerp Υbar * Zbar +
        (W - What)ᴴ * (Υᴴ * R⁻¹ * Υ) * (W - What) := by
  intro Υbar Zbar What
  have hΥbar : Function.Injective Υbar.mulVec := injective_posDefInvSqrt_mul hR hΥ
  have hres : posDefInvSqrt R * (Z - Υ * W) = Zbar - Υbar * W := by
    dsimp only [Zbar, Υbar]
    rw [Matrix.mul_sub, Matrix.mul_assoc]
  have hWhat : What = (Υbarᴴ * Υbar)⁻¹ * Υbarᴴ * Zbar :=
    condInterferenceMLE_eq_whitened hR Υ Z
  calc (Z - Υ * W)ᴴ * R⁻¹ * (Z - Υ * W)
      = (posDefInvSqrt R * (Z - Υ * W))ᴴ * (posDefInvSqrt R * (Z - Υ * W)) :=
        (conjTranspose_posDefInvSqrt_mul hR (Z - Υ * W) (Z - Υ * W)).symm
    _ = (Zbar - Υbar * W)ᴴ * (Zbar - Υbar * W) := by rw [hres]
    _ = Zbarᴴ * orthoProjPerp Υbar * Zbar +
          (W - What)ᴴ * (Υbarᴴ * Υbar) * (W - What) := by
        rw [hWhat]
        exact conjTranspose_mul_sub_mul_self_eq hΥbar Zbar W
    _ = Zbarᴴ * orthoProjPerp Υbar * Zbar +
          (W - What)ᴴ * (Υᴴ * R⁻¹ * Υ) * (W - What) := by
        rw [conjTranspose_posDefInvSqrt_mul hR Υ Υ]

/-- Conditional Rao test statistic for given covariance $\mathbf{R}$ (Eq. (17)):
$$t_{\text{Rao}_{\mathbf{R}}} =
\mathrm{tr}\!\left[\bar{\mathbf{Z}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}}(\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}})^{-1}\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{Z}}\right].$$ -/
noncomputable def condRaoGivenR {N K p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  let Φbar := posDefInvSqrt R * Φ
  let Υbar := posDefInvSqrt R * Υ
  let Zbar := posDefInvSqrt R * Z
  (Zbarᴴ * orthoProjPerp Υbar * Φbar *
    (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ * orthoProjPerp Υbar * Zbar).trace

/-- Definitional formula for `condRaoGivenR`. -/
theorem condRaoGivenR_def {N K p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    let Φbar := posDefInvSqrt R * Φ
    let Υbar := posDefInvSqrt R * Υ
    let Zbar := posDefInvSqrt R * Z
    condRaoGivenR R Φ Υ Z =
      (Zbarᴴ * orthoProjPerp Υbar * Φbar *
        (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ * orthoProjPerp Υbar * Zbar).trace := rfl

/-- Substituting $\hat{\mathbf{W}}(\mathbf{R})$ into $t_{\text{Rao}_{\mathbf{R},\mathbf{W}}}$
yields $t_{\text{Rao}_{\mathbf{R}}}$ (Eq. (17)). -/
theorem condRaoGivenRW_at_mle_eq_condRaoGivenR {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    condRaoGivenRW R Φ Υ Z (condInterferenceMLE R Υ Z) = condRaoGivenR R Φ Υ Z := by
  let Υbar := posDefInvSqrt R * Υ
  let Zbar := posDefInvSqrt R * Z
  let Φbar := posDefInvSqrt R * Φ
  have hZ0 : posDefInvSqrt R * (Z - Υ * condInterferenceMLE R Υ Z) =
      orthoProjPerp Υbar * Zbar := by
    rw [condInterferenceMLE_eq_whitened hR Υ Z, Matrix.mul_sub, orthoProjPerp_def, orthoProj_def,
      Matrix.sub_mul, Matrix.one_mul]
    dsimp only [Υbar, Zbar]
    simp only [Matrix.mul_assoc]
  have hZ0H : (posDefInvSqrt R * (Z - Υ * condInterferenceMLE R Υ Z))ᴴ =
      Zbarᴴ * orthoProjPerp Υbar := by
    rw [hZ0, Matrix.conjTranspose_mul, (isHermitian_orthoProjPerp Υbar).eq]
  rw [condRaoGivenRW_eq_trace hR]
  dsimp only [condRaoGivenR]
  change ((posDefInvSqrt R * (Z - Υ * condInterferenceMLE R Υ Z))ᴴ * Φbar *
      (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ *
      (posDefInvSqrt R * (Z - Υ * condInterferenceMLE R Υ Z))).trace = _
  rw [hZ0H]
  rw [hZ0]
  dsimp only [Υbar, Zbar, Φbar]
  simp only [Matrix.mul_assoc]

/-- Matrix factor $\mathbf{\Delta}(\mathbf{R})$ (Eq. (19), corrected with $\mathbf{\Upsilon}^H$):
$$\mathbf{\Delta}(\mathbf{R}) = \mathbf{\Phi}^H \mathbf{R}^{-1}\left[\mathbf{Z} -
\mathbf{\Upsilon}(\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}\mathbf{\Upsilon}^H
\mathbf{R}^{-1}\mathbf{Z}\right].$$ -/
noncomputable def deltaMat {N K p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin p) (Fin K) ℂ :=
  Φᴴ * R⁻¹ * (Z - Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Z)

/-- Definitional formula for `deltaMat`. -/
theorem deltaMat_def {N K p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    deltaMat R Φ Υ Z = Φᴴ * R⁻¹ * (Z - Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Z) := rfl

/-- Matrix factor $\mathbf{\Lambda}(\mathbf{R})$ (Eq. (20)):
$$\mathbf{\Lambda}(\mathbf{R}) = \left[\mathbf{\Phi}^H \mathbf{R}^{-1}\mathbf{\Phi} -
\mathbf{\Phi}^H \mathbf{R}^{-1}\mathbf{\Upsilon}(\mathbf{\Upsilon}^H \mathbf{R}^{-1}
\mathbf{\Upsilon})^{-1}\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Phi}\right]^{-1}.$$ -/
noncomputable def lambdaMat {N p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (Φᴴ * R⁻¹ * Φ - Φᴴ * R⁻¹ * Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Φ)⁻¹

/-- Definitional formula for `lambdaMat`. -/
theorem lambdaMat_def {N p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ) :
    lambdaMat R Φ Υ =
      (Φᴴ * R⁻¹ * Φ - Φᴴ * R⁻¹ * Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Φ)⁻¹ := rfl

/-- Whitened representation of $\mathbf{\Delta}(\mathbf{R})$:
$\mathbf{\Delta}(\mathbf{R}) = \bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{Z}}$. -/
theorem deltaMat_eq_whitened {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    let Φbar := posDefInvSqrt R * Φ
    let Υbar := posDefInvSqrt R * Υ
    let Zbar := posDefInvSqrt R * Z
    deltaMat R Φ Υ Z = Φbarᴴ * orthoProjPerp Υbar * Zbar := by
  intro Φbar Υbar Zbar
  have hΦZ : Φᴴ * R⁻¹ * Z = Φbarᴴ * Zbar := (conjTranspose_posDefInvSqrt_mul hR Φ Z).symm
  have hΦΥ : Φᴴ * R⁻¹ * Υ = Φbarᴴ * Υbar := (conjTranspose_posDefInvSqrt_mul hR Φ Υ).symm
  have hΥΥ : Υᴴ * R⁻¹ * Υ = Υbarᴴ * Υbar := (conjTranspose_posDefInvSqrt_mul hR Υ Υ).symm
  have hΥZ : Υᴴ * R⁻¹ * Z = Υbarᴴ * Zbar := (conjTranspose_posDefInvSqrt_mul hR Υ Z).symm
  dsimp only [deltaMat]
  rw [Matrix.mul_sub]
  have hterm : Φᴴ * R⁻¹ * (Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Z) =
      (Φᴴ * R⁻¹ * Υ) * (Υᴴ * R⁻¹ * Υ)⁻¹ * (Υᴴ * R⁻¹ * Z) := by
    simp only [Matrix.mul_assoc]
  rw [hterm, hΦZ, hΦΥ, hΥΥ, hΥZ]
  calc Φbarᴴ * Zbar - Φbarᴴ * Υbar * (Υbarᴴ * Υbar)⁻¹ * (Υbarᴴ * Zbar)
      = Φbarᴴ * (1 - Υbar * (Υbarᴴ * Υbar)⁻¹ * Υbarᴴ) * Zbar := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Φbarᴴ * orthoProjPerp Υbar * Zbar := rfl

/-- Whitened representation of $\mathbf{\Lambda}(\mathbf{R})$:
$\mathbf{\Lambda}(\mathbf{R}) = (\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}})^{-1}$. -/
theorem lambdaMat_eq_whitened {N p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ) :
    let Φbar := posDefInvSqrt R * Φ
    let Υbar := posDefInvSqrt R * Υ
    lambdaMat R Φ Υ = (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ := by
  intro Φbar Υbar
  have hΦΦ : Φᴴ * R⁻¹ * Φ = Φbarᴴ * Φbar := (conjTranspose_posDefInvSqrt_mul hR Φ Φ).symm
  have hΦΥ : Φᴴ * R⁻¹ * Υ = Φbarᴴ * Υbar := (conjTranspose_posDefInvSqrt_mul hR Φ Υ).symm
  have hΥΥ : Υᴴ * R⁻¹ * Υ = Υbarᴴ * Υbar := (conjTranspose_posDefInvSqrt_mul hR Υ Υ).symm
  have hΥΦ : Υᴴ * R⁻¹ * Φ = Υbarᴴ * Φbar := (conjTranspose_posDefInvSqrt_mul hR Υ Φ).symm
  dsimp only [lambdaMat]
  calc (Φᴴ * R⁻¹ * Φ - Φᴴ * R⁻¹ * Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * Υᴴ * R⁻¹ * Φ)⁻¹
      = (Φᴴ * R⁻¹ * Φ - (Φᴴ * R⁻¹ * Υ) * (Υᴴ * R⁻¹ * Υ)⁻¹ * (Υᴴ * R⁻¹ * Φ))⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (Φbarᴴ * Φbar - (Φbarᴴ * Υbar) * (Υbarᴴ * Υbar)⁻¹ * (Υbarᴴ * Φbar))⁻¹ := by
        rw [hΦΦ, hΦΥ, hΥΥ, hΥΦ]
    _ = (Φbarᴴ * (1 - Υbar * (Υbarᴴ * Υbar)⁻¹ * Υbarᴴ) * Φbar)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ := rfl

/-- Trace identity $t_{\text{Rao}_{\mathbf{R}}} =
\mathrm{tr}(\mathbf{\Delta}(\mathbf{R})^H \mathbf{\Lambda}(\mathbf{R})
\mathbf{\Delta}(\mathbf{R}))$ (Eq. (18)). -/
theorem condRaoGivenR_eq_trace_delta_lambda {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    condRaoGivenR R Φ Υ Z = ((deltaMat R Φ Υ Z)ᴴ * lambdaMat R Φ Υ * deltaMat R Φ Υ Z).trace := by
  let Φbar := posDefInvSqrt R * Φ
  let Υbar := posDefInvSqrt R * Υ
  let Zbar := posDefInvSqrt R * Z
  rw [deltaMat_eq_whitened hR, lambdaMat_eq_whitened hR]
  dsimp only [condRaoGivenR]
  have hadj : (Φbarᴴ * orthoProjPerp Υbar * Zbar)ᴴ = Zbarᴴ * orthoProjPerp Υbar * Φbar := by
    calc (Φbarᴴ * orthoProjPerp Υbar * Zbar)ᴴ
        = Zbarᴴ * (Φbarᴴ * orthoProjPerp Υbar)ᴴ := Matrix.conjTranspose_mul _ _
      _ = Zbarᴴ * ((orthoProjPerp Υbar)ᴴ * Φbarᴴᴴ) := by congr 1; exact Matrix.conjTranspose_mul _ _
      _ = Zbarᴴ * orthoProjPerp Υbar * Φbar := by
          rw [(isHermitian_orthoProjPerp Υbar).eq, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
  change _ = ((Φbarᴴ * orthoProjPerp Υbar * Zbar)ᴴ * (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ *
      (Φbarᴴ * orthoProjPerp Υbar * Zbar)).trace
  rw [hadj]
  dsimp only [Φbar, Υbar, Zbar]
  simp only [Matrix.mul_assoc]

end ConditionalRao

/-! ### 3. MAP estimators under $H_0$ and Sherman–Morrison–Woodbury inversion -/

section BayesianRaoDerivation

/-- Regularized prior-plus-sample covariance scale matrix
$\mathbf{M}_{\text{prior}} = \mathbf{S} + \eta \mathbf{\Sigma}$. -/
noncomputable def priorScaleMat {N : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  S + (η : ℂ) • scaleMat

/-- Definitional formula for `priorScaleMat`. -/
theorem priorScaleMat_def {N : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ) :
    priorScaleMat S scaleMat η = S + (η : ℂ) • scaleMat := rfl

/-- $\mathbf{S} + \eta\mathbf{\Sigma}$ is positive definite whenever $\mathbf{S} \succeq 0$,
$\mathbf{\Sigma} \succ 0$, and $\eta > 0$. -/
theorem priorScaleMat_posDef {N : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) :
    (priorScaleMat S scaleMat η).PosDef := by
  have hηC : (0 : ℂ) < (η : ℂ) := by
    rw [RCLike.pos_iff]; exact ⟨by simpa using hη, by simp⟩
  dsimp only [priorScaleMat]
  rw [add_comm]
  exact (hScale.smul hηC).add_posSemidef hS

/-- MAP covariance estimator under $H_0$ for given $\mathbf{W}$ (Eq. (21)):
$$\hat{\mathbf{R}}_0(\mathbf{W}) = \frac{(\mathbf{Z} - \mathbf{\Upsilon}\mathbf{W})
(\mathbf{Z} - \mathbf{\Upsilon}\mathbf{W})^H + \mathbf{S} + \eta\mathbf{\Sigma}}
{\eta + N + L + K}.$$ -/
noncomputable def covMapGivenW {N K q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ) (L : ℕ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ)
    (W : Matrix (Fin q) (Fin K) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)⁻¹ •
    ((Z - Υ * W) * (Z - Υ * W)ᴴ + priorScaleMat S scaleMat η)

/-- Whitened factorization of $\hat{\mathbf{R}}_0(\mathbf{W})$ (Eq. (21)):
$$\hat{\mathbf{R}}_0(\mathbf{W}) = (\mathbf{S} + \eta\mathbf{\Sigma})^{1/2}
\frac{(\breve{\mathbf{Z}} - \breve{\mathbf{\Upsilon}}\mathbf{W})
(\breve{\mathbf{Z}} - \breve{\mathbf{\Upsilon}}\mathbf{W})^H + \mathbf{I}_N}
{\eta + N + L + K} (\mathbf{S} + \eta\mathbf{\Sigma})^{1/2}.$$ -/
theorem covMapGivenW_eq_whitened {N K q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ)
    (W : Matrix (Fin q) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Zbreve := posDefInvSqrt M * Z
    let Υbreve := posDefInvSqrt M * Υ
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    covMapGivenW S scaleMat η L Υ Z W =
      posDefSqrt M * (α⁻¹ • ((Zbreve - Υbreve * W) * (Zbreve - Υbreve * W)ᴴ + 1)) *
        posDefSqrt M := by
  intro M Zbreve Υbreve α
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hZ0 : Z - Υ * W = posDefSqrt M * (Zbreve - Υbreve * W) := by
    dsimp only [Zbreve, Υbreve]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mul]
  dsimp only [covMapGivenW, M, α]
  calc α⁻¹ • ((Z - Υ * W) * (Z - Υ * W)ᴴ + M)
      = α⁻¹ • (posDefSqrt M * (Zbreve - Υbreve * W) *
          ((Zbreve - Υbreve * W)ᴴ * posDefSqrt M) + posDefSqrt M * posDefSqrt M) := by
          rw [hZ0, Matrix.conjTranspose_mul, (isHermitian_posDefSqrt hM.posSemidef).eq,
            posDefSqrt_mul_self hM.posSemidef]
    _ = α⁻¹ • (posDefSqrt M * ((Zbreve - Υbreve * W) * (Zbreve - Υbreve * W)ᴴ + 1) *
          posDefSqrt M) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = posDefSqrt M * (α⁻¹ • ((Zbreve - Υbreve * W) * (Zbreve - Υbreve * W)ᴴ + 1)) *
          posDefSqrt M := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Determinant factorization for the $H_0$ marginal posterior (Eq. (23)):
$$\det\!\left[(\mathbf{Z} - \mathbf{\Upsilon}\mathbf{W})(\mathbf{Z} - \mathbf{\Upsilon}
\mathbf{W})^H + \mathbf{S} + \eta\mathbf{\Sigma}\right] =
\det(\mathbf{S} + \eta\mathbf{\Sigma}) \cdot \det\!\left[\mathbf{I}_K +
(\breve{\mathbf{Z}} - \breve{\mathbf{\Upsilon}}\mathbf{W})^H
(\breve{\mathbf{Z}} - \breve{\mathbf{\Upsilon}}\mathbf{W})\right].$$ -/
theorem det_marginal_h0_eq {N K q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ)
    (W : Matrix (Fin q) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Zbreve := posDefInvSqrt M * Z
    let Υbreve := posDefInvSqrt M * Υ
    ((Z - Υ * W) * (Z - Υ * W)ᴴ + M).det =
      M.det * (1 + (Zbreve - Υbreve * W)ᴴ * (Zbreve - Υbreve * W)).det := by
  intro M Zbreve Υbreve
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hcomm : ((Z - Υ * W) * (Z - Υ * W)ᴴ + M).det =
      (M + (Z - Υ * W) * (Z - Υ * W)ᴴ).det := by rw [add_comm]
  rw [hcomm, Matrix.det_add_mul (Z - Υ * W) (Z - Υ * W)ᴴ hM_unit]
  congr 3
  have hZ0 : posDefInvSqrt M * (Z - Υ * W) = Zbreve - Υbreve * W := by
    dsimp only [Zbreve, Υbreve]
    rw [Matrix.mul_sub, Matrix.mul_assoc]
  calc (Z - Υ * W)ᴴ * M⁻¹ * (Z - Υ * W)
      = (posDefInvSqrt M * (Z - Υ * W))ᴴ * (posDefInvSqrt M * (Z - Υ * W)) :=
        (conjTranspose_posDefInvSqrt_mul hM (Z - Υ * W) (Z - Υ * W)).symm
    _ = (Zbreve - Υbreve * W)ᴴ * (Zbreve - Υbreve * W) := by rw [hZ0]

/-- MAP estimator of the interference coordinate matrix $\mathbf{W}$ under $H_0$ (Eq. (24)):
$$\hat{\mathbf{W}}_{\text{MAP}} = (\breve{\mathbf{\Upsilon}}^H \breve{\mathbf{\Upsilon}})^{-1}
\breve{\mathbf{\Upsilon}}^H \breve{\mathbf{Z}}.$$ -/
noncomputable def interferenceMap {N K q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin q) (Fin K) ℂ :=
  let M := priorScaleMat S scaleMat η
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  (Υbreveᴴ * Υbreve)⁻¹ * Υbreveᴴ * Zbreve

/-- Quadratic objective factorization proving $\hat{\mathbf{W}}_{\text{MAP}}$ minimizes
$\mathbf{I}_K + (\breve{\mathbf{Z}} - \breve{\mathbf{\Upsilon}}\mathbf{W})^H
(\breve{\mathbf{Z}} - \breve{\mathbf{\Upsilon}}\mathbf{W})$ in the Loewner order (Eq. (24)). -/
theorem interferenceMap_optimality {N K q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η)
    {Υ : Matrix (Fin N) (Fin q) ℂ} (hΥ : Function.Injective Υ.mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) (W : Matrix (Fin q) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Υbreve := posDefInvSqrt M * Υ
    let Zbreve := posDefInvSqrt M * Z
    let What := interferenceMap S scaleMat η Υ Z
    (Zbreve - Υbreve * W)ᴴ * (Zbreve - Υbreve * W) =
      Zbreveᴴ * orthoProjPerp Υbreve * Zbreve +
        (W - What)ᴴ * (Υbreveᴴ * Υbreve) * (W - What) := by
  intro M Υbreve Zbreve What
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hΥbreve : Function.Injective Υbreve.mulVec := injective_posDefInvSqrt_mul hM hΥ
  exact conjTranspose_mul_sub_mul_self_eq hΥbreve Zbreve W

/-- MAP estimator of the noise covariance matrix $\mathbf{R}$ under $H_0$ (Eq. (25)):
$$\hat{\mathbf{R}}_0 = (\mathbf{S} + \eta\mathbf{\Sigma})^{1/2}
\frac{\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{Z}}\breve{\mathbf{Z}}^H
\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot} + \mathbf{I}_N}{\eta + N + L + K}
(\mathbf{S} + \eta\mathbf{\Sigma})^{1/2}.$$ -/
noncomputable def covMapH0 {N K q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ) (L : ℕ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let M := priorScaleMat S scaleMat η
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
  posDefSqrt M *
    (α⁻¹ • (orthoProjPerp Υbreve * Zbreve * Zbreveᴴ * orthoProjPerp Υbreve + 1)) *
    posDefSqrt M

/-- Evaluating $\hat{\mathbf{R}}_0(\mathbf{W})$ at $\hat{\mathbf{W}}_{\text{MAP}}$ yields
$\hat{\mathbf{R}}_0$ (Eq. (25)). -/
theorem covMapGivenW_at_map_eq_covMapH0 {N K q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    covMapGivenW S scaleMat η L Υ Z (interferenceMap S scaleMat η Υ Z) =
      covMapH0 S scaleMat η L Υ Z := by
  let M := priorScaleMat S scaleMat η
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  have hres : Zbreve - Υbreve * interferenceMap S scaleMat η Υ Z =
      orthoProjPerp Υbreve * Zbreve := by
    dsimp only [interferenceMap]
    rw [orthoProjPerp_def, orthoProj_def]
    dsimp only [M, Υbreve, Zbreve]
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hresH : (Zbreve - Υbreve * interferenceMap S scaleMat η Υ Z)ᴴ =
      Zbreveᴴ * orthoProjPerp Υbreve := by
    rw [hres, Matrix.conjTranspose_mul, (isHermitian_orthoProjPerp Υbreve).eq]
  rw [covMapGivenW_eq_whitened hS hScale hη]
  dsimp only [covMapH0]
  change posDefSqrt M * (_ • ((Zbreve - Υbreve * interferenceMap S scaleMat η Υ Z) *
      (Zbreve - Υbreve * interferenceMap S scaleMat η Υ Z)ᴴ + 1)) * posDefSqrt M = _
  rw [hresH, hres]
  dsimp only [M, Υbreve, Zbreve]
  simp only [Matrix.mul_assoc]

/-- $\hat{\mathbf{R}}_0$ is positive definite whenever $\mathbf{S} \succeq 0$,
$\mathbf{\Sigma} \succ 0$, and $\eta > 0$. -/
theorem covMapH0_posDef {N K q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    (covMapH0 S scaleMat η L Υ Z).PosDef := by
  have hM : (priorScaleMat S scaleMat η).PosDef := priorScaleMat_posDef hS hScale hη
  let M := priorScaleMat S scaleMat η
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let U := orthoProjPerp Υbreve * Zbreve
  have hα : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hαC : (0 : ℂ) < ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)⁻¹ := by
    have h1 : (0 : ℂ) < ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ) := by
      rw [RCLike.pos_iff]; exact ⟨by simpa using hα, by simp⟩
    exact inv_pos.mpr h1
  have hmid :
      (((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)⁻¹ • (U * Uᴴ + 1)).PosDef := by
    have h1 : (1 + U * Uᴴ).PosDef :=
      Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose U)
    rw [add_comm] at h1
    exact h1.smul hαC
  have hsqrt_inj : Function.Injective (posDefSqrt M).mulVec := by
    intro u v huv
    have h1 := congrArg (posDefInvSqrt M *ᵥ ·) huv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, posDefInvSqrt_mul_posDefSqrt hM] at h1
    simpa only [Matrix.one_mulVec] using h1
  have heq : covMapH0 S scaleMat η L Υ Z =
      (posDefSqrt M)ᴴ * (((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)⁻¹ • (U * Uᴴ + 1)) *
        posDefSqrt M := by
    have hUUH : U * Uᴴ = orthoProjPerp Υbreve * Zbreve * Zbreveᴴ * orthoProjPerp Υbreve := by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul, (isHermitian_orthoProjPerp Υbreve).eq]
      simp only [Matrix.mul_assoc]
    rw [hUUH, (isHermitian_posDefSqrt hM.posSemidef).eq]
    dsimp only [covMapH0, M, Υbreve, Zbreve]
  rw [heq]
  exact hmid.conjTranspose_mul_mul_same hsqrt_inj

/-- **Sherman–Morrison–Woodbury inverse of $\hat{\mathbf{R}}_0$** (Eq. (26)):
$$\hat{\mathbf{R}}_0^{-1} = \alpha (\mathbf{S} + \eta\mathbf{\Sigma})^{-1/2}
\left[\mathbf{I}_N - \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{Z}}
(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{Z}})^{-1} \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\right] (\mathbf{S} + \eta\mathbf{\Sigma})^{-1/2}$$
where $\alpha = \eta + N + L + K$. -/
theorem covMapH0_inv_eq {N K q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Υ : Matrix (Fin N) (Fin q) ℂ} (hΥ : Function.Injective Υ.mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Υbreve := posDefInvSqrt M * Υ
    let Zbreve := posDefInvSqrt M * Z
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    (covMapH0 S scaleMat η L Υ Z)⁻¹ =
      α • (posDefInvSqrt M *
        (1 - orthoProjPerp Υbreve * Zbreve *
          (1 + Zbreveᴴ * orthoProjPerp Υbreve * Zbreve)⁻¹ *
          Zbreveᴴ * orthoProjPerp Υbreve) *
        posDefInvSqrt M) := by
  intro M Υbreve Zbreve α
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hΥbreve : Function.Injective Υbreve.mulVec := injective_posDefInvSqrt_mul hM hΥ
  let U := orthoProjPerp Υbreve * Zbreve
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    exact Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hwood : (1 + U * Uᴴ)⁻¹ = 1 - U * (1 + Uᴴ * U)⁻¹ * Uᴴ := by
    have hw := Matrix.PosDef.woodbury_inv_add_div_smul_self_mul_conjTranspose
      (Matrix.PosDef.one (n := Fin N) (R := ℂ)) zero_lt_one zero_le_one U
    simpa [inv_one] using hw
  have hmid_inv : (α⁻¹ • (U * Uᴴ + 1))⁻¹ = α • (1 - U * (1 + Uᴴ * U)⁻¹ * Uᴴ) := by
    rw [add_comm (U * Uᴴ) 1, matrix_inv_smul _ (inv_ne_zero hα_ne), inv_inv, hwood]
  have hprod : covMapH0 S scaleMat η L Υ Z =
      (posDefSqrt M * (α⁻¹ • (U * Uᴴ + 1))) * posDefSqrt M := by
    have hUUH : U * Uᴴ = orthoProjPerp Υbreve * Zbreve * Zbreveᴴ * orthoProjPerp Υbreve := by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul, (isHermitian_orthoProjPerp Υbreve).eq]
      simp only [Matrix.mul_assoc]
    rw [hUUH]
    dsimp only [covMapH0, M, Υbreve, Zbreve, α]
  rw [hprod, Matrix.mul_inv_rev, Matrix.mul_inv_rev (posDefSqrt M) (α⁻¹ • (U * Uᴴ + 1)),
    hmid_inv, ← posDefInvSqrt_def, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]
  refine congrArg (fun X ↦ α • (posDefInvSqrt M * (X * posDefInvSqrt M))) ?_
  have hUU : Uᴴ * U = Zbreveᴴ * orthoProjPerp Υbreve * Zbreve := by
    dsimp only [U]
    calc (orthoProjPerp Υbreve * Zbreve)ᴴ * (orthoProjPerp Υbreve * Zbreve)
        = Zbreveᴴ * ((orthoProjPerp Υbreve)ᴴ * orthoProjPerp Υbreve) * Zbreve := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Zbreveᴴ * orthoProjPerp Υbreve * Zbreve := by
          rw [(isHermitian_orthoProjPerp Υbreve).eq, orthoProjPerp_mul_self hΥbreve]
  have hUH : Uᴴ = Zbreveᴴ * orthoProjPerp Υbreve := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, (isHermitian_orthoProjPerp Υbreve).eq]
  rw [hUU, hUH]
  dsimp only [U]
  simp only [Matrix.mul_assoc]

/-- Key interference-subspace identity (Eq. (27)):
$$\hat{\mathbf{R}}_0^{-1}\mathbf{\Upsilon} = \alpha (\mathbf{S} + \eta\mathbf{\Sigma})^{-1}
\mathbf{\Upsilon}.$$ -/
theorem covMapH0_inv_mul_interference {N K q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Υ : Matrix (Fin N) (Fin q) ℂ} (hΥ : Function.Injective Υ.mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    (covMapH0 S scaleMat η L Υ Z)⁻¹ * Υ = α • (M⁻¹ * Υ) := by
  intro M α
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hΥbreve : Function.Injective (posDefInvSqrt M * Υ).mulVec :=
    injective_posDefInvSqrt_mul hM hΥ
  rw [covMapH0_inv_eq hS hScale hη L hΥ Z, Matrix.smul_mul]
  congr 1
  set Υbreve := posDefInvSqrt M * Υ
  set Zbreve := posDefInvSqrt M * Z
  set C := 1 - orthoProjPerp Υbreve * Zbreve *
    (1 + Zbreveᴴ * orthoProjPerp Υbreve * Zbreve)⁻¹ * Zbreveᴴ * orthoProjPerp Υbreve
  have hC_Υbreve : C * Υbreve = Υbreve := by
    dsimp only [C]
    rw [Matrix.sub_mul, Matrix.one_mul]
    have h0 : orthoProjPerp Υbreve * Zbreve *
        (1 + Zbreveᴴ * orthoProjPerp Υbreve * Zbreve)⁻¹ *
        Zbreveᴴ * orthoProjPerp Υbreve * Υbreve = 0 := by
      calc _ = orthoProjPerp Υbreve * Zbreve *
              (1 + Zbreveᴴ * orthoProjPerp Υbreve * Zbreve)⁻¹ *
              Zbreveᴴ * (orthoProjPerp Υbreve * Υbreve) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [orthoProjPerp_mul_self_left hΥbreve, Matrix.mul_zero]
    rw [h0, sub_zero]
  calc posDefInvSqrt M * C * posDefInvSqrt M * Υ
      = posDefInvSqrt M * (C * Υbreve) := by dsimp only [Υbreve]; simp only [Matrix.mul_assoc]
    _ = (posDefInvSqrt M * posDefInvSqrt M) * Υ := by
        rw [hC_Υbreve]; dsimp only [Υbreve]; simp only [Matrix.mul_assoc]
    _ = M⁻¹ * Υ := by rw [posDefInvSqrt_mul_self hM]

/-- Simplified matrix $\mathbf{\Delta}(\hat{\mathbf{R}}_0)$ (Eq. (28)):
$$\mathbf{\Delta}(\hat{\mathbf{R}}_0) = \alpha \breve{\mathbf{\Phi}}^H
\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{Z}}
(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{Z}})^{-1}.$$ -/
theorem deltaMat_covMapH0 {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Υ : Matrix (Fin N) (Fin q) ℂ} (hΥ : Function.Injective Υ.mulVec)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Φbreve := posDefInvSqrt M * Φ
    let Υbreve := posDefInvSqrt M * Υ
    let Zbreve := posDefInvSqrt M * Z
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    deltaMat (covMapH0 S scaleMat η L Υ Z) Φ Υ Z =
      α • (Φbreveᴴ * orthoProjPerp Υbreve * Zbreve *
        (1 + Zbreveᴴ * orthoProjPerp Υbreve * Zbreve)⁻¹) := by
  intro M Φbreve Υbreve Zbreve α
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hΥbreve : Function.Injective Υbreve.mulVec := injective_posDefInvSqrt_mul hM hΥ
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hα_ne : α ≠ 0 := by
    dsimp only [α]; exact Complex.ofReal_ne_zero.mpr hα_pos.ne'
  set R0 := covMapH0 S scaleMat η L Υ Z
  have hR0_inv := covMapH0_inv_eq hS hScale hη L hΥ Z
  have hR0_Υ := covMapH0_inv_mul_interference hS hScale hη L hΥ Z
  have hΥ_R0_Υ : Υᴴ * R0⁻¹ * Υ = α • (Υbreveᴴ * Υbreve) := by
    calc Υᴴ * R0⁻¹ * Υ = Υᴴ * (R0⁻¹ * Υ) := Matrix.mul_assoc _ _ _
      _ = Υᴴ * (α • (M⁻¹ * Υ)) := by rw [hR0_Υ]
      _ = α • (Υᴴ * M⁻¹ * Υ) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = α • (Υbreveᴴ * Υbreve) := by rw [conjTranspose_posDefInvSqrt_mul hM Υ Υ]
  have hΥ_R0_Z : Υᴴ * R0⁻¹ * Z = α • (Υbreveᴴ * Zbreve) := by
    calc Υᴴ * R0⁻¹ * Z = (Υᴴ * R0⁻¹) * Z := rfl
      _ = (R0⁻¹ * Υ)ᴴ * Z := by
          have hR0 : R0.PosDef := covMapH0_posDef hS hScale hη L Υ Z
          rw [Matrix.conjTranspose_mul, hR0.inv.isHermitian.eq]
      _ = (α • (M⁻¹ * Υ))ᴴ * Z := by rw [hR0_Υ]
      _ = star α • (Υᴴ * M⁻¹ * Z) := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM.inv.isHermitian.eq,
            Matrix.smul_mul, Matrix.mul_assoc]
      _ = α • (Υbreveᴴ * Zbreve) := by
          have hstar : star α = α := by dsimp only [α]; simp
          rw [hstar, conjTranspose_posDefInvSqrt_mul hM Υ Z]
  have hproj_term : Z - Υ * (Υᴴ * R0⁻¹ * Υ)⁻¹ * Υᴴ * R0⁻¹ * Z =
      posDefSqrt M * (orthoProjPerp Υbreve * Zbreve) := by
    rw [hΥ_R0_Υ, matrix_inv_smul α hα_ne]
    have hassoc1 : Υ * (α⁻¹ • (Υbreveᴴ * Υbreve)⁻¹) * Υᴴ * R0⁻¹ * Z =
        Υ * (α⁻¹ • (Υbreveᴴ * Υbreve)⁻¹) * (Υᴴ * R0⁻¹ * Z) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc1, hΥ_R0_Z, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hα_ne, one_smul]
    have hZ : Z = posDefSqrt M * Zbreve := by
      dsimp only [Zbreve]; rw [← Matrix.mul_assoc, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mul]
    have hΥeq : Υ = posDefSqrt M * Υbreve := by
      dsimp only [Υbreve]; rw [← Matrix.mul_assoc, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mul]
    calc Z - Υ * (Υbreveᴴ * Υbreve)⁻¹ * (Υbreveᴴ * Zbreve)
        = posDefSqrt M * (Zbreve - Υbreve * (Υbreveᴴ * Υbreve)⁻¹ * Υbreveᴴ * Zbreve) := by
          nth_rw 1 [hZ]
          nth_rw 1 [hΥeq]
          rw [Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
      _ = posDefSqrt M * (orthoProjPerp Υbreve * Zbreve) := by
          rw [orthoProjPerp_def, orthoProj_def, Matrix.sub_mul, Matrix.one_mul]
  dsimp only [deltaMat]
  rw [hproj_term, hR0_inv, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  set Q := orthoProjPerp Υbreve
  set B := Zbreveᴴ * Q * Zbreve
  set Kmat := (1 + B)⁻¹
  have hΦ_mul : Φᴴ * posDefInvSqrt M = Φbreveᴴ := by
    dsimp only [Φbreve]
    rw [Matrix.conjTranspose_mul, (isHermitian_posDefInvSqrt hM).eq]
  have hcancel : Φᴴ * (posDefInvSqrt M * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) *
      posDefInvSqrt M) * (posDefSqrt M * (Q * Zbreve)) =
      Φbreveᴴ * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) * (Q * Zbreve) := by
    calc _ = (Φᴴ * posDefInvSqrt M) * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) *
              ((posDefInvSqrt M * posDefSqrt M) * (Q * Zbreve)) := by
            simp only [Matrix.mul_assoc]
      _ = Φbreveᴴ * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) * (Q * Zbreve) := by
            rw [hΦ_mul, posDefInvSqrt_mul_posDefSqrt hM, Matrix.one_mul]
  rw [hcancel]
  have hQsq : Q * (Q * Zbreve) = Q * Zbreve := by
    rw [← Matrix.mul_assoc, orthoProjPerp_mul_self hΥbreve]
  have hK_id : Kmat = 1 - Kmat * B := by
    have hB_pos : (1 + B).PosDef := by
      have hpsd : B.PosSemidef := by
        dsimp only [B]
        exact (posSemidef_orthoProjPerp hΥbreve).conjTranspose_mul_mul_same Zbreve
      exact Matrix.PosDef.one.add_posSemidef hpsd
    have hunit : IsUnit (1 + B).det := (Matrix.isUnit_iff_isUnit_det _).mp hB_pos.isUnit
    have hmul : Kmat * (1 + B) = 1 := Matrix.nonsing_inv_mul _ hunit
    rw [Matrix.mul_add, Matrix.mul_one] at hmul
    exact eq_sub_of_add_eq hmul
  calc Φbreveᴴ * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) * (Q * Zbreve)
      = Φbreveᴴ * Q * Zbreve - Φbreveᴴ * Q * Zbreve * Kmat * B := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        dsimp only [B]
        simp only [Matrix.mul_assoc, hQsq]
    _ = Φbreveᴴ * Q * Zbreve * (1 - Kmat * B) := by
        rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Φbreveᴴ * Q * Zbreve * Kmat := by rw [← hK_id]

/-- Simplified matrix $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$ before Woodbury expansion
(Eq. (29), with corrected prefactor $\alpha^{-1}$):
$$\mathbf{\Lambda}(\hat{\mathbf{R}}_0) = \alpha^{-1} \left[\breve{\mathbf{\Phi}}^H
\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}} -
\breve{\mathbf{\Phi}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{Z}}
(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{Z}})^{-1}\breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{\Phi}}\right]^{-1}.$$ -/
theorem lambdaMat_covMapH0 {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Υ : Matrix (Fin N) (Fin q) ℂ} (hΥ : Function.Injective Υ.mulVec)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Φbreve := posDefInvSqrt M * Φ
    let Υbreve := posDefInvSqrt M * Υ
    let Zbreve := posDefInvSqrt M * Z
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    lambdaMat (covMapH0 S scaleMat η L Υ Z) Φ Υ =
      α⁻¹ • (Φbreveᴴ * orthoProjPerp Υbreve * Φbreve -
        Φbreveᴴ * orthoProjPerp Υbreve * Zbreve *
          (1 + Zbreveᴴ * orthoProjPerp Υbreve * Zbreve)⁻¹ *
          Zbreveᴴ * orthoProjPerp Υbreve * Φbreve)⁻¹ := by
  intro M Φbreve Υbreve Zbreve α
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hα_ne : α ≠ 0 := by
    dsimp only [α]; exact Complex.ofReal_ne_zero.mpr hα_pos.ne'
  set R0 := covMapH0 S scaleMat η L Υ Z
  have hR0_inv := covMapH0_inv_eq hS hScale hη L hΥ Z
  have hR0_Υ := covMapH0_inv_mul_interference hS hScale hη L hΥ Z
  set Q := orthoProjPerp Υbreve
  set B := Zbreveᴴ * Q * Zbreve
  set Kmat := (1 + B)⁻¹
  have hΦ_mul : Φᴴ * posDefInvSqrt M = Φbreveᴴ := by
    dsimp only [Φbreve]
    rw [Matrix.conjTranspose_mul, (isHermitian_posDefInvSqrt hM).eq]
  have hΦ_R0_Φ : Φᴴ * R0⁻¹ * Φ =
      α • (Φbreveᴴ * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) * Φbreve) := by
    rw [hR0_inv, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc Φᴴ * (posDefInvSqrt M * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) * posDefInvSqrt M) * Φ
        = (Φᴴ * posDefInvSqrt M) * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) *
            (posDefInvSqrt M * Φ) := by simp only [Matrix.mul_assoc]
      _ = Φbreveᴴ * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) * Φbreve := by rw [hΦ_mul]
  have hΥ_R0_Υ : Υᴴ * R0⁻¹ * Υ = α • (Υbreveᴴ * Υbreve) := by
    calc Υᴴ * R0⁻¹ * Υ = Υᴴ * (R0⁻¹ * Υ) := Matrix.mul_assoc _ _ _
      _ = Υᴴ * (α • (M⁻¹ * Υ)) := by rw [hR0_Υ]
      _ = α • (Υᴴ * M⁻¹ * Υ) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = α • (Υbreveᴴ * Υbreve) := by rw [conjTranspose_posDefInvSqrt_mul hM Υ Υ]
  have hΦ_R0_Υ : Φᴴ * R0⁻¹ * Υ = α • (Φbreveᴴ * Υbreve) := by
    calc Φᴴ * R0⁻¹ * Υ = Φᴴ * (R0⁻¹ * Υ) := Matrix.mul_assoc _ _ _
      _ = Φᴴ * (α • (M⁻¹ * Υ)) := by rw [hR0_Υ]
      _ = α • (Φᴴ * M⁻¹ * Υ) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = α • (Φbreveᴴ * Υbreve) := by rw [conjTranspose_posDefInvSqrt_mul hM Φ Υ]
  have hΥ_R0_Φ : Υᴴ * R0⁻¹ * Φ = α • (Υbreveᴴ * Φbreve) := by
    calc Υᴴ * R0⁻¹ * Φ = (Υᴴ * R0⁻¹) * Φ := rfl
      _ = (R0⁻¹ * Υ)ᴴ * Φ := by
          have hR0 : R0.PosDef := covMapH0_posDef hS hScale hη L Υ Z
          rw [Matrix.conjTranspose_mul, hR0.inv.isHermitian.eq]
      _ = (α • (M⁻¹ * Υ))ᴴ * Φ := by rw [hR0_Υ]
      _ = α • (Υbreveᴴ * Φbreve) := by
          have hstar : star α = α := by dsimp only [α]; simp
          rw [Matrix.conjTranspose_smul, hstar, Matrix.conjTranspose_mul, hM.inv.isHermitian.eq,
            Matrix.smul_mul]
          congr 1
          calc Υᴴ * M⁻¹ * Φ = (posDefInvSqrt M * Υ)ᴴ * (posDefInvSqrt M * Φ) :=
                (conjTranspose_posDefInvSqrt_mul hM Υ Φ).symm
            _ = Υbreveᴴ * Φbreve := rfl
  have hsub : Φᴴ * R0⁻¹ * Φ - Φᴴ * R0⁻¹ * Υ * (Υᴴ * R0⁻¹ * Υ)⁻¹ * Υᴴ * R0⁻¹ * Φ =
      α • (Φbreveᴴ * Q * Φbreve - Φbreveᴴ * Q * Zbreve * Kmat * Zbreveᴴ * Q * Φbreve) := by
    rw [hΦ_R0_Φ, hΦ_R0_Υ, hΥ_R0_Υ, matrix_inv_smul α hα_ne]
    have hassoc : (α • (Φbreveᴴ * Υbreve)) * (α⁻¹ • (Υbreveᴴ * Υbreve)⁻¹) * Υᴴ * R0⁻¹ * Φ =
        (α • (Φbreveᴴ * Υbreve)) * (α⁻¹ • (Υbreveᴴ * Υbreve)⁻¹) * (Υᴴ * R0⁻¹ * Φ) := by
      simp only [Matrix.mul_assoc]
    have hprod_α : (α • (Φbreveᴴ * Υbreve)) * (α⁻¹ • (Υbreveᴴ * Υbreve)⁻¹) *
        (α • (Υbreveᴴ * Φbreve)) =
        α • (Φbreveᴴ * Υbreve * (Υbreveᴴ * Υbreve)⁻¹ * Υbreveᴴ * Φbreve) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, hΥ_R0_Φ, hprod_α, ← smul_sub]
    congr 1
    have hQsub : Φbreveᴴ * (1 - Q * Zbreve * Kmat * Zbreveᴴ * Q) * Φbreve -
        Φbreveᴴ * Υbreve * (Υbreveᴴ * Υbreve)⁻¹ * Υbreveᴴ * Φbreve =
        Φbreveᴴ * (1 - Υbreve * (Υbreveᴴ * Υbreve)⁻¹ * Υbreveᴴ) * Φbreve -
        Φbreveᴴ * Q * Zbreve * Kmat * Zbreveᴴ * Q * Φbreve := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      abel_nf
    rw [hQsub]
    rfl
  dsimp only [lambdaMat]
  rw [hsub, matrix_inv_smul α hα_ne]

/-- **Woodbury expansion of $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$**
(Eq. (29x), with corrected prefactor $\alpha^{-1}$):
$$\mathbf{\Lambda}(\hat{\mathbf{R}}_0) = \alpha^{-1} \left\{
(\breve{\mathbf{\Phi}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}})^{-1}
+ (\breve{\mathbf{\Phi}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}})^{-1}
\breve{\mathbf{\Phi}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{Z}}
(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{Z}} - \breve{\mathbf{Z}}^H
\mathbf{P}_{\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}}}
\breve{\mathbf{Z}})^{-1}
\breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}}
(\breve{\mathbf{\Phi}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}})^{-1}
\right\}.$$ -/
theorem lambdaMat_covMapH0_woodbury {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Φbreve := posDefInvSqrt M * Φ
    let Υbreve := posDefInvSqrt M * Υ
    let Zbreve := posDefInvSqrt M * Z
    let Q := orthoProjPerp Υbreve
    let G := Φbreveᴴ * Q * Φbreve
    let PΦ := orthoProj (Q * Φbreve)
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    lambdaMat (covMapH0 S scaleMat η L Υ Z) Φ Υ =
      α⁻¹ • (G⁻¹ + G⁻¹ * Φbreveᴴ * Q * Zbreve *
        (1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve)⁻¹ *
        Zbreveᴴ * Q * Φbreve * G⁻¹) := by
  intro M Φbreve Υbreve Zbreve Q G PΦ α
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols hM hB
  have hΥ := injective_right_fromCols hB
  have hΥbreve := injective_posDefInvSqrt_mul hM hΥ
  have hG_pos : G.PosDef := (orthoProjPerp_fromCols_eq_sub hBbreve).1
  rw [lambdaMat_covMapH0 hS hScale hη L hΥ Φ Z]
  congr 1
  let U := Φbreveᴴ * Q * Zbreve
  let C1 := (1 + Zbreveᴴ * Q * Zbreve)⁻¹
  have hC1_pos : C1.PosDef := by
    have hpsd : (Zbreveᴴ * Q * Zbreve).PosSemidef :=
      (posSemidef_orthoProjPerp hΥbreve).conjTranspose_mul_mul_same Zbreve
    exact (Matrix.PosDef.one.add_posSemidef hpsd).inv
  have hUH : Uᴴ = Zbreveᴴ * Q * Φbreve := by
    calc (Φbreveᴴ * Q * Zbreve)ᴴ
        = Zbreveᴴ * (Φbreveᴴ * Q)ᴴ := Matrix.conjTranspose_mul _ _
      _ = Zbreveᴴ * (Qᴴ * Φbreveᴴᴴ) := by congr 1; exact Matrix.conjTranspose_mul _ _
      _ = Zbreveᴴ * Q * Φbreve := by
          rw [(isHermitian_orthoProjPerp Υbreve).eq, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
  have hsub_eq : Φbreveᴴ * Q * Φbreve -
      Φbreveᴴ * Q * Zbreve * (1 + Zbreveᴴ * Q * Zbreve)⁻¹ * Zbreveᴴ * Q * Φbreve =
      G - U * C1 * Uᴴ := by
    rw [hUH]
    dsimp only [G, U, C1]
    simp only [Matrix.mul_assoc]
  have hcap_eq : C1⁻¹ - Uᴴ * G⁻¹ * U = 1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve := by
    have hC1_inv : C1⁻¹ = 1 + Zbreveᴴ * Q * Zbreve := by
      have hpsd : (Zbreveᴴ * Q * Zbreve).PosSemidef :=
        (posSemidef_orthoProjPerp hΥbreve).conjTranspose_mul_mul_same Zbreve
      have hunit : IsUnit (1 + Zbreveᴴ * Q * Zbreve).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef hpsd).isUnit
      exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hunit)
    have hPΦ_eq : Zbreveᴴ * PΦ * Zbreve = Uᴴ * G⁻¹ * U := by
      have hQ_conj : (Q * Φbreve)ᴴ = Φbreveᴴ * Q := by
        rw [Matrix.conjTranspose_mul, (isHermitian_orthoProjPerp Υbreve).eq]
      have hG_eq : Φbreveᴴ * Q * (Q * Φbreve) = G := by
        calc Φbreveᴴ * Q * (Q * Φbreve)
            = Φbreveᴴ * (Q * Q) * Φbreve := by simp only [Matrix.mul_assoc]
          _ = G := by rw [orthoProjPerp_mul_self hΥbreve]
      rw [hUH]
      dsimp only [PΦ, U]
      rw [orthoProj_def, hQ_conj, hG_eq]
      simp only [Matrix.mul_assoc]
    rw [hC1_inv, hPΦ_eq]
  have hcap_pos : (C1⁻¹ - Uᴴ * G⁻¹ * U).PosDef := by
    rw [hcap_eq]
    have hproj_sub : Q - PΦ = orthoProjPerp (Matrix.fromCols Φbreve Υbreve) :=
      (orthoProjPerp_fromCols_eq_sub hBbreve).2.symm
    have hdiff : 1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve =
        1 + Zbreveᴴ * (Q - PΦ) * Zbreve := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hdiff, hproj_sub]
    exact Matrix.PosDef.one.add_posSemidef
      ((posSemidef_orthoProjPerp hBbreve).conjTranspose_mul_mul_same Zbreve)
  have hwood := Matrix.add_mul_mul_inv_eq_sub G (-U) C1 Uᴴ hG_pos.isUnit hC1_pos.isUnit
    (by
      have hc : C1⁻¹ + Uᴴ * G⁻¹ * (-U) = C1⁻¹ - Uᴴ * G⁻¹ * U := by
        rw [Matrix.mul_neg, ← sub_eq_add_neg]
      rw [hc]
      exact hcap_pos.isUnit)
  have hneg : G + (-U) * C1 * Uᴴ = G - U * C1 * Uᴴ := by
    rw [Matrix.neg_mul, Matrix.neg_mul, ← sub_eq_add_neg]
  have hc : C1⁻¹ + Uᴴ * G⁻¹ * (-U) = C1⁻¹ - Uᴴ * G⁻¹ * U := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg]
  rw [hsub_eq, ← hneg, hwood, hc, hcap_eq, hUH]
  dsimp only [U]
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]

/-! ### 4. The Bayesian Rao test statistic (`B-Rao-I`) -/

/-- **Bayesian Rao test statistic with interference rejection (`B-Rao-I`)** (Eq. (33)):
$$t_{\text{B-Rao-I}} = \mathrm{tr}\!\left[
\left(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{Z}}\right)^{-1}
\breve{\mathbf{Z}}^H \mathbf{P}_{\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{\Phi}}} \breve{\mathbf{Z}}
\left(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{B}}}^{\bot}
\breve{\mathbf{Z}}\right)^{-1}\right],$$
where $\breve{\mathbf{X}} = (\mathbf{S} + \eta\mathbf{\Sigma})^{-1/2}\mathbf{X}$ and
$\breve{\mathbf{B}} = [\breve{\mathbf{\Phi}}, \breve{\mathbf{\Upsilon}}]$. -/
noncomputable def bRaoI {N K p q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  let M := priorScaleMat S scaleMat η
  let Φbreve := posDefInvSqrt M * Φ
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let Q := orthoProjPerp Υbreve
  let PΦ := orthoProj (Q * Φbreve)
  let QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  ((1 + Zbreveᴴ * Q * Zbreve)⁻¹ * (Zbreveᴴ * PΦ * Zbreve) *
    (1 + Zbreveᴴ * QB * Zbreve)⁻¹).trace

/-- **Compact Woodbury form of `B-Rao-I` before partitioned projector substitution**
(Eq. (32)):
$$t_{\text{B-Rao-I}} = \mathrm{tr}\!\left[
\left(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{Z}}\right)^{-1}
\breve{\mathbf{Z}}^H \mathbf{P}_{\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{\Phi}}} \breve{\mathbf{Z}}
\left(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{Z}} - \breve{\mathbf{Z}}^H
\mathbf{P}_{\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}}}
\breve{\mathbf{Z}}\right)^{-1}\right].$$ -/
theorem bRaoI_eq_compact {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Φbreve := posDefInvSqrt M * Φ
    let Υbreve := posDefInvSqrt M * Υ
    let Zbreve := posDefInvSqrt M * Z
    let Q := orthoProjPerp Υbreve
    let PΦ := orthoProj (Q * Φbreve)
    bRaoI S scaleMat η Φ Υ Z =
      ((1 + Zbreveᴴ * Q * Zbreve)⁻¹ * (Zbreveᴴ * PΦ * Zbreve) *
        (1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve)⁻¹).trace := by
  intro M Φbreve Υbreve Zbreve Q PΦ
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols hM hB
  have hproj : orthoProjPerp (Matrix.fromCols Φbreve Υbreve) = Q - PΦ :=
    (orthoProjPerp_fromCols_eq_sub hBbreve).2
  dsimp only [bRaoI]
  rw [hproj, Matrix.mul_sub, Matrix.sub_mul]
  dsimp only [M, Φbreve, Υbreve, Zbreve, Q, PΦ]
  congr 2
  abel_nf

/-- **Derivation of `B-Rao-I` from $\mathrm{tr}(\mathbf{\Delta}(\hat{\mathbf{R}}_0)^H
\mathbf{\Lambda}(\hat{\mathbf{R}}_0)\mathbf{\Delta}(\hat{\mathbf{R}}_0))$** (Eqs. (30)–(33)):
$$\mathrm{tr}\!\left(\mathbf{\Delta}(\hat{\mathbf{R}}_0)^H
\mathbf{\Lambda}(\hat{\mathbf{R}}_0)\mathbf{\Delta}(\hat{\mathbf{R}}_0)\right) =
\alpha \, t_{\text{B-Rao-I}},$$
where $\alpha = \eta + N + L + K > 0$ (combining $\alpha$ from $\mathbf{\Delta}(\hat{\mathbf{R}}_0)$
and $\alpha^{-1}$ from $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$). -/
theorem trace_delta_lambda_covMapH0_eq {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    let R0 := covMapH0 S scaleMat η L Υ Z
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    ((deltaMat R0 Φ Υ Z)ᴴ * (lambdaMat R0 Φ Υ) * (deltaMat R0 Φ Υ Z)).trace =
      α * bRaoI S scaleMat η Φ Υ Z := by
  intro R0 α
  dsimp only [R0, α]
  have hM : (priorScaleMat S scaleMat η).PosDef := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols hM hB
  have hΥ := injective_right_fromCols hB
  have hΥbreve := injective_posDefInvSqrt_mul hM hΥ
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hα_ne : ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hΔ := deltaMat_covMapH0 hS hScale hη L hΥ Φ Z
  have hΛ := lambdaMat_covMapH0_woodbury hS hScale hη L hB Z
  dsimp only at hΔ hΛ
  rw [hΔ, hΛ]
  set M := priorScaleMat S scaleMat η
  set Φbreve := posDefInvSqrt M * Φ
  set Υbreve := posDefInvSqrt M * Υ
  set Zbreve := posDefInvSqrt M * Z
  set Q := orthoProjPerp Υbreve
  set G := Φbreveᴴ * Q * Φbreve
  set PΦ := orthoProj (Q * Φbreve)
  set QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  set C1 := (1 + Zbreveᴴ * Q * Zbreve)⁻¹
  set E := Zbreveᴴ * PΦ * Zbreve
  set D := 1 + Zbreveᴴ * Q * Zbreve - E
  set c : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
  have hC1_herm : C1.IsHermitian := by
    have hpsd : (Zbreveᴴ * Q * Zbreve).PosSemidef :=
      (posSemidef_orthoProjPerp hΥbreve).conjTranspose_mul_mul_same Zbreve
    exact (Matrix.PosDef.one.add_posSemidef hpsd).inv.isHermitian
  have hstar : star c = c := by dsimp only [c]; simp
  simp only [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
  congr 1
  have hΔH : (Φbreveᴴ * Q * Zbreve * C1)ᴴ = C1 * Zbreveᴴ * Q * Φbreve := by
    have hQH : Qᴴ = Q := isHermitian_orthoProjPerp Υbreve
    calc (Φbreveᴴ * Q * Zbreve * C1)ᴴ
        = C1ᴴ * (Φbreveᴴ * Q * Zbreve)ᴴ := Matrix.conjTranspose_mul _ _
      _ = C1ᴴ * (Zbreveᴴ * (Φbreveᴴ * Q)ᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = C1ᴴ * (Zbreveᴴ * (Qᴴ * Φbreveᴴᴴ)) := by congr 2; exact Matrix.conjTranspose_mul _ _
      _ = C1 * Zbreveᴴ * Q * Φbreve := by
          rw [hC1_herm.eq, hQH, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  have hPΦ_eq : Q * Φbreve * G⁻¹ * Φbreveᴴ * Q = PΦ := by
    have hQ_conj : (Q * Φbreve)ᴴ = Φbreveᴴ * Q := by
      rw [Matrix.conjTranspose_mul, (isHermitian_orthoProjPerp Υbreve).eq]
    have hG_eq : (Q * Φbreve)ᴴ * (Q * Φbreve) = G := by
      rw [hQ_conj]
      calc Φbreveᴴ * Q * (Q * Φbreve)
          = Φbreveᴴ * (Q * Q) * Φbreve := by simp only [Matrix.mul_assoc]
        _ = G := by rw [orthoProjPerp_mul_self hΥbreve]
    calc Q * Φbreve * G⁻¹ * Φbreveᴴ * Q
        = (Q * Φbreve) * ((Q * Φbreve)ᴴ * (Q * Φbreve))⁻¹ * (Q * Φbreve)ᴴ := by
          rw [hG_eq, hQ_conj]; simp only [Matrix.mul_assoc]
      _ = PΦ := rfl
  have hstep30 :
      (Φbreveᴴ * Q * Zbreve * C1)ᴴ *
        (G⁻¹ + G⁻¹ * Φbreveᴴ * Q * Zbreve * D⁻¹ * Zbreveᴴ * Q * Φbreve * G⁻¹) *
        (Φbreveᴴ * Q * Zbreve * C1) =
      C1 * (E + E * D⁻¹ * E) * C1 := by
    rw [hΔH]
    calc C1 * Zbreveᴴ * Q * Φbreve *
          (G⁻¹ + G⁻¹ * Φbreveᴴ * Q * Zbreve * D⁻¹ * Zbreveᴴ * Q * Φbreve * G⁻¹) *
          (Φbreveᴴ * Q * Zbreve * C1)
        = C1 * (Zbreveᴴ * (Q * Φbreve * G⁻¹ * Φbreveᴴ * Q) * Zbreve +
            (Zbreveᴴ * (Q * Φbreve * G⁻¹ * Φbreveᴴ * Q) * Zbreve) * D⁻¹ *
              (Zbreveᴴ * (Q * Φbreve * G⁻¹ * Φbreveᴴ * Q) * Zbreve)) * C1 := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = C1 * (E + E * D⁻¹ * E) * C1 := by rw [hPΦ_eq]
  have hD_pos : D.PosDef := by
    have hproj_sub : Q - PΦ = QB := (orthoProjPerp_fromCols_eq_sub hBbreve).2.symm
    have hdiff : D = 1 + Zbreveᴴ * (Q - PΦ) * Zbreve := by
      dsimp only [D, E]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hdiff, hproj_sub]
    exact Matrix.PosDef.one.add_posSemidef
      ((posSemidef_orthoProjPerp hBbreve).conjTranspose_mul_mul_same Zbreve)
  have hstep31 : E + E * D⁻¹ * E = E * (D⁻¹ * (1 + Zbreveᴴ * Q * Zbreve)) := by
    have hD_unit : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hD_pos.isUnit
    have h1 : (1 : Matrix (Fin K) (Fin K) ℂ) + D⁻¹ * E =
        D⁻¹ * (1 + Zbreveᴴ * Q * Zbreve) := by
      calc (1 : Matrix (Fin K) (Fin K) ℂ) + D⁻¹ * E
          = D⁻¹ * D + D⁻¹ * E := by rw [Matrix.nonsing_inv_mul _ hD_unit]
        _ = D⁻¹ * (D + E) := (Matrix.mul_add D⁻¹ D E).symm
        _ = D⁻¹ * (1 + Zbreveᴴ * Q * Zbreve) := by dsimp only [D]; rw [sub_add_cancel]
    calc E + E * D⁻¹ * E = E * (1 + D⁻¹ * E) := by
          rw [Matrix.mul_add, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = E * (D⁻¹ * (1 + Zbreveᴴ * Q * Zbreve)) := by rw [h1]
  have hC1_cancel : (1 + Zbreveᴴ * Q * Zbreve) * C1 = 1 := by
    have hpsd : (Zbreveᴴ * Q * Zbreve).PosSemidef :=
      (posSemidef_orthoProjPerp hΥbreve).conjTranspose_mul_mul_same Zbreve
    have hunit : IsUnit (1 + Zbreveᴴ * Q * Zbreve).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef hpsd).isUnit
    exact Matrix.mul_nonsing_inv _ hunit
  have hD_eq_QB : D = 1 + Zbreveᴴ * QB * Zbreve := by
    have hproj_sub : Q - PΦ = QB := (orthoProjPerp_fromCols_eq_sub hBbreve).2.symm
    dsimp only [D, E]
    rw [← hproj_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hstep30, hstep31]
  calc (C1 * (E * (D⁻¹ * (1 + Zbreveᴴ * Q * Zbreve))) * C1).trace
      = (C1 * E * D⁻¹ * ((1 + Zbreveᴴ * Q * Zbreve) * C1)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (C1 * E * D⁻¹).trace := by rw [hC1_cancel, Matrix.mul_one]
    _ = bRaoI S scaleMat η Φ Υ Z := by dsimp only [bRaoI]; rw [hD_eq_QB]

/-- Real nonnegativity of `bRaoI` (Eq. (33)): its imaginary part vanishes and its real part is
nonnegative whenever $\mathbf{S} \succeq 0$, $\mathbf{\Sigma} \succ 0$, $\eta > 0$, and
$[\mathbf{\Phi}, \mathbf{\Upsilon}]$ has full column rank. -/
theorem bRaoI_im_eq_zero_and_re_nonneg {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    (bRaoI S scaleMat η Φ Υ Z).im = 0 ∧ 0 ≤ (bRaoI S scaleMat η Φ Υ Z).re := by
  have hM : (priorScaleMat S scaleMat η).PosDef := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols hM hB
  have hΥ := injective_right_fromCols hB
  have hΥbreve := injective_posDefInvSqrt_mul hM hΥ
  let M := priorScaleMat S scaleMat η
  let Φbreve := posDefInvSqrt M * Φ
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let Q := orthoProjPerp Υbreve
  let G := Φbreveᴴ * Q * Φbreve
  let PΦ := orthoProj (Q * Φbreve)
  let QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  have hG_pos : G.PosDef := (orthoProjPerp_fromCols_eq_sub hBbreve).1
  have hD_pos : (1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve).PosDef := by
    have hproj_sub : Q - PΦ = QB := (orthoProjPerp_fromCols_eq_sub hBbreve).2.symm
    have hdiff : 1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve =
        1 + Zbreveᴴ * (Q - PΦ) * Zbreve := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hdiff, hproj_sub]
    exact Matrix.PosDef.one.add_posSemidef
      ((posSemidef_orthoProjPerp hBbreve).conjTranspose_mul_mul_same Zbreve)
  let α : ℂ := ((η + (N : ℝ) + (0 : ℕ) + (K : ℝ) : ℝ) : ℂ)
  have hα_pos : 0 < η + (N : ℝ) + (0 : ℕ) + (K : ℝ) := by positivity
  have hαC_inv : (0 : ℂ) < α⁻¹ := by
    have h1 : (0 : ℂ) < α := by
      dsimp only [α]; rw [RCLike.pos_iff]; exact ⟨by simpa using hα_pos, by simp⟩
    exact inv_pos.mpr h1
  let R0 := covMapH0 S scaleMat η 0 Υ Z
  have hΛ := lambdaMat_covMapH0_woodbury hS hScale hη 0 hB Z
  dsimp only at hΛ
  have hΛ_psd : (lambdaMat R0 Φ Υ).PosSemidef := by
    dsimp only [R0]
    rw [hΛ]
    have hterm2 : (G⁻¹ * Φbreveᴴ * Q * Zbreve *
        (1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve)⁻¹ *
        Zbreveᴴ * Q * Φbreve * G⁻¹).PosSemidef := by
      set V := Zbreveᴴ * Q * Φbreve * G⁻¹
      have hVH : Vᴴ = G⁻¹ * Φbreveᴴ * Q * Zbreve := by
        calc (Zbreveᴴ * Q * Φbreve * G⁻¹)ᴴ
            = G⁻¹ᴴ * (Zbreveᴴ * Q * Φbreve)ᴴ := Matrix.conjTranspose_mul _ _
          _ = G⁻¹ᴴ * (Φbreveᴴ * (Zbreveᴴ * Q)ᴴ) := by congr 1; exact Matrix.conjTranspose_mul _ _
          _ = G⁻¹ᴴ * (Φbreveᴴ * (Qᴴ * Zbreveᴴᴴ)) := by
              congr 2; exact Matrix.conjTranspose_mul _ _
          _ = G⁻¹ * Φbreveᴴ * Q * Zbreve := by
              have hQH : Qᴴ = Q := isHermitian_orthoProjPerp Υbreve
              rw [hG_pos.inv.isHermitian.eq, hQH, Matrix.conjTranspose_conjTranspose]
              simp only [Matrix.mul_assoc]
      have heq : G⁻¹ * Φbreveᴴ * Q * Zbreve *
          (1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve)⁻¹ *
          Zbreveᴴ * Q * Φbreve * G⁻¹ =
          Vᴴ * (1 + Zbreveᴴ * Q * Zbreve - Zbreveᴴ * PΦ * Zbreve)⁻¹ * V := by
        rw [hVH]; dsimp only [V]; simp only [Matrix.mul_assoc]
      dsimp only [G, Φbreve, Q, Υbreve, Zbreve, PΦ] at heq
      rw [heq]
      exact hD_pos.inv.posSemidef.conjTranspose_mul_mul_same V
    exact ((hG_pos.inv.posSemidef.add hterm2).smul hαC_inv.le)
  have htr0 : 0 ≤ ((deltaMat R0 Φ Υ Z)ᴴ * (lambdaMat R0 Φ Υ) * (deltaMat R0 Φ Υ Z)).trace :=
    (hΛ_psd.conjTranspose_mul_mul_same (deltaMat R0 Φ Υ Z)).trace_nonneg
  have hrel := trace_delta_lambda_covMapH0_eq hS hScale hη 0 hB Z
  dsimp only at hrel
  rw [hrel] at htr0
  rw [RCLike.nonneg_iff] at htr0
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at htr0
  exact ⟨(mul_eq_zero.mp htr0.2).resolve_left hα_pos.ne',
    nonneg_of_mul_nonneg_right htr0.1 hα_pos⟩

end BayesianRaoDerivation

end Papers.arxiv_2504_13235
