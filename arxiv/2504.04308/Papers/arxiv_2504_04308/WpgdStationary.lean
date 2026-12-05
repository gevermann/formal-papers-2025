module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2504_04308.FixedPoint
public import Papers.arxiv_2504_04308.WpgdRisk

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Spectral Bridge and First-Order Stationarity for One-Step WPGD

This module establishes the basis-free matrix formulations `h1Mat` and `h2Mat` of the scalar
fixed-point maps from `sec/wpgd.tex` and `supp/supp_wpgd_unique.tex` of `arXiv:2504.04308v1`,
proves their equivalence with the eigenvalue-indexed maps `h1` and `h2` under any orthogonal
eigendecomposition, and characterizes first-order stationarity of the population WPGD risk via
Fréchet derivatives and explicit matrix/vector gradients, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_04308.h2Mat`, `Papers.arxiv_2504_04308.h1Mat`: basis-free matrix
  formulations of the inner and outer fixed-point maps, shown equal to `h2` and `h1` under any
  orthogonal eigendecomposition (`h2Mat_eq_h2_of_orth_diag`, `h1Mat_eq_h1_of_orth_diag`).
* `Papers.arxiv_2504_04308.IsCorrVecInEigenspace`,
  `Papers.arxiv_2504_04308.isCorrVecInEigenspace_iff_ne_zero`,
  `Papers.arxiv_2504_04308.IsMultitaskLaw.taskCorrVec_eigenvector_decomp`: eigenspace
  characterization of the correlation-vector condition (`assum:rb:in:eigenspace`).
* `Papers.arxiv_2504_04308.wpgdOptRisk`, `Papers.arxiv_2504_04308.IsWpgdGlobalMin`,
  `Papers.arxiv_2504_04308.IsWpgdStationary`, `Papers.arxiv_2504_04308.wpgdRiskGradP`,
  `Papers.arxiv_2504_04308.wpgdRiskGradW`: optimal WPGD risk, global optimality, first-order
  stationarity, explicit gradients, and Fréchet differentiability equivalences
  (`isWpgdStationary_iff_hasFDerivAt`, `isWpgdStationary_iff_grad`,
  `IsWpgdGlobalMin.isWpgdStationary`).

## Source correspondence

* Section `Optimization landscape of WPGD` (`sec/wpgd.tex`): `assum:rb:in:eigenspace`, `func:h`,
  `func:g`, `eqn:wpgd:risk`.
* Appendix `Optimization landscape of WPGD` (`supp/supp_wpgd_unique.tex`): `grad P`, `grad w`, and
  basis-free trace identities for `h_2(γ)` and `h_1(h_2(γ))`.

## Formalization Notes

None in this file (the printed `P*` formula discrepancy in `eqn:pstar_and_wstar` is resolved via
`pstar_cfcSqrt_eq` and refuted on a genuine multitask law in `WpgdCounterexample.lean`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal MatrixOrder

namespace Papers.arxiv_2504_04308

/-! ## Spectral Bridge and Basis-Free `h1Mat`, `h2Mat` -/

section SpectralBridge

/-- Basis-free matrix formulation of the inner fixed-point map `h2`. -/
noncomputable def h2Mat {d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) (σ γ : ℝ) : ℝ :=
  let M := covX.trace + σ ^ 2
  let K := ((γ / M) • covX + 1)⁻¹
  (1 + M * (covX * K * covX * K).trace / (covX * covX * K * covX * K).trace)⁻¹

/-- Unfolding lemma for `h2Mat`. -/
theorem h2Mat_def {d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) (σ γ : ℝ) :
    h2Mat covX σ γ =
      let M := covX.trace + σ ^ 2
      let K := ((γ / M) • covX + 1)⁻¹
      (1 + M * (covX * K * covX * K).trace / (covX * covX * K * covX * K).trace)⁻¹ := rfl

/-- Basis-free matrix formulation of the outer fixed-point map `h1`. -/
noncomputable def h1Mat {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (gbar : ℝ) : ℝ :=
  let w := (gbar • R + 1)⁻¹ *ᵥ r
  (w ⬝ᵥ (R *ᵥ w)) / (w ⬝ᵥ w)

/-- Unfolding lemma for `h1Mat`. -/
theorem h1Mat_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (gbar : ℝ) :
    h1Mat R r gbar =
      let w := (gbar • R + 1)⁻¹ *ᵥ r
      (w ⬝ᵥ (R *ᵥ w)) / (w ⬝ᵥ w) := rfl

/-- Correlation-vector eigenspace condition (`assum:rb:in:eigenspace` in `sec/wpgd.tex`): `r`
equals `E *ᵥ a` for some nonzero coefficient vector `a ∈ ℝ^n`. -/
def IsCorrVecInEigenspace {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : Prop :=
  ∃ a : Fin n → ℝ, a ≠ 0 ∧ r = E *ᵥ a

/-- Unfolding lemma for `IsCorrVecInEigenspace`. -/
@[simp]
theorem isCorrVecInEigenspace_iff {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    IsCorrVecInEigenspace E r ↔ ∃ a : Fin n → ℝ, a ≠ 0 ∧ r = E *ᵥ a := Iff.rfl

private lemma orth_mul_self_eq_one {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1) :
    U * Uᵀ = 1 :=
  _root_.mul_eq_one_comm.mpr hU

/-- For an orthogonal eigenvector matrix `E` (`Eᵀ * E = 1`), `IsCorrVecInEigenspace E r` is
equivalent to `r ≠ 0`. -/
theorem isCorrVecInEigenspace_iff_ne_zero {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : Eᵀ * E = 1) (r : Fin n → ℝ) :
    IsCorrVecInEigenspace E r ↔ r ≠ 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩ hr0
    apply ha
    calc
      a = 1 *ᵥ a := (one_mulVec a).symm
      _ = Eᵀ *ᵥ (E *ᵥ a) := by rw [← hE, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hr0, mulVec_zero]
  · intro hr
    refine ⟨Eᵀ *ᵥ r, fun ha0 ↦ hr ?_, ?_⟩
    · calc
        r = 1 *ᵥ r := (one_mulVec r).symm
        _ = E *ᵥ (Eᵀ *ᵥ r) := by rw [← orth_mul_self_eq_one hE, Matrix.mulVec_mulVec]
        _ = 0 := by rw [ha0, mulVec_zero]
    · rw [Matrix.mulVec_mulVec, orth_mul_self_eq_one hE, one_mulVec]

private lemma orth_conj_mul {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (v w : Fin m → ℝ) :
    (U * diagonal v * Uᵀ) * (U * diagonal w * Uᵀ) = U * diagonal (v * w) * Uᵀ := by
  calc
    (U * diagonal v * Uᵀ) * (U * diagonal w * Uᵀ)
        = U * diagonal v * (Uᵀ * U) * diagonal w * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (v * w) * Uᵀ := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc, diagonal_mul_diagonal, Pi.mul_def]

private lemma orth_conj_inv {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    {v : Fin m → ℝ} (hv : ∀ i, v i ≠ 0) :
    (U * diagonal v * Uᵀ)⁻¹ = U * diagonal (fun i ↦ (v i)⁻¹) * Uᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [orth_conj_mul hU]
  have hv1 : (v * fun i ↦ (v i)⁻¹) = fun _ ↦ (1 : ℝ) := funext fun i ↦ mul_inv_cancel₀ (hv i)
  rw [hv1, diagonal_one, Matrix.mul_one, orth_mul_self_eq_one hU]

private lemma orth_conj_trace {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (v : Fin m → ℝ) :
    (U * diagonal v * Uᵀ).trace = ∑ i, v i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

private lemma orth_conj_diag_one {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (c : ℝ) (v : Fin m → ℝ) (b : ℝ) :
    c • (U * diagonal v * Uᵀ) + b • (1 : Matrix (Fin m) (Fin m) ℝ) =
      U * diagonal (fun i ↦ c * v i + b) * Uᵀ := by
  have hUU : U * (1 : Matrix (Fin m) (Fin m) ℝ) * Uᵀ = 1 := by
    rw [Matrix.mul_one, orth_mul_self_eq_one hU]
  calc
    c • (U * diagonal v * Uᵀ) + b • (1 : Matrix (Fin m) (Fin m) ℝ)
        = U * (c • diagonal v + b • (1 : Matrix (Fin m) (Fin m) ℝ)) * Uᵀ := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, hUU, Matrix.add_mul, Matrix.mul_add]
    _ = U * diagonal (fun i ↦ c * v i + b) * Uᵀ := by
          rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add]
          simp [smul_eq_mul]

private lemma orth_diag_quad {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (v : Fin m → ℝ) (i : Fin m) :
    let e := U *ᵥ Pi.single i (1 : ℝ)
    e ≠ 0 ∧ e ⬝ᵥ ((U * diagonal v * Uᵀ) *ᵥ e) = v i := by
  dsimp only
  let e : Fin m → ℝ := U *ᵥ Pi.single i (1 : ℝ)
  have hUe : Uᵀ *ᵥ e = Pi.single i (1 : ℝ) := by
    simp only [e, Matrix.mulVec_mulVec, hU, one_mulVec]
  have hne : e ≠ 0 := fun h0 ↦ by
    have h1 := congrFun hUe i
    rw [h0, mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  refine ⟨hne, ?_⟩
  calc
    e ⬝ᵥ ((U * diagonal v * Uᵀ) *ᵥ e)
        = e ⬝ᵥ (U *ᵥ (diagonal v *ᵥ (Uᵀ *ᵥ e))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (Uᵀ *ᵥ e) ⬝ᵥ (diagonal v *ᵥ (Uᵀ *ᵥ e)) := by
          rw [Matrix.dotProduct_mulVec e U, ← Matrix.mulVec_transpose U e]
    _ = (Pi.single i (1 : ℝ)) ⬝ᵥ (diagonal v *ᵥ Pi.single i 1) := by rw [hUe]
    _ = v i := by simp [dotProduct, mulVec_diagonal, Pi.single_apply]

private lemma hermitian_spectral_real {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
    Uᵀ * U = 1 ∧ A = U * diagonal hA.eigenvalues * Uᵀ :=
  ⟨by simpa [Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self hA.eigenvectorUnitary),
   by simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
     using hA.spectral_theorem⟩

/-- Positive-definite matrix square root `CFC.sqrt covX` is invertible (`IsUnit`). -/
theorem cfcSqrt_isUnit {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ} (hcov : covX.PosDef) :
    IsUnit (CFC.sqrt covX) := by
  have hsq : CFC.sqrt covX * CFC.sqrt covX = covX :=
    CFC.sqrt_mul_sqrt_self covX hcov.posSemidef.nonneg
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
  have hdet : (CFC.sqrt covX).det ^ 2 = covX.det := by rw [sq, ← Matrix.det_mul, hsq]
  rw [h0, zero_pow two_ne_zero] at hdet
  exact hcov.det_pos.ne' hdet.symm

/-- Inverse `covX⁻¹` equals the product of `(CFC.sqrt covX)⁻¹` with itself. -/
theorem cfcSqrt_inv_mul_inv {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosDef) :
    covX⁻¹ = (CFC.sqrt covX)⁻¹ * (CFC.sqrt covX)⁻¹ := by
  have hsq : CFC.sqrt covX * CFC.sqrt covX = covX :=
    CFC.sqrt_mul_sqrt_self covX hcov.posSemidef.nonneg
  let _ := (cfcSqrt_isUnit hcov).invertible
  apply Matrix.inv_eq_right_inv
  calc
    covX * ((CFC.sqrt covX)⁻¹ * (CFC.sqrt covX)⁻¹)
        = (CFC.sqrt covX * CFC.sqrt covX) * ((CFC.sqrt covX)⁻¹ * (CFC.sqrt covX)⁻¹) := by
          rw [hsq]
    _ = CFC.sqrt covX * ((CFC.sqrt covX * (CFC.sqrt covX)⁻¹) * (CFC.sqrt covX)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_inv_of_invertible, Matrix.one_mul, Matrix.mul_inv_of_invertible]

/-- For any positive-definite `covX` and any orthogonal diagonalization `covX = U diag(s) Uᵀ`,
`h2Mat covX σ γ` equals `h2 s σ γ` whenever `0 ≤ γ`. -/
theorem h2Mat_eq_h2_of_orth_diag {d : ℕ} {covX U : Matrix (Fin d) (Fin d) ℝ}
    {s : Fin d → ℝ} {σ : ℝ} (hcov : covX.PosDef) (hU : Uᵀ * U = 1)
    (hdiag : covX = U * diagonal s * Uᵀ) (_hσ : 0 ≤ σ) {γ : ℝ} (hγ : 0 ≤ γ) :
    h2Mat covX σ γ = h2 s σ γ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [h2Mat_def, Subsingleton.elim covX 0]
  have : NeZero d := ⟨hd.ne'⟩
  have hs : ∀ i, 0 < s i := fun i ↦ by
    obtain ⟨hne, hq⟩ := orth_diag_quad hU s i
    have hpos := hcov.dotProduct_mulVec_pos hne
    rw [star_trivial, hdiag, hq] at hpos
    exact hpos
  have htr : covX.trace = ∑ i, s i := by rw [hdiag]; exact orth_conj_trace hU s
  set M := σ ^ 2 + ∑ i, s i
  have hM_eq : covX.trace + σ ^ 2 = M := by rw [htr]; ring
  have hM_pos : 0 < M := h2_M_pos s σ hs
  have hv_ne : ∀ i, (γ / M) * s i + 1 ≠ 0 := fun i ↦
    (add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hγ hM_pos.le) (hs i).le) one_pos).ne'
  have hK_eq : ((γ / (covX.trace + σ ^ 2)) • covX + 1)⁻¹ =
      U * diagonal (fun i ↦ ((γ / M) * s i + 1)⁻¹) * Uᵀ := by
    rw [hM_eq, hdiag, ← one_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ),
      orth_conj_diag_one hU (γ / M) s 1]
    exact orth_conj_inv hU hv_ne
  let k : Fin d → ℝ := fun i ↦ ((γ / M) * s i + 1)⁻¹
  have hk_eq : ∀ i, s i * k i = M * s i / (M + s i * γ) := fun i ↦ by
    have hden0 : M + s i * γ ≠ 0 := (add_pos_of_pos_of_nonneg hM_pos (mul_nonneg (hs i).le hγ)).ne'
    dsimp only [k]; field_simp [hM_pos.ne', hden0]
    rw [add_comm (s i * γ) M, mul_div_cancel_right₀ _ hden0]
  have htr1 : (covX * ((γ / (covX.trace + σ ^ 2)) • covX + 1)⁻¹ * covX *
      ((γ / (covX.trace + σ ^ 2)) • covX + 1)⁻¹).trace =
      M ^ 2 * ∑ i, s i ^ 2 / (M + s i * γ) ^ 2 := by
    rw [hK_eq, hdiag, orth_conj_mul hU, orth_conj_mul hU, orth_conj_mul hU, orth_conj_trace hU,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change s i * k i * s i * k i = M ^ 2 * (s i ^ 2 / (M + s i * γ) ^ 2)
    have hden0 : M + s i * γ ≠ 0 := (add_pos_of_pos_of_nonneg hM_pos (mul_nonneg (hs i).le hγ)).ne'
    rw [show s i * k i * s i * k i = (s i * k i) ^ 2 from by ring, hk_eq i]
    field_simp [hden0]
  have htr2 : (covX * covX * ((γ / (covX.trace + σ ^ 2)) • covX + 1)⁻¹ * covX *
      ((γ / (covX.trace + σ ^ 2)) • covX + 1)⁻¹).trace =
      M ^ 2 * ∑ i, s i ^ 3 / (M + s i * γ) ^ 2 := by
    rw [hK_eq, hdiag, orth_conj_mul hU, orth_conj_mul hU, orth_conj_mul hU, orth_conj_mul hU,
      orth_conj_trace hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change s i * s i * k i * s i * k i = M ^ 2 * (s i ^ 3 / (M + s i * γ) ^ 2)
    have hden0 : M + s i * γ ≠ 0 := (add_pos_of_pos_of_nonneg hM_pos (mul_nonneg (hs i).le hγ)).ne'
    rw [show s i * s i * k i * s i * k i = s i * (s i * k i) ^ 2 from by ring, hk_eq i]
    field_simp [hden0]
  rw [h2Mat_def, h2_def]
  dsimp only
  rw [htr1, htr2, hM_eq, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hM_pos.ne'),
    ← mul_div_assoc]

/-- Basis-free `h2Mat` agrees with `h2 hCov.eigenvalues σ γ` for positive-definite `covX`. -/
theorem h2Mat_eq_h2_eigenvalues {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosDef) {σ γ : ℝ} (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) :
    h2Mat covX σ γ = h2 hcov.isHermitian.eigenvalues σ γ := by
  obtain ⟨hU, hdiag⟩ := hermitian_spectral_real hcov.isHermitian
  exact h2Mat_eq_h2_of_orth_diag hcov hU hdiag hσ hγ

/-- For any positive-semidefinite `R` and any orthogonal diagonalization `R = E diag(lam) Eᵀ`
with `r = E *ᵥ a`, `h1Mat R r gbar` equals `h1 lam a gbar` whenever `0 ≤ gbar`. -/
theorem h1Mat_eq_h1_of_orth_diag {n : ℕ} {R E : Matrix (Fin n) (Fin n) ℝ}
    {lam a r : Fin n → ℝ} (hR : R.PosSemidef) (hE : Eᵀ * E = 1)
    (hdiag : R = E * diagonal lam * Eᵀ) (hr : r = E *ᵥ a) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    h1Mat R r gbar = h1 lam a gbar := by
  have hlam : ∀ i, 0 ≤ lam i := fun i ↦ by
    have hnn := hR.dotProduct_mulVec_nonneg (E *ᵥ Pi.single i (1 : ℝ))
    rw [star_trivial, hdiag, (orth_diag_quad hE lam i).2] at hnn
    exact hnn
  have hv_ne : ∀ i, gbar * lam i + 1 ≠ 0 := fun i ↦
    (by linarith [mul_nonneg hgbar (hlam i)] : 0 < gbar * lam i + 1).ne'
  have hinv : (gbar • R + 1)⁻¹ = E * diagonal (fun i ↦ (1 + lam i * gbar)⁻¹) * Eᵀ := by
    rw [hdiag, ← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ),
      orth_conj_diag_one hE gbar lam 1, orth_conj_inv hE hv_ne]
    congr 3; ext i; congr 1; ring
  let v : Fin n → ℝ := fun i ↦ a i / (1 + lam i * gbar)
  have hw_eq : (gbar • R + 1)⁻¹ *ᵥ r = E *ᵥ v := by
    rw [hinv, hr]
    calc
      (E * diagonal (fun i ↦ (1 + lam i * gbar)⁻¹) * Eᵀ) *ᵥ (E *ᵥ a)
          = E *ᵥ (diagonal (fun i ↦ (1 + lam i * gbar)⁻¹) *ᵥ ((Eᵀ * E) *ᵥ a)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = E *ᵥ v := by
            rw [hE, one_mulVec]; congr 1; ext i
            simp [v, mulVec_diagonal, div_eq_mul_inv, mul_comm]
  have hEw_eq : Eᵀ *ᵥ (E *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hE, one_mulVec]
  have hnum : (E *ᵥ v) ⬝ᵥ (R *ᵥ (E *ᵥ v)) = ∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2 := by
    calc
      (E *ᵥ v) ⬝ᵥ (R *ᵥ (E *ᵥ v))
          = (E *ᵥ v) ⬝ᵥ (E *ᵥ (diagonal lam *ᵥ (Eᵀ *ᵥ (E *ᵥ v)))) := by
            simp only [hdiag, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Eᵀ *ᵥ (E *ᵥ v)) ⬝ᵥ (diagonal lam *ᵥ (Eᵀ *ᵥ (E *ᵥ v))) := by
          rw [Matrix.dotProduct_mulVec (E *ᵥ v) E, ← Matrix.mulVec_transpose E (E *ᵥ v)]
      _ = ∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2 := by
          rw [hEw_eq]; simp only [dotProduct, mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [v]
          have hd0 : 1 + lam i * gbar ≠ 0 := by linarith [mul_nonneg (hlam i) hgbar]
          field_simp [hd0]
  have hden : (E *ᵥ v) ⬝ᵥ (E *ᵥ v) = ∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2 := by
    calc
      (E *ᵥ v) ⬝ᵥ (E *ᵥ v) = (Eᵀ *ᵥ (E *ᵥ v)) ⬝ᵥ v := by
          rw [Matrix.dotProduct_mulVec (E *ᵥ v) E, ← Matrix.mulVec_transpose E (E *ᵥ v)]
      _ = ∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2 := by
          rw [hEw_eq]; simp only [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [v]
          have hd0 : 1 + lam i * gbar ≠ 0 := by linarith [mul_nonneg (hlam i) hgbar]
          field_simp [hd0]
  rw [h1Mat_def, h1_def]
  dsimp only
  rw [hw_eq, hnum, hden]

/-- Basis-free `h1Mat` agrees with `h1 hR.eigenvalues a gbar` in the eigenbasis of `R`. -/
theorem h1Mat_eq_h1_eigenvalues {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (r : Fin n → ℝ) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    h1Mat R r gbar = h1 hR.isHermitian.eigenvalues
      ((hR.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ r) gbar := by
  obtain ⟨hE, hdiag⟩ := hermitian_spectral_real hR.isHermitian
  have hr : r = (hR.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      ((hR.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ r) := by
    rw [Matrix.mulVec_mulVec, orth_mul_self_eq_one hE, one_mulVec]
  exact h1Mat_eq_h1_of_orth_diag hR hE hdiag hr hgbar

/-- Positivity of `h2Mat covX σ γ` for positive-definite `covX` in positive dimension. -/
theorem h2Mat_pos {d : ℕ} [NeZero d] {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosDef) {σ γ : ℝ} (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) :
    0 < h2Mat covX σ γ := by
  rw [h2Mat_eq_h2_eigenvalues hcov hσ hγ]
  exact h2_pos hcov.isHermitian.eigenvalues σ hcov.eigenvalues_pos hγ

/-- Upper bound `h2Mat covX σ γ < 1` for positive-definite `covX` in positive dimension. -/
theorem h2Mat_lt_one {d : ℕ} [NeZero d] {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosDef) {σ γ : ℝ} (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) :
    h2Mat covX σ γ < 1 := by
  rw [h2Mat_eq_h2_eigenvalues hcov hσ hγ]
  exact h2_lt_one hcov.isHermitian.eigenvalues σ hcov.eigenvalues_pos hγ

/-- Specialization of `h2Mat` at the identity covariance `covX = 1`. -/
theorem h2Mat_one {d : ℕ} [NeZero d] {σ γ : ℝ} (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) :
    h2Mat (1 : Matrix (Fin d) (Fin d) ℝ) σ γ = (d + σ ^ 2 + 1)⁻¹ := by
  have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) = 1 * diagonal (fun _ ↦ (1 : ℝ)) * 1ᵀ := by simp
  rw [h2Mat_eq_h2_of_orth_diag Matrix.PosDef.one (by simp) hdiag hσ hγ]
  exact h2_one_vec σ hγ

/-- Pulling `(CFC.sqrt covX)⁻¹` through `(c • 1 + covX⁻¹)⁻¹` gives `(c • covX + 1)⁻¹`. -/
theorem pstar_cfcSqrt_eq {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    (c • covX + 1)⁻¹ = (CFC.sqrt covX)⁻¹ * (c • 1 + covX⁻¹)⁻¹ * (CFC.sqrt covX)⁻¹ := by
  have hsq : CFC.sqrt covX * CFC.sqrt covX = covX :=
    CFC.sqrt_mul_sqrt_self covX hcov.posSemidef.nonneg
  let _ := (cfcSqrt_isUnit hcov).invertible
  have hcov_inv := cfcSqrt_inv_mul_inv hcov
  have hpos : (c • (1 : Matrix (Fin d) (Fin d) ℝ) + covX⁻¹).PosDef :=
    Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.one.smul hc) hcov.inv
  let _ := hpos.isUnit.invertible
  have hmid : CFC.sqrt covX * covX⁻¹ * CFC.sqrt covX = 1 := by
    rw [hcov_inv]
    calc
      CFC.sqrt covX * ((CFC.sqrt covX)⁻¹ * (CFC.sqrt covX)⁻¹) * CFC.sqrt covX
          = (CFC.sqrt covX * (CFC.sqrt covX)⁻¹) * ((CFC.sqrt covX)⁻¹ * CFC.sqrt covX) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hfac : c • covX + 1 = CFC.sqrt covX * (c • 1 + covX⁻¹) * CFC.sqrt covX := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hsq]
    congr 1; exact hmid.symm
  apply Matrix.inv_eq_right_inv
  rw [hfac]
  calc
    CFC.sqrt covX * (c • 1 + covX⁻¹) * CFC.sqrt covX *
        ((CFC.sqrt covX)⁻¹ * (c • 1 + covX⁻¹)⁻¹ * (CFC.sqrt covX)⁻¹)
        = CFC.sqrt covX * ((c • 1 + covX⁻¹) *
            ((CFC.sqrt covX * (CFC.sqrt covX)⁻¹) * (c • 1 + covX⁻¹)⁻¹)) *
            (CFC.sqrt covX)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_inv_of_invertible, Matrix.one_mul, Matrix.mul_inv_of_invertible,
            Matrix.mul_one, Matrix.mul_inv_of_invertible]

namespace IsMultitaskLaw

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {S : MultitaskSpace n d Ω}

/-- Sum of eigenvalues of `S.covX` equals `S.covX.trace`. -/
theorem covX_trace_eq_sum_eigenvalues (hS : IsMultitaskLaw S) :
    (∑ i, hS.covX_posDef.isHermitian.eigenvalues i) = S.covX.trace :=
  hS.covX_posDef.isHermitian.trace_eq_sum_eigenvalues.symm

/-- Every eigenvalue of `S.covX` is strictly positive. -/
theorem covX_eigenvalues_pos (hS : IsMultitaskLaw S) (i : Fin d) :
    0 < hS.covX_posDef.isHermitian.eigenvalues i :=
  hS.covX_posDef.eigenvalues_pos i

/-- Every eigenvalue of `S.taskCorrMat` is nonnegative. -/
theorem taskCorrMat_eigenvalues_nonneg (hS : IsMultitaskLaw S) (i : Fin n) :
    0 ≤ hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues i :=
  hS.correlatedTask.taskCorrMat_posSemidef.eigenvalues_nonneg i

/-- Orthogonal-eigenbasis coordinates of `S.taskCorrVec` are nonzero and vanish on the null
eigenspace of `S.taskCorrMat`. -/
theorem taskCorrVec_eigenvector_decomp (hS : IsMultitaskLaw S) (hr : S.taskCorrVec ≠ 0) :
    let hR := hS.correlatedTask.taskCorrMat_posSemidef.isHermitian
    let E : Matrix (Fin n) (Fin n) ℝ := hR.eigenvectorUnitary
    let a : Fin n → ℝ := Eᵀ *ᵥ S.taskCorrVec
    S.taskCorrVec = E *ᵥ a ∧ (∃ i, a i ≠ 0) ∧ (∀ i, hR.eigenvalues i = 0 → a i = 0) := by
  let hR := hS.correlatedTask.taskCorrMat_posSemidef.isHermitian
  let E : Matrix (Fin n) (Fin n) ℝ := hR.eigenvectorUnitary
  let a : Fin n → ℝ := Eᵀ *ᵥ S.taskCorrVec
  obtain ⟨hE, hdiag⟩ := hermitian_spectral_real hR
  change Eᵀ * E = 1 at hE
  change S.taskCorrMat = E * diagonal hR.eigenvalues * Eᵀ at hdiag
  have hr_eq : S.taskCorrVec = E *ᵥ a := by
    rw [show a = Eᵀ *ᵥ S.taskCorrVec from rfl, Matrix.mulVec_mulVec, orth_mul_self_eq_one hE,
      one_mulVec]
  have ha_ne : ∃ i, a i ≠ 0 := by
    by_contra h0; push Not at h0
    have ha0 : a = 0 := funext h0
    rw [ha0, mulVec_zero] at hr_eq
    exact hr hr_eq
  have ha_supp : ∀ i, hR.eigenvalues i = 0 → a i = 0 := by
    obtain ⟨u, hu⟩ := hS.correlatedTask.taskCorrVec_mem_range
    have hu' : S.taskCorrMat *ᵥ u = S.taskCorrVec := hu
    have ha_eq : a = diagonal hR.eigenvalues *ᵥ (Eᵀ *ᵥ u) := by
      calc
        a = Eᵀ *ᵥ (S.taskCorrMat *ᵥ u) := by rw [hu']
        _ = (Eᵀ * E * diagonal hR.eigenvalues * Eᵀ) *ᵥ u := by
            conv_lhs => rw [hdiag]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = diagonal hR.eigenvalues *ᵥ (Eᵀ *ᵥ u) := by
            rw [hE, Matrix.one_mul, Matrix.mulVec_mulVec]
    intro i hi; rw [ha_eq, mulVec_diagonal, hi, zero_mul]
  exact ⟨hr_eq, ha_ne, ha_supp⟩

end IsMultitaskLaw

end SpectralBridge

/-! ## Optimal Risk, Stationarity, and Fréchet Gradients -/

section Stationarity

/-- Infimal population WPGD risk over all preconditioners `P` and weights `ω`. -/
noncomputable def wpgdOptRisk {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) : ℝ :=
  sInf (Set.range fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRisk S p.1 p.2)

/-- Unfolding lemma for `wpgdOptRisk`. -/
theorem wpgdOptRisk_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) :
    wpgdOptRisk S =
      sInf (Set.range fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRisk S p.1 p.2) :=
  rfl

/-- Global optimality predicate for `(P, ω)` with respect to `wpgdRisk S`. -/
def IsWpgdGlobalMin {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) : Prop :=
  ∀ P' ω', wpgdRisk S P ω ≤ wpgdRisk S P' ω'

/-- Unfolding lemma for `IsWpgdGlobalMin`. -/
theorem isWpgdGlobalMin_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    IsWpgdGlobalMin S P ω ↔ ∀ P' ω', wpgdRisk S P ω ≤ wpgdRisk S P' ω' := Iff.rfl

/-- Characterization of `IsWpgdGlobalMin`. -/
@[simp]
theorem isWpgdGlobalMin_iff {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    IsWpgdGlobalMin S P ω ↔ ∀ P' ω', wpgdRisk S P ω ≤ wpgdRisk S P' ω' := Iff.rfl

/-- Any global minimizer achieves `wpgdOptRisk S`. -/
theorem wpgdOptRisk_eq_of_isWpgdGlobalMin {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {P : Matrix (Fin d) (Fin d) ℝ} {ω : Fin n → ℝ}
    (hmin : IsWpgdGlobalMin S P ω) :
    wpgdOptRisk S = wpgdRisk S P ω := by
  rw [wpgdOptRisk_def]
  exact le_antisymm
    (csInf_le ⟨wpgdRisk S P ω, Set.forall_mem_range.mpr fun p ↦ hmin p.1 p.2⟩ ⟨(P, ω), rfl⟩)
    (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun p ↦ hmin p.1 p.2))

/-- Matrix gradient of `wpgdRiskPoly` with respect to `P` (for symmetric `covX`). -/
noncomputable def wpgdRiskGradP {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (-2 * (ω ⬝ᵥ r)) • (covX * covX) +
    (2 * (covX.trace + σ ^ 2) * (ω ⬝ᵥ ω)) • (covX * P * covX) +
    (2 * (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω))) • (covX * P * covX * covX)

/-- Unfolding lemma for `wpgdRiskGradP`. -/
theorem wpgdRiskGradP_def {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRiskGradP covX R r σ P ω =
      (-2 * (ω ⬝ᵥ r)) • (covX * covX) +
        (2 * (covX.trace + σ ^ 2) * (ω ⬝ᵥ ω)) • (covX * P * covX) +
        (2 * (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω))) • (covX * P * covX * covX) := rfl

/-- Vector gradient of `wpgdRiskPoly` with respect to `ω` (for symmetric `R`). -/
noncomputable def wpgdRiskGradW {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) : Fin n → ℝ :=
  (-2 * (covX * covX * P).trace) • r +
    (2 * (covX.trace + σ ^ 2) * (covX * Pᵀ * covX * P).trace) • ω +
    (2 * (covX * covX * Pᵀ * covX * P).trace) • ((1 + R) *ᵥ ω)

/-- Unfolding lemma for `wpgdRiskGradW`. -/
theorem wpgdRiskGradW_def {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRiskGradW covX R r σ P ω =
      (-2 * (covX * covX * P).trace) • r +
        (2 * (covX.trace + σ ^ 2) * (covX * Pᵀ * covX * P).trace) • ω +
        (2 * (covX * covX * Pᵀ * covX * P).trace) • ((1 + R) *ᵥ ω) := rfl

/-- First-order stationarity of `(P, ω)` for `wpgdRisk S` along all directional lines. -/
def IsWpgdStationary {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) : Prop :=
  ∀ H v, HasDerivAt (fun t : ℝ ↦ wpgdRisk S (P + t • H) (ω + t • v)) 0 0

/-- Unfolding lemma for `IsWpgdStationary`. -/
theorem isWpgdStationary_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    IsWpgdStationary S P ω ↔
      ∀ H v, HasDerivAt (fun t : ℝ ↦ wpgdRisk S (P + t • H) (ω + t • v)) 0 0 := Iff.rfl

/-- Characterization of `IsWpgdStationary`. -/
@[simp]
theorem isWpgdStationary_iff {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    IsWpgdStationary S P ω ↔
      ∀ H v, HasDerivAt (fun t : ℝ ↦ wpgdRisk S (P + t • H) (ω + t • v)) 0 0 := Iff.rfl

/-- Nonnegativity of Frobenius self-inner-product `tr(Mᵀ * M)`. -/
theorem trace_transpose_mul_self_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (Mᵀ * M).trace := by
  have hsum : (Mᵀ * M).trace = ∑ i, ∑ j, M j i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Frobenius trace `tr(Mᵀ * M)` vanishes if and only if `M = 0`. -/
theorem trace_transpose_mul_self_eq_zero_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (Mᵀ * M).trace = 0 ↔ M = 0 := by
  have hsum : (Mᵀ * M).trace = ∑ i, ∑ j, M j i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by simp [h]⟩
  ext j i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (h i (Finset.mem_univ i)) j (Finset.mem_univ j))

section FDerivHelpers

open scoped Matrix.Norms.Elementwise

private def bilinCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp b).toContinuousLinearMap

private lemma bilinCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : E) :
    bilinCLM b x y = b x y := rfl

private noncomputable def wpgdRiskFDeriv {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (H, v) ↦
        ((wpgdRiskGradP covX R r σ P ω)ᵀ * H).trace + (wpgdRiskGradW covX R r σ P ω) ⬝ᵥ v
      map_add' := fun (H₁, v₁) (H₂, v₂) ↦ by
        simp only [Matrix.mul_add, Matrix.trace_add, dotProduct_add]; ring
      map_smul' := fun c (H, v) ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.trace_smul,
          dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }

private lemma hasFDerivAt_wpgdRiskPoly {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    (hcov : covXᵀ = covX) (hR : Rᵀ = R)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    HasFDerivAt
      (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRiskPoly covX R r σ p.1 p.2)
      (wpgdRiskFDeriv covX R r σ P ω) (P, ω) := by
  let L_P : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ (covX * covX * H).trace
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c A ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  let L_W : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v ⬝ᵥ r
      map_add' := fun u v ↦ add_dotProduct u v r
      map_smul' := fun c v ↦ smul_dotProduct c v r }
  let B_P1 := bilinCLM (E := Matrix (Fin d) (Fin d) ℝ)
    { toFun := fun A ↦
        { toFun := fun B ↦ (covX * Aᵀ * covX * B).trace
          map_add' := fun B₁ B₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c B ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ by
        simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ by
        simp [Matrix.transpose_smul, Matrix.trace_smul] }
  let B_P2 := bilinCLM (E := Matrix (Fin d) (Fin d) ℝ)
    { toFun := fun A ↦
        { toFun := fun B ↦ (covX * covX * Aᵀ * covX * B).trace
          map_add' := fun B₁ B₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c B ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ by
        simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ by
        simp [Matrix.transpose_smul, Matrix.trace_smul] }
  let B_W1 := bilinCLM (E := Fin n → ℝ)
    { toFun := fun u ↦
        { toFun := fun v ↦ u ⬝ᵥ v
          map_add' := fun v₁ v₂ ↦ dotProduct_add u v₁ v₂
          map_smul' := fun c v ↦ dotProduct_smul c u v }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ add_dotProduct u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ smul_dotProduct c u v }
  let B_W2 := bilinCLM (E := Fin n → ℝ)
    { toFun := fun u ↦
        { toFun := fun v ↦ u ⬝ᵥ (R *ᵥ v)
          map_add' := fun v₁ v₂ ↦ by rw [mulVec_add, dotProduct_add]
          map_smul' := fun c v ↦ by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ add_dotProduct u₁ u₂ (R *ᵥ v)
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ smul_dotProduct c u (R *ᵥ v) }
  let M := covX.trace + σ ^ 2
  have h12 := ((L_P.hasFDerivAt.comp (P, ω) hasFDerivAt_fst).mul
    (L_W.hasFDerivAt.comp (P, ω) hasFDerivAt_snd)).const_mul (2 : ℝ)
  have hbP1 := B_P1.hasFDerivAt_of_bilinear hasFDerivAt_fst hasFDerivAt_fst (x := (P, ω))
  have hbP2 := B_P2.hasFDerivAt_of_bilinear hasFDerivAt_fst hasFDerivAt_fst (x := (P, ω))
  have hbW1 := B_W1.hasFDerivAt_of_bilinear hasFDerivAt_snd hasFDerivAt_snd (x := (P, ω))
  have hbW2 := B_W2.hasFDerivAt_of_bilinear hasFDerivAt_snd hasFDerivAt_snd (x := (P, ω))
  have htot := (((h12.neg.add ((hbW1.const_mul M).mul hbP1)).add
    ((hbW1.add hbW2).mul hbP2)).const_add M)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
    rw [wpgdRiskPoly_def]
    dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Function.comp_apply,
      bilinCLM_apply, B_P1, B_P2, B_W1, B_W2, L_P, L_W, M]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ring)).congr_fderiv (ContinuousLinearMap.ext fun ⟨H, v⟩ ↦ ?_)
  have hsym1 : (covX * Hᵀ * covX * P).trace = (covX * Pᵀ * covX * H).trace := by
    calc
      (covX * Hᵀ * covX * P).trace = ((covX * Hᵀ * covX * P)ᵀ).trace :=
          (Matrix.trace_transpose _).symm
      _ = (Pᵀ * covX * H * covX).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hcov, Matrix.mul_assoc]
      _ = (covX * Pᵀ * covX * H).trace := by
          rw [Matrix.trace_mul_comm (Pᵀ * covX * H) covX]; simp only [Matrix.mul_assoc]
  have hsym2 : (covX * covX * Hᵀ * covX * P).trace = (covX * covX * Pᵀ * covX * H).trace := by
    calc
      (covX * covX * Hᵀ * covX * P).trace = ((covX * covX * Hᵀ * covX * P)ᵀ).trace :=
          (Matrix.trace_transpose _).symm
      _ = (Pᵀ * covX * H * (covX * covX)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hcov, Matrix.mul_assoc]
      _ = (covX * covX * Pᵀ * covX * H).trace := by
          rw [Matrix.trace_mul_comm (Pᵀ * covX * H) (covX * covX)]; simp only [Matrix.mul_assoc]
  have hsymW : v ⬝ᵥ (R *ᵥ ω) = ω ⬝ᵥ (R *ᵥ v) := by
    rw [dotProduct_comm v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR]
  have hGP : ((wpgdRiskGradP covX R r σ P ω)ᵀ * H).trace =
      -2 * (ω ⬝ᵥ r) * (covX * covX * H).trace +
        2 * M * (ω ⬝ᵥ ω) * (covX * Pᵀ * covX * H).trace +
        2 * (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) * (covX * covX * Pᵀ * covX * H).trace := by
    rw [wpgdRiskGradP_def]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hcov,
      Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc]; rfl
  have hGW : wpgdRiskGradW covX R r σ P ω ⬝ᵥ v =
      -2 * (covX * covX * P).trace * (v ⬝ᵥ r) +
        2 * M * (covX * Pᵀ * covX * P).trace * (v ⬝ᵥ ω) +
        2 * (covX * covX * Pᵀ * covX * P).trace * (v ⬝ᵥ ω + v ⬝ᵥ (R *ᵥ ω)) := by
    rw [wpgdRiskGradW_def]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Matrix.add_mulVec, Matrix.one_mulVec]
    rw [dotProduct_comm r v, dotProduct_comm ω v, dotProduct_comm (R *ᵥ ω) v]
  change -(2 * ((covX * covX * P).trace * (v ⬝ᵥ r) + (ω ⬝ᵥ r) * (covX * covX * H).trace)) +
      (M * (ω ⬝ᵥ ω) * ((covX * Pᵀ * covX * H).trace + (covX * Hᵀ * covX * P).trace) +
        (covX * Pᵀ * covX * P).trace * (M * (ω ⬝ᵥ v + v ⬝ᵥ ω))) +
      (((ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) *
          ((covX * covX * Pᵀ * covX * H).trace + (covX * covX * Hᵀ * covX * P).trace)) +
        (covX * covX * Pᵀ * covX * P).trace *
          ((ω ⬝ᵥ v + v ⬝ᵥ ω) + (ω ⬝ᵥ (R *ᵥ v) + v ⬝ᵥ (R *ᵥ ω)))) =
    ((wpgdRiskGradP covX R r σ P ω)ᵀ * H).trace + wpgdRiskGradW covX R r σ P ω ⬝ᵥ v
  rw [hGP, hGW, hsym1, hsym2, hsymW, dotProduct_comm ω v]
  dsimp only [M]; ring

private lemma hasDerivAt_line_pair {n d : ℕ} (P H : Matrix (Fin d) (Fin d) ℝ)
    (ω v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (P + t • H, ω + t • v)) (H, v) 0 := by
  have hP : HasFDerivAt (fun t : ℝ ↦ P + t • H) ((ContinuousLinearMap.id ℝ ℝ).smulRight H) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const H).const_add P
  have hW : HasFDerivAt (fun t : ℝ ↦ ω + t • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add ω
  exact (hP.prodMk hW).hasDerivAt.congr_deriv (Prod.ext (one_smul ℝ H) (one_smul ℝ v))

private lemma hasDerivAt_wpgdRiskPoly_line {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    {L : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) →L[ℝ] ℝ}
    {P H : Matrix (Fin d) (Fin d) ℝ} {ω v : Fin n → ℝ}
    (hfd : HasFDerivAt
      (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRiskPoly covX R r σ p.1 p.2)
      L (P, ω)) :
    HasDerivAt
      (fun t : ℝ ↦ wpgdRiskPoly covX R r σ (P + t • H) (ω + t • v)) (L (H, v)) 0 := by
  have hpt : (P + (0 : ℝ) • H, ω + (0 : ℝ) • v) = (P, ω) := by simp
  have hfd0 : HasFDerivAt
      (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRiskPoly covX R r σ p.1 p.2)
      L (P + (0 : ℝ) • H, ω + (0 : ℝ) • v) := by rwa [hpt]
  exact hfd0.comp_hasDerivAt 0 (hasDerivAt_line_pair P H ω v)

/-- Under the elementwise norm on `Matrix (Fin d) (Fin d) ℝ`, `IsWpgdStationary S P ω` holds if
and only if the Fréchet derivative of `p ↦ wpgdRisk S p.1 p.2` at `(P, ω)` is zero. -/
theorem isWpgdStationary_iff_hasFDerivAt {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    IsWpgdStationary S P ω ↔
      HasFDerivAt (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRisk S p.1 p.2)
        (0 : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) →L[ℝ] ℝ) (P, ω) := by
  have hrisk : (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRisk S p.1 p.2) =
      fun p ↦ wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd p.1 p.2 := by
    ext p; exact wpgdRisk_eq_wpgdRiskPoly hS p.1 p.2
  have hfd := hasFDerivAt_wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd
    hS.covX_posDef.isHermitian.isSymm.eq
    hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.isSymm.eq P ω
  rw [hrisk]
  constructor
  · intro hstat
    have hD0 : wpgdRiskFDeriv S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω = 0 := by
      refine ContinuousLinearMap.ext fun ⟨H, v⟩ ↦ ?_
      have hcomp := hasDerivAt_wpgdRiskPoly_line S.covX S.taskCorrMat S.taskCorrVec S.noiseStd
        (H := H) (v := v) hfd
      have hstat_Hv : HasDerivAt
          (fun t : ℝ ↦ wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd
            (P + t • H) (ω + t • v)) 0 0 := by
        simpa [← wpgdRisk_eq_wpgdRiskPoly hS] using hstat H v
      exact hcomp.unique hstat_Hv
    rwa [← hD0]
  · intro h0 H v
    have hcomp := hasDerivAt_wpgdRiskPoly_line S.covX S.taskCorrMat S.taskCorrVec S.noiseStd
      (H := H) (v := v) h0
    simp only [wpgdRisk_eq_wpgdRiskPoly hS]
    exact hcomp.congr_deriv (zero_apply (H, v))

/-- `IsWpgdStationary S P ω` holds if and only if both gradients `wpgdRiskGradP` and
`wpgdRiskGradW` vanish at `(P, ω)`. -/
theorem isWpgdStationary_iff_grad {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    IsWpgdStationary S P ω ↔
      wpgdRiskGradP S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω = 0 ∧
      wpgdRiskGradW S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω = 0 := by
  rw [isWpgdStationary_iff_hasFDerivAt hS]
  have hrisk : (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRisk S p.1 p.2) =
      fun p ↦ wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd p.1 p.2 := by
    ext p; exact wpgdRisk_eq_wpgdRiskPoly hS p.1 p.2
  have hfd := hasFDerivAt_wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd
    hS.covX_posDef.isHermitian.isSymm.eq
    hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.isSymm.eq P ω
  rw [hrisk]
  constructor
  · intro h0
    have hDeq := hfd.unique h0
    have hP0 : ((wpgdRiskGradP S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω)ᵀ *
        wpgdRiskGradP S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω).trace = 0 := by
      simpa [wpgdRiskFDeriv] using DFunLike.congr_fun hDeq
        (wpgdRiskGradP S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω, 0)
    have hW0 : wpgdRiskGradW S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω ⬝ᵥ
        wpgdRiskGradW S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω = 0 := by
      simpa [wpgdRiskFDeriv] using DFunLike.congr_fun hDeq
        (0, wpgdRiskGradW S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω)
    exact ⟨(trace_transpose_mul_self_eq_zero_iff _).mp hP0, dotProduct_self_eq_zero.mp hW0⟩
  · rintro ⟨hP, hW⟩
    have hDeq : wpgdRiskFDeriv S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω = 0 := by
      refine ContinuousLinearMap.ext fun ⟨H, v⟩ ↦ ?_; simp [wpgdRiskFDeriv, hP, hW]
    rwa [← hDeq]

/-- Every global minimizer of `wpgdRisk S` is stationary. -/
theorem IsWpgdGlobalMin.isWpgdStationary {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {P : Matrix (Fin d) (Fin d) ℝ} {ω : Fin n → ℝ}
    (hS : IsMultitaskLaw S) (hmin : IsWpgdGlobalMin S P ω) :
    IsWpgdStationary S P ω := by
  intro H v
  have hfd := hasFDerivAt_wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd
    hS.covX_posDef.isHermitian.isSymm.eq
    hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.isSymm.eq P ω
  have hderiv_poly := hasDerivAt_wpgdRiskPoly_line S.covX S.taskCorrMat S.taskCorrVec S.noiseStd
    (H := H) (v := v) hfd
  have hderiv : HasDerivAt (fun t : ℝ ↦ wpgdRisk S (P + t • H) (ω + t • v))
      (wpgdRiskFDeriv S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω (H, v)) 0 := by
    simp only [wpgdRisk_eq_wpgdRiskPoly hS]; exact hderiv_poly
  have hloc : IsLocalMin (fun t : ℝ ↦ wpgdRisk S (P + t • H) (ω + t • v)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (P + t • H) (ω + t • v)
  rwa [hloc.hasDerivAt_eq_zero hderiv] at hderiv

end FDerivHelpers

end Stationarity

end Papers.arxiv_2504_04308
