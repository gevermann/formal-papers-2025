module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naumann, "Derivative of the truncated
   singular value and eigen decomposition", arXiv:2511.14651, https://arxiv.org/abs/2511.14651.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14651.TruncatedSVDIterative
public import Papers.arxiv_2511_14651.TruncatedSVDSquareSummary

/-!
# Truncated Singular Value Decomposition: Iterative Summary & Reconstruction

Asymmetric-gauge summary formulas and full `dA` reconstruction theorems for the iterative solver
case in Section 2.5 (lines 527–550) of Jan Naumann, *Derivative of the truncated singular value and
eigen decomposition* (`arXiv:2511.14651`).

## Main declarations

- `svdIterU1Asymm`, `svdIterV1Asymm`, `svdIterDU`, `svdIterDV`, `svdIter_asymm_gauge_sum`.
- `svdIter_reconstructs_dA_of_sylvester_u`, `svdIter_reconstructs_dA_of_sylvester_v`,
  `svdIter_reconstructs_dA_of_isTruncatedSVD`.

## Source correspondence & errata

Correspondence with `main.tex`: Section 2.5 Summary (lines 527–550).
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix
open scoped Matrix
open Filter Topology

section Section25Summary
section Helpers
private lemma one_sub_conjTranspose {k ι α : Type*} [Fintype ι] [DecidableEq k] [Ring α]
    [StarRing α] (W : Matrix k ι α) : (1 - W * Wᴴ)ᴴ = 1 - W * Wᴴ := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private lemma map_ofReal_mul_inv_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) (hS_ne : ∀ i, S i i ≠ 0) :
    S.map Complex.ofReal * (S.map Complex.ofReal)⁻¹ = 1 := by
  rw [inv_map_ofReal_of_isDiag hS hS_ne, map_ofReal_eq_diagonal_of_isDiag hS, ← map_ofReal_diagonal]
  exact mul_diagonal_ofReal_inv hS_ne

private lemma inv_mul_map_ofReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) (hS_ne : ∀ i, S i i ≠ 0) :
    (S.map Complex.ofReal)⁻¹ * S.map Complex.ofReal = 1 := by
  rw [inv_map_ofReal_of_isDiag hS hS_ne, map_ofReal_eq_diagonal_of_isDiag hS, ← map_ofReal_diagonal]
  exact diagonal_ofReal_inv_mul hS_ne

private lemma isTruncatedSVD_conjTranspose {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ}
    {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ}
    {V_perp : Matrix m ι₂ ℂ} (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    IsTruncatedSVD Aᴴ V S U V_perp S_perp U_perp := by
  refine ⟨?_, h.s_isDiag, h.sPerp_isDiag, h.s_nonneg, h.sPerp_nonneg,
    h.v_conjTranspose_mul, h.u_conjTranspose_mul, h.vPerp_conjTranspose_mul,
    h.uPerp_conjTranspose_mul, h.vPerp_conjTranspose_mul_v, h.v_conjTranspose_mul_vPerp,
    h.uPerp_conjTranspose_mul_u, h.u_conjTranspose_mul_uPerp⟩
  rw [h.eq_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_map_ofReal_of_isDiag h.s_isDiag,
    Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_map_ofReal_of_isDiag h.sPerp_isDiag,
    Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

section SubVars
variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
  {A₀ : Matrix n m ℂ} {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ}
  {V₀ : Matrix m ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ}
  {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}

private lemma one_sub_u_mul_u [DecidableEq n]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) : (1 - U₀ * U₀ᴴ) * U₀ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.u_conjTranspose_mul, Matrix.mul_one,
    sub_self]

private lemma one_sub_u_mul_uPerp [DecidableEq n]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    (1 - U₀ * U₀ᴴ) * U_perp₀ = U_perp₀ := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.u_conjTranspose_mul_uPerp,
    Matrix.mul_zero, sub_zero]

private lemma v_conjTranspose_mul_one_sub_v [DecidableEq m]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) : V₀ᴴ * (1 - V₀ * V₀ᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.v_conjTranspose_mul, Matrix.one_mul,
    sub_self]

private lemma one_sub_v_mul_v [DecidableEq m]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) : (1 - V₀ * V₀ᴴ) * V₀ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.v_conjTranspose_mul, Matrix.mul_one,
    sub_self]
end SubVars
end Helpers
section SummaryDefs
variable {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [DecidableEq ι₁]
  (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ)

/-- Asymmetric-gauge summary formula for `svdU1` (line 537). -/
noncomputable def svdIterU1Asymm : Matrix ι₁ ι₁ ℂ :=
  invSqDiffKernel (diag S₀) ⊙
      (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) +
    svdSummaryDiagGauge U₀ S₀ V₀ dA
/-- Defining formula for `svdIterU1Asymm`. -/
theorem svdIterU1Asymm_def : svdIterU1Asymm U₀ S₀ V₀ dA = invSqDiffKernel (diag S₀) ⊙
      (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) +
    svdSummaryDiagGauge U₀ S₀ V₀ dA := rfl
@[simp, grind =] theorem svdIterU1Asymm_apply (i j : ι₁) : svdIterU1Asymm U₀ S₀ V₀ dA i j =
    invSqDiffKernel (diag S₀) i j *
        (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) i j +
      svdSummaryDiagGauge U₀ S₀ V₀ dA i j := by rw [svdIterU1Asymm_def]; simp

/-- Asymmetric-gauge summary formula for `svdV1` (line 538), with zero diagonal. -/
noncomputable def svdIterV1Asymm : Matrix ι₁ ι₁ ℂ :=
  invSqDiffKernel (diag S₀) ⊙
    (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal)
/-- Defining formula for `svdIterV1Asymm`. -/
theorem svdIterV1Asymm_def : svdIterV1Asymm U₀ S₀ V₀ dA = invSqDiffKernel (diag S₀) ⊙
    (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) := rfl
@[simp, grind =] theorem svdIterV1Asymm_apply (i j : ι₁) : svdIterV1Asymm U₀ S₀ V₀ dA i j =
    invSqDiffKernel (diag S₀) i j *
      (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) i j := by
  rw [svdIterV1Asymm_def]; simp

/-- Iterative summary formula `U₀ * svdIterU1Asymm U₀ S₀ V₀ dA + uTilde2` (line 532). -/
noncomputable def svdIterDU (uTilde2 : Matrix n ι₁ ℂ) : Matrix n ι₁ ℂ :=
  U₀ * svdIterU1Asymm U₀ S₀ V₀ dA + uTilde2
/-- Defining formula for `svdIterDU`. -/
theorem svdIterDU_def (uTilde2 : Matrix n ι₁ ℂ) :
    svdIterDU U₀ S₀ V₀ dA uTilde2 = U₀ * svdIterU1Asymm U₀ S₀ V₀ dA + uTilde2 := rfl
@[simp, grind =] theorem svdIterDU_apply (uTilde2 : Matrix n ι₁ ℂ) (i : n) (j : ι₁) :
    svdIterDU U₀ S₀ V₀ dA uTilde2 i j = (U₀ * svdIterU1Asymm U₀ S₀ V₀ dA + uTilde2) i j := rfl

/-- Iterative summary formula `V₀ * svdIterV1Asymm U₀ S₀ V₀ dA + vTilde2` (line 533). -/
noncomputable def svdIterDV (vTilde2 : Matrix m ι₁ ℂ) : Matrix m ι₁ ℂ :=
  V₀ * svdIterV1Asymm U₀ S₀ V₀ dA + vTilde2
/-- Defining formula for `svdIterDV`. -/
theorem svdIterDV_def (vTilde2 : Matrix m ι₁ ℂ) :
    svdIterDV U₀ S₀ V₀ dA vTilde2 = V₀ * svdIterV1Asymm U₀ S₀ V₀ dA + vTilde2 := rfl
@[simp, grind =] theorem svdIterDV_apply (vTilde2 : Matrix m ι₁ ℂ) (i : m) (j : ι₁) :
    svdIterDV U₀ S₀ V₀ dA vTilde2 i j = (V₀ * svdIterV1Asymm U₀ S₀ V₀ dA + vTilde2) i j := rfl
end SummaryDefs
private lemma invSqDiffKernel_hadamard_antiHermitian {ι : Type*} [DecidableEq ι] (s : ι → ℝ)
    {B : Matrix ι ι ℂ} (hB : Bᴴ = B) : (invSqDiffKernel s ⊙ B)ᴴ = -(invSqDiffKernel s ⊙ B) := by
  have hk : (invSqDiffKernel s)ᴴ = -invSqDiffKernel s := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp only [conjTranspose_apply, Matrix.neg_apply, invSqDiffKernel_apply, Ne.symm hij, hij,
        ↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← neg_sub (s j ^ 2) (s i ^ 2), Complex.ofReal_neg, inv_neg]
  rw [conjTranspose_hadamard, hB, hk, hadamard_comm]; ext i j; simp
private lemma one_hadamard_invSqDiffKernel_local {ι : Type*} [DecidableEq ι] (s : ι → ℝ)
    (M : Matrix ι ι ℂ) : (1 : Matrix ι ι ℂ) ⊙ (invSqDiffKernel s ⊙ M) = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]
private lemma one_hadamard_of_isDiag_local {ι : Type*} [DecidableEq ι] {D : Matrix ι ι ℂ}
    (hD : D.IsDiag) : (1 : Matrix ι ι ℂ) ⊙ D = D := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hD hij]
private lemma one_hadamard_neg_eq_zero {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℂ}
    (h : (1 : Matrix ι ι ℂ) ⊙ M = 0) : (1 : Matrix ι ι ℂ) ⊙ (-M) = 0 := by
  ext i j; by_cases hij : i = j
  · subst hij; have h0 := congrArg (fun X ↦ X i i) h
    rw [hadamard_apply, one_apply_eq, one_mul, Matrix.zero_apply] at h0
    rw [hadamard_apply, one_apply_eq, one_mul, Matrix.neg_apply, Matrix.zero_apply, h0, neg_zero]
  · simp [hij]
section AntiHermitianAndGauge
variable {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [DecidableEq ι₁]

/-- `svdIterV1Asymm` is anti-Hermitian whenever `S₀` is diagonal. -/
theorem svdIterV1Asymm_isAntiHermitian (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (svdIterV1Asymm U₀ S₀ V₀ dA)ᴴ = -svdIterV1Asymm U₀ S₀ V₀ dA := by
  have hB : (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal)ᴴ =
      S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal := by
    simp only [conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_map_ofReal_of_isDiag hS₀, Matrix.mul_assoc]; exact add_comm _ _
  rw [svdIterV1Asymm_def]; exact invSqDiffKernel_hadamard_antiHermitian _ hB

/-- `svdIterU1Asymm` is anti-Hermitian whenever `S₀` is diagonal. -/
theorem svdIterU1Asymm_isAntiHermitian (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (svdIterU1Asymm U₀ S₀ V₀ dA)ᴴ = -svdIterU1Asymm U₀ S₀ V₀ dA := by
  have hB : (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀)ᴴ =
      U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀ := by
    simp only [conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_map_ofReal_of_isDiag hS₀, Matrix.mul_assoc]; exact add_comm _ _
  rw [svdIterU1Asymm_def, conjTranspose_add, invSqDiffKernel_hadamard_antiHermitian _ hB,
    svdSummaryDiagGauge_isAntiHermitian U₀ hS₀ V₀ dA, neg_add]

/-- The diagonal of `svdIterV1Asymm` vanishes identically. -/
theorem svdIterV1Asymm_diag_eq_zero (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ)
    (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdIterV1Asymm U₀ S₀ V₀ dA = 0 := by
  rw [svdIterV1Asymm_def]; exact one_hadamard_invSqDiffKernel_local _ _

/-- The asymmetric gauge formulas satisfy
`1 ⊙ (svdIterU1Asymm + (svdIterV1Asymm)ᴴ) = svdSummaryDiagGauge`. -/
theorem svdIter_asymm_gauge_sum (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ} (hS₀ : S₀.IsDiag)
    (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (1 : Matrix ι₁ ι₁ ℂ) ⊙ (svdIterU1Asymm U₀ S₀ V₀ dA + (svdIterV1Asymm U₀ S₀ V₀ dA)ᴴ) =
      svdSummaryDiagGauge U₀ S₀ V₀ dA := by
  rw [svdIterV1Asymm_isAntiHermitian U₀ hS₀ V₀ dA, Matrix.hadamard_add,
    one_hadamard_neg_eq_zero (svdIterV1Asymm_diag_eq_zero U₀ S₀ V₀ dA), add_zero,
    svdIterU1Asymm_def, Matrix.hadamard_add, one_hadamard_invSqDiffKernel_local, zero_add,
    one_hadamard_of_isDiag_local (svdSummaryDiagGauge_isDiag U₀ hS₀ V₀ dA)]

/-- Orthogonality-preserving tangent relation `dU_recᴴ * U₀ + U₀ᴴ * dU_rec = 0`. -/
theorem svdIterDU_conjTranspose_mul_add (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) {uTilde2 : Matrix n ι₁ ℂ}
    (hU : U₀ᴴ * U₀ = 1) (hU2_orth : U₀ᴴ * uTilde2 = 0) :
    (svdIterDU U₀ S₀ V₀ dA uTilde2)ᴴ * U₀ + U₀ᴴ * svdIterDU U₀ S₀ V₀ dA uTilde2 = 0 := by
  rw [svdIterDU_def, conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc, hU, Matrix.mul_one, (conjTranspose_mul_eq_zero_iff U₀ uTilde2).mpr hU2_orth,
    add_zero, ← Matrix.mul_assoc U₀ᴴ U₀, hU, Matrix.one_mul, hU2_orth, add_zero,
    svdIterU1Asymm_isAntiHermitian U₀ hS₀ V₀ dA, neg_add_cancel]

/-- Orthogonality-preserving tangent relation `dV_recᴴ * V₀ + V₀ᴴ * dV_rec = 0`. -/
theorem svdIterDV_conjTranspose_mul_add (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) {vTilde2 : Matrix m ι₁ ℂ}
    (hV : V₀ᴴ * V₀ = 1) (hV2_orth : V₀ᴴ * vTilde2 = 0) :
    (svdIterDV U₀ S₀ V₀ dA vTilde2)ᴴ * V₀ + V₀ᴴ * svdIterDV U₀ S₀ V₀ dA vTilde2 = 0 := by
  rw [svdIterDV_def, conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc, hV, Matrix.mul_one, (conjTranspose_mul_eq_zero_iff V₀ vTilde2).mpr hV2_orth,
    add_zero, ← Matrix.mul_assoc V₀ᴴ V₀, hV, Matrix.one_mul, hV2_orth, add_zero,
    svdIterV1Asymm_isAntiHermitian U₀ hS₀ V₀ dA, neg_add_cancel]
section GaugeAgreement
variable {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ} {V₀ dV : Matrix m ι₁ ℂ}
  {dA : Matrix n m ℂ}

/-- Agreement `svdIterU1Asymm U₀ S₀ V₀ dA = svdU1 U₀ dU` under `1 ⊙ svdV1 V₀ dV = 0`. -/
theorem svdIterU1Asymm_eq_svdU1
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ)
    (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag) (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU)
    (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) (hS₀_ne : ∀ i, S₀ i i ≠ 0) (hS₀_nn : ∀ i, 0 ≤ S₀ i i)
    (hS₀_distinct : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV = 0) :
    svdIterU1Asymm U₀ S₀ V₀ dA = svdU1 U₀ dU := by
  have hoff := svd_offDiagMask_svdU1_eq_of_nonneg h_proj hS₀ hdS hU1 hV1 hS₀_nn hS₀_distinct
  have hdiag_sum := svd_diag_svdU1_add_conjTranspose_svdV1_eq h_proj hS₀ hdS hU1 hV1 hS₀_ne
  rw [Matrix.hadamard_add, hV1, one_hadamard_neg_eq_zero h_gauge, add_zero,
    ← svdSummaryDiagGauge_def] at hdiag_sum
  rw [svdIterU1Asymm_def, ← hoff, ← hdiag_sum, add_comm, one_hadamard_add_offDiagMask_hadamard]

/-- Agreement `svdIterV1Asymm U₀ S₀ V₀ dA = svdV1 V₀ dV` under `1 ⊙ svdV1 V₀ dV = 0`. -/
theorem svdIterV1Asymm_eq_svdV1
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ)
    (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag) (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU)
    (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) (hS₀_nn : ∀ i, 0 ≤ S₀ i i)
    (hS₀_distinct : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV = 0) :
    svdIterV1Asymm U₀ S₀ V₀ dA = svdV1 V₀ dV := by
  have hoff := svd_offDiagMask_svdV1_eq_of_nonneg h_proj hS₀ hdS hU1 hV1 hS₀_nn hS₀_distinct
  rw [svdIterV1Asymm_def, ← hoff, ← zero_add (offDiagMask ι₁ ℂ ⊙ svdV1 V₀ dV), ← h_gauge,
    one_hadamard_add_offDiagMask_hadamard]

/-- Algebraic agreement `svdIterDU U₀ S₀ V₀ dA (svdUTilde2Iter U₀ dU) = dU` under
`1 ⊙ svdV1 V₀ dV = 0`. -/
theorem svdIterDU_eq_dU [DecidableEq n]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ)
    (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag) (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU)
    (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) (hS₀_ne : ∀ i, S₀ i i ≠ 0) (hS₀_nn : ∀ i, 0 ≤ S₀ i i)
    (hS₀_distinct : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV = 0) :
    svdIterDU U₀ S₀ V₀ dA (svdUTilde2Iter U₀ dU) = dU := by
  rw [svdIterDU_def, svdIterU1Asymm_eq_svdU1 h_proj hS₀ hdS hU1 hV1 hS₀_ne hS₀_nn hS₀_distinct
    h_gauge, ← svdIter_dU_split U₀ dU]

/-- Algebraic agreement `svdIterDV U₀ S₀ V₀ dA (svdVTilde2Iter V₀ dV) = dV` under
`1 ⊙ svdV1 V₀ dV = 0`. -/
theorem svdIterDV_eq_dV [DecidableEq m]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ)
    (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag) (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU)
    (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) (hS₀_nn : ∀ i, 0 ≤ S₀ i i)
    (hS₀_distinct : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV = 0) :
    svdIterDV U₀ S₀ V₀ dA (svdVTilde2Iter V₀ dV) = dV := by
  rw [svdIterDV_def, svdIterV1Asymm_eq_svdV1 h_proj hS₀ hdS hU1 hV1 hS₀_nn hS₀_distinct h_gauge,
    ← svdIter_dV_split V₀ dV]
end GaugeAgreement
section CurveSummary
variable {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
  {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
  {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
  {V_perp : ℝ → Matrix m ι₂ ℂ} {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
  {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
  {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}

/-- Curve agreement `svdIterDU (U t₀) (S t₀) (V t₀) dA (svdUTilde2Iter (U t₀) dU) = dU` under
`1 ⊙ svdV1 (V t₀) dV = 0`. -/
theorem svdIterDU_eq_dU_of_isTruncatedSVD [DecidableEq n]
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV = 0) :
    svdIterDU (U t₀) (S t₀) (V t₀) dA (svdUTilde2Iter (U t₀) dU) = dU :=
  svdIterDU_eq_dU
    (svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    h_svd.self_of_nhds.s_isDiag (isDiag_dS_of_isTruncatedSVD h_svd hS)
    (conjTranspose_svdU1_of_isTruncatedSVD h_svd hU)
    (conjTranspose_svdV1_of_isTruncatedSVD h_svd hV) hS₀_ne h_svd.self_of_nhds.s_nonneg
    hS₀_distinct h_gauge

/-- Curve agreement `svdIterDV (U t₀) (S t₀) (V t₀) dA (svdVTilde2Iter (V t₀) dV) = dV` under
`1 ⊙ svdV1 (V t₀) dV = 0`. -/
theorem svdIterDV_eq_dV_of_isTruncatedSVD [DecidableEq m]
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV = 0) :
    svdIterDV (U t₀) (S t₀) (V t₀) dA (svdVTilde2Iter (V t₀) dV) = dV :=
  svdIterDV_eq_dV
    (svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    h_svd.self_of_nhds.s_isDiag (isDiag_dS_of_isTruncatedSVD h_svd hS)
    (conjTranspose_svdU1_of_isTruncatedSVD h_svd hU)
    (conjTranspose_svdV1_of_isTruncatedSVD h_svd hV) h_svd.self_of_nhds.s_nonneg
    hS₀_distinct h_gauge
end CurveSummary
end AntiHermitianAndGauge
section Reconstruction
private lemma svdIter_eq_of_four_blocks {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [DecidableEq n] [DecidableEq m] (U₀ : Matrix n ι₁ ℂ) (V₀ : Matrix m ι₁ ℂ) {X Y : Matrix n m ℂ}
    (h11 : U₀ᴴ * X * V₀ = U₀ᴴ * Y * V₀)
    (h22 : (1 - U₀ * U₀ᴴ) * X * (1 - V₀ * V₀ᴴ) = (1 - U₀ * U₀ᴴ) * Y * (1 - V₀ * V₀ᴴ))
    (h12 : U₀ᴴ * X * (1 - V₀ * V₀ᴴ) = U₀ᴴ * Y * (1 - V₀ * V₀ᴴ))
    (h21 : (1 - U₀ * U₀ᴴ) * X * V₀ = (1 - U₀ * U₀ᴴ) * Y * V₀) : X = Y := by
  have b11 : U₀ * U₀ᴴ * X * V₀ * V₀ᴴ = U₀ * U₀ᴴ * Y * V₀ * V₀ᴴ := by
    simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ U₀ * M * V₀ᴴ) h11
  have b12 : U₀ * U₀ᴴ * X * (1 - V₀ * V₀ᴴ) = U₀ * U₀ᴴ * Y * (1 - V₀ * V₀ᴴ) := by
    simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ U₀ * M) h12
  have b21 : (1 - U₀ * U₀ᴴ) * X * V₀ * V₀ᴴ = (1 - U₀ * U₀ᴴ) * Y * V₀ * V₀ᴴ := by
    simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ M * V₀ᴴ) h21
  rw [svdIter_dA_split_four_blocks X U₀ V₀, svdIter_dA_split_four_blocks Y U₀ V₀, b11, h22, b12,
    b21]
private lemma svdIter_kept_block_reconstructs {n m ι₁ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [DecidableEq ι₁]
    {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
    (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hS₀_pos : ∀ i, 0 < S₀ i i)
    (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j) :
    (svdSummaryDS U₀ V₀ dA).map Complex.ofReal +
      svdIterU1Asymm U₀ S₀ V₀ dA * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdIterV1Asymm U₀ S₀ V₀ dA)ᴴ = U₀ᴴ * dA * V₀ := by
  let M : Matrix ι₁ ι₁ ℂ := U₀ᴴ * dA * V₀
  have hMconj : Mᴴ = V₀ᴴ * dAᴴ * U₀ := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hS₀_nz : ∀ i, S₀ i i ≠ 0 := fun i ↦ (hS₀_pos i).ne'
  rw [svdSummaryDS_map_ofReal, svdIterV1Asymm_isAntiHermitian U₀ hS₀ V₀ dA,
    map_ofReal_eq_diagonal_of_isDiag hS₀]
  ext i j; by_cases hij : i = j
  · subst hij
    have hU1 : svdIterU1Asymm U₀ S₀ V₀ dA i i =
        ((S₀ i i)⁻¹ : ℂ) * ((2 : ℂ)⁻¹ * (M i i - Mᴴ i i)) := by
      rw [svdIterU1Asymm_apply, invSqDiffKernel_apply, ite_eq_left rfl, zero_mul, zero_add,
        svdSummaryDiagGauge_apply, inv_map_ofReal_of_isDiag hS₀ hS₀_nz, diagonal_apply_eq,
        ← hMconj]; rfl
    have hV1 : svdIterV1Asymm U₀ S₀ V₀ dA i i = 0 := by
      rw [svdIterV1Asymm_apply, invSqDiffKernel_apply, ite_eq_left rfl, zero_mul]
    have hne : (S₀ i i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hS₀_nz i)
    simp only [Matrix.add_apply, hadamard_apply, one_apply_eq, one_mul, mul_diagonal,
      Matrix.neg_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← hMconj]
    rw [show (U₀ᴴ * dA * V₀) i i = M i i from rfl, hU1, hV1]; field_simp [hne]; ring
  · have hsq : (S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Ne,
        Complex.ofReal_eq_zero, sub_eq_zero]
      exact fun h ↦ hS₀_ne i j hij ((sq_eq_sq₀ (hS₀_pos i).le (hS₀_pos j).le).mp h.symm)
    have hU1 : svdIterU1Asymm U₀ S₀ V₀ dA i j = (((S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2)⁻¹) *
        (M i j * (S₀ j j : ℂ) + (S₀ i i : ℂ) * Mᴴ i j) := by
      rw [svdIterU1Asymm_apply, svdSummaryDiagGauge_isDiag U₀ hS₀ V₀ dA hij, add_zero,
        invSqDiffKernel_apply, ite_eq_right hij, diag_apply, diag_apply, Matrix.add_apply,
        Matrix.mul_assoc (S₀.map Complex.ofReal) V₀ᴴ,
        Matrix.mul_assoc (S₀.map Complex.ofReal) (V₀ᴴ * dAᴴ) U₀,
        map_ofReal_eq_diagonal_of_isDiag hS₀, mul_diagonal, diagonal_mul, ← hMconj,
        Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    have hV1 : svdIterV1Asymm U₀ S₀ V₀ dA i j = (((S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2)⁻¹) *
        ((S₀ i i : ℂ) * M i j + Mᴴ i j * (S₀ j j : ℂ)) := by
      rw [svdIterV1Asymm_apply, invSqDiffKernel_apply, ite_eq_right hij, diag_apply, diag_apply,
        Matrix.add_apply, Matrix.mul_assoc (S₀.map Complex.ofReal) U₀ᴴ,
        Matrix.mul_assoc (S₀.map Complex.ofReal) (U₀ᴴ * dA) V₀,
        map_ofReal_eq_diagonal_of_isDiag hS₀, diagonal_mul, mul_diagonal, ← hMconj,
        Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    simp only [Matrix.add_apply, hadamard_apply, one_apply_ne hij, zero_mul, zero_add,
      mul_diagonal, Matrix.neg_apply, diagonal_mul]
    rw [hU1, hV1, show (U₀ᴴ * dA * V₀) i j = M i j from rfl]; field_simp [hsq]; ring
section ReconstructMain
variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq n] [DecidableEq m] [DecidableEq ι₁] [DecidableEq ι₂]
  {A₀ : Matrix n m ℂ} {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
  {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
private lemma vTilde2_from_uTilde2_coupled {dA : Matrix n m ℂ}
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hS₀_nz : ∀ i, S₀ i i ≠ 0) {uTilde2 : Matrix n ι₁ ℂ} (hU2_orth : U₀ᴴ * uTilde2 = 0)
    (h_sylv_u : uTilde2 * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * uTilde2 =
      (1 - U₀ * U₀ᴴ) * dA * V₀ * S₀.map Complex.ofReal + A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀) :
    let vTilde2 : Matrix m ι₁ ℂ := (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹ +
      A₀ᴴ * uTilde2 * (S₀.map Complex.ofReal)⁻¹
    V₀ᴴ * vTilde2 = (0 : Matrix ι₁ ι₁ ℂ) ∧
      (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ = vTilde2 * S₀.map Complex.ofReal - A₀ᴴ * uTilde2 ∧
      (1 - U₀ * U₀ᴴ) * dA * V₀ = uTilde2 * S₀.map Complex.ofReal - A₀ * vTilde2 := by
  let vTilde2 : Matrix m ι₁ ℂ := (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹ +
    A₀ᴴ * uTilde2 * (S₀.map Complex.ofReal)⁻¹
  have hVA : V₀ᴴ * A₀ᴴ = S₀.map Complex.ofReal * U₀ᴴ := by
    have hAV : A₀ * V₀ = U₀ * S₀.map Complex.ofReal := by
      rw [h_svd.eq_add, Matrix.add_mul, Matrix.mul_assoc (U₀ * S₀.map Complex.ofReal),
        Matrix.mul_assoc (U_perp₀ * S_perp₀.map Complex.ofReal), h_svd.v_conjTranspose_mul,
        Matrix.mul_one, h_svd.vPerp_conjTranspose_mul_v, Matrix.mul_zero, add_zero]
    simpa only [Matrix.conjTranspose_mul, conjTranspose_map_ofReal_of_isDiag h_svd.s_isDiag,
      Matrix.mul_assoc] using congrArg conjTranspose hAV
  have hV2_orth : V₀ᴴ * vTilde2 = 0 := by
    dsimp only [vTilde2]
    rw [Matrix.mul_add, ← Matrix.mul_assoc V₀ᴴ, ← Matrix.mul_assoc V₀ᴴ, ← Matrix.mul_assoc V₀ᴴ,
      v_conjTranspose_mul_one_sub_v h_svd, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
      zero_add, ← Matrix.mul_assoc V₀ᴴ (A₀ᴴ * uTilde2), ← Matrix.mul_assoc V₀ᴴ A₀ᴴ uTilde2,
      hVA, Matrix.mul_assoc (S₀.map Complex.ofReal) U₀ᴴ, hU2_orth, Matrix.mul_zero, Matrix.zero_mul]
  have h_coupled_v :
      (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ = vTilde2 * S₀.map Complex.ofReal - A₀ᴴ * uTilde2 := by
    dsimp only [vTilde2]
    rw [Matrix.add_mul, Matrix.mul_assoc _ _ (S₀.map Complex.ofReal), Matrix.mul_assoc (A₀ᴴ * _),
      inv_mul_map_ofReal_eq_one h_svd.s_isDiag hS₀_nz, Matrix.mul_one, Matrix.mul_one,
      add_sub_cancel_right]
  have h_coupled_u : (1 - U₀ * U₀ᴴ) * dA * V₀ = uTilde2 * S₀.map Complex.ofReal - A₀ * vTilde2 := by
    have hAv : A₀ * vTilde2 * S₀.map Complex.ofReal =
        A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ + A₀ * A₀ᴴ * uTilde2 := by
      rw [Matrix.mul_assoc A₀ vTilde2, eq_add_of_sub_eq h_coupled_v.symm, Matrix.mul_add,
        ← Matrix.mul_assoc A₀, ← Matrix.mul_assoc A₀, Matrix.mul_assoc A₀ A₀ᴴ]
    have hmul : (uTilde2 * S₀.map Complex.ofReal) * S₀.map Complex.ofReal =
        ((1 - U₀ * U₀ᴴ) * dA * V₀ + A₀ * vTilde2) * S₀.map Complex.ofReal := by
      rw [Matrix.mul_assoc, ← sq, eq_add_of_sub_eq h_sylv_u, Matrix.add_mul, hAv]; abel
    have hinv := congrArg (fun M ↦ M * (S₀.map Complex.ofReal)⁻¹) hmul
    rw [Matrix.mul_assoc (uTilde2 * S₀.map Complex.ofReal),
      Matrix.mul_assoc ((1 - U₀ * U₀ᴴ) * dA * V₀ + A₀ * vTilde2),
      map_ofReal_mul_inv_eq_one h_svd.s_isDiag hS₀_nz, Matrix.mul_one, Matrix.mul_one] at hinv
    exact eq_sub_of_add_eq hinv.symm
  exact ⟨hV2_orth, h_coupled_v, h_coupled_u⟩
private lemma uTilde2_from_vTilde2_coupled {dA : Matrix n m ℂ}
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hS₀_nz : ∀ i, S₀ i i ≠ 0) {vTilde2 : Matrix m ι₁ ℂ} (hV2_orth : V₀ᴴ * vTilde2 = 0)
    (h_sylv_v : vTilde2 * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * vTilde2 =
      (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * S₀.map Complex.ofReal + A₀ᴴ * (1 - U₀ * U₀ᴴ) * dA * V₀) :
    let uTilde2 : Matrix n ι₁ ℂ := (1 - U₀ * U₀ᴴ) * dA * V₀ * (S₀.map Complex.ofReal)⁻¹ +
      A₀ * vTilde2 * (S₀.map Complex.ofReal)⁻¹
    U₀ᴴ * uTilde2 = (0 : Matrix ι₁ ι₁ ℂ) ∧
      (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ = vTilde2 * S₀.map Complex.ofReal - A₀ᴴ * uTilde2 ∧
      (1 - U₀ * U₀ᴴ) * dA * V₀ = uTilde2 * S₀.map Complex.ofReal - A₀ * vTilde2 := by
  have h := vTilde2_from_uTilde2_coupled (isTruncatedSVD_conjTranspose h_svd) hS₀_nz
    hV2_orth (dA := dAᴴ) (by simpa only [Matrix.conjTranspose_conjTranspose] using h_sylv_v)
  simpa only [Matrix.conjTranspose_conjTranspose, and_comm, and_left_comm] using h

/-- General reconstruction theorem for the iterative summary formulas (lines 531–538) for arbitrary
rectangular matrices, requiring no `U_perp` or `V_perp` completeness assumptions. -/
theorem svdIter_reconstructs_dA (dA : Matrix n m ℂ)
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hS₀_pos : ∀ i, 0 < S₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    {uTilde2 : Matrix n ι₁ ℂ} {vTilde2 : Matrix m ι₁ ℂ}
    (hU2_orth : U₀ᴴ * uTilde2 = 0) (hV2_orth : V₀ᴴ * vTilde2 = 0)
    (h_coupled_v : (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ = vTilde2 * S₀.map Complex.ofReal - A₀ᴴ * uTilde2)
    (h_coupled_u : (1 - U₀ * U₀ᴴ) * dA * V₀ = uTilde2 * S₀.map Complex.ofReal - A₀ * vTilde2)
    {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ} {dV_perp : Matrix m ι₂ ℂ}
    (h_discarded : (1 - U₀ * U₀ᴴ) * dA * (1 - V₀ * V₀ᴴ) =
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        (1 - U₀ * U₀ᴴ) * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * (1 - V₀ * V₀ᴴ))
    (h_crossU : (svdIterDU U₀ S₀ V₀ dA uTilde2)ᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0)
    (h_crossV : dV_perpᴴ * V₀ + V_perp₀ᴴ * svdIterDV U₀ S₀ V₀ dA vTilde2 = 0) :
    (svdIterDU U₀ S₀ V₀ dA uTilde2)ᴴ * U₀ + U₀ᴴ * svdIterDU U₀ S₀ V₀ dA uTilde2 = 0 ∧
      (svdIterDV U₀ S₀ V₀ dA vTilde2)ᴴ * V₀ + V₀ᴴ * svdIterDV U₀ S₀ V₀ dA vTilde2 = 0 ∧
      dA = svdIterDU U₀ S₀ V₀ dA uTilde2 * S₀.map Complex.ofReal * V₀ᴴ +
        U₀ * (svdSummaryDS U₀ V₀ dA).map Complex.ofReal * V₀ᴴ +
        U₀ * S₀.map Complex.ofReal * (svdIterDV U₀ S₀ V₀ dA vTilde2)ᴴ +
        dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ := by
  let dU_rec := svdIterDU U₀ S₀ V₀ dA uTilde2; let dS_rec := svdSummaryDS U₀ V₀ dA
  let dV_rec := svdIterDV U₀ S₀ V₀ dA vTilde2
  refine ⟨svdIterDU_conjTranspose_mul_add U₀ h_svd.s_isDiag V₀ dA h_svd.u_conjTranspose_mul
      hU2_orth,
    svdIterDV_conjTranspose_mul_add U₀ h_svd.s_isDiag V₀ dA h_svd.v_conjTranspose_mul hV2_orth, ?_⟩
  let RHS : Matrix n m ℂ := dU_rec * S₀.map Complex.ofReal * V₀ᴴ +
    U₀ * dS_rec.map Complex.ofReal * V₀ᴴ + U₀ * S₀.map Complex.ofReal * dV_recᴴ +
    dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
    U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
    U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ
  have hU1_rec : svdU1 U₀ dU_rec = svdIterU1Asymm U₀ S₀ V₀ dA := by
    rw [svdU1_def, show dU_rec = svdIterDU U₀ S₀ V₀ dA uTilde2 from rfl, svdIterDU_def,
      Matrix.mul_add, ← Matrix.mul_assoc, h_svd.u_conjTranspose_mul, Matrix.one_mul, hU2_orth,
      add_zero]
  have hV1_rec : svdV1 V₀ dV_rec = svdIterV1Asymm U₀ S₀ V₀ dA := by
    rw [svdV1_def, show dV_rec = svdIterDV U₀ S₀ V₀ dA vTilde2 from rfl, svdIterDV_def,
      Matrix.mul_add, ← Matrix.mul_assoc, h_svd.v_conjTranspose_mul, Matrix.one_mul, hV2_orth,
      add_zero]
  have hu_proj : (1 - U₀ * U₀ᴴ) * dU_rec = uTilde2 := by
    rw [show dU_rec = svdIterDU U₀ S₀ V₀ dA uTilde2 from rfl, svdIterDU_def, Matrix.mul_add,
      ← Matrix.mul_assoc, one_sub_u_mul_u h_svd, Matrix.zero_mul, zero_add, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, hU2_orth, Matrix.mul_zero, sub_zero]
  have hv_proj : (1 - V₀ * V₀ᴴ) * dV_rec = vTilde2 := by
    rw [show dV_rec = svdIterDV U₀ S₀ V₀ dA vTilde2 from rfl, svdIterDV_def, Matrix.mul_add,
      ← Matrix.mul_assoc, one_sub_v_mul_v h_svd, Matrix.zero_mul, zero_add, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, hV2_orth, Matrix.mul_zero, sub_zero]
  refine svdIter_eq_of_four_blocks U₀ V₀ ?_ ?_ ?_ ?_
  · rw [svd_u_conjTranspose_mul_dA_mul_v h_svd (rfl : RHS = RHS), hU1_rec, hV1_rec]
    exact (svdIter_kept_block_reconstructs dA h_svd.s_isDiag hS₀_pos hS₀_ne).symm
  · rw [svdIter_one_sub_u_mul_dA_mul_one_sub_v h_svd (rfl : RHS = RHS), h_discarded]
  · have hconj := congrArg conjTranspose h_coupled_v
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, conjTranspose_map_ofReal_of_isDiag h_svd.s_isDiag,
      Matrix.mul_assoc] at hconj
    rw [← Matrix.mul_assoc U₀ᴴ dA] at hconj
    have h_dV_proj : dV_recᴴ * (1 - V₀ * V₀ᴴ) = vTilde2ᴴ := by
      simpa only [Matrix.conjTranspose_mul, one_sub_conjTranspose] using
        congrArg conjTranspose hv_proj
    have h_uT2_A : uTilde2ᴴ * A₀ = dU_recᴴ * U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ := by
      have hdU_proj : dU_recᴴ * U_perp₀ = uTilde2ᴴ * U_perp₀ := by
        rw [show dU_rec = svdIterDU U₀ S₀ V₀ dA uTilde2 from rfl, svdIterDU_def, conjTranspose_add,
          Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_assoc,
          h_svd.u_conjTranspose_mul_uPerp, Matrix.mul_zero, zero_add]
      have hu2_proj : uTilde2ᴴ * (1 - U₀ * U₀ᴴ) = uTilde2ᴴ := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          (conjTranspose_mul_eq_zero_iff U₀ uTilde2).mpr hU2_orth, Matrix.zero_mul, sub_zero]
      rw [hdU_proj, Matrix.mul_assoc uTilde2ᴴ U_perp₀,
        Matrix.mul_assoc uTilde2ᴴ (U_perp₀ * S_perp₀.map Complex.ofReal),
        svdIter_one_sub_u_mul_A h_svd, ← Matrix.mul_assoc uTilde2ᴴ, hu2_proj]
    rw [svdIter_u_conjTranspose_mul_dA_mul_one_sub_v h_svd (rfl : RHS = RHS) h_crossU,
      Matrix.mul_assoc (S₀.map Complex.ofReal), h_dV_proj, ← h_uT2_A]; exact hconj
  · rw [svdIter_one_sub_u_mul_dA_mul_v h_svd (rfl : RHS = RHS) h_crossV, hu_proj,
      svdIter_A_mul_one_sub_v h_svd, Matrix.mul_assoc A₀, hv_proj, h_coupled_u]

/-- Reconstruction theorem from any solution `uTilde2` of the constrained `u`-Sylvester equation
(line 542) and its recovery `vTilde2` via line 543. -/
theorem svdIter_reconstructs_dA_of_sylvester_u (dA : Matrix n m ℂ)
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hS₀_pos : ∀ i, 0 < S₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    {uTilde2 : Matrix n ι₁ ℂ} (hU2_orth : U₀ᴴ * uTilde2 = 0)
    (h_sylv_u : uTilde2 * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * uTilde2 =
      (1 - U₀ * U₀ᴴ) * dA * V₀ * S₀.map Complex.ofReal + A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀)
    {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ} {dV_perp : Matrix m ι₂ ℂ}
    (h_discarded : (1 - U₀ * U₀ᴴ) * dA * (1 - V₀ * V₀ᴴ) =
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        (1 - U₀ * U₀ᴴ) * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * (1 - V₀ * V₀ᴴ))
    (h_crossU : (svdIterDU U₀ S₀ V₀ dA uTilde2)ᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0)
    (h_crossV : dV_perpᴴ * V₀ + V_perp₀ᴴ * svdIterDV U₀ S₀ V₀ dA
      ((1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹ +
        A₀ᴴ * uTilde2 * (S₀.map Complex.ofReal)⁻¹) = 0) :
    let vTilde2 := (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹ +
      A₀ᴴ * uTilde2 * (S₀.map Complex.ofReal)⁻¹
    let dU_rec := svdIterDU U₀ S₀ V₀ dA uTilde2; let dS_rec := svdSummaryDS U₀ V₀ dA
    let dV_rec := svdIterDV U₀ S₀ V₀ dA vTilde2
    V₀ᴴ * vTilde2 = 0 ∧ dU_recᴴ * U₀ + U₀ᴴ * dU_rec = 0 ∧ dV_recᴴ * V₀ + V₀ᴴ * dV_rec = 0 ∧
      dA = dU_rec * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS_rec.map Complex.ofReal * V₀ᴴ +
        U₀ * S₀.map Complex.ofReal * dV_recᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ := by
  dsimp only; obtain ⟨hV2_orth, h_cv, h_cu⟩ :=
    vTilde2_from_uTilde2_coupled h_svd (fun i ↦ (hS₀_pos i).ne') hU2_orth h_sylv_u
  obtain ⟨h1, h2, h3⟩ := svdIter_reconstructs_dA dA h_svd hS₀_pos hS₀_ne hU2_orth hV2_orth h_cv h_cu
    h_discarded h_crossU h_crossV
  exact ⟨hV2_orth, h1, h2, h3⟩

/-- Dual reconstruction theorem from any solution `vTilde2` of the constrained `v`-Sylvester
equation (line 547) and its recovery `uTilde2` via line 548. -/
theorem svdIter_reconstructs_dA_of_sylvester_v (dA : Matrix n m ℂ)
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hS₀_pos : ∀ i, 0 < S₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    {vTilde2 : Matrix m ι₁ ℂ} (hV2_orth : V₀ᴴ * vTilde2 = 0)
    (h_sylv_v : vTilde2 * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * vTilde2 =
      (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * S₀.map Complex.ofReal + A₀ᴴ * (1 - U₀ * U₀ᴴ) * dA * V₀)
    {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ} {dV_perp : Matrix m ι₂ ℂ}
    (h_discarded : (1 - U₀ * U₀ᴴ) * dA * (1 - V₀ * V₀ᴴ) =
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        (1 - U₀ * U₀ᴴ) * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * (1 - V₀ * V₀ᴴ))
    (h_crossU : (svdIterDU U₀ S₀ V₀ dA ((1 - U₀ * U₀ᴴ) * dA * V₀ * (S₀.map Complex.ofReal)⁻¹ +
        A₀ * vTilde2 * (S₀.map Complex.ofReal)⁻¹))ᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0)
    (h_crossV : dV_perpᴴ * V₀ + V_perp₀ᴴ * svdIterDV U₀ S₀ V₀ dA vTilde2 = 0) :
    let uTilde2 := (1 - U₀ * U₀ᴴ) * dA * V₀ * (S₀.map Complex.ofReal)⁻¹ +
      A₀ * vTilde2 * (S₀.map Complex.ofReal)⁻¹
    let dU_rec := svdIterDU U₀ S₀ V₀ dA uTilde2; let dS_rec := svdSummaryDS U₀ V₀ dA
    let dV_rec := svdIterDV U₀ S₀ V₀ dA vTilde2
    U₀ᴴ * uTilde2 = 0 ∧ dU_recᴴ * U₀ + U₀ᴴ * dU_rec = 0 ∧ dV_recᴴ * V₀ + V₀ᴴ * dV_rec = 0 ∧
      dA = dU_rec * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS_rec.map Complex.ofReal * V₀ᴴ +
        U₀ * S₀.map Complex.ofReal * dV_recᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ := by
  dsimp only; obtain ⟨hU2_orth, h_cv, h_cu⟩ :=
    uTilde2_from_vTilde2_coupled h_svd (fun i ↦ (hS₀_pos i).ne') hV2_orth h_sylv_v
  obtain ⟨h1, h2, h3⟩ := svdIter_reconstructs_dA dA h_svd hS₀_pos hS₀_ne hU2_orth hV2_orth h_cv h_cu
    h_discarded h_crossU h_crossV
  exact ⟨hU2_orth, h1, h2, h3⟩

/-- Curve corollary of `svdIter_reconstructs_dA` along any differentiable truncated SVD
curve with positive distinct kept singular values. -/
theorem svdIter_reconstructs_dA_of_isTruncatedSVD
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
    {V_perp : ℝ → Matrix m ι₂ ℂ} {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
    {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
    {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_pos : ∀ i, 0 < S t₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j) :
    let dU_rec := svdIterDU (U t₀) (S t₀) (V t₀) dA (svdUTilde2Iter (U t₀) dU)
    let dS_rec := svdSummaryDS (U t₀) (V t₀) dA
    let dV_rec := svdIterDV (U t₀) (S t₀) (V t₀) dA (svdVTilde2Iter (V t₀) dV)
    dU_recᴴ * U t₀ + (U t₀)ᴴ * dU_rec = 0 ∧ dV_recᴴ * V t₀ + (V t₀)ᴴ * dV_rec = 0 ∧
      dU_recᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0 ∧
      dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * dV_rec = 0 ∧
      dA = dU_rec * (S t₀).map Complex.ofReal * (V t₀)ᴴ +
        U t₀ * dS_rec.map Complex.ofReal * (V t₀)ᴴ + U t₀ * (S t₀).map Complex.ofReal * dV_recᴴ +
        dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
        U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
        U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ := by
  dsimp only; have hsvd₀ := h_svd.self_of_nhds
  have hdA := isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp
  have hcrossU : (svdIterDU (U t₀) (S t₀) (V t₀) dA (svdUTilde2Iter (U t₀) dU))ᴴ * U_perp t₀ +
      (U t₀)ᴴ * dU_perp = 0 := by
    rw [show (svdIterDU (U t₀) (S t₀) (V t₀) dA (svdUTilde2Iter (U t₀) dU))ᴴ * U_perp t₀ =
      dUᴴ * U_perp t₀ by
      rw [svdIterDU_def, conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul,
        Matrix.mul_assoc, hsvd₀.u_conjTranspose_mul_uPerp, Matrix.mul_zero, zero_add,
        svdUTilde2Iter_def, Matrix.conjTranspose_mul, one_sub_conjTranspose, Matrix.mul_assoc,
        one_sub_u_mul_uPerp hsvd₀]]
    exact dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp
  have hcrossV : dV_perpᴴ * V t₀ +
      (V_perp t₀)ᴴ * svdIterDV (U t₀) (S t₀) (V t₀) dA (svdVTilde2Iter (V t₀) dV) = 0 := by
    rw [show (V_perp t₀)ᴴ * svdIterDV (U t₀) (S t₀) (V t₀) dA (svdVTilde2Iter (V t₀) dV) =
      (V_perp t₀)ᴴ * dV by
      rw [svdIterDV_def, Matrix.mul_add, ← Matrix.mul_assoc, hsvd₀.vPerp_conjTranspose_mul_v,
        Matrix.zero_mul, zero_add, svdVTilde2Iter_def, ← Matrix.mul_assoc, Matrix.mul_sub,
        Matrix.mul_one, ← Matrix.mul_assoc, hsvd₀.vPerp_conjTranspose_mul_v, Matrix.zero_mul,
        sub_zero]]
    exact dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp
  obtain ⟨hU_orth, hV_orth, hdA_eq⟩ := svdIter_reconstructs_dA dA hsvd₀ hS₀_pos hS₀_ne
    (u_conjTranspose_mul_svdUTilde2Iter hsvd₀.u_conjTranspose_mul)
    (v_conjTranspose_mul_svdVTilde2Iter hsvd₀.v_conjTranspose_mul)
    (svdIter_one_sub_v_mul_dA_conjTranspose_mul_u hsvd₀ hdA
      (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp))
    (svdIter_one_sub_u_mul_dA_mul_v_coupled hsvd₀ hdA
      (dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp))
    (svdIter_one_sub_u_mul_dA_mul_one_sub_v hsvd₀ hdA) hcrossU hcrossV
  exact ⟨hU_orth, hV_orth, hcrossU, hcrossV, hdA_eq⟩
end ReconstructMain
end Reconstruction
end Section25Summary
end Papers.arxiv_2511_14651
