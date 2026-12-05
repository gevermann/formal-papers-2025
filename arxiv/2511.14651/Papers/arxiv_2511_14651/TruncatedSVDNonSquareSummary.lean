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

public import Papers.arxiv_2511_14651.TruncatedSVDNonSquare
public import Papers.arxiv_2511_14651.TruncatedSVDSquareSummary

/-!
# Truncated Singular Value Decomposition: Non-Square Summary & Reconstruction

Asymmetric-gauge summary formulas and full `dA` reconstruction theorems for both the tall (`n > m`)
and wide (`n < m`) regimes in Section 2.4 (lines 422–445) of Jan Naumann, *Derivative of the
truncated singular value and eigen decomposition* (`arXiv:2511.14651`).

## Main declarations

- `svdNonSquareU1Asymm`, `svdNonSquareV1Asymm`, `svdNonSquareDUTall`, `svdNonSquareDVTall`,
  `svdNonSquareDUWide`, `svdNonSquareDVWide`.
- `svdNonSquareTall_reconstructs_dA`, `svdNonSquareTall_reconstructs_dA_of_isTallTruncatedSVD`,
  `svdNonSquareWide_reconstructs_dA`, `svdNonSquareWide_reconstructs_dA_of_isWideTruncatedSVD`.

## Source correspondence & errata

Correspondence with `main.tex`: Section 2.4 Summary (lines 422–445).
Errata: line 442 writes `\mathbb{1}_n` inside
`(\mathbb{1}_n - V V^\dagger - V_\perp V_\perp^\dagger) \dd A^\dagger U S^{-1}`; since
`V V^\dagger, V_\perp V_\perp^\dagger \in \mathbb{C}^{m \times m}`, this is repaired to
`(1 : Matrix m m ℂ) - V₀ * V₀ᴴ - V_perp₀ * V_perp₀ᴴ`.
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix
open scoped Matrix
open Filter Topology

section Section24SummaryAndReconstruction
section Helpers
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

private lemma tall_dA_deriv {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
    {V_perp : ℝ → Matrix m ι₂ ℂ} {U_top : ℝ → Matrix n ι₃ ℂ}
    {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
    {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
    {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t)
      (S t) (V t) (U_perp t) (S_perp t) (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀)
    (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    dA = dU * (S t₀).map Complex.ofReal * (V t₀)ᴴ + U t₀ * dS.map Complex.ofReal * (V t₀)ᴴ +
      U t₀ * (S t₀).map Complex.ofReal * dVᴴ +
      dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ :=
  isTruncatedSVD_hasDerivAt_eq (h_tall.mono fun _ ht ↦ ht.toIsTruncatedSVD)
    hA hU hS hV hU_perp hS_perp hV_perp

private lemma wide_dA_deriv {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
    {V_perp : ℝ → Matrix m ι₂ ℂ} {V_top : ℝ → Matrix m ι₃ ℂ}
    {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
    {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
    {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t)
      (S t) (V t) (U_perp t) (S_perp t) (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀)
    (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    dA = dU * (S t₀).map Complex.ofReal * (V t₀)ᴴ + U t₀ * dS.map Complex.ofReal * (V t₀)ᴴ +
      U t₀ * (S t₀).map Complex.ofReal * dVᴴ +
      dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ :=
  isTruncatedSVD_hasDerivAt_eq (h_wide.mono fun _ ht ↦ ht.toIsTruncatedSVD)
    hA hU hS hV hU_perp hS_perp hV_perp
end Helpers
section SummaryDefs
variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
  (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ)
/-- Asymmetric-gauge summary formula for `svdU1` in the non-square case (line 432). -/
noncomputable def svdNonSquareU1Asymm [DecidableEq ι₁] (dA : Matrix n m ℂ) : Matrix ι₁ ι₁ ℂ :=
  invSqDiffKernel (diag S₀) ⊙ (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal +
    S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) + svdSummaryDiagGauge U₀ S₀ V₀ dA
/-- Defining formula for `svdNonSquareU1Asymm`. -/
theorem svdNonSquareU1Asymm_def [DecidableEq ι₁] (dA : Matrix n m ℂ) :
    svdNonSquareU1Asymm U₀ S₀ V₀ dA = invSqDiffKernel (diag S₀) ⊙ (U₀ᴴ * dA * V₀ *
      S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) +
      svdSummaryDiagGauge U₀ S₀ V₀ dA := rfl
/-- Entrywise evaluation of `svdNonSquareU1Asymm`. -/ @[simp, grind =]
theorem svdNonSquareU1Asymm_apply [DecidableEq ι₁] (dA : Matrix n m ℂ) (i j : ι₁) :
    svdNonSquareU1Asymm U₀ S₀ V₀ dA i j = invSqDiffKernel (diag S₀) i j * (U₀ᴴ * dA * V₀ *
      S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) i j +
      svdSummaryDiagGauge U₀ S₀ V₀ dA i j := by
  rw [svdNonSquareU1Asymm_def, Matrix.add_apply, hadamard_apply]
/-- Asymmetric-gauge summary formula for `svdV1` in the non-square case (line 433). -/
noncomputable def svdNonSquareV1Asymm [DecidableEq ι₁] (dA : Matrix n m ℂ) : Matrix ι₁ ι₁ ℂ :=
  invSqDiffKernel (diag S₀) ⊙
    (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal)
/-- Defining formula for `svdNonSquareV1Asymm`. -/
theorem svdNonSquareV1Asymm_def [DecidableEq ι₁] (dA : Matrix n m ℂ) :
    svdNonSquareV1Asymm U₀ S₀ V₀ dA = invSqDiffKernel (diag S₀) ⊙
      (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) := rfl
/-- Entrywise evaluation of `svdNonSquareV1Asymm`. -/ @[simp, grind =]
theorem svdNonSquareV1Asymm_apply [DecidableEq ι₁] (dA : Matrix n m ℂ) (i j : ι₁) :
    svdNonSquareV1Asymm U₀ S₀ V₀ dA i j = invSqDiffKernel (diag S₀) i j *
      (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) i j := by
  rw [svdNonSquareV1Asymm_def, hadamard_apply]
variable [Fintype ι₂] (U_perp₀ : Matrix n ι₂ ℂ) (S_perp₀ : Matrix ι₂ ι₂ ℝ)
  (V_perp₀ : Matrix m ι₂ ℂ) (dA : Matrix n m ℂ)
/-- Asymmetric-gauge summary formula for `dU` in the tall case (`n > m`, line 427). -/
noncomputable def svdNonSquareDUTall [DecidableEq n] [DecidableEq ι₁] : Matrix n ι₁ ℂ :=
  U₀ * svdNonSquareU1Asymm U₀ S₀ V₀ dA +
    U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA +
    ((1 : Matrix n n ℂ) - U₀ * U₀ᴴ - U_perp₀ * U_perp₀ᴴ) * dA * V₀ * (S₀.map Complex.ofReal)⁻¹
/-- Defining formula for `svdNonSquareDUTall`. -/
theorem svdNonSquareDUTall_def [DecidableEq n] [DecidableEq ι₁] :
    svdNonSquareDUTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = U₀ * svdNonSquareU1Asymm U₀ S₀ V₀ dA +
      U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA +
      ((1 : Matrix n n ℂ) - U₀ * U₀ᴴ - U_perp₀ * U_perp₀ᴴ) * dA * V₀ *
        (S₀.map Complex.ofReal)⁻¹ := rfl
/-- Entrywise evaluation of `svdNonSquareDUTall`. -/ @[simp, grind =]
theorem svdNonSquareDUTall_apply [DecidableEq n] [DecidableEq ι₁] (i : n) (j : ι₁) :
    svdNonSquareDUTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA i j =
      (U₀ * svdNonSquareU1Asymm U₀ S₀ V₀ dA +
        U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA +
        ((1 : Matrix n n ℂ) - U₀ * U₀ᴴ - U_perp₀ * U_perp₀ᴴ) * dA * V₀ *
          (S₀.map Complex.ofReal)⁻¹) i j := rfl
/-- Asymmetric-gauge summary formula for `dV` in the tall case (`n > m`, line 428). -/
noncomputable def svdNonSquareDVTall [DecidableEq ι₁] : Matrix m ι₁ ℂ :=
  V₀ * svdNonSquareV1Asymm U₀ S₀ V₀ dA + V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
/-- Defining formula for `svdNonSquareDVTall`. -/
theorem svdNonSquareDVTall_def [DecidableEq ι₁] :
    svdNonSquareDVTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = V₀ * svdNonSquareV1Asymm U₀ S₀ V₀ dA +
      V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := rfl
/-- Entrywise evaluation of `svdNonSquareDVTall`. -/ @[simp, grind =]
theorem svdNonSquareDVTall_apply [DecidableEq ι₁] (i : m) (j : ι₁) :
    svdNonSquareDVTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA i j =
      (V₀ * svdNonSquareV1Asymm U₀ S₀ V₀ dA +
        V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA) i j := rfl
/-- Asymmetric-gauge summary formula for `dU` in the wide case (`n < m`, line 441). -/
noncomputable def svdNonSquareDUWide [DecidableEq ι₁] : Matrix n ι₁ ℂ :=
  U₀ * svdNonSquareU1Asymm U₀ S₀ V₀ dA + U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
/-- Defining formula for `svdNonSquareDUWide`. -/
theorem svdNonSquareDUWide_def [DecidableEq ι₁] :
    svdNonSquareDUWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = U₀ * svdNonSquareU1Asymm U₀ S₀ V₀ dA +
      U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := rfl
/-- Entrywise evaluation of `svdNonSquareDUWide`. -/ @[simp, grind =]
theorem svdNonSquareDUWide_apply [DecidableEq ι₁] (i : n) (j : ι₁) :
    svdNonSquareDUWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA i j =
      (U₀ * svdNonSquareU1Asymm U₀ S₀ V₀ dA +
        U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA) i j := rfl
/-- Repaired asymmetric-gauge summary formula for `dV` in the wide case (`n < m`, line 442). -/
noncomputable def svdNonSquareDVWide [DecidableEq m] [DecidableEq ι₁] : Matrix m ι₁ ℂ :=
  V₀ * svdNonSquareV1Asymm U₀ S₀ V₀ dA +
    V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA +
    ((1 : Matrix m m ℂ) - V₀ * V₀ᴴ - V_perp₀ * V_perp₀ᴴ) * dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹
/-- Defining formula for `svdNonSquareDVWide`. -/
theorem svdNonSquareDVWide_def [DecidableEq m] [DecidableEq ι₁] :
    svdNonSquareDVWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = V₀ * svdNonSquareV1Asymm U₀ S₀ V₀ dA +
      V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA +
      ((1 : Matrix m m ℂ) - V₀ * V₀ᴴ - V_perp₀ * V_perp₀ᴴ) * dAᴴ * U₀ *
        (S₀.map Complex.ofReal)⁻¹ := rfl
/-- Entrywise evaluation of `svdNonSquareDVWide`. -/ @[simp, grind =]
theorem svdNonSquareDVWide_apply [DecidableEq m] [DecidableEq ι₁] (i : m) (j : ι₁) :
    svdNonSquareDVWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA i j =
      (V₀ * svdNonSquareV1Asymm U₀ S₀ V₀ dA +
        V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA +
        ((1 : Matrix m m ℂ) - V₀ * V₀ᴴ - V_perp₀ * V_perp₀ᴴ) * dAᴴ * U₀ *
          (S₀.map Complex.ofReal)⁻¹) i j := rfl
end SummaryDefs
private lemma invSqDiffKernel_conjTranspose_local {ι : Type*} [DecidableEq ι] (s : ι → ℝ) :
    (invSqDiffKernel s)ᴴ = -invSqDiffKernel s := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · have hne : j ≠ i := Ne.symm hij
    simp only [conjTranspose_apply, Matrix.neg_apply, invSqDiffKernel_apply, hne, hij, ↓reduceIte,
      star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← neg_sub (s j ^ 2) (s i ^ 2), Complex.ofReal_neg, inv_neg]
private lemma invSqDiffKernel_hadamard_antiHerm {ι : Type*} [DecidableEq ι] (s : ι → ℝ)
    {B : Matrix ι ι ℂ} (hB : Bᴴ = B) : (invSqDiffKernel s ⊙ B)ᴴ = -(invSqDiffKernel s ⊙ B) := by
  rw [conjTranspose_hadamard, hB, invSqDiffKernel_conjTranspose_local, hadamard_comm]; ext i j; simp
private lemma compProj_mul_left {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq ι₁] {U₀ : Matrix n ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ}
    (hU : U₀ᴴ * U₀ = 1) (hUUp : U₀ᴴ * U_perp₀ = 0) :
    U₀ᴴ * ((1 : Matrix n n ℂ) - U₀ * U₀ᴴ - U_perp₀ * U_perp₀ᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    ← Matrix.mul_assoc, hUUp, Matrix.zero_mul, sub_self, zero_sub, neg_zero]

section AntiHermitianAndTangentOrthogonality
variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [DecidableEq ι₁]
private lemma herm_add_conj {ι : Type*} (X : Matrix ι ι ℂ) : (X + Xᴴ)ᴴ = X + Xᴴ := by
  simp only [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
/-- `svdNonSquareU1Asymm` is anti-Hermitian whenever `S₀` is diagonal. -/
theorem svdNonSquareU1Asymm_isAntiHermitian (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (svdNonSquareU1Asymm U₀ S₀ V₀ dA)ᴴ = -svdNonSquareU1Asymm U₀ S₀ V₀ dA := by
  have hB : (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀)ᴴ =
      U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀ := by
    simpa only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_map_ofReal_of_isDiag hS₀, Matrix.mul_assoc] using
      herm_add_conj (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal)
  rw [svdNonSquareU1Asymm_def, conjTranspose_add, invSqDiffKernel_hadamard_antiHerm _ hB,
    svdSummaryDiagGauge_isAntiHermitian U₀ hS₀ V₀ dA, neg_add]
/-- `svdNonSquareV1Asymm` is anti-Hermitian whenever `S₀` is diagonal. -/
theorem svdNonSquareV1Asymm_isAntiHermitian (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (svdNonSquareV1Asymm U₀ S₀ V₀ dA)ᴴ = -svdNonSquareV1Asymm U₀ S₀ V₀ dA := by
  have hB : (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal)ᴴ =
      S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal := by
    simpa only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_map_ofReal_of_isDiag hS₀, Matrix.mul_assoc] using
      herm_add_conj (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀)
  rw [svdNonSquareV1Asymm_def, invSqDiffKernel_hadamard_antiHerm _ hB]
private lemma left_orth_two_term {k l ι₂ : Type*} [Fintype k] [Fintype l] [Fintype ι₂]
    [DecidableEq l] {W₀ : Matrix k l ℂ} {W_perp₀ : Matrix k ι₂ ℂ} {M₁ : Matrix l l ℂ}
    {M₂ : Matrix ι₂ l ℂ} (hW : W₀ᴴ * W₀ = 1) (hWWp : W₀ᴴ * W_perp₀ = 0) :
    W₀ᴴ * (W₀ * M₁ + W_perp₀ * M₂) = M₁ := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hW, Matrix.one_mul, ← Matrix.mul_assoc, hWWp,
    Matrix.zero_mul, add_zero]
private lemma left_orth_three_term {k l ι₂ : Type*} [Fintype k] [Fintype l] [Fintype ι₂]
    [DecidableEq k] [DecidableEq l] {W₀ : Matrix k l ℂ} {W_perp₀ : Matrix k ι₂ ℂ}
    {M₁ : Matrix l l ℂ} {M₂ : Matrix ι₂ l ℂ} {R : Matrix k l ℂ} (hW : W₀ᴴ * W₀ = 1)
    (hWWp : W₀ᴴ * W_perp₀ = 0) :
    W₀ᴴ * (W₀ * M₁ + W_perp₀ * M₂ +
      ((1 : Matrix k k ℂ) - W₀ * W₀ᴴ - W_perp₀ * W_perp₀ᴴ) * R) = M₁ := by
  rw [Matrix.mul_add, left_orth_two_term hW hWWp, ← Matrix.mul_assoc, compProj_mul_left hW hWWp,
    Matrix.zero_mul, add_zero]
private lemma right_orth_two_term {k l ι₂ : Type*} [Fintype k] [Fintype l] [Fintype ι₂]
    [DecidableEq ι₂] {W₀ : Matrix k l ℂ} {W_perp₀ : Matrix k ι₂ ℂ} {M₁ : Matrix l l ℂ}
    {M₂ : Matrix ι₂ l ℂ} (hWpW : W_perp₀ᴴ * W₀ = 0) (hWp : W_perp₀ᴴ * W_perp₀ = 1) :
    W_perp₀ᴴ * (W₀ * M₁ + W_perp₀ * M₂) = M₂ := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hWpW, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, hWp,
    Matrix.one_mul]
private lemma right_orth_three_term {k l ι₂ : Type*} [Fintype k] [Fintype l] [Fintype ι₂]
    [DecidableEq k] [DecidableEq ι₂] {W₀ : Matrix k l ℂ} {W_perp₀ : Matrix k ι₂ ℂ}
    {M₁ : Matrix l l ℂ} {M₂ : Matrix ι₂ l ℂ} {R : Matrix k l ℂ} (hWpW : W_perp₀ᴴ * W₀ = 0)
    (hWp : W_perp₀ᴴ * W_perp₀ = 1) :
    W_perp₀ᴴ * (W₀ * M₁ + W_perp₀ * M₂ +
      ((1 : Matrix k k ℂ) - W₀ * W₀ᴴ - W_perp₀ * W_perp₀ᴴ) * R) = M₂ := by
  have hP := compProj_mul_left hWp hWpW; rw [sub_right_comm] at hP
  rw [Matrix.mul_add, right_orth_two_term hWpW hWp, ← Matrix.mul_assoc, hP, Matrix.zero_mul,
    add_zero]
private lemma tangent_orth_two_term {k l ι₂ : Type*} [Fintype k] [Fintype l] [Fintype ι₂]
    [DecidableEq l] {W₀ : Matrix k l ℂ} {W_perp₀ : Matrix k ι₂ ℂ} {M₁ : Matrix l l ℂ}
    {M₂ : Matrix ι₂ l ℂ} (hM1 : M₁ᴴ = -M₁) (hW : W₀ᴴ * W₀ = 1) (hWWp : W₀ᴴ * W_perp₀ = 0) :
    (W₀ * M₁ + W_perp₀ * M₂)ᴴ * W₀ + W₀ᴴ * (W₀ * M₁ + W_perp₀ * M₂) = 0 := by
  have hL := left_orth_two_term (M₁ := M₁) (M₂ := M₂) hW hWWp; have hR := congrArg conjTranspose hL
  simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose] at hR
  rw [hR, hL, hM1, neg_add_cancel]
private lemma tangent_orth_three_term {k l ι₂ : Type*} [Fintype k] [Fintype l] [Fintype ι₂]
    [DecidableEq k] [DecidableEq l] {W₀ : Matrix k l ℂ} {W_perp₀ : Matrix k ι₂ ℂ}
    {M₁ : Matrix l l ℂ} {M₂ : Matrix ι₂ l ℂ} {R : Matrix k l ℂ} (hM1 : M₁ᴴ = -M₁)
    (hW : W₀ᴴ * W₀ = 1) (hWWp : W₀ᴴ * W_perp₀ = 0) :
    let P := (1 : Matrix k k ℂ) - W₀ * W₀ᴴ - W_perp₀ * W_perp₀ᴴ
    (W₀ * M₁ + W_perp₀ * M₂ + P * R)ᴴ * W₀ + W₀ᴴ * (W₀ * M₁ + W_perp₀ * M₂ + P * R) = 0 := by
  intro P; have hL := left_orth_three_term (M₁ := M₁) (M₂ := M₂) (R := R) hW hWWp
  have hR := congrArg conjTranspose hL
  simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose] at hR
  dsimp only [P]; rw [hR, hL, hM1, neg_add_cancel]
section TangentOrth
variable [Fintype ι₂] (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ)
  (U_perp₀ : Matrix n ι₂ ℂ) (S_perp₀ : Matrix ι₂ ι₂ ℝ) (V_perp₀ : Matrix m ι₂ ℂ) (dA : Matrix n m ℂ)
/-- Orthogonality-preserving tangent relation for `svdNonSquareDUTall`. -/
theorem svdNonSquareDUTall_conjTranspose_mul_add [DecidableEq n] (hS₀ : S₀.IsDiag)
    (hU : U₀ᴴ * U₀ = 1) (hUUp : U₀ᴴ * U_perp₀ = 0) :
    (svdNonSquareDUTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * U₀ +
      U₀ᴴ * svdNonSquareDUTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0 := by
  rw [svdNonSquareDUTall_def, Matrix.mul_assoc _ dA, Matrix.mul_assoc _ (dA * V₀)]
  exact tangent_orth_three_term (svdNonSquareU1Asymm_isAntiHermitian U₀ hS₀ V₀ dA) hU hUUp
/-- Orthogonality-preserving tangent relation for `svdNonSquareDVTall`. -/
theorem svdNonSquareDVTall_conjTranspose_mul_add (hS₀ : S₀.IsDiag) (hV : V₀ᴴ * V₀ = 1)
    (hVVp : V₀ᴴ * V_perp₀ = 0) :
    (svdNonSquareDVTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * V₀ +
      V₀ᴴ * svdNonSquareDVTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0 := by
  rw [svdNonSquareDVTall_def]
  exact tangent_orth_two_term (svdNonSquareV1Asymm_isAntiHermitian U₀ hS₀ V₀ dA) hV hVVp
/-- Orthogonality-preserving tangent relation for `svdNonSquareDUWide`. -/
theorem svdNonSquareDUWide_conjTranspose_mul_add (hS₀ : S₀.IsDiag) (hU : U₀ᴴ * U₀ = 1)
    (hUUp : U₀ᴴ * U_perp₀ = 0) :
    (svdNonSquareDUWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * U₀ +
      U₀ᴴ * svdNonSquareDUWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0 := by
  rw [svdNonSquareDUWide_def]
  exact tangent_orth_two_term (svdNonSquareU1Asymm_isAntiHermitian U₀ hS₀ V₀ dA) hU hUUp
/-- Orthogonality-preserving tangent relation for `svdNonSquareDVWide`. -/
theorem svdNonSquareDVWide_conjTranspose_mul_add [DecidableEq m] (hS₀ : S₀.IsDiag)
    (hV : V₀ᴴ * V₀ = 1) (hVVp : V₀ᴴ * V_perp₀ = 0) :
    (svdNonSquareDVWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * V₀ +
      V₀ᴴ * svdNonSquareDVWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0 := by
  rw [svdNonSquareDVWide_def, Matrix.mul_assoc _ dAᴴ, Matrix.mul_assoc _ (dAᴴ * U₀)]
  exact tangent_orth_three_term (svdNonSquareV1Asymm_isAntiHermitian U₀ hS₀ V₀ dA) hV hVVp
end TangentOrth
end AntiHermitianAndTangentOrthogonality
section GaugeAndCurveAgreement
variable {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [DecidableEq ι₁]
/-- Exact agreement `svdNonSquareU1Asymm U₀ S₀ V₀ dA = svdU1 U₀ dU` under the asymmetric gauge. -/
theorem svdNonSquareU1Asymm_eq_svdU1 {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
    {V₀ dV : Matrix m ι₁ ℂ} {dA : Matrix n m ℂ}
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_ne : ∀ i, S₀ i i ≠ 0) (hS₀_nn : ∀ i, 0 ≤ S₀ i i)
    (hS₀_distinct : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV = 0) :
    svdNonSquareU1Asymm U₀ S₀ V₀ dA = svdU1 U₀ dU := by
  have hoff := svd_offDiagMask_svdU1_eq_of_nonneg h_proj hS₀ hdS hU1 hV1 hS₀_nn hS₀_distinct
  have hdiag := svd_diag_svdU1_add_conjTranspose_svdV1_eq h_proj hS₀ hdS hU1 hV1 hS₀_ne
  have hneg : (1 : Matrix ι₁ ι₁ ℂ) ⊙ (-svdV1 V₀ dV) = -((1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV) := by
    ext i j; simp
  rw [hV1, Matrix.hadamard_add, hneg, h_gauge, neg_zero, add_zero, ← svdSummaryDiagGauge_def]
    at hdiag
  rw [svdNonSquareU1Asymm_def, ← hoff, ← hdiag, add_comm, one_hadamard_add_offDiagMask_hadamard]
/-- Exact agreement `svdNonSquareV1Asymm U₀ S₀ V₀ dA = svdV1 V₀ dV` under the asymmetric gauge. -/
theorem svdNonSquareV1Asymm_eq_svdV1 {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
    {V₀ dV : Matrix m ι₁ ℂ} {dA : Matrix n m ℂ}
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_nn : ∀ i, 0 ≤ S₀ i i) (hS₀_distinct : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV = 0) :
    svdNonSquareV1Asymm U₀ S₀ V₀ dA = svdV1 V₀ dV := by
  have hoff := svd_offDiagMask_svdV1_eq_of_nonneg h_proj hS₀ hdS hU1 hV1 hS₀_nn hS₀_distinct
  rw [svdNonSquareV1Asymm_def, ← hoff, ← zero_add (offDiagMask ι₁ ℂ ⊙ svdV1 V₀ dV), ← h_gauge,
    one_hadamard_add_offDiagMask_hadamard]
section CurveAgreement
variable [Fintype ι₂] [DecidableEq ι₂] {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ}
  {S : ℝ → Matrix ι₁ ι₁ ℝ} {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
  {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ} {dA : Matrix n m ℂ}
  {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ} {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ}
  {dS_perp : Matrix ι₂ ι₂ ℝ} {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
private lemma svdNonSquare_u1_curve (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t)
      (U_perp t) (S_perp t) (V_perp t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV = 0) :
    svdNonSquareU1Asymm (U t₀) (S t₀) (V t₀) dA = svdU1 (U t₀) dU :=
  svdNonSquareU1Asymm_eq_svdU1 (svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD h_svd hA hU hS hV
      hU_perp hS_perp hV_perp) h_svd.self_of_nhds.s_isDiag (isDiag_dS_of_isTruncatedSVD h_svd hS)
    (conjTranspose_svdU1_of_isTruncatedSVD h_svd hU)
    (conjTranspose_svdV1_of_isTruncatedSVD h_svd hV) hS₀_ne h_svd.self_of_nhds.s_nonneg
    hS₀_distinct h_gauge
private lemma svdNonSquare_v1_curve (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t)
      (U_perp t) (S_perp t) (V_perp t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV = 0) :
    svdNonSquareV1Asymm (U t₀) (S t₀) (V t₀) dA = svdV1 (V t₀) dV :=
  svdNonSquareV1Asymm_eq_svdV1 (svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD h_svd hA hU hS hV
      hU_perp hS_perp hV_perp) h_svd.self_of_nhds.s_isDiag (isDiag_dS_of_isTruncatedSVD h_svd hS)
    (conjTranspose_svdU1_of_isTruncatedSVD h_svd hU)
    (conjTranspose_svdV1_of_isTruncatedSVD h_svd hV) h_svd.self_of_nhds.s_nonneg hS₀_distinct
    h_gauge
private lemma svdNonSquare_u2_v2_eq (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t)
      (U_perp t) (S_perp t) (V_perp t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j) :
    svdSummaryU2 (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA =
        svdU2 (U_perp t₀) dU ∧ svdSummaryV2 (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀)
        (V_perp t₀) dA = svdV2 (V_perp t₀) dV := by
  have hsvd₀ := h_svd.self_of_nhds
  have hdA := isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp
  have h12 := svd_u_conjTranspose_mul_dA_mul_vPerp hsvd₀ hdA
    (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp)
  have h21 := svd_uPerp_conjTranspose_mul_dA_mul_v hsvd₀ hdA
    (dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp)
  rw [svdSummaryU2_def, svdSummaryV2_def]
  exact ⟨(svd_svdU2_eq_of_nonneg h12 h21 hsvd₀.s_isDiag hsvd₀.sPerp_isDiag hsvd₀.s_nonneg
      hsvd₀.sPerp_nonneg h_disj).symm,
    (svd_svdV2_eq_of_nonneg h12 h21 hsvd₀.s_isDiag hsvd₀.sPerp_isDiag hsvd₀.s_nonneg
      hsvd₀.sPerp_nonneg h_disj).symm⟩
/-- Exact curve agreement `svdNonSquareDUTall ... = dU` in the tall asymmetric gauge. -/
theorem svdNonSquareDUTall_eq_dU [Fintype ι₃] [DecidableEq ι₃] [DecidableEq n]
    {U_top : ℝ → Matrix n ι₃ ℂ} (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t) (S t)
      (V t) (U_perp t) (S_perp t) (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀)
    (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV = 0) :
    svdNonSquareDUTall (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = dU := by
  have h_svd := h_tall.mono fun _ ht ↦ ht.toIsTruncatedSVD
  rw [svdNonSquareDUTall_def,
    svdNonSquare_u1_curve h_svd hA hU hS hV hU_perp hS_perp hV_perp hS₀_ne hS₀_distinct h_gauge,
    (svdNonSquare_u2_v2_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp h_disj).1,
    ← svdNonSquare_uTop_proj_dU_eq_one_sub_of_isTallTruncatedSVD h_tall hA hU hS hV hU_perp
      hS_perp hV_perp hcardU hS₀_ne,
    ← svdNonSquare_dU_split_tall dU (h_tall.self_of_nhds.u_mul_conjTranspose_add hcardU)]
/-- Exact curve agreement `svdNonSquareDVTall ... = dV` in the tall asymmetric gauge. -/
theorem svdNonSquareDVTall_eq_dV [DecidableEq ι₃] {U_top : ℝ → Matrix n ι₃ ℂ}
    (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂)
    (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV = 0) :
    svdNonSquareDVTall (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = dV := by
  classical
  have h_svd := h_tall.mono fun _ ht ↦ ht.toIsTruncatedSVD
  rw [svdNonSquareDVTall_def,
    svdNonSquare_v1_curve h_svd hA hU hS hV hU_perp hS_perp hV_perp hS₀_distinct h_gauge,
    (svdNonSquare_u2_v2_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp h_disj).2,
    ← svd_dV_split dV (h_tall.self_of_nhds.v_mul_conjTranspose_add hcardV)]
/-- Exact curve agreement `svdNonSquareDUWide ... = dU` in the wide asymmetric gauge. -/
theorem svdNonSquareDUWide_eq_dU [DecidableEq ι₃] {V_top : ℝ → Matrix m ι₃ ℂ}
    (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t)
      (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV = 0) :
    svdNonSquareDUWide (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = dU := by
  classical
  have h_svd := h_wide.mono fun _ ht ↦ ht.toIsTruncatedSVD
  rw [svdNonSquareDUWide_def,
    svdNonSquare_u1_curve h_svd hA hU hS hV hU_perp hS_perp hV_perp hS₀_ne hS₀_distinct h_gauge,
    (svdNonSquare_u2_v2_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp h_disj).1,
    ← svd_dU_split dU (h_wide.self_of_nhds.u_mul_conjTranspose_add hcardU)]
/-- Exact curve agreement `svdNonSquareDVWide ... = dV` in the wide asymmetric gauge. -/
theorem svdNonSquareDVWide_eq_dV [Fintype ι₃] [DecidableEq ι₃] [DecidableEq m]
    {V_top : ℝ → Matrix m ι₃ ℂ} (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t) (S t)
      (V t) (U_perp t) (S_perp t) (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀)
    (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV = 0) :
    svdNonSquareDVWide (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = dV := by
  have h_svd := h_wide.mono fun _ ht ↦ ht.toIsTruncatedSVD
  rw [svdNonSquareDVWide_def,
    svdNonSquare_v1_curve h_svd hA hU hS hV hU_perp hS_perp hV_perp hS₀_distinct h_gauge,
    (svdNonSquare_u2_v2_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp h_disj).2,
    ← svdNonSquare_vTop_proj_dV_eq_one_sub_of_isWideTruncatedSVD h_wide hA hU hS hV hU_perp
      hS_perp hV_perp hcardV hS₀_ne,
    ← svdNonSquare_dV_split_wide dV (h_wide.self_of_nhds.v_mul_conjTranspose_add hcardV)]
end CurveAgreement
end GaugeAndCurveAgreement
section Reconstruction
private lemma kept_block_reconstructs_asymm {n m ι₁ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [DecidableEq ι₁] {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ}
    {V₀ : Matrix m ι₁ ℂ} (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hS₀_pos : ∀ i, 0 < S₀ i i)
    (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j) :
    (svdSummaryDS U₀ V₀ dA).map Complex.ofReal +
      svdNonSquareU1Asymm U₀ S₀ V₀ dA * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdNonSquareV1Asymm U₀ S₀ V₀ dA)ᴴ = U₀ᴴ * dA * V₀ := by
  let M : Matrix ι₁ ι₁ ℂ := U₀ᴴ * dA * V₀
  have hMconj : Mᴴ = V₀ᴴ * dAᴴ * U₀ := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hS₀_nz : ∀ i, S₀ i i ≠ 0 := fun i ↦ (hS₀_pos i).ne'
  rw [svdSummaryDS_map_ofReal, svdNonSquareV1Asymm_isAntiHermitian U₀ hS₀ V₀ dA,
    map_ofReal_eq_diagonal_of_isDiag hS₀]
  ext i j; by_cases hij : i = j
  · subst hij
    have hU1 : svdNonSquareU1Asymm U₀ S₀ V₀ dA i i =
        ((S₀ i i)⁻¹ : ℂ) * ((2 : ℂ)⁻¹ * (M i i - Mᴴ i i)) := by
      rw [svdNonSquareU1Asymm_apply, invSqDiffKernel_apply, ite_eq_left rfl, zero_mul, zero_add,
        svdSummaryDiagGauge_apply, inv_map_ofReal_of_isDiag hS₀ hS₀_nz, diagonal_apply_eq,
        ← hMconj]; rfl
    have hV1 : svdNonSquareV1Asymm U₀ S₀ V₀ dA i i = 0 := by
      rw [svdNonSquareV1Asymm_apply, invSqDiffKernel_apply, ite_eq_left rfl, zero_mul]
    simp only [Matrix.add_apply, hadamard_apply, one_apply_eq, one_mul, mul_diagonal,
      Matrix.neg_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← hMconj]
    rw [show (U₀ᴴ * dA * V₀) i i = M i i from rfl, hU1, hV1, neg_zero, mul_zero, add_zero]
    field_simp [Complex.ofReal_ne_zero.mpr (hS₀_nz i)]; ring
  · have hsq : (S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Ne,
        Complex.ofReal_eq_zero, sub_eq_zero]
      exact fun h ↦ hS₀_ne i j hij ((sq_eq_sq₀ (hS₀_pos i).le (hS₀_pos j).le).mp h.symm)
    have hU1 : svdNonSquareU1Asymm U₀ S₀ V₀ dA i j = (((S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2)⁻¹) *
        (M i j * (S₀ j j : ℂ) + (S₀ i i : ℂ) * Mᴴ i j) := by
      rw [svdNonSquareU1Asymm_apply, svdSummaryDiagGauge_isDiag U₀ hS₀ V₀ dA hij, add_zero,
        invSqDiffKernel_apply, ite_eq_right hij, diag_apply, diag_apply, Matrix.add_apply,
        Matrix.mul_assoc (S₀.map Complex.ofReal) V₀ᴴ, Matrix.mul_assoc (S₀.map _) _ U₀,
        map_ofReal_eq_diagonal_of_isDiag hS₀, mul_diagonal, diagonal_mul, ← hMconj,
        Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    have hV1 : svdNonSquareV1Asymm U₀ S₀ V₀ dA i j = (((S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2)⁻¹) *
        ((S₀ i i : ℂ) * M i j + Mᴴ i j * (S₀ j j : ℂ)) := by
      rw [svdNonSquareV1Asymm_apply, invSqDiffKernel_apply, ite_eq_right hij, diag_apply,
        diag_apply, Matrix.add_apply, Matrix.mul_assoc (S₀.map Complex.ofReal) U₀ᴴ,
        Matrix.mul_assoc (S₀.map _) _ V₀, map_ofReal_eq_diagonal_of_isDiag hS₀,
        diagonal_mul, mul_diagonal, ← hMconj, Complex.ofReal_sub, Complex.ofReal_pow,
        Complex.ofReal_pow]
    simp only [Matrix.add_apply, hadamard_apply, one_apply_ne hij, zero_mul, zero_add, mul_diagonal,
      Matrix.neg_apply, diagonal_mul]
    rw [hU1, hV1, show (U₀ᴴ * dA * V₀) i j = M i j from rfl]; field_simp [hsq]; ring
section CrossRecHelpers
variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
  {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
private lemma summary_u2_entry (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag)
    (k : ι₂) (j : ι₁) : svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA k j =
      (((S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2)⁻¹) * ((U_perp₀ᴴ * dA * V₀) k j * (S₀ j j : ℂ) +
        (S_perp₀ k k : ℂ) * (V_perp₀ᴴ * dAᴴ * U₀) k j) := by
  classical
  rw [svdSummaryU2_apply, rectInvSqDiffKernel_apply, diag_apply, diag_apply,
    Matrix.add_apply, Matrix.mul_assoc (S_perp₀.map Complex.ofReal) V_perp₀ᴴ,
    Matrix.mul_assoc (S_perp₀.map _) _ U₀, map_ofReal_eq_diagonal_of_isDiag hS₀,
    map_ofReal_eq_diagonal_of_isDiag hSp₀, mul_diagonal, diagonal_mul, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_pow]
private lemma summary_v2_entry (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag)
    (k : ι₂) (j : ι₁) : svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA k j =
      (((S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2)⁻¹) *
        ((S_perp₀ k k : ℂ) * (U_perp₀ᴴ * dA * V₀) k j +
          (V_perp₀ᴴ * dAᴴ * U₀) k j * (S₀ j j : ℂ)) := by
  classical
  rw [svdSummaryV2_apply, rectInvSqDiffKernel_apply, diag_apply, diag_apply,
    Matrix.add_apply, Matrix.mul_assoc (S_perp₀.map Complex.ofReal) U_perp₀ᴴ,
    Matrix.mul_assoc (S_perp₀.map _) _ V₀, map_ofReal_eq_diagonal_of_isDiag hS₀,
    map_ofReal_eq_diagonal_of_isDiag hSp₀, diagonal_mul, mul_diagonal, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_pow]
private lemma sq_sub_sq_ne_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≠ a) :
    (a : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Ne,
    Complex.ofReal_eq_zero, sub_eq_zero]
  exact fun h ↦ hab ((sq_eq_sq₀ hb ha).mp h.symm)
private lemma cross12_reconstructs (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag)
    (hS₀_nn : ∀ j, 0 ≤ S₀ j j) (hSp₀_nn : ∀ i, 0 ≤ S_perp₀ i i)
    (h_disj : ∀ i j, S_perp₀ i i ≠ S₀ j j) :
    S₀.map Complex.ofReal * (svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ -
      (svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * S_perp₀.map Complex.ofReal =
      U₀ᴴ * dA * V_perp₀ := by
  classical
  rw [map_ofReal_eq_diagonal_of_isDiag hS₀, map_ofReal_eq_diagonal_of_isDiag hSp₀]
  ext j k; have hne := sq_sub_sq_ne_zero (hS₀_nn j) (hSp₀_nn k) (h_disj k j)
  have hstarQ : (starRingEnd ℂ) ((U_perp₀ᴴ * dA * V₀) k j) = (V₀ᴴ * dAᴴ * U_perp₀) j k := by
    rw [← Complex.star_def, ← conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hstarP : (starRingEnd ℂ) ((V_perp₀ᴴ * dAᴴ * U₀) k j) = (U₀ᴴ * dA * V_perp₀) j k := by
    rw [← Complex.star_def, ← conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hV2 : (svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ j k =
      (((S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2)⁻¹) *
        ((S_perp₀ k k : ℂ) * (V₀ᴴ * dAᴴ * U_perp₀) j k +
          (U₀ᴴ * dA * V_perp₀) j k * (S₀ j j : ℂ)) := by
    rw [conjTranspose_apply, summary_v2_entry dA hS₀ hSp₀ k j, star_mul, star_inv₀]
    simp only [map_sub, map_pow, Complex.star_def, Complex.conj_ofReal, map_add, map_mul, hstarQ,
      hstarP, mul_comm]
  have hU2 : (svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ j k =
      (((S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2)⁻¹) *
        ((V₀ᴴ * dAᴴ * U_perp₀) j k * (S₀ j j : ℂ) +
          (S_perp₀ k k : ℂ) * (U₀ᴴ * dA * V_perp₀) j k) := by
    rw [conjTranspose_apply, summary_u2_entry dA hS₀ hSp₀ k j, star_mul, star_inv₀]
    simp only [map_sub, map_pow, Complex.star_def, Complex.conj_ofReal, map_add, map_mul, hstarQ,
      hstarP, mul_comm]
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, hV2, hU2]; field_simp [hne]; ring
private lemma cross21_reconstructs (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag)
    (hS₀_nn : ∀ j, 0 ≤ S₀ j j) (hSp₀_nn : ∀ i, 0 ≤ S_perp₀ i i)
    (h_disj : ∀ i j, S_perp₀ i i ≠ S₀ j j) :
    svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA =
      U_perp₀ᴴ * dA * V₀ := by
  classical
  rw [map_ofReal_eq_diagonal_of_isDiag hS₀, map_ofReal_eq_diagonal_of_isDiag hSp₀]
  ext k j; have hne := sq_sub_sq_ne_zero (hS₀_nn j) (hSp₀_nn k) (h_disj k j)
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, summary_u2_entry dA hS₀ hSp₀ k j,
    summary_v2_entry dA hS₀ hSp₀ k j]; field_simp [hne]; ring
end CrossRecHelpers
private lemma proj_congr {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
    (U : Matrix n ι₁ ℂ) (V : Matrix m ι₂ ℂ) {X Y : Matrix n m ℂ} (h : Uᴴ * X * V = Uᴴ * Y * V) :
    U * Uᴴ * X * V * Vᴴ = U * Uᴴ * Y * V * Vᴴ := by
  simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ U * M * Vᴴ) h
private lemma eq_of_six_blocks_tall_eq {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq n] [DecidableEq m]
    {U₀ : Matrix n ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ} {U_top₀ : Matrix n ι₃ ℂ}
    {V₀ : Matrix m ι₁ ℂ} {V_perp₀ : Matrix m ι₂ ℂ}
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1)
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1) {X Y : Matrix n m ℂ}
    (h11 : U₀ᴴ * X * V₀ = U₀ᴴ * Y * V₀) (h22 : U_perp₀ᴴ * X * V_perp₀ = U_perp₀ᴴ * Y * V_perp₀)
    (h12 : U₀ᴴ * X * V_perp₀ = U₀ᴴ * Y * V_perp₀) (h21 : U_perp₀ᴴ * X * V₀ = U_perp₀ᴴ * Y * V₀)
    (h31 : U_top₀ᴴ * X * V₀ = U_top₀ᴴ * Y * V₀)
    (h32 : U_top₀ᴴ * X * V_perp₀ = U_top₀ᴴ * Y * V_perp₀) : X = Y := by
  rw [svdNonSquare_dA_split_six_blocks_tall X hU_comp hV_comp,
    svdNonSquare_dA_split_six_blocks_tall Y hU_comp hV_comp, proj_congr U₀ V₀ h11,
    proj_congr U_perp₀ V_perp₀ h22, proj_congr U₀ V_perp₀ h12, proj_congr U_perp₀ V₀ h21,
    proj_congr U_top₀ V₀ h31, proj_congr U_top₀ V_perp₀ h32]
private lemma eq_of_six_blocks_wide_eq {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq n] [DecidableEq m]
    {U₀ : Matrix n ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ} {V₀ : Matrix m ι₁ ℂ}
    {V_perp₀ : Matrix m ι₂ ℂ} {V_top₀ : Matrix m ι₃ ℂ}
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1)
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ = 1) {X Y : Matrix n m ℂ}
    (h11 : U₀ᴴ * X * V₀ = U₀ᴴ * Y * V₀) (h22 : U_perp₀ᴴ * X * V_perp₀ = U_perp₀ᴴ * Y * V_perp₀)
    (h12 : U₀ᴴ * X * V_perp₀ = U₀ᴴ * Y * V_perp₀) (h21 : U_perp₀ᴴ * X * V₀ = U_perp₀ᴴ * Y * V₀)
    (h13 : U₀ᴴ * X * V_top₀ = U₀ᴴ * Y * V_top₀)
    (h23 : U_perp₀ᴴ * X * V_top₀ = U_perp₀ᴴ * Y * V_top₀) : X = Y := by
  rw [svdNonSquare_dA_split_six_blocks_wide X hU_comp hV_comp,
    svdNonSquare_dA_split_six_blocks_wide Y hU_comp hV_comp, proj_congr U₀ V₀ h11,
    proj_congr U_perp₀ V_perp₀ h22, proj_congr U₀ V_perp₀ h12, proj_congr U_perp₀ V₀ h21,
    proj_congr U₀ V_top₀ h13, proj_congr U_perp₀ V_top₀ h23]
/-- Full `dA` reconstruction theorem for the tall (`n > m`) asymmetric-gauge summary formulas. -/
theorem svdNonSquareTall_reconstructs_dA {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    [DecidableEq ι₃] {A₀ : Matrix n m ℂ} {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ}
    {V₀ : Matrix m ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ}
    {V_perp₀ : Matrix m ι₂ ℂ} {U_top₀ : Matrix n ι₃ ℂ} (dA : Matrix n m ℂ)
    (h_tall : IsTallTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ U_top₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂) (hS₀_pos : ∀ i, 0 < S₀ i i)
    (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j) (h_disj : ∀ i j, S_perp₀ i i ≠ S₀ j j)
    {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ} {dV_perp : Matrix m ι₂ ℂ}
    (h_discarded : U_perp₀ᴴ * dA * V_perp₀ = dS_perp.map Complex.ofReal +
      U_perp₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal +
      S_perp₀.map Complex.ofReal * dV_perpᴴ * V_perp₀)
    (h_crossU : (svdNonSquareDUTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * U_perp₀ +
      U₀ᴴ * dU_perp = 0)
    (h_crossV : dV_perpᴴ * V₀ +
      V_perp₀ᴴ * svdNonSquareDVTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0)
    (h_topDiscarded : U_top₀ᴴ * dA * V_perp₀ = U_top₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal) :
    let dU_rec := svdNonSquareDUTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    let dS_rec := svdSummaryDS U₀ V₀ dA
    let dV_rec := svdNonSquareDVTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    dU_recᴴ * U₀ + U₀ᴴ * dU_rec = 0 ∧ dV_recᴴ * V₀ + V₀ᴴ * dV_rec = 0 ∧
      dA = dU_rec * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS_rec.map Complex.ofReal * V₀ᴴ +
        U₀ * S₀.map Complex.ofReal * dV_recᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ := by
  dsimp only; have h_svd := h_tall.toIsTruncatedSVD
  refine ⟨svdNonSquareDUTall_conjTranspose_mul_add U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    h_svd.s_isDiag h_svd.u_conjTranspose_mul h_svd.u_conjTranspose_mul_uPerp,
    svdNonSquareDVTall_conjTranspose_mul_add U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    h_svd.s_isDiag h_svd.v_conjTranspose_mul h_svd.v_conjTranspose_mul_vPerp, ?_⟩
  let dU_rec := svdNonSquareDUTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
  let dS_rec := svdSummaryDS U₀ V₀ dA
  let dV_rec := svdNonSquareDVTall U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
  let RHS : Matrix n m ℂ := dU_rec * S₀.map Complex.ofReal * V₀ᴴ +
    U₀ * dS_rec.map Complex.ofReal * V₀ᴴ + U₀ * S₀.map Complex.ofReal * dV_recᴴ +
    dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
    U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
    U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ
  have hU2 : svdU2 U_perp₀ dU_rec = svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := by
    dsimp only [dU_rec]; rw [svdU2_def, svdNonSquareDUTall_def, Matrix.mul_assoc _ dA,
      Matrix.mul_assoc _ (dA * V₀)]
    exact right_orth_three_term h_svd.uPerp_conjTranspose_mul_u h_svd.uPerp_conjTranspose_mul
  have hV2 : svdV2 V_perp₀ dV_rec = svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := by
    dsimp only [dV_rec]; rw [svdV2_def, svdNonSquareDVTall_def]
    exact right_orth_two_term h_svd.vPerp_conjTranspose_mul_v h_svd.vPerp_conjTranspose_mul
  classical
  refine eq_of_six_blocks_tall_eq (h_tall.u_mul_conjTranspose_add hcardU)
    (h_tall.v_mul_conjTranspose_add hcardV) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [svd_u_conjTranspose_mul_dA_mul_v h_svd (rfl : RHS = RHS), Matrix.mul_assoc]
    dsimp only [dU_rec, dV_rec, dS_rec]
    rw [svdU1_def, svdV1_def, svdNonSquareDUTall_def, svdNonSquareDVTall_def, Matrix.mul_assoc _ dA,
      Matrix.mul_assoc _ (dA * V₀), left_orth_three_term h_svd.u_conjTranspose_mul
      h_svd.u_conjTranspose_mul_uPerp, left_orth_two_term h_svd.v_conjTranspose_mul
      h_svd.v_conjTranspose_mul_vPerp, ← Matrix.mul_assoc]
    exact (kept_block_reconstructs_asymm dA h_svd.s_isDiag hS₀_pos hS₀_ne).symm
  · rw [svd_uPerp_conjTranspose_mul_dA_mul_vPerp h_svd (rfl : RHS = RHS), h_discarded]
  · rw [svd_u_conjTranspose_mul_dA_mul_vPerp h_svd (rfl : RHS = RHS) h_crossU, hU2, hV2]
    exact (cross12_reconstructs dA h_svd.s_isDiag h_svd.sPerp_isDiag (fun i ↦ (hS₀_pos i).le)
      h_svd.sPerp_nonneg h_disj).symm
  · rw [svd_uPerp_conjTranspose_mul_dA_mul_v h_svd (rfl : RHS = RHS) h_crossV, hU2, hV2]
    exact (cross21_reconstructs dA h_svd.s_isDiag h_svd.sPerp_isDiag (fun i ↦ (hS₀_pos i).le)
      h_svd.sPerp_nonneg h_disj).symm
  · rw [svdNonSquare_uTop_conjTranspose_mul_dA_mul_v h_tall (rfl : RHS = RHS)]
    dsimp only [dU_rec]; rw [svdNonSquareDUTall_def, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_assoc, h_tall.uTop_conjTranspose_mul_u, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, h_tall.uTop_conjTranspose_mul_uPerp, Matrix.zero_mul, zero_add,
      ← h_tall.uTop_mul_conjTranspose_eq hcardU]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U_top₀ᴴ U_top₀,
      h_tall.uTop_conjTranspose_mul, Matrix.one_mul, inv_mul_map_ofReal_eq_one h_svd.s_isDiag
      (fun i ↦ (hS₀_pos i).ne'), Matrix.mul_one]
  · rw [svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp h_tall (rfl : RHS = RHS), h_topDiscarded]
/-- Full `dA` reconstruction theorem for the wide (`n < m`) asymmetric-gauge summary formulas. -/
theorem svdNonSquareWide_reconstructs_dA {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq m] [DecidableEq ι₁] [DecidableEq ι₂]
    [DecidableEq ι₃] {A₀ : Matrix n m ℂ} {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ}
    {V₀ : Matrix m ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ}
    {V_perp₀ : Matrix m ι₂ ℂ} {V_top₀ : Matrix m ι₃ ℂ} (dA : Matrix n m ℂ)
    (h_wide : IsWideTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ V_top₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hS₀_pos : ∀ i, 0 < S₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_disj : ∀ i j, S_perp₀ i i ≠ S₀ j j) {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
    {dV_perp : Matrix m ι₂ ℂ}
    (h_discarded : U_perp₀ᴴ * dA * V_perp₀ = dS_perp.map Complex.ofReal +
      U_perp₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal +
      S_perp₀.map Complex.ofReal * dV_perpᴴ * V_perp₀)
    (h_crossU : (svdNonSquareDUWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * U_perp₀ +
      U₀ᴴ * dU_perp = 0)
    (h_crossV : dV_perpᴴ * V₀ +
      V_perp₀ᴴ * svdNonSquareDVWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0)
    (h_topDiscarded : U_perp₀ᴴ * dA * V_top₀ = S_perp₀.map Complex.ofReal * dV_perpᴴ * V_top₀) :
    let dU_rec := svdNonSquareDUWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    let dS_rec := svdSummaryDS U₀ V₀ dA
    let dV_rec := svdNonSquareDVWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    dU_recᴴ * U₀ + U₀ᴴ * dU_rec = 0 ∧ dV_recᴴ * V₀ + V₀ᴴ * dV_rec = 0 ∧
      dA = dU_rec * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS_rec.map Complex.ofReal * V₀ᴴ +
        U₀ * S₀.map Complex.ofReal * dV_recᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ := by
  dsimp only; have h_svd := h_wide.toIsTruncatedSVD
  refine ⟨svdNonSquareDUWide_conjTranspose_mul_add U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    h_svd.s_isDiag h_svd.u_conjTranspose_mul h_svd.u_conjTranspose_mul_uPerp,
    svdNonSquareDVWide_conjTranspose_mul_add U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    h_svd.s_isDiag h_svd.v_conjTranspose_mul h_svd.v_conjTranspose_mul_vPerp, ?_⟩
  let dU_rec := svdNonSquareDUWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
  let dS_rec := svdSummaryDS U₀ V₀ dA
  let dV_rec := svdNonSquareDVWide U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
  let RHS : Matrix n m ℂ := dU_rec * S₀.map Complex.ofReal * V₀ᴴ +
    U₀ * dS_rec.map Complex.ofReal * V₀ᴴ + U₀ * S₀.map Complex.ofReal * dV_recᴴ +
    dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
    U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
    U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ
  have hU2 : svdU2 U_perp₀ dU_rec = svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := by
    dsimp only [dU_rec]; rw [svdU2_def, svdNonSquareDUWide_def]
    exact right_orth_two_term h_svd.uPerp_conjTranspose_mul_u h_svd.uPerp_conjTranspose_mul
  have hV2 : svdV2 V_perp₀ dV_rec = svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := by
    dsimp only [dV_rec]; rw [svdV2_def, svdNonSquareDVWide_def, Matrix.mul_assoc _ dAᴴ,
      Matrix.mul_assoc _ (dAᴴ * U₀)]
    exact right_orth_three_term h_svd.vPerp_conjTranspose_mul_v h_svd.vPerp_conjTranspose_mul
  have hVtop : dV_recᴴ * V_top₀ = (S₀.map Complex.ofReal)⁻¹ * U₀ᴴ * dA * V_top₀ := by
    have hVtop' : V_top₀ᴴ * dV_rec = V_top₀ᴴ * dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹ := by
      dsimp only [dV_rec]; rw [svdNonSquareDVWide_def, Matrix.mul_add, Matrix.mul_add,
        ← Matrix.mul_assoc, h_wide.vTop_conjTranspose_mul_v, Matrix.zero_mul, zero_add,
        ← Matrix.mul_assoc, h_wide.vTop_conjTranspose_mul_vPerp, Matrix.zero_mul, zero_add,
        ← h_wide.vTop_mul_conjTranspose_eq hcardV]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V_top₀ᴴ V_top₀,
        h_wide.vTop_conjTranspose_mul, Matrix.one_mul]
    have hconj := congrArg conjTranspose hVtop'
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, conjTranspose_map_ofReal_of_isDiag h_svd.s_isDiag,
      Matrix.mul_assoc] at hconj
    simpa only [← Matrix.mul_assoc] using hconj
  classical
  refine eq_of_six_blocks_wide_eq (h_wide.u_mul_conjTranspose_add hcardU)
    (h_wide.v_mul_conjTranspose_add hcardV) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [svd_u_conjTranspose_mul_dA_mul_v h_svd (rfl : RHS = RHS)]
    dsimp only [dU_rec, dV_rec, dS_rec]
    rw [svdU1_def, svdV1_def, svdNonSquareDUWide_def, svdNonSquareDVWide_def,
      Matrix.mul_assoc _ dAᴴ, Matrix.mul_assoc _ (dAᴴ * U₀), left_orth_two_term
      h_svd.u_conjTranspose_mul h_svd.u_conjTranspose_mul_uPerp, left_orth_three_term
      h_svd.v_conjTranspose_mul h_svd.v_conjTranspose_mul_vPerp]
    exact (kept_block_reconstructs_asymm dA h_svd.s_isDiag hS₀_pos hS₀_ne).symm
  · rw [svd_uPerp_conjTranspose_mul_dA_mul_vPerp h_svd (rfl : RHS = RHS), h_discarded]
  · rw [svd_u_conjTranspose_mul_dA_mul_vPerp h_svd (rfl : RHS = RHS) h_crossU, hU2, hV2]
    exact (cross12_reconstructs dA h_svd.s_isDiag h_svd.sPerp_isDiag (fun i ↦ (hS₀_pos i).le)
      h_svd.sPerp_nonneg h_disj).symm
  · rw [svd_uPerp_conjTranspose_mul_dA_mul_v h_svd (rfl : RHS = RHS) h_crossV, hU2, hV2]
    exact (cross21_reconstructs dA h_svd.s_isDiag h_svd.sPerp_isDiag (fun i ↦ (hS₀_pos i).le)
      h_svd.sPerp_nonneg h_disj).symm
  · rw [svdNonSquare_u_conjTranspose_mul_dA_mul_vTop h_wide (rfl : RHS = RHS),
      Matrix.mul_assoc (S₀.map Complex.ofReal) dV_recᴴ V_top₀, hVtop,
      ← Matrix.mul_assoc (S₀.map Complex.ofReal), ← Matrix.mul_assoc (S₀.map Complex.ofReal),
      ← Matrix.mul_assoc (S₀.map Complex.ofReal),
      map_ofReal_mul_inv_eq_one h_svd.s_isDiag (fun i ↦ (hS₀_pos i).ne'), Matrix.one_mul]
  · rw [svdNonSquare_uPerp_conjTranspose_mul_dA_mul_vTop h_wide (rfl : RHS = RHS), h_topDiscarded]
private lemma crossU_of_uPerp_eq {n ι₁ ι₂ : Type*} [Fintype n]
    {U₀ dU : Matrix n ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ} {dU_perp : Matrix n ι₂ ℂ}
    {M : Matrix n ι₁ ℂ} (hM : U_perp₀ᴴ * M = U_perp₀ᴴ * dU)
    (h0 : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) : Mᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0 := by
  have h1 := congrArg conjTranspose hM
  simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose] at h1; rwa [h1]
section CurveReconstruction
variable {n m ι₁ ι₂ ι₃ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
  {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
  {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
  {V_perp : ℝ → Matrix m ι₂ ℂ} {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
  {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
  {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
/-- Curve corollary of `svdNonSquareTall_reconstructs_dA`. -/
theorem svdNonSquareTall_reconstructs_dA_of_isTallTruncatedSVD [DecidableEq n]
    {U_top : ℝ → Matrix n ι₃ ℂ} (h_tall : ∀ᶠ t in 𝓝 t₀, IsTallTruncatedSVD (A t) (U t) (S t)
      (V t) (U_perp t) (S_perp t) (V_perp t) (U_top t)) (hA : HasDerivAt A dA t₀)
    (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂) (hS₀_pos : ∀ i, 0 < S t₀ i i)
    (hS₀_ne : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j) (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j) :
    let dU_rec := svdNonSquareDUTall (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA
    let dS_rec := svdSummaryDS (U t₀) (V t₀) dA
    let dV_rec := svdNonSquareDVTall (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA
    dU_recᴴ * U t₀ + (U t₀)ᴴ * dU_rec = 0 ∧ dV_recᴴ * V t₀ + (V t₀)ᴴ * dV_rec = 0 ∧
      dU_recᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0 ∧ dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * dV_rec = 0 ∧
      dA = dU_rec * (S t₀).map Complex.ofReal * (V t₀)ᴴ +
        U t₀ * dS_rec.map Complex.ofReal * (V t₀)ᴴ + U t₀ * (S t₀).map Complex.ofReal * dV_recᴴ +
        dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
        U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
        U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ := by
  classical
  dsimp only
  have h_svd := h_tall.mono fun _ ht ↦ ht.toIsTruncatedSVD
  have htall₀ := h_tall.self_of_nhds; have hsvd₀ := htall₀.toIsTruncatedSVD
  have hdA := tall_dA_deriv h_tall hA hU hS hV hU_perp hS_perp hV_perp
  obtain ⟨hU2_eq, hV2_eq⟩ := svdNonSquare_u2_v2_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp h_disj
  have hcrossU : (svdNonSquareDUTall (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀)
      (V_perp t₀) dA)ᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0 := by
    refine crossU_of_uPerp_eq (U₀ := U t₀) (dU := dU) ?_
      (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp)
    rw [svdNonSquareDUTall_def, Matrix.mul_assoc _ dA, Matrix.mul_assoc _ (dA * V t₀),
      right_orth_three_term hsvd₀.uPerp_conjTranspose_mul_u hsvd₀.uPerp_conjTranspose_mul,
      hU2_eq, svdU2_def]
  have hcrossV : dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * svdNonSquareDVTall (U t₀) (S t₀) (V t₀)
      (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = 0 := by
    rw [svdNonSquareDVTall_def, right_orth_two_term hsvd₀.vPerp_conjTranspose_mul_v
      hsvd₀.vPerp_conjTranspose_mul, hV2_eq, svdV2_def]
    exact dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp
  obtain ⟨hU_orth, hV_orth, hdA_eq⟩ := svdNonSquareTall_reconstructs_dA dA htall₀ hcardU hcardV
    hS₀_pos hS₀_ne h_disj (svd_uPerp_conjTranspose_mul_dA_mul_vPerp hsvd₀ hdA) hcrossU hcrossV
    (svdNonSquare_uTop_conjTranspose_mul_dA_mul_vPerp htall₀ hdA)
  exact ⟨hU_orth, hV_orth, hcrossU, hcrossV, hdA_eq⟩
/-- Curve corollary of `svdNonSquareWide_reconstructs_dA`. -/
theorem svdNonSquareWide_reconstructs_dA_of_isWideTruncatedSVD [DecidableEq m]
    {V_top : ℝ → Matrix m ι₃ ℂ} (h_wide : ∀ᶠ t in 𝓝 t₀, IsWideTruncatedSVD (A t) (U t) (S t)
      (V t) (U_perp t) (S_perp t) (V_perp t) (V_top t)) (hA : HasDerivAt A dA t₀)
    (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃)
    (hS₀_pos : ∀ i, 0 < S t₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j) :
    let dU_rec := svdNonSquareDUWide (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA
    let dS_rec := svdSummaryDS (U t₀) (V t₀) dA
    let dV_rec := svdNonSquareDVWide (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA
    dU_recᴴ * U t₀ + (U t₀)ᴴ * dU_rec = 0 ∧ dV_recᴴ * V t₀ + (V t₀)ᴴ * dV_rec = 0 ∧
      dU_recᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0 ∧ dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * dV_rec = 0 ∧
      dA = dU_rec * (S t₀).map Complex.ofReal * (V t₀)ᴴ +
        U t₀ * dS_rec.map Complex.ofReal * (V t₀)ᴴ + U t₀ * (S t₀).map Complex.ofReal * dV_recᴴ +
        dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
        U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
        U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ := by
  classical
  dsimp only
  have h_svd := h_wide.mono fun _ ht ↦ ht.toIsTruncatedSVD
  have hwide₀ := h_wide.self_of_nhds; have hsvd₀ := hwide₀.toIsTruncatedSVD
  have hdA := wide_dA_deriv h_wide hA hU hS hV hU_perp hS_perp hV_perp
  obtain ⟨hU2_eq, hV2_eq⟩ := svdNonSquare_u2_v2_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp h_disj
  have hcrossU : (svdNonSquareDUWide (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀)
      (V_perp t₀) dA)ᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0 := by
    refine crossU_of_uPerp_eq (U₀ := U t₀) (dU := dU) ?_
      (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp)
    rw [svdNonSquareDUWide_def, right_orth_two_term hsvd₀.uPerp_conjTranspose_mul_u
      hsvd₀.uPerp_conjTranspose_mul, hU2_eq, svdU2_def]
  have hcrossV : dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * svdNonSquareDVWide (U t₀) (S t₀) (V t₀)
      (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = 0 := by
    rw [svdNonSquareDVWide_def, Matrix.mul_assoc _ dAᴴ, Matrix.mul_assoc _ (dAᴴ * U t₀),
      right_orth_three_term hsvd₀.vPerp_conjTranspose_mul_v hsvd₀.vPerp_conjTranspose_mul,
      hV2_eq, svdV2_def]
    exact dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp
  obtain ⟨hU_orth, hV_orth, hdA_eq⟩ := svdNonSquareWide_reconstructs_dA dA hwide₀ hcardU hcardV
    hS₀_pos hS₀_ne h_disj (svd_uPerp_conjTranspose_mul_dA_mul_vPerp hsvd₀ hdA) hcrossU hcrossV
    (svdNonSquare_uPerp_conjTranspose_mul_dA_mul_vTop hwide₀ hdA)
  exact ⟨hU_orth, hV_orth, hcrossU, hcrossV, hdA_eq⟩
end CurveReconstruction
end Reconstruction
end Section24SummaryAndReconstruction
end Papers.arxiv_2511_14651
