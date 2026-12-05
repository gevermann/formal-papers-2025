module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Gourab Kumar Sar, Timoteo
   Carletti, Dibakar Ghosh, "A Two-Dimensional Swarmalator Model with Higher-Order
   Interactions", arXiv:2504.16599, https://arxiv.org/abs/2504.16599, DOI:
   https://doi.org/10.1137/24m1707912. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16599.ThinPhaseWaveSpectrum

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Thin Phase Wave Characteristic Polynomial, Eigenvalues, and Spectral Stability

Formalization of the thin phase wave characteristic polynomial factorization, complex eigenvalue
branches, exact transverse spectral stability equivalence for $N \ge 5$, and compiling
counterexamples for the $N = 4$ and $N = 3$ source boundary omissions (Section 3.2.3 of
Anwar–Sar–Carletti–Ghosh, `arXiv:2504.16599`).

Equilibria, rainbow order-parameter signatures, Jacobian translation invariance, and complex
discrete Fourier block diagonalization are proved in
`Papers.arxiv_2504_16599.ThinPhaseWaveEquilibria` and
`Papers.arxiv_2504_16599.ThinPhaseWaveSpectrum`.

## Main declarations

- `Papers.arxiv_2504_16599.thinWaveDiscriminant`, `thinWaveMode2Poly`, `thinWaveEigenvalue5`,
  `thinWaveEigenvalue6`, `map_thinWaveMode2Poly_eq`: mode-2 quadratic factor and complex
  eigenvalue branches.
- `Papers.arxiv_2504_16599.charpoly_fderiv_thinPhaseWave`,
  `map_charpoly_fderiv_thinPhaseWave_eq_prod`: exact real characteristic polynomial and complex
  linear factorization for every $N \ge 3$ with $N \neq 4$.
- `Papers.arxiv_2504_16599.IsThinWaveSpectrallyStable`, `isThinWaveSpectrallyStable_iff`,
  `not_isThinWaveSpectrallyStable_of_nonpos`: intrinsic transverse spectral stability predicate and
  exact stability equivalence for $N \ge 5$.
- `Papers.arxiv_2504_16599.thinPhaseWave_fin4_erratum_counterexample`,
  `thinPhaseWave_fin3_erratum_counterexample`: compiling source discrepancy counterexamples at
  $N = 4$
  and $N = 3$.

## Source correspondence

- Section 3.2.3, Eq. (8): re-exported via `Papers.arxiv_2504_16599.ThinPhaseWaveEquilibria`.
- Section 3.2.3, Eq. (9): `thinWaveDiscriminant`, `thinWaveMode2Poly`, `thinWaveEigenvalue5`,
  `thinWaveEigenvalue6`, `charpoly_fderiv_thinPhaseWave`,
  `map_charpoly_fderiv_thinPhaseWave_eq_prod`.
- Section 3.2.3, Eq. (10): `IsThinWaveSpectrallyStable`, `isThinWaveSpectrallyStable_iff`,
  `not_isThinWaveSpectrallyStable_of_nonpos`.

## Formalization Notes

- Section 3.2.3, Eq. (9) prints `4k_1^2` (lowercase $k_1$) instead of `4 K_1^2`; we use `K_1`.
- Section 3.2.3 states Eq. (9) for the $N$-agent system without excluding $N = 4$; at $N = 4$ the
  Fourier mode $2 \equiv -2 \pmod 4$ collides with $4 \mid 4$, collapsing `2 * φ` cosines/sines to
  $1 / 0$ and replacing the eigenvalues $\{-J/4, \lambda_5, \lambda_6\}$ by `0` and roots of
  $X^2 + 2 K_2 X - 2 J K_1$ (`thinPhaseWave_fin4_erratum_counterexample`).
- Section 3.2.3 states Eq. (10) without requiring $N \ge 5$; at $N = 3$ the multiplicity $N - 3 = 0$
  eliminates $\lambda_4 = -(J + 2 K_1 + 2 K_2)/2$, so stability holds even when
  $-J \not< 2(K_1 + K_2)$ (`thinPhaseWave_fin3_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics Polynomial

section ThinWaveSpectrum

private noncomputable def complexRealSqrt (d : ℝ) : ℂ :=
  if 0 ≤ d then ((Real.sqrt d : ℝ) : ℂ) else Complex.I * ((Real.sqrt (-d) : ℝ) : ℂ)

private lemma complexRealSqrt_sq (d : ℝ) : (complexRealSqrt d) ^ 2 = (d : ℂ) := by
  rw [complexRealSqrt]
  split_ifs with hd
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hd]
  · have hneg : 0 ≤ -d := by linarith
    calc
      (Complex.I * ((Real.sqrt (-d) : ℝ) : ℂ)) ^ 2
          = Complex.I ^ 2 * (((Real.sqrt (-d) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      _ = (-1 : ℂ) * ((-d : ℝ) : ℂ) := by rw [Complex.I_sq, Real.sq_sqrt hneg]
      _ = (d : ℂ) := by push_cast; ring

/-- Mode-2 quadratic discriminant
$D(J, K_1, K_2) = J^2 + 68 J K_1 + 4 K_1^2 + 40 J K_2 + 16 K_1 K_2 + 16 K_2^2$. -/
def thinWaveDiscriminant (J K₁ K₂ : ℝ) : ℝ :=
  J ^ 2 + 68 * J * K₁ + 4 * K₁ ^ 2 + 40 * J * K₂ + 16 * K₁ * K₂ + 16 * K₂ ^ 2

theorem thinWaveDiscriminant_def (J K₁ K₂ : ℝ) :
    thinWaveDiscriminant J K₁ K₂ =
      J ^ 2 + 68 * J * K₁ + 4 * K₁ ^ 2 + 40 * J * K₂ + 16 * K₁ * K₂ + 16 * K₂ ^ 2 := rfl

/-- Real quadratic factor whose complex roots are the mode-2 eigenvalues $\lambda_5, \lambda_6$:
$X^2 + \frac{J + 2 K_1 + 4 K_2}{4} X - \frac{J (2 K_1 + K_2)}{2}$. -/
noncomputable def thinWaveMode2Poly (J K₁ K₂ : ℝ) : Polynomial ℝ :=
  X ^ 2 + C ((J + 2 * K₁ + 4 * K₂) / 4) * X + C (J * (-2 * K₁ - K₂) / 2)

theorem thinWaveMode2Poly_def (J K₁ K₂ : ℝ) :
    thinWaveMode2Poly J K₁ K₂ =
      X ^ 2 + C ((J + 2 * K₁ + 4 * K₂) / 4) * X + C (J * (-2 * K₁ - K₂) / 2) := rfl

/-- Mode-2 eigenvalue branch $\lambda_5 = \frac{1}{8}(-J - 2 K_1 - 4 K_2 + \sqrt{D})$ in
$\mathbb{C}$. -/
noncomputable def thinWaveEigenvalue5 (J K₁ K₂ : ℝ) : ℂ :=
  ((-(J : ℂ) - 2 * (K₁ : ℂ) - 4 * (K₂ : ℂ)) +
    if 0 ≤ thinWaveDiscriminant J K₁ K₂ then
      ((Real.sqrt (thinWaveDiscriminant J K₁ K₂) : ℝ) : ℂ)
    else Complex.I * ((Real.sqrt (-thinWaveDiscriminant J K₁ K₂) : ℝ) : ℂ)) / 8

/-- Mode-2 eigenvalue branch $\lambda_6 = \frac{1}{8}(-J - 2 K_1 - 4 K_2 - \sqrt{D})$ in
$\mathbb{C}$. -/
noncomputable def thinWaveEigenvalue6 (J K₁ K₂ : ℝ) : ℂ :=
  ((-(J : ℂ) - 2 * (K₁ : ℂ) - 4 * (K₂ : ℂ)) -
    if 0 ≤ thinWaveDiscriminant J K₁ K₂ then
      ((Real.sqrt (thinWaveDiscriminant J K₁ K₂) : ℝ) : ℂ)
    else Complex.I * ((Real.sqrt (-thinWaveDiscriminant J K₁ K₂) : ℝ) : ℂ)) / 8

theorem thinWaveEigenvalue5_def (J K₁ K₂ : ℝ) :
    thinWaveEigenvalue5 J K₁ K₂ =
      ((-(J : ℂ) - 2 * (K₁ : ℂ) - 4 * (K₂ : ℂ)) +
        if 0 ≤ thinWaveDiscriminant J K₁ K₂ then
          ((Real.sqrt (thinWaveDiscriminant J K₁ K₂) : ℝ) : ℂ)
        else Complex.I * ((Real.sqrt (-thinWaveDiscriminant J K₁ K₂) : ℝ) : ℂ)) / 8 := rfl

theorem thinWaveEigenvalue6_def (J K₁ K₂ : ℝ) :
    thinWaveEigenvalue6 J K₁ K₂ =
      ((-(J : ℂ) - 2 * (K₁ : ℂ) - 4 * (K₂ : ℂ)) -
        if 0 ≤ thinWaveDiscriminant J K₁ K₂ then
          ((Real.sqrt (thinWaveDiscriminant J K₁ K₂) : ℝ) : ℂ)
        else Complex.I * ((Real.sqrt (-thinWaveDiscriminant J K₁ K₂) : ℝ) : ℂ)) / 8 := rfl

private lemma thinWaveEigenvalue5_eq (J K₁ K₂ : ℝ) :
    thinWaveEigenvalue5 J K₁ K₂ =
      ((-(J : ℂ) - 2 * (K₁ : ℂ) - 4 * (K₂ : ℂ)) +
        complexRealSqrt (thinWaveDiscriminant J K₁ K₂)) / 8 := rfl

private lemma thinWaveEigenvalue6_eq (J K₁ K₂ : ℝ) :
    thinWaveEigenvalue6 J K₁ K₂ =
      ((-(J : ℂ) - 2 * (K₁ : ℂ) - 4 * (K₂ : ℂ)) -
        complexRealSqrt (thinWaveDiscriminant J K₁ K₂)) / 8 := rfl

private lemma thinWaveDiscriminant_sub_sq (J K₁ K₂ : ℝ) :
    thinWaveDiscriminant J K₁ K₂ - (J + 2 * K₁ + 4 * K₂) ^ 2 = 32 * J * (2 * K₁ + K₂) := by
  rw [thinWaveDiscriminant_def]
  ring

/-- Over $\mathbb{C}[X]$, `thinWaveMode2Poly J K₁ K₂` factors into the two linear factors
$(X - \lambda_5)(X - \lambda_6)$. -/
theorem map_thinWaveMode2Poly_eq (J K₁ K₂ : ℝ) :
    (thinWaveMode2Poly J K₁ K₂).map (algebraMap ℝ ℂ) =
      (X - C (thinWaveEigenvalue5 J K₁ K₂)) * (X - C (thinWaveEigenvalue6 J K₁ K₂)) := by
  rw [thinWaveMode2Poly_def]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C]
  have hsum : thinWaveEigenvalue5 J K₁ K₂ + thinWaveEigenvalue6 J K₁ K₂ =
      -(((J + 2 * K₁ + 4 * K₂) / 4 : ℝ) : ℂ) := by
    rw [thinWaveEigenvalue5_eq, thinWaveEigenvalue6_eq]
    push_cast
    ring
  have hprod : thinWaveEigenvalue5 J K₁ K₂ * thinWaveEigenvalue6 J K₁ K₂ =
      ((J * (-2 * K₁ - K₂) / 2 : ℝ) : ℂ) := by
    rw [thinWaveEigenvalue5_eq, thinWaveEigenvalue6_eq]
    have hsq := complexRealSqrt_sq (thinWaveDiscriminant J K₁ K₂)
    have hdiff := congrArg (algebraMap ℝ ℂ) (thinWaveDiscriminant_sub_sq J K₁ K₂)
    push_cast at hdiff
    calc
      ((-(J : ℂ) - 2 * (K₁ : ℂ) - 4 * (K₂ : ℂ)) +
          complexRealSqrt (thinWaveDiscriminant J K₁ K₂)) / 8 *
        (((-(J : ℂ) - 2 * (K₁ : ℂ) - 4 * (K₂ : ℂ)) -
          complexRealSqrt (thinWaveDiscriminant J K₁ K₂)) / 8)
          = (((J : ℂ) + 2 * (K₁ : ℂ) + 4 * (K₂ : ℂ)) ^ 2 -
              (complexRealSqrt (thinWaveDiscriminant J K₁ K₂)) ^ 2) / 64 := by ring
      _ = (((J : ℂ) + 2 * (K₁ : ℂ) + 4 * (K₂ : ℂ)) ^ 2 -
            (thinWaveDiscriminant J K₁ K₂ : ℂ)) / 64 := by rw [hsq]
      _ = -(32 * (J : ℂ) * (2 * (K₁ : ℂ) + (K₂ : ℂ))) / 64 := by linear_combination -hdiff / 64
      _ = ((J * (-2 * K₁ - K₂) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hC1 : algebraMap ℝ ℂ ((J + 2 * K₁ + 4 * K₂) / 4) =
      -(thinWaveEigenvalue5 J K₁ K₂ + thinWaveEigenvalue6 J K₁ K₂) := by
    rw [hsum, neg_neg]; rfl
  have hC2 : algebraMap ℝ ℂ (J * (-2 * K₁ - K₂) / 2) =
      thinWaveEigenvalue5 J K₁ K₂ * thinWaveEigenvalue6 J K₁ K₂ := hprod.symm
  rw [hC1, hC2, C_neg, C_mul]
  simp only [map_add]
  ring

private lemma charpoly_fin3_eq_det (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.charpoly =
      (X - C (M 0 0)) * ((X - C (M 1 1)) * (X - C (M 2 2)) - C (M 1 2) * C (M 2 1)) -
      (-C (M 0 1)) * (-C (M 1 0) * (X - C (M 2 2)) - (-C (M 1 2)) * (-C (M 2 0))) +
      (-C (M 0 2)) * ((-C (M 1 0)) * (-C (M 2 1)) - (X - C (M 1 1)) * (-C (M 2 0))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h02, h10, h12, h20, h21, zero_sub]
  ring

private lemma charpoly_block_zero (N : ℕ) (J K₁ K₂ : ℝ) (m : Fin N) (hm : (m : ℕ) = 0) :
    (dftBlockDiagMatrix N J K₁ K₂ m).charpoly = X ^ 3 := by
  have h0 : dftBlockDiagMatrix N J K₁ K₂ m = 0 := by
    ext r c; simp [dftBlockDiagMatrix_apply, hm]
  rw [h0, Matrix.charpoly_zero]
  simp

private lemma charpoly_block_mode2 {N : ℕ} (hN4 : N ≠ 4) (J K₁ K₂ : ℝ) (m : Fin N)
    (hm0 : (m : ℕ) ≠ 0) (hm2 : (m : ℕ) = 2 ∨ (m : ℕ) + 2 = N) :
    (dftBlockDiagMatrix N J K₁ K₂ m).charpoly =
      (X + C ((J : ℂ) / 4)) * (thinWaveMode2Poly J K₁ K₂).map (algebraMap ℝ ℂ) := by
  have hnot42 : ¬ (N = 4 ∧ (m : ℕ) = 2) := fun ⟨h4, _⟩ ↦ hN4 h4
  have hent : ∀ r c : Fin 3, dftBlockDiagMatrix N J K₁ K₂ m r c =
      match r, c with
      | 0, 0 => -(J : ℂ) / 4 | 0, 1 => 0 | 0, 2 => 3 * (J : ℂ) / 4
      | 1, 0 => 0 | 1, 1 => -(J : ℂ) / 4 | 1, 2 => 3 * (J : ℂ) / 4
      | 2, 0 => (3 * (K₁ : ℂ) + 2 * (K₂ : ℂ)) / 4
      | 2, 1 => (3 * (K₁ : ℂ) + 2 * (K₂ : ℂ)) / 4
      | 2, 2 => -((K₁ : ℂ) + 2 * (K₂ : ℂ)) / 2 := by
    intro r c
    simp only [dftBlockDiagMatrix_apply, hm0, ↓reduceIte, hnot42, hm2]
    rfl
  rw [charpoly_fin3_eq_det]
  simp only [hent, thinWaveMode2Poly_def, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap, C_0]
  have hc2 : C ((J : ℂ) / 4) * C (((J + 2 * K₁ + 4 * K₂) / 4 : ℝ) : ℂ) +
      C ((J * (-2 * K₁ - K₂) / 2 : ℝ) : ℂ) =
      (-C (-(J : ℂ) / 4)) * (-C (-((K₁ : ℂ) + 2 * (K₂ : ℂ)) / 2)) * 2 +
      (-C (-(J : ℂ) / 4)) ^ 2 -
      C (3 * (J : ℂ) / 4) * C ((3 * (K₁ : ℂ) + 2 * (K₂ : ℂ)) / 4) * 2 := by
    simp only [← C_ofNat, ← C_neg, ← C_mul, ← C_add, ← C_sub, ← C_pow]
    congr 1; push_cast; ring
  have hc1 : C ((J : ℂ) / 4) + C (((J + 2 * K₁ + 4 * K₂) / 4 : ℝ) : ℂ) =
      -C (-(J : ℂ) / 4) * 2 - C (-((K₁ : ℂ) + 2 * (K₂ : ℂ)) / 2) := by
    simp only [← C_ofNat, ← C_neg, ← C_mul, ← C_add, ← C_sub]
    congr 1; push_cast; ring
  have hc0 : C ((J : ℂ) / 4) * C ((J * (-2 * K₁ - K₂) / 2 : ℝ) : ℂ) =
      (-C (-(J : ℂ) / 4)) ^ 2 * (-C (-((K₁ : ℂ) + 2 * (K₂ : ℂ)) / 2)) -
      (-C (-(J : ℂ) / 4)) * C (3 * (J : ℂ) / 4) *
        C ((3 * (K₁ : ℂ) + 2 * (K₂ : ℂ)) / 4) * 2 := by
    simp only [← C_ofNat, ← C_neg, ← C_mul, ← C_sub, ← C_pow]
    congr 1; push_cast; ring
  linear_combination -X ^ 2 * hc1 - X * hc2 - hc0

private lemma charpoly_block_mode2_fin4 (J K₁ K₂ : ℝ) :
    (dftBlockDiagMatrix 4 J K₁ K₂ ⟨2, by norm_num⟩).charpoly =
      X * (X ^ 2 + C (2 * (K₂ : ℂ)) * X - C (2 * (J : ℂ) * (K₁ : ℂ))) := by
  have hent : ∀ r c : Fin 3, dftBlockDiagMatrix 4 J K₁ K₂ ⟨2, by norm_num⟩ r c =
      match r, c with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => (J : ℂ)
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => (J : ℂ)
      | 2, 0 => (K₁ : ℂ) | 2, 1 => (K₁ : ℂ) | 2, 2 => -2 * (K₂ : ℂ) := by
    intro r c
    simp [dftBlockDiagMatrix_apply]
    rfl
  rw [charpoly_fin3_eq_det]
  simp only [hent, C_0, C_neg, C_mul, C_ofNat]
  ring

private lemma charpoly_block_other {N : ℕ} (J K₁ K₂ : ℝ) (m : Fin N)
    (hm0 : (m : ℕ) ≠ 0) (hm2 : ¬ ((m : ℕ) = 2 ∨ (m : ℕ) + 2 = N)) :
    (dftBlockDiagMatrix N J K₁ K₂ m).charpoly =
      X * (X + C ((J : ℂ) / 2)) * (X + C (((J + 2 * K₁ + 2 * K₂) / 2 : ℝ) : ℂ)) := by
  have hnot42 : ¬ (N = 4 ∧ (m : ℕ) = 2) := fun ⟨_, h2⟩ ↦ hm2 (Or.inl h2)
  have hent : ∀ r c : Fin 3, dftBlockDiagMatrix N J K₁ K₂ m r c =
      match r, c with
      | 0, 0 => -(J : ℂ) / 2 | 0, 1 => 0 | 0, 2 => (J : ℂ) / 2
      | 1, 0 => 0 | 1, 1 => -(J : ℂ) / 2 | 1, 2 => (J : ℂ) / 2
      | 2, 0 => ((K₁ : ℂ) + (K₂ : ℂ)) / 2
      | 2, 1 => ((K₁ : ℂ) + (K₂ : ℂ)) / 2
      | 2, 2 => -((K₁ : ℂ) + (K₂ : ℂ)) := by
    intro r c
    simp only [dftBlockDiagMatrix_apply, hm0, ↓reduceIte, hnot42, hm2]
    rfl
  rw [charpoly_fin3_eq_det]
  simp only [hent, C_0]
  have hc2 : C ((J : ℂ) / 2) + C (((J + 2 * K₁ + 2 * K₂) / 2 : ℝ) : ℂ) =
      -C (-(J : ℂ) / 2) * 2 - C (-((K₁ : ℂ) + (K₂ : ℂ))) := by
    simp only [← C_ofNat, ← C_neg, ← C_mul, ← C_add, ← C_sub]
    congr 1; push_cast; ring
  have hc1 : C ((J : ℂ) / 2) * C (((J + 2 * K₁ + 2 * K₂) / 2 : ℝ) : ℂ) =
      (-C (-(J : ℂ) / 2)) * (-C (-((K₁ : ℂ) + (K₂ : ℂ)))) * 2 +
      (-C (-(J : ℂ) / 2)) ^ 2 -
      C ((J : ℂ) / 2) * C (((K₁ : ℂ) + (K₂ : ℂ)) / 2) * 2 := by
    simp only [← C_ofNat, ← C_neg, ← C_mul, ← C_add, ← C_sub, ← C_pow]
    congr 1; push_cast; ring
  have hc0 : (0 : Polynomial ℂ) =
      (-C (-(J : ℂ) / 2)) ^ 2 * (-C (-((K₁ : ℂ) + (K₂ : ℂ)))) -
      (-C (-(J : ℂ) / 2)) * C ((J : ℂ) / 2) * C (((K₁ : ℂ) + (K₂ : ℂ)) / 2) * 2 := by
    rw [← C_0]
    simp only [← C_ofNat, ← C_neg, ← C_mul, ← C_sub, ← C_pow]
    congr 1; ring
  linear_combination -X ^ 2 * hc2 - X * hc1 - hc0

/-- Exact real characteristic polynomial factorization of the linearized vector field around any
positive-chirality thin phase wave equilibrium for every population size $N \ge 3$ with $N \neq 4$.
-/
theorem charpoly_fderiv_thinPhaseWave {N : ℕ} (hN : 3 ≤ N) (hN4 : N ≠ 4)
    (J K₁ K₂ C₁ C₂ C₃ : ℝ) :
    ((fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (thinPhaseWaveConfig N C₁ C₂ C₃)).toLinearMap).charpoly =
      X ^ N * (X + C (J / 4)) ^ 2 * (X + C (J / 2)) ^ (N - 3) *
        (X + C ((J + 2 * K₁ + 2 * K₂) / 2)) ^ (N - 3) * (thinWaveMode2Poly J K₁ K₂) ^ 2 := by
  rw [fderiv_vectorField_thinPhaseWaveConfig]
  change (thinWaveJacCLM N J K₁ K₂).toLinearMap.charpoly = _
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [map_charpoly_thinWaveJacCLM hN J K₁ K₂]
  let m0 : Fin N := ⟨0, by omega⟩
  let m2 : Fin N := ⟨2, by omega⟩
  let mN2 : Fin N := ⟨N - 2, by omega⟩
  have hm2_ne0 : m2 ≠ m0 := by simp [Fin.ext_iff, m2, m0]
  have hmN2_ne0 : mN2 ≠ m0 := by simp [Fin.ext_iff, mN2, m0]; omega
  have hmN2_ne2 : mN2 ≠ m2 := by simp [Fin.ext_iff, mN2, m2]; omega
  let S : Finset (Fin N) := {m0, m2, mN2}
  have hS_sub : S ⊆ Finset.univ := Finset.subset_univ S
  rw [← Finset.prod_sdiff hS_sub]
  have hS_prod : ∏ m ∈ S, (dftBlockDiagMatrix N J K₁ K₂ m).charpoly =
      (dftBlockDiagMatrix N J K₁ K₂ m0).charpoly *
        ((dftBlockDiagMatrix N J K₁ K₂ m2).charpoly *
         (dftBlockDiagMatrix N J K₁ K₂ mN2).charpoly) := by
    simp [S, hm2_ne0.symm, hmN2_ne0.symm, hmN2_ne2.symm]
  have hrest : ∏ m ∈ (Finset.univ \ S), (dftBlockDiagMatrix N J K₁ K₂ m).charpoly =
      (X * (X + C ((J : ℂ) / 2)) *
        (X + C (((J + 2 * K₁ + 2 * K₂) / 2 : ℝ) : ℂ))) ^ (N - 3) := by
    have hcongr : ∀ m ∈ (Finset.univ \ S), (dftBlockDiagMatrix N J K₁ K₂ m).charpoly =
        X * (X + C ((J : ℂ) / 2)) *
          (X + C (((J + 2 * K₁ + 2 * K₂) / 2 : ℝ) : ℂ)) := by
      intro m hm
      rw [Finset.mem_sdiff] at hm
      have hm_notin : m ∉ S := hm.2
      have hne0 : (m : ℕ) ≠ 0 := fun h ↦ hm_notin (by
        simp [S, Fin.ext_iff, m0, h])
      have hnot2 : ¬ ((m : ℕ) = 2 ∨ (m : ℕ) + 2 = N) := by
        rintro (h2 | hp2)
        · exact hm_notin (by simp [S, Fin.ext_iff, m2, h2])
        · exact hm_notin (by simp [S, Fin.ext_iff, mN2]; omega)
      exact charpoly_block_other J K₁ K₂ m hne0 hnot2
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_sdiff_of_subset hS_sub,
      Finset.card_univ, Fintype.card_fin]
    have hScard : S.card = 3 := by
      simp [S, hm2_ne0.symm, hmN2_ne0.symm, hmN2_ne2.symm]
    rw [hScard]
  rw [hS_prod, hrest, charpoly_block_zero N J K₁ K₂ m0 rfl,
    charpoly_block_mode2 hN4 J K₁ K₂ m2 (by simp [m2]) (Or.inl rfl),
    charpoly_block_mode2 hN4 J K₁ K₂ mN2 (by simp [mN2]; omega) (Or.inr (by simp [mN2]; omega))]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp only [C_add, C_mul, C_div, C_ofNat]
  have hpowX : (X : Polynomial ℂ) ^ 3 * ((X : Polynomial ℂ) ^ (N - 3)) =
      (X : Polynomial ℂ) ^ N := by
    rw [← pow_add, show 3 + (N - 3) = N by omega]
  rw [mul_pow, mul_pow]
  linear_combination hpowX *
    ((X + C (J : ℂ) / 2) ^ (N - 3) *
      (X + (C (J : ℂ) + 2 * C (K₁ : ℂ) + 2 * C (K₂ : ℂ)) / 2) ^ (N - 3) *
      ((X + C (J : ℂ) / 4) * (thinWaveMode2Poly J K₁ K₂).map (algebraMap ℝ ℂ)) *
      ((X + C (J : ℂ) / 4) * (thinWaveMode2Poly J K₁ K₂).map (algebraMap ℝ ℂ)))

/-- Complete complex linear factorization of the thin phase wave Jacobian characteristic
polynomial over $\mathbb{C}[X]$ for every $N \ge 3$ with $N \neq 4$. -/
theorem map_charpoly_fderiv_thinPhaseWave_eq_prod {N : ℕ} (hN : 3 ≤ N) (hN4 : N ≠ 4)
    (J K₁ K₂ C₁ C₂ C₃ : ℝ) :
    ((fderiv ℝ (vectorField J K₁ K₂ 0 0 0)
        (thinPhaseWaveConfig N C₁ C₂ C₃)).toLinearMap).charpoly.map (algebraMap ℝ ℂ) =
      X ^ N * (X + C ((J / 4 : ℝ) : ℂ)) ^ 2 * (X + C ((J / 2 : ℝ) : ℂ)) ^ (N - 3) *
        (X + C (((J + 2 * K₁ + 2 * K₂) / 2 : ℝ) : ℂ)) ^ (N - 3) *
        (X - C (thinWaveEigenvalue5 J K₁ K₂)) ^ 2 *
        (X - C (thinWaveEigenvalue6 J K₁ K₂)) ^ 2 := by
  rw [charpoly_fderiv_thinPhaseWave hN hN4 J K₁ K₂ C₁ C₂ C₃]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap]
  rw [map_thinWaveMode2Poly_eq J K₁ K₂]
  ring

end ThinWaveSpectrum

section ThinWaveStability

/-- Intrinsic transverse spectral stability predicate for the thin phase wave equilibrium: the
$N$-fold rotational-symmetry zero eigenvalue has exact algebraic multiplicity $N$, and every
nonzero complex eigenvalue of the linearized vector field has strictly negative real part. -/
def IsThinWaveSpectrallyStable (N : ℕ) (J K₁ K₂ : ℝ) : Prop :=
  let χ := ((fderiv ℝ (vectorField J K₁ K₂ 0 0 0)
    (thinPhaseWaveConfig N 0 0 0)).toLinearMap).charpoly
  X ^ N ∣ χ ∧ ¬ X ^ (N + 1) ∣ χ ∧ ∀ z : ℂ, aeval z χ = 0 → z ≠ 0 → z.re < 0

theorem isThinWaveSpectrallyStable_def (N : ℕ) (J K₁ K₂ : ℝ) :
    IsThinWaveSpectrallyStable N J K₁ K₂ ↔
      let χ := ((fderiv ℝ (vectorField J K₁ K₂ 0 0 0)
        (thinPhaseWaveConfig N 0 0 0)).toLinearMap).charpoly
      X ^ N ∣ χ ∧ ¬ X ^ (N + 1) ∣ χ ∧ ∀ z : ℂ, aeval z χ = 0 → z ≠ 0 → z.re < 0 := Iff.rfl

private lemma quadratic_hurwitz_iff (b c : ℝ) :
    (∀ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → z.re < 0) ↔ 0 < b ∧ 0 < c := by
  let d : ℝ := b ^ 2 - 4 * c
  let s : ℂ := complexRealSqrt d
  let z₁ : ℂ := (-(b : ℂ) + s) / 2
  let z₂ : ℂ := (-(b : ℂ) - s) / 2
  have hz1 : z₁ ^ 2 + (b : ℂ) * z₁ + (c : ℂ) = 0 := by
    have hs := complexRealSqrt_sq d
    have hd : (d : ℂ) = (b : ℂ) ^ 2 - 4 * (c : ℂ) := by push_cast [d]; ring
    calc
      z₁ ^ 2 + (b : ℂ) * z₁ + (c : ℂ)
          = (s ^ 2 - ((b : ℂ) ^ 2 - 4 * (c : ℂ))) / 4 := by dsimp [z₁]; ring
      _ = 0 := by rw [hs, hd, sub_self, zero_div]
  have hz2 : z₂ ^ 2 + (b : ℂ) * z₂ + (c : ℂ) = 0 := by
    have hs := complexRealSqrt_sq d
    have hd : (d : ℂ) = (b : ℂ) ^ 2 - 4 * (c : ℂ) := by push_cast [d]; ring
    calc
      z₂ ^ 2 + (b : ℂ) * z₂ + (c : ℂ)
          = (s ^ 2 - ((b : ℂ) ^ 2 - 4 * (c : ℂ))) / 4 := by dsimp [z₂]; ring
      _ = 0 := by rw [hs, hd, sub_self, zero_div]
  constructor
  · intro h
    have hre1 := h z₁ hz1
    have hre2 := h z₂ hz2
    have hsum : z₁.re + z₂.re = -b := by
      have hC : z₁ + z₂ = -(b : ℂ) := by dsimp [z₁, z₂]; ring
      simpa using congrArg Complex.re hC
    have hb : 0 < b := by linarith
    have hc : 0 < c := by
      have him := congrArg Complex.im hz1
      have hre := congrArg Complex.re hz1
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at him
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] at hre
      by_cases hzim : z₁.im = 0
      · have hprod : z₁ * z₂ = (c : ℂ) := by
          have hs := complexRealSqrt_sq d
          have hd : (d : ℂ) = (b : ℂ) ^ 2 - 4 * (c : ℂ) := by push_cast [d]; ring
          calc
            z₁ * z₂ = ((b : ℂ) ^ 2 - s ^ 2) / 4 := by dsimp [z₁, z₂]; ring
            _ = (c : ℂ) := by rw [hs, hd]; ring
        have him2 : z₂.im = 0 := by
          have hC : z₁.im + z₂.im = 0 := by
            have := congrArg Complex.im (show z₁ + z₂ = -(b : ℂ) by dsimp [z₁, z₂]; ring)
            simpa using this
          linarith
        have hc_eq : z₁.re * z₂.re = c := by
          have := congrArg Complex.re hprod
          simpa [Complex.mul_re, hzim, him2] using this
        nlinarith
      · have h2re : 2 * z₁.re + b = 0 := by
          have hfact : z₁.im * (2 * z₁.re + b) = 0 := by linarith
          exact (mul_eq_zero.mp hfact).resolve_left hzim
        have hre_eq : z₁.re = -b / 2 := by linarith
        rw [hre_eq] at hre
        have hcsq : c = b ^ 2 / 4 + z₁.im ^ 2 := by linarith
        nlinarith [sq_pos_of_ne_zero hzim]
    exact ⟨hb, hc⟩
  · rintro ⟨hb, hc⟩ z hz
    have him := congrArg Complex.im hz
    have hre := congrArg Complex.re hz
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at him
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hre
    by_cases hzim : z.im = 0
    · rw [hzim, mul_zero, sub_zero] at hre
      by_contra hge
      have hzge : 0 ≤ z.re := le_of_not_gt hge
      nlinarith [sq_nonneg z.re]
    · have hfact : z.im * (2 * z.re + b) = 0 := by linarith
      have h2re : 2 * z.re + b = 0 := (mul_eq_zero.mp hfact).resolve_left hzim
      linarith

private lemma aeval_zero_eq_eval_zero (p : Polynomial ℝ) :
    aeval (0 : ℂ) p = ((p.eval 0 : ℝ) : ℂ) := by
  have h := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (0 : ℝ) p
  simpa using h

private lemma mode2Poly_aeval_iff (J K₁ K₂ : ℝ) (z : ℂ) :
    aeval z (thinWaveMode2Poly J K₁ K₂) = 0 ↔
      z ^ 2 + (((J + 2 * K₁ + 4 * K₂) / 4 : ℝ) : ℂ) * z +
        ((J * (-2 * K₁ - K₂) / 2 : ℝ) : ℂ) = 0 := by
  rw [thinWaveMode2Poly_def]
  simp [map_add, map_pow, map_mul, aeval_X, aeval_C]

/-- Exact transverse spectral stability equivalence for the thin phase wave state when $N \ge 5$.
-/
theorem isThinWaveSpectrallyStable_iff {N : ℕ} (hN : 5 ≤ N) (J K₁ K₂ : ℝ) :
    IsThinWaveSpectrallyStable N J K₁ K₂ ↔
      0 < J ∧ -J < 2 * (K₁ + K₂) ∧ 2 * K₁ + K₂ < 0 ∧ -J < 2 * (K₁ + 2 * K₂) := by
  have hN3 : 3 ≤ N := by omega
  have hN4 : N ≠ 4 := by omega
  have hN3_pos : 0 < N - 3 := by omega
  rw [isThinWaveSpectrallyStable_def]
  dsimp only
  set χ := ((fderiv ℝ (vectorField J K₁ K₂ 0 0 0)
    (thinPhaseWaveConfig N 0 0 0)).toLinearMap).charpoly
  have hχ : χ = X ^ N * (X + C (J / 4)) ^ 2 * (X + C (J / 2)) ^ (N - 3) *
      (X + C ((J + 2 * K₁ + 2 * K₂) / 2)) ^ (N - 3) * (thinWaveMode2Poly J K₁ K₂) ^ 2 :=
    charpoly_fderiv_thinPhaseWave hN3 hN4 J K₁ K₂ 0 0 0
  set Q : Polynomial ℝ :=
    (X + C (J / 4)) ^ 2 * (X + C (J / 2)) ^ (N - 3) *
      (X + C ((J + 2 * K₁ + 2 * K₂) / 2)) ^ (N - 3) * (thinWaveMode2Poly J K₁ K₂) ^ 2
  have hχ_eq : χ = X ^ N * Q := by rw [hχ]; simp only [Q]; ring
  have hdvdN : X ^ N ∣ χ := ⟨Q, hχ_eq⟩
  have hndvd_iff : ¬ X ^ (N + 1) ∣ χ ↔ Q.eval 0 ≠ 0 := by
    rw [hχ_eq, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero N X_ne_zero),
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have hroots_iff : (¬ X ^ (N + 1) ∣ χ ∧ ∀ z : ℂ, aeval z χ = 0 → z ≠ 0 → z.re < 0) ↔
      (∀ z : ℂ, aeval z Q = 0 → z.re < 0) := by
    rw [hndvd_iff]
    constructor
    · rintro ⟨hq0, hnz⟩ z hz
      by_cases hz0 : z = 0
      · subst hz0
        rw [aeval_zero_eq_eval_zero, Complex.ofReal_eq_zero] at hz
        exact absurd hz hq0
      · exact hnz z (by rw [hχ_eq, map_mul, hz, mul_zero]) hz0
    · intro hneg
      refine ⟨fun hq0 ↦ ?_, fun z hz hzne ↦ ?_⟩
      · have h0 : aeval (0 : ℂ) Q = 0 := by
          rw [aeval_zero_eq_eval_zero, hq0, Complex.ofReal_zero]
        have hlt := hneg 0 h0
        simp at hlt
      · rw [hχ_eq, map_mul, mul_eq_zero] at hz
        rcases hz with hpow | hq
        · rw [map_pow, aeval_X, pow_eq_zero_iff (by omega)] at hpow
          exact absurd hpow hzne
        · exact hneg z hq
  rw [and_iff_right hdvdN, hroots_iff]
  have hQ_aeval : ∀ z : ℂ, aeval z Q = 0 ↔
      z = -((J / 4 : ℝ) : ℂ) ∨ z = -((J / 2 : ℝ) : ℂ) ∨
      z = -(((J + 2 * K₁ + 2 * K₂) / 2 : ℝ) : ℂ) ∨ aeval z (thinWaveMode2Poly J K₁ K₂) = 0 := by
    intro z
    simp only [Q, map_mul, map_pow, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
      pow_eq_zero_iff hN3_pos.ne', map_add, aeval_X, aeval_C]
    simp only [Complex.coe_algebraMap, add_eq_zero_iff_eq_neg, or_assoc]
  constructor
  · intro hneg
    have h1 : (-((J / 4 : ℝ) : ℂ)).re < 0 := hneg _ ((hQ_aeval _).mpr (Or.inl rfl))
    have hJ : 0 < J := by simp at h1; linarith
    have h3 : (-(((J + 2 * K₁ + 2 * K₂) / 2 : ℝ) : ℂ)).re < 0 :=
      hneg _ ((hQ_aeval _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have h4 : -J < 2 * (K₁ + K₂) := by simp at h3; linarith
    have hmode : ∀ z : ℂ, z ^ 2 + (((J + 2 * K₁ + 4 * K₂) / 4 : ℝ) : ℂ) * z +
        ((J * (-2 * K₁ - K₂) / 2 : ℝ) : ℂ) = 0 → z.re < 0 := fun z hz ↦
      hneg z ((hQ_aeval z).mpr (Or.inr (Or.inr (Or.inr ((mode2Poly_aeval_iff J K₁ K₂ z).mpr hz)))))
    obtain ⟨hb, hc⟩ := (quadratic_hurwitz_iff ((J + 2 * K₁ + 4 * K₂) / 4)
      (J * (-2 * K₁ - K₂) / 2)).mp hmode
    have h56_b : -J < 2 * (K₁ + 2 * K₂) := by linarith
    have h56_c : 2 * K₁ + K₂ < 0 := by
      have : 0 < J * (-2 * K₁ - K₂) := by linarith
      nlinarith
    exact ⟨hJ, h4, h56_c, h56_b⟩
  · rintro ⟨hJ, h4, h56_c, h56_b⟩ z hz
    rcases (hQ_aeval z).mp hz with rfl | rfl | rfl | hm
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · have hb : 0 < (J + 2 * K₁ + 4 * K₂) / 4 := by linarith
      have hc : 0 < J * (-2 * K₁ - K₂) / 2 := by nlinarith
      exact (quadratic_hurwitz_iff _ _).mpr ⟨hb, hc⟩ z ((mode2Poly_aeval_iff J K₁ K₂ z).mp hm)

/-- Non-emergence under repulsive spatial coupling: for $N \ge 5$ and $J \le 0$, no thin phase
wave equilibrium is spectrally stable. -/
theorem not_isThinWaveSpectrallyStable_of_nonpos {N : ℕ} (hN : 5 ≤ N) {J : ℝ} (hJ : J ≤ 0)
    (K₁ K₂ : ℝ) : ¬ IsThinWaveSpectrallyStable N J K₁ K₂ := by
  rw [isThinWaveSpectrallyStable_iff hN]
  intro ⟨hpos, _⟩
  linarith

/-- Positive witness for `IsThinWaveSpectrallyStable`: for $N = 5$, $(J, K_1, K_2) = (2, -1, 1)$
satisfies all spectral stability inequalities and hence is spectrally stable. -/
theorem isThinWaveSpectrallyStable_witness : IsThinWaveSpectrallyStable 5 2 (-1) 1 := by
  rw [isThinWaveSpectrallyStable_iff (by norm_num : 5 ≤ 5)]
  norm_num

/-- Negative witness for `IsThinWaveSpectrallyStable`: for $N = 5$, $(J, K_1, K_2) = (1, 1, 1)$
violates $2 K_1 + K_2 < 0$ and hence is not spectrally stable. -/
theorem not_isThinWaveSpectrallyStable_witness : ¬ IsThinWaveSpectrallyStable 5 1 1 1 := by
  rw [isThinWaveSpectrallyStable_iff (by norm_num : 5 ≤ 5)]
  norm_num

end ThinWaveStability

section SourceErrataCounterexamples

/-- Counterexample witnessing the $N = 4$ spectral erratum: at $N = 4$ and $(J, K_1, K_2) =
(2, -1, 1)$, all four paper stability inequalities and the equilibrium and thin-phase-wave order
parameter predicates hold, yet the Jacobian characteristic polynomial equals
$X^6 (X + 1)^4 (X^2 + 2X + 4)$, so $-J / 4 = -1 / 2$ is not a root and $X^6$ divides the
characteristic polynomial (refuting both the $N = 4$ eigenvalue formula and stability). -/
theorem thinPhaseWave_fin4_erratum_counterexample :
    let J : ℝ := 2
    let K₁ : ℝ := -1
    let K₂ : ℝ := 1
    let z := thinPhaseWaveConfig 4 0 0 0
    let χ := ((fderiv ℝ (vectorField J K₁ K₂ 0 0 0) z).toLinearMap).charpoly
    IsEquilibrium J K₁ K₂ 0 0 0 z.1 z.2.1 z.2.2 ∧
    IsThinPhaseWaveOrderParams (rainbowSPlus 4 1 z.1 z.2.2) (rainbowSMinus 4 1 z.1 z.2.2)
      (rainbowTPlus 4 1 z.2.1 z.2.2) (rainbowTMinus 4 1 z.2.1 z.2.2) ∧
    (0 < J ∧ -J < 2 * (K₁ + K₂) ∧ 2 * K₁ + K₂ < 0 ∧ -J < 2 * (K₁ + 2 * K₂)) ∧
    χ = X ^ 6 * (X + 1) ^ 4 * (X ^ 2 + 2 * X + 4) ∧
    χ.eval (-J / 4) ≠ 0 ∧
    X ^ 6 ∣ χ ∧
    ¬ IsThinWaveSpectrallyStable 4 J K₁ K₂ := by
  dsimp only
  have heq := isEquilibrium_thinPhaseWaveConfig 4 2 (-1) 1 0 0 0
  have hop := (isThinPhaseWaveOrderParams_thinPhaseWaveConfig (by norm_num : 3 ≤ 4) 0 0 0).2.2.2.2
  have hineq : (0 : ℝ) < 2 ∧ -(2 : ℝ) < 2 * ((-1 : ℝ) + 1) ∧
      2 * (-1 : ℝ) + 1 < 0 ∧ -(2 : ℝ) < 2 * ((-1 : ℝ) + 2 * 1) := by norm_num
  have hχ : ((fderiv ℝ (vectorField 2 (-1) 1 0 0 0)
        (thinPhaseWaveConfig 4 0 0 0)).toLinearMap).charpoly =
      X ^ 6 * (X + 1) ^ 4 * (X ^ 2 + 2 * X + 4) := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    change (thinWaveJacCLM 4 2 (-1) 1).toLinearMap.charpoly.map (algebraMap ℝ ℂ) = _
    rw [map_charpoly_thinWaveJacCLM (by norm_num : 3 ≤ 4) 2 (-1) 1, Fin.prod_univ_four]
    have h0 := charpoly_block_zero 4 2 (-1) 1 (0 : Fin 4) rfl
    have h1 := charpoly_block_other 2 (-1) 1 (1 : Fin 4) (by decide) (by decide)
    have h2 : (dftBlockDiagMatrix 4 2 (-1) 1 (2 : Fin 4)).charpoly =
        X * (X ^ 2 + C (2 * ((1 : ℝ) : ℂ)) * X - C (2 * ((2 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ))) :=
      charpoly_block_mode2_fin4 2 (-1) 1
    have h3 := charpoly_block_other 2 (-1) 1 (3 : Fin 4) (by decide) (by decide)
    rw [h0, h1, h2, h3]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
    norm_num
    simp only [C_ofNat]
    ring_nf
  have heval : (((fderiv ℝ (vectorField 2 (-1) 1 0 0 0)
      (thinPhaseWaveConfig 4 0 0 0)).toLinearMap).charpoly).eval (-(2 : ℝ) / 4) ≠ 0 := by
    rw [hχ]
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
    norm_num
  have hdvd6 : X ^ 6 ∣ ((fderiv ℝ (vectorField 2 (-1) 1 0 0 0)
      (thinPhaseWaveConfig 4 0 0 0)).toLinearMap).charpoly := by
    rw [hχ]
    exact ⟨(X + 1) ^ 4 * (X ^ 2 + 2 * X + 4), by ring⟩
  have hnstab : ¬ IsThinWaveSpectrallyStable 4 2 (-1) 1 := by
    rw [isThinWaveSpectrallyStable_def]
    intro ⟨_, hndvd5, _⟩
    apply hndvd5
    exact dvd_trans (pow_dvd_pow X (by norm_num : 5 ≤ 6)) hdvd6
  exact ⟨heq, hop, hineq, hχ, heval, hdvd6, hnstab⟩

/-- Counterexample witnessing the $N = 3$ stability-boundary erratum: at $N = 3$ and
$(J, K_1, K_2) = (1, -3, 9 / 5)$, the thin phase wave state is spectrally stable even though
$-J \not< 2 (K_1 + K_2)$ (because $N - 3 = 0$ eliminates the $\lambda_4$ factor from the
characteristic polynomial). -/
theorem thinPhaseWave_fin3_erratum_counterexample :
    let J : ℝ := 1
    let K₁ : ℝ := -3
    let K₂ : ℝ := 9 / 5
    IsThinWaveSpectrallyStable 3 J K₁ K₂ ∧ ¬ (-J < 2 * (K₁ + K₂)) := by
  dsimp only
  have hnot : ¬ (-(1 : ℝ) < 2 * ((-3 : ℝ) + 9 / 5)) := by norm_num
  refine ⟨?_, hnot⟩
  rw [isThinWaveSpectrallyStable_def]
  dsimp only
  have hχ : ((fderiv ℝ (vectorField 1 (-3) (9 / 5) 0 0 0)
        (thinPhaseWaveConfig 3 0 0 0)).toLinearMap).charpoly =
      X ^ 3 * (X + C (1 / 4 : ℝ)) ^ 2 * (thinWaveMode2Poly 1 (-3) (9 / 5)) ^ 2 := by
    rw [charpoly_fderiv_thinPhaseWave (by norm_num : 3 ≤ 3) (by norm_num : 3 ≠ 4) 1 (-3) (9 / 5)
      0 0 0]
    norm_num
  rw [hχ]
  set Q : Polynomial ℝ := (X + C (1 / 4 : ℝ)) ^ 2 * (thinWaveMode2Poly 1 (-3) (9 / 5)) ^ 2
  have hmul : X ^ 3 * (X + C (1 / 4 : ℝ)) ^ 2 * (thinWaveMode2Poly 1 (-3) (9 / 5)) ^ 2 =
      X ^ 3 * Q := by
    simp only [Q]; ring
  rw [hmul]
  refine ⟨dvd_mul_right _ _, ?_, fun z hz hzne ↦ ?_⟩
  · rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero 3 X_ne_zero),
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    simp only [Q, thinWaveMode2Poly_def, eval_mul, eval_pow, eval_add, eval_X, eval_C]
    norm_num
  · rw [map_mul, mul_eq_zero] at hz
    rcases hz with hpow | hq
    · rw [map_pow, aeval_X, pow_eq_zero_iff (by norm_num)] at hpow
      exact absurd hpow hzne
    · simp only [Q, map_mul, map_pow, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hq
      rcases hq with h1 | h2
      · simp only [map_add, aeval_X, aeval_C, Complex.coe_algebraMap,
          add_eq_zero_iff_eq_neg] at h1
        rw [h1]
        norm_num
      · rw [mode2Poly_aeval_iff] at h2
        have hb : (0 : ℝ) < (1 + 2 * (-3) + 4 * (9 / 5)) / 4 := by norm_num
        have hc : (0 : ℝ) < 1 * (-2 * (-3) - 9 / 5) / 2 := by norm_num
        exact (quadratic_hurwitz_iff _ _).mpr ⟨hb, hc⟩ z (by simpa using h2)

end SourceErrataCounterexamples

end Papers.arxiv_2504_16599
