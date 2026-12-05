module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Selime Gürol, John W.
   Pearson, Anthony T. Weaver, "Block Alpha-Circulant Preconditioners for All-at-Once
   Diffusion-Based Covariance Operators", arXiv:2506.03947, https://arxiv.org/abs/2506.03947.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2506_03947.SpectralAnalysis

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kronecker–DFT Diagonalization and Eigenvector-Matrix Conditioning

Formalizes Section 2.2 (repaired Equations 4–7) and Section 5.1 / Figure 2 (right panel) of
`arXiv:2506.03947`:

1. Unitarity of the discrete Fourier transform matrix $U$ and invertibility of the diagonal
   scaling matrix $\Gamma_\alpha$.
2. Diagonalization $(C_\alpha)_{\mathbb{C}} = \Gamma_\alpha^{-1} U^* \Lambda U \Gamma_\alpha$
   of the $\alpha$-circulant shift matrix.
3. Repaired Kronecker–DFT decompositions of $\mathcal{P}_\alpha$ and $\mathcal{P}_\alpha^{-1}$,
   and decoupling of the complex block-diagonal linear system into $\ell$ independent shifted
   block systems $(A - \lambda_j I_n) x_j = b_j$.
4. Exact Euclidean $\ell_2$ condition numbers
   $\kappa_2(U^* \Gamma_\alpha) = \kappa_2(U \Gamma_\alpha) = \alpha^{-(\ell - 1)/\ell}$ and
   divergence to $+\infty$ as $\alpha \to 0^+$ for $\ell \ge 2$.

## Source correspondence

- Equations `eq:palpha`, `eq:Paform`, `eq:full_blockproblem`, `eq:blockproblem` (repaired,
  Section 2.2), and Figure 2 right panel (Section 5.1) of `arXiv:2506.03947` (`Resubmission.tex`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_03947/Errata.lean`.
-/

namespace Papers.arxiv_2506_03947

open Matrix Filter
open scoped Matrix Kronecker Topology

public section

/-! ### DFT unitarity, $\Gamma_\alpha$ invertibility, and diagonalization of $C_\alpha$ -/

section KroneckerAndDFT

private lemma sum_exp_two_pi_I_int_div (ℓ : ℕ) (hℓ : 0 < ℓ) (m : ℤ) :
    (∑ j : Fin ℓ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j.1 : ℂ) / (ℓ : ℂ))) =
      if (ℓ : ℤ) ∣ m then (ℓ : ℂ) else 0 := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (ℓ : ℂ))
  have hterm : ∀ j : Fin ℓ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j.1 : ℂ) / (ℓ : ℂ)) = ζ ^ j.1 := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) ℓ]
  by_cases hdvd : (ℓ : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (((ℓ : ℤ) * q : ℤ) : ℂ) / (ℓ : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hℓC]
      rw [show ζ = Complex.exp _ from rfl, harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hζ1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (m : ℂ) = ((q * (ℓ : ℤ) : ℤ) : ℂ) := by
        have hq' : (2 * Real.pi * Complex.I) * ((m : ℂ) / (ℓ : ℂ)) =
            (2 * Real.pi * Complex.I) * (q : ℂ) := by
          linear_combination hq
        have hdiv : (m : ℂ) / (ℓ : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI hq'
        have h1 : (m : ℂ) = (q : ℂ) * (ℓ : ℂ) := (div_eq_iff hℓC).mp hdiv
        push_cast
        exact h1
      have hm : m = (ℓ : ℤ) * q := by
        have : m = q * (ℓ : ℤ) := by exact_mod_cast hmul
        linarith
      exact hdvd ⟨q, hm⟩
    have hζpow : ζ ^ ℓ = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (ℓ : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (ℓ : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hℓC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp only [hdvd, ↓reduceIte]
    rw [geom_sum_eq hζ_ne, hζpow, sub_self, zero_div]

/-- Left unitarity $U^* U = I_\ell$ of the DFT matrix $U$. -/
theorem fourierMatrix_conjTranspose_mul_self {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (fourierMatrix ℓ)ᴴ * fourierMatrix ℓ = 1 := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin ℓ,
      (fourierMatrix ℓ)ᴴ r k * fourierMatrix ℓ k c =
        ((ℓ : ℂ))⁻¹ * Complex.exp
          (2 * Real.pi * Complex.I * (((c.1 : ℤ) - (r.1 : ℤ) : ℤ) : ℂ) * (k.1 : ℂ) / (ℓ : ℂ)) := by
    intro k
    rw [Matrix.conjTranspose_apply, fourierMatrix_apply, fourierMatrix_apply,
      RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * ((k.1 * r.1 : ℕ) : ℂ) / (ℓ : ℂ)) =
        -(2 * Real.pi * Complex.I * ((k.1 * r.1 : ℕ) : ℂ) / (ℓ : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hsqrt : (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) =
        ((ℓ : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hℓR.le, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    calc
      (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 * r.1 : ℕ) : ℂ) / (ℓ : ℂ))) *
          ((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k.1 * c.1 : ℕ) : ℂ) / (ℓ : ℂ)))
        = ((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 * r.1 : ℕ) : ℂ) / (ℓ : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * ((k.1 * c.1 : ℕ) : ℂ) / (ℓ : ℂ))) := by ring
      _ = ((ℓ : ℂ))⁻¹ * Complex.exp
            (2 * Real.pi * Complex.I * (((c.1 : ℤ) - (r.1 : ℤ) : ℤ) : ℂ) * (k.1 : ℂ) /
              (ℓ : ℂ)) := by
        rw [hsqrt, ← Complex.exp_add]
        congr 2
        push_cast
        ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_I_int_div ℓ hℓ ((c.1 : ℤ) - (r.1 : ℤ))]
  have hdvd_iff : (ℓ : ℤ) ∣ ((c.1 : ℤ) - (r.1 : ℤ)) ↔ r = c := by
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith [c.2, r.2]
      subst hq0
      exact Fin.ext (by omega)
    · rintro rfl
      simp
  by_cases hrc : r = c
  · simp [hrc, inv_mul_cancel₀ hℓC]
  · simp [hdvd_iff, hrc]

/-- Right unitarity $U U^* = I_\ell$ of the DFT matrix $U$. -/
theorem fourierMatrix_mul_conjTranspose {ℓ : ℕ} (hℓ : 0 < ℓ) :
    fourierMatrix ℓ * (fourierMatrix ℓ)ᴴ = 1 :=
  mul_eq_one_comm.mp (fourierMatrix_conjTranspose_mul_self hℓ)

/-- Membership of the DFT matrix $U$ in the unitary group $U(\ell)$. -/
theorem fourierMatrix_mem_unitaryGroup {ℓ : ℕ} (hℓ : 0 < ℓ) :
    fourierMatrix ℓ ∈ Matrix.unitaryGroup (Fin ℓ) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (fourierMatrix_mul_conjTranspose hℓ)

/-- Invertibility of the diagonal scaling matrix $\Gamma_\alpha$ for $\alpha > 0$. -/
theorem gammaScaling_isUnit (ℓ : ℕ) {α : ℝ} (hα : 0 < α) :
    IsUnit (gammaScaling ℓ α) := by
  let Ginv : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
    Matrix.diagonal fun r : Fin ℓ ↦ ((α ^ (-((r.1 : ℝ) / (ℓ : ℝ))) : ℝ) : ℂ)
  have hmul : gammaScaling ℓ α * Ginv = 1 := by
    rw [gammaScaling_def, diagonal_mul_diagonal]
    convert diagonal_one with r
    rw [← Complex.ofReal_mul, ← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  exact ⟨⟨gammaScaling ℓ α, Ginv, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- Entrywise formula for $\Gamma_\alpha^{-1}$ when $\alpha > 0$. -/
theorem gammaScaling_inv_apply (ℓ : ℕ) {α : ℝ} (hα : 0 < α) (r c : Fin ℓ) :
    (gammaScaling ℓ α)⁻¹ r c =
      if r = c then ((α ^ (-((r.1 : ℝ) / (ℓ : ℝ))) : ℝ) : ℂ) else 0 := by
  let Ginv : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
    Matrix.diagonal fun k : Fin ℓ ↦ ((α ^ (-((k.1 : ℝ) / (ℓ : ℝ))) : ℝ) : ℂ)
  have hinv : (gammaScaling ℓ α)⁻¹ = Ginv := by
    apply Matrix.inv_eq_right_inv
    rw [gammaScaling_def, diagonal_mul_diagonal]
    convert diagonal_one with k
    rw [← Complex.ofReal_mul, ← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  rw [hinv]
  dsimp only [Ginv]
  rw [Matrix.diagonal_apply]

/-- **Repaired Eq. (4) (shift-matrix diagonalization)**:
$(C_\alpha)_{\mathbb{C}} = \Gamma_\alpha^{-1} U^* \Lambda U \Gamma_\alpha$ for $\ell \ge 1$ and
$\alpha > 0$. -/
theorem alphaCirculant_eq_conj {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α) :
    (alphaCirculant ℓ α).map Complex.ofReal =
      (gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ * scaledRootDiag ℓ α *
        fourierMatrix ℓ * gammaScaling ℓ α := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hGinv : (gammaScaling ℓ α)⁻¹ =
      Matrix.diagonal fun r : Fin ℓ ↦ ((α ^ (-((r.1 : ℝ) / (ℓ : ℝ))) : ℝ) : ℂ) := by
    ext r c
    rw [gammaScaling_inv_apply ℓ hα, Matrix.diagonal_apply]
  rw [hGinv, scaledRootDiag_def, gammaScaling_def]
  ext r c
  rw [Matrix.map_apply, alphaCirculant_apply, Matrix.mul_diagonal]
  rw [Matrix.mul_assoc (Matrix.diagonal _) (fourierMatrix ℓ)ᴴ,
    Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul, Matrix.mul_apply]
  have hterm : ∀ j : Fin ℓ,
      ((fourierMatrix ℓ)ᴴ * Matrix.diagonal (scaledRoot ℓ α)) r j * fourierMatrix ℓ j c =
        ((ℓ : ℂ))⁻¹ * ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((c.1 : ℤ) + 1 - (r.1 : ℤ) : ℤ) : ℂ) * (j.1 : ℂ) / (ℓ : ℂ)) := by
    intro j
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, fourierMatrix_apply, fourierMatrix_apply,
      scaledRoot_def, RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * ((j.1 * r.1 : ℕ) : ℂ) / (ℓ : ℂ)) =
        -(2 * Real.pi * Complex.I * ((j.1 * r.1 : ℕ) : ℂ) / (ℓ : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hsqrt : (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) =
        ((ℓ : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hℓR.le, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    calc
      (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 * r.1 : ℕ) : ℂ) / (ℓ : ℂ))) *
          (((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (ℓ : ℂ))) *
          ((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.1 * c.1 : ℕ) : ℂ) / (ℓ : ℂ)))
        = ((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ)) *
            ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * ((j.1 * r.1 : ℕ) : ℂ) / (ℓ : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (ℓ : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((j.1 * c.1 : ℕ) : ℂ) / (ℓ : ℂ))) := by ring
      _ = ((ℓ : ℂ))⁻¹ * ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((c.1 : ℤ) + 1 - (r.1 : ℤ) : ℤ) : ℂ) * (j.1 : ℂ) / (ℓ : ℂ)) := by
        rw [hsqrt, ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        push_cast
        ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_I_int_div ℓ hℓ ((c.1 : ℤ) + 1 - (r.1 : ℤ))]
  have hpow_comb :
      ((α ^ (-((r.1 : ℝ) / (ℓ : ℝ))) : ℝ) : ℂ) *
        (((ℓ : ℂ))⁻¹ * ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) * (ℓ : ℂ)) *
        ((α ^ ((c.1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) =
      ((α ^ ((((c.1 : ℝ) + 1 - (r.1 : ℝ)) / (ℓ : ℝ))) : ℝ) : ℂ) := by
    have hcancel : ((ℓ : ℂ))⁻¹ * ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) * (ℓ : ℂ) =
        ((α ^ ((ℓ : ℝ)⁻¹) : ℝ) : ℂ) := by
      rw [mul_comm _ (ℓ : ℂ), ← mul_assoc, mul_comm (ℓ : ℂ), inv_mul_cancel₀ hℓC, one_mul]
    rw [hcancel, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hα,
      ← Real.rpow_add hα]
    congr 2
    ring
  by_cases hsub : r.1 = c.1 + 1
  · have hdvd : (ℓ : ℤ) ∣ ((c.1 : ℤ) + 1 - (r.1 : ℤ)) := by
      have : (c.1 : ℤ) + 1 - (r.1 : ℤ) = 0 := by omega
      rw [this]
      exact dvd_zero _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, hpow_comb]
    simp only [hsub, ↓reduceIte, Complex.ofReal_one]
    have h0 : ((c.1 : ℝ) + 1 - ((c.1 + 1 : ℕ) : ℝ)) / (ℓ : ℝ) = 0 := by
      push_cast
      ring
    rw [h0, Real.rpow_zero, Complex.ofReal_one]
  · by_cases hwrap : r.1 = 0 ∧ c.1 + 1 = ℓ
    · have hdvd : (ℓ : ℤ) ∣ ((c.1 : ℤ) + 1 - (r.1 : ℤ)) := by
        have : (c.1 : ℤ) + 1 - (r.1 : ℤ) = (ℓ : ℤ) := by omega
        rw [this]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, hpow_comb]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub,
        ite_eq_left_iff.mpr fun h ↦ absurd hwrap h]
      have h1 : ((c.1 : ℝ) + 1 - (r.1 : ℝ)) / (ℓ : ℝ) = 1 := by
        have hrc : (c.1 : ℝ) + 1 - (r.1 : ℝ) = (ℓ : ℝ) := by
          rw [hwrap.1, Nat.cast_zero, sub_zero]
          exact_mod_cast hwrap.2
        rw [hrc, div_self hℓR.ne']
      rw [h1, Real.rpow_one]
    · have hndvd : ¬ ((ℓ : ℤ) ∣ ((c.1 : ℤ) + 1 - (r.1 : ℤ))) := by
        rintro ⟨q, hq⟩
        have hq01 : q = 0 ∨ q = 1 := by
          have hlo : -((ℓ : ℤ) - 1) ≤ (c.1 : ℤ) + 1 - (r.1 : ℤ) := by omega
          have hhi : (c.1 : ℤ) + 1 - (r.1 : ℤ) ≤ (ℓ : ℤ) := by omega
          have hq_gt : -1 < q := by nlinarith
          have hq_le : q ≤ 1 := by nlinarith
          omega
        rcases hq01 with rfl | rfl
        · exact hsub (by omega)
        · exact hwrap ⟨by omega, by omega⟩
      simp [hsub, hwrap, hndvd]

end KroneckerAndDFT

/-! ### Block Kronecker–DFT decomposition of $\mathcal{P}_\alpha$ and $\mathcal{P}_\alpha^{-1}$ -/

section BlockKronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Repaired Eq. (4) (`eq:palpha`)**: Kronecker–DFT diagonalization of $\mathcal{P}_\alpha$. -/
theorem blockAlphaPrecond_kronecker_decomp {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) :
    (blockAlphaPrecond ℓ α A).map Complex.ofReal =
      (((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) ⊗ₖ (1 : Matrix n n ℂ)) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ A.map Complex.ofReal -
          scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ)) *
        ((fourierMatrix ℓ * gammaScaling ℓ α) ⊗ₖ (1 : Matrix n n ℂ)) := by
  have hGdet : IsUnit (gammaScaling ℓ α).det :=
    (isUnit_iff_isUnit_det _).mp (gammaScaling_isUnit ℓ hα)
  have hSinvS : ((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) *
      (fourierMatrix ℓ * gammaScaling ℓ α) = 1 := by
    calc
      ((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) * (fourierMatrix ℓ * gammaScaling ℓ α)
        = (gammaScaling ℓ α)⁻¹ * ((fourierMatrix ℓ)ᴴ * fourierMatrix ℓ) * gammaScaling ℓ α := by
          simp only [Matrix.mul_assoc]
      _ = (gammaScaling ℓ α)⁻¹ * gammaScaling ℓ α := by
          rw [fourierMatrix_conjTranspose_mul_self hℓ, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul _ hGdet
  have hmapP : (blockAlphaPrecond ℓ α A).map Complex.ofReal =
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ A.map Complex.ofReal -
        (alphaCirculant ℓ α).map Complex.ofReal ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [blockAlphaPrecond_def]
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
      Matrix.neg_apply, Matrix.one_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg]
    by_cases hij : i = j <;> by_cases hpq : p = q <;> simp [hij, hpq, sub_eq_add_neg]
  rw [hmapP, alphaCirculant_eq_conj hℓ hα, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hSinvS, Matrix.mul_assoc]

/-- **Repaired Eq. (5) (`eq:Paform`)**: Kronecker–DFT decomposition of $\mathcal{P}_\alpha^{-1}$. -/
theorem blockAlphaPrecond_inv_kronecker_decomp {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    ((blockAlphaPrecond ℓ α A)⁻¹).map Complex.ofReal =
      (((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) ⊗ₖ (1 : Matrix n n ℂ)) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ A.map Complex.ofReal -
          scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ))⁻¹ *
        ((fourierMatrix ℓ * gammaScaling ℓ α) ⊗ₖ (1 : Matrix n n ℂ)) := by
  have hGdet : IsUnit (gammaScaling ℓ α).det :=
    (isUnit_iff_isUnit_det _).mp (gammaScaling_isUnit ℓ hα)
  have hSinvS : ((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) *
      (fourierMatrix ℓ * gammaScaling ℓ α) = 1 := by
    calc
      ((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) * (fourierMatrix ℓ * gammaScaling ℓ α)
        = (gammaScaling ℓ α)⁻¹ * ((fourierMatrix ℓ)ᴴ * fourierMatrix ℓ) * gammaScaling ℓ α := by
          simp only [Matrix.mul_assoc]
      _ = (gammaScaling ℓ α)⁻¹ * gammaScaling ℓ α := by
          rw [fourierMatrix_conjTranspose_mul_self hℓ, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul _ hGdet
  have hSSinv : (fourierMatrix ℓ * gammaScaling ℓ α) *
      ((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) = 1 :=
    mul_eq_one_comm.mp hSinvS
  set S : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ :=
    (fourierMatrix ℓ * gammaScaling ℓ α) ⊗ₖ (1 : Matrix n n ℂ)
  set Sinv : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ :=
    ((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) ⊗ₖ (1 : Matrix n n ℂ)
  set B : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ :=
    (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ A.map Complex.ofReal -
      scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ)
  have hSinvS_kron : Sinv * S = 1 := by
    simp only [Sinv, S, ← Matrix.mul_kronecker_mul, hSinvS, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hSSinv_kron : S * Sinv = 1 := by
    simp only [Sinv, S, ← Matrix.mul_kronecker_mul, hSSinv, Matrix.mul_one,
      Matrix.one_kronecker_one]
  let φ : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ →+* Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hφ_eq : ∀ M : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ,
      φ M = M.map Complex.ofReal := fun M ↦ by
    ext ij kl
    simp [φ, Complex.ofRealHom_eq_coe]
  have hPunit : IsUnit ((blockAlphaPrecond ℓ α A).map Complex.ofReal) := by
    rw [← hφ_eq]
    exact (blockAlphaPrecond_isUnit hℓ hα hA hα_ne).map φ.toMonoidHom
  have hSunit : IsUnit S := ⟨⟨S, Sinv, hSSinv_kron, hSinvS_kron⟩, rfl⟩
  have hSinvUnit : IsUnit Sinv := ⟨⟨Sinv, S, hSinvS_kron, hSSinv_kron⟩, rfl⟩
  have hdecomp : (blockAlphaPrecond ℓ α A).map Complex.ofReal = Sinv * B * S :=
    blockAlphaPrecond_kronecker_decomp hℓ hα A
  have hBeq : B = S * (blockAlphaPrecond ℓ α A).map Complex.ofReal * Sinv := by
    rw [hdecomp]
    calc
      B = 1 * B * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (S * Sinv) * B * (S * Sinv) := by rw [hSSinv_kron]
      _ = S * (Sinv * B * S) * Sinv := by simp only [Matrix.mul_assoc]
  have hBdet : IsUnit B.det :=
    (isUnit_iff_isUnit_det B).mp (hBeq ▸ (hSunit.mul hPunit).mul hSinvUnit)
  have hmap_inv : ((blockAlphaPrecond ℓ α A)⁻¹).map Complex.ofReal =
      ((blockAlphaPrecond ℓ α A).map Complex.ofReal)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hφ_eq, ← hφ_eq, ← map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (blockAlphaPrecond_isUnit hℓ hα hA hα_ne)),
      map_one]
  rw [hmap_inv]
  apply Matrix.inv_eq_right_inv
  rw [hdecomp]
  calc
    (Sinv * B * S) * (Sinv * B⁻¹ * S)
      = Sinv * B * (S * Sinv) * B⁻¹ * S := by simp only [Matrix.mul_assoc]
    _ = Sinv * (B * B⁻¹) * S := by rw [hSSinv_kron, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Sinv * S := by rw [mul_nonsing_inv B hBdet, Matrix.mul_one]
    _ = 1 := hSinvS_kron

/-- **Equations (6)–(7) (`eq:full_blockproblem`, `eq:blockproblem`)**: decoupling of the complex
block-diagonal linear system into $\ell$ independent shifted block systems
$(A - \lambda_j I_n) x_j = b_j$. -/
theorem blockDiag_mulVec_iff (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ) (x b : Fin ℓ × n → ℂ) :
    (((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ A.map Complex.ofReal -
        scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ x = b) ↔
      ∀ j : Fin ℓ, shiftedBlock ℓ α A j *ᵥ (fun p ↦ x (j, p)) = fun p ↦ b (j, p) := by
  have hentry : ∀ (j : Fin ℓ) (p : n),
      (((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ A.map Complex.ofReal -
          scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ x) (j, p) =
        (shiftedBlock ℓ α A j *ᵥ (fun q ↦ x (j, q))) p := by
    intro j p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [shiftedBlock_apply, Matrix.one_apply]
    · intro k _ hkj
      exact Finset.sum_eq_zero fun q _ ↦ by
        simp [Matrix.one_apply, hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  constructor
  · intro h j
    ext p
    rw [← hentry j p]
    exact congrFun h (j, p)
  · intro h
    ext ⟨j, p⟩
    rw [hentry j p]
    exact congrFun (h j) p

end BlockKronecker

/-! ### Section 5.1 / Figure 2: $\ell_2$ condition number of $U^* \Gamma_\alpha$ -/

section EigenvectorMatrixConditionNumber

open scoped Matrix.Norms.L2Operator

/-- **Section 5.1 / Figure 2 (right panel)**: for $\ell \ge 1$ and $0 < \alpha \le 1$, the
Euclidean $\ell_2$ condition number of the eigenvector matrix $U^* \Gamma_\alpha$ is
$\alpha^{-(\ell - 1)/\ell}$. -/
theorem l2CondNumber_fourier_mul_gammaScaling {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ((fourierMatrix ℓ)ᴴ * gammaScaling ℓ α).l2CondNumber =
      α ^ (-(((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ))) := by
  have hUstar : (fourierMatrix ℓ)ᴴ ∈ Matrix.unitaryGroup (Fin ℓ) ℂ :=
    Unitary.star_mem (fourierMatrix_mem_unitaryGroup hℓ)
  have hcond_eq : ((fourierMatrix ℓ)ᴴ * gammaScaling ℓ α).l2CondNumber =
      (gammaScaling ℓ α).l2CondNumber := by
    simpa [Matrix.mul_one] using
      Matrix.l2CondNumber_unitary_mul_mul (gammaScaling ℓ α) hUstar (one_mem _)
  rw [hcond_eq, Matrix.l2CondNumber_def]
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hnormG : ‖gammaScaling ℓ α‖ = 1 := by
    rw [gammaScaling_def, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hα0.le _)]
      have hge : (0 : ℝ) ≤ (r.1 : ℝ) / (ℓ : ℝ) := div_nonneg (Nat.cast_nonneg _) hℓR.le
      calc
        α ^ ((r.1 : ℝ) / (ℓ : ℝ)) ≤ α ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hα0 hα1 hge
        _ = 1 := Real.rpow_zero α
    · have h0 := norm_le_pi_norm
        (fun r : Fin ℓ ↦ ((α ^ ((r.1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ⟨0, hℓ⟩
      simpa using h0
  have hGinv : (gammaScaling ℓ α)⁻¹ =
      Matrix.diagonal fun r : Fin ℓ ↦ ((α ^ (-((r.1 : ℝ) / (ℓ : ℝ))) : ℝ) : ℂ) := by
    ext r c
    rw [gammaScaling_inv_apply ℓ hα0, Matrix.diagonal_apply]
  have hnormGinv : ‖(gammaScaling ℓ α)⁻¹‖ = α ^ (-(((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ))) := by
    rw [hGinv, Matrix.l2_opNorm_diagonal]
    have hnonneg : 0 ≤ α ^ (-(((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ))) := Real.rpow_nonneg hα0.le _
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun r ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hα0.le _)]
      have hle : (r.1 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r.1 ≤ ℓ - 1)
      have hexp : -(((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ)) ≤ -((r.1 : ℝ) / (ℓ : ℝ)) :=
        neg_le_neg (div_le_div_of_nonneg_right hle hℓR.le)
      exact Real.rpow_le_rpow_of_exponent_ge hα0 hα1 hexp
    · have hlast := norm_le_pi_norm
        (fun r : Fin ℓ ↦ ((α ^ (-((r.1 : ℝ) / (ℓ : ℝ))) : ℝ) : ℂ))
        ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
      simpa [Complex.norm_real, Real.norm_of_nonneg hnonneg] using hlast
  rw [hnormG, hnormGinv, one_mul]

/-- Companion condition-number identity for the repaired Eq. (4) factor $U \Gamma_\alpha$:
$\kappa_2(U \Gamma_\alpha) = \alpha^{-(\ell - 1)/\ell}$ for $\ell \ge 1$ and
$0 < \alpha \le 1$. -/
theorem l2CondNumber_fourier_mul_gammaScaling_noConj {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (fourierMatrix ℓ * gammaScaling ℓ α).l2CondNumber =
      α ^ (-(((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ))) := by
  have hUstar : (fourierMatrix ℓ)ᴴ ∈ Matrix.unitaryGroup (Fin ℓ) ℂ :=
    Unitary.star_mem (fourierMatrix_mem_unitaryGroup hℓ)
  have h1 : (fourierMatrix ℓ * gammaScaling ℓ α).l2CondNumber =
      (gammaScaling ℓ α).l2CondNumber := by
    simpa [Matrix.mul_one] using Matrix.l2CondNumber_unitary_mul_mul
      (gammaScaling ℓ α) (fourierMatrix_mem_unitaryGroup hℓ) (one_mem _)
  have h2 : ((fourierMatrix ℓ)ᴴ * gammaScaling ℓ α).l2CondNumber =
      (gammaScaling ℓ α).l2CondNumber := by
    simpa [Matrix.mul_one] using Matrix.l2CondNumber_unitary_mul_mul
      (gammaScaling ℓ α) hUstar (one_mem _)
  rw [h1, ← h2, l2CondNumber_fourier_mul_gammaScaling hℓ hα0 hα1]

/-- **Section 5.1 / Figure 2 (ill-conditioning as $\alpha \to 0^+$)**: for $\ell \ge 2$,
$\kappa_2(U^* \Gamma_\alpha) \to +\infty$ as $\alpha \to 0^+$. -/
theorem tendsto_l2CondNumber_fourier_mul_gammaScaling_atTop {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun α : ℝ ↦ ((fourierMatrix ℓ)ᴴ * gammaScaling ℓ α).l2CondNumber)
      (𝓝[>] 0) atTop := by
  have hℓpos : 0 < ℓ := by omega
  have hexp_neg : -(((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ)) < 0 := by
    have hnum : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓpos
    exact neg_lt_zero.mpr (div_pos hnum hden)
  refine (tendsto_rpow_neg_nhdsGT_zero hexp_neg).congr' ?_
  have hIoc : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  filter_upwards [hIoc] with α ⟨hα0, hα1⟩
  exact (l2CondNumber_fourier_mul_gammaScaling hℓpos hα0 hα1).symm

end EigenvectorMatrixConditionNumber

end

end Papers.arxiv_2506_03947
