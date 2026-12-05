module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.SpecialFunctions
public import Papers.arxiv_2511_12654.SubsetBijection
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Complex Ginibre Modes, Projection Kernels, and Joint Eigenvalue Measure

This module formalizes the orthonormal modes, subset projection kernels, polar-coordinate
orthogonality relations, and Vandermonde/Slater determinant form of the complex Ginibre ensemble
$\mathcal{G}_N$ from Section 1 (Equation 1.1) and Section 2 (Equations 2.1–2.7) of Offer
Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Orthonormal Ginibre Modes and Kernels -/

/-- The `k`-th orthonormal mode $\psi_{N, k}(z) = \sqrt{\frac{N^{k+1}}{\pi k!}} z^k e^{-N|z|^2/2}$
of the size-`N` complex Ginibre ensemble on $\mathbb{C}$. -/
noncomputable def ginibreBasis (N k : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt ((N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ))) : ℝ) : ℂ) *
    z ^ k * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ))

/-- Unfolding lemma for `ginibreBasis`. -/
theorem ginibreBasis_def (N k : ℕ) (z : ℂ) :
    ginibreBasis N k z =
      ((Real.sqrt ((N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ))) : ℝ) : ℂ) *
        z ^ k * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) := by
  dsimp only [ginibreBasis]

/-- The `k`-th orthonormal outer mode
$\phi_k(z) = \sqrt{\frac{N^{k+1}}{\pi \Gamma(k+1, NR^2)}} z^k e^{-N|z|^2/2}$
on $\{z \in \mathbb{C} : |z| > R\}$. -/
noncomputable def ginibreOuterMode (N k : ℕ) (R : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt ((N : ℝ) ^ (k + 1) /
    (Real.pi * Real.upperIncompleteGamma (k + 1) (N * R ^ 2))) : ℝ) : ℂ) *
    z ^ k * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ))

/-- Unfolding lemma for `ginibreOuterMode`. -/
theorem ginibreOuterMode_def (N k : ℕ) (R : ℝ) (z : ℂ) :
    ginibreOuterMode N k R z =
      ((Real.sqrt ((N : ℝ) ^ (k + 1) /
        (Real.pi * Real.upperIncompleteGamma (k + 1) (N * R ^ 2))) : ℝ) : ℂ) *
        z ^ k * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) := by
  dsimp only [ginibreOuterMode]

/-- The `k`-th orthonormal inner mode
$\tilde{\phi}_k(z) = \sqrt{\frac{N^{k+1}}{\pi \gamma(k+1, NR^2)}} z^k e^{-N|z|^2/2}$
on $\{z \in \mathbb{C} : |z| < R\}$. -/
noncomputable def ginibreInnerMode (N k : ℕ) (R : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt ((N : ℝ) ^ (k + 1) /
    (Real.pi * TauCeti.lowerIncompleteGamma (k + 1) (N * R ^ 2))) : ℝ) : ℂ) *
    z ^ k * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ))

/-- Unfolding lemma for `ginibreInnerMode`. -/
theorem ginibreInnerMode_def (N k : ℕ) (R : ℝ) (z : ℂ) :
    ginibreInnerMode N k R z =
      ((Real.sqrt ((N : ℝ) ^ (k + 1) /
        (Real.pi * TauCeti.lowerIncompleteGamma (k + 1) (N * R ^ 2))) : ℝ) : ℂ) *
        z ^ k * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) := by
  dsimp only [ginibreInnerMode]

/-- The size-`N` complex Ginibre correlation kernel
$K_N(z, w) = \sum_{k=0}^{N-1} \psi_{N, k}(z) \overline{\psi_{N, k}(w)}$. -/
noncomputable def ginibreKernel (N : ℕ) (z w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, ginibreBasis N k z * starRingEnd ℂ (ginibreBasis N k w)

/-- Unfolding lemma for `ginibreKernel`. -/
theorem ginibreKernel_def (N : ℕ) (z w : ℂ) :
    ginibreKernel N z w =
      ∑ k ∈ Finset.range N, ginibreBasis N k z * starRingEnd ℂ (ginibreBasis N k w) := by
  dsimp only [ginibreKernel]

/-- The outer subset projection kernel
$K^J(z, w) = \mathbf{1}_{\{|z|, |w| > R\}} \sum_{k \in J} \phi_k(z) \overline{\phi_k(w)}$. -/
noncomputable def ginibreOuterSubsetKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) (z w : ℂ) : ℂ :=
  if R < ‖z‖ ∧ R < ‖w‖ then
    ∑ k ∈ J, ginibreOuterMode N k.1 R z * starRingEnd ℂ (ginibreOuterMode N k.1 R w)
  else 0

/-- Unfolding lemma for `ginibreOuterSubsetKernel`. -/
theorem ginibreOuterSubsetKernel_def (N : ℕ) (R : ℝ) (J : Finset (Fin N)) (z w : ℂ) :
    ginibreOuterSubsetKernel N R J z w =
      if R < ‖z‖ ∧ R < ‖w‖ then
        ∑ k ∈ J, ginibreOuterMode N k.1 R z * starRingEnd ℂ (ginibreOuterMode N k.1 R w)
      else 0 := by
  dsimp only [ginibreOuterSubsetKernel]

/-- The inner subset projection kernel
$K_{\mathrm{inner}}^J(z, w) = \mathbf{1}_{\{|z|, |w| < R\}}
\sum_{k \notin J} \tilde{\phi}_k(z) \overline{\tilde{\phi}_k(w)}$. -/
noncomputable def ginibreInnerSubsetKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) (z w : ℂ) : ℂ :=
  if ‖z‖ < R ∧ ‖w‖ < R then
    ∑ k ∈ Finset.univ \ J, ginibreInnerMode N k.1 R z * starRingEnd ℂ (ginibreInnerMode N k.1 R w)
  else 0

/-- Unfolding lemma for `ginibreInnerSubsetKernel`. -/
theorem ginibreInnerSubsetKernel_def (N : ℕ) (R : ℝ) (J : Finset (Fin N)) (z w : ℂ) :
    ginibreInnerSubsetKernel N R J z w =
      if ‖z‖ < R ∧ ‖w‖ < R then
        ∑ k ∈ Finset.univ \ J,
          ginibreInnerMode N k.1 R z * starRingEnd ℂ (ginibreInnerMode N k.1 R w)
      else 0 := by
  dsimp only [ginibreInnerSubsetKernel]

/-- Outer modes rescale the full Ginibre basis by $Q(k+1, NR^2)^{-1/2}$. -/
theorem ginibreOuterMode_eq_smul_ginibreBasis {N : ℕ} (hN : 0 < N) (k : ℕ) {R : ℝ} (_hR : 0 < R)
    (z : ℂ) :
    ginibreOuterMode N k R z =
      (((Real.sqrt (Real.regularizedUpperGamma (k + 1) (N * R ^ 2)))⁻¹ : ℝ) : ℂ) *
        ginibreBasis N k z := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hGamma : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial k
  have hQ_eq : Real.regularizedUpperGamma (k + 1) (N * R ^ 2) =
      Real.upperIncompleteGamma (k + 1) (N * R ^ 2) / (k.factorial : ℝ) := by
    rw [Real.regularizedUpperGamma_of_pos_left hk_pos, hGamma]
  have hU_nonneg : 0 ≤ Real.upperIncompleteGamma (k + 1) (N * R ^ 2) :=
    Real.upperIncompleteGamma_nonneg _ _
  have hsqrt : Real.sqrt ((N : ℝ) ^ (k + 1) /
      (Real.pi * Real.upperIncompleteGamma (k + 1) (N * R ^ 2))) =
      (Real.sqrt (Real.regularizedUpperGamma (k + 1) (N * R ^ 2)))⁻¹ *
        Real.sqrt ((N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ))) := by
    rw [hQ_eq, Real.sqrt_div hU_nonneg, inv_div, Real.sqrt_div (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_nonneg, Real.sqrt_mul Real.pi_nonneg]
    have hU_ne : Real.sqrt (Real.upperIncompleteGamma (k + 1) (N * R ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.upperIncompleteGamma_pos hk_pos _)).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac_ne : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
    field_simp [hU_ne, hpi_ne, hfac_ne]
  rw [ginibreOuterMode_def, ginibreBasis_def, hsqrt, Complex.ofReal_mul]; ring

/-- Inner modes rescale the full Ginibre basis by $(1 - Q(k+1, NR^2))^{-1/2}$. -/
theorem ginibreInnerMode_eq_smul_ginibreBasis {N : ℕ} (hN : 0 < N) (k : ℕ) {R : ℝ} (hR : 0 < R)
    (z : ℂ) :
    ginibreInnerMode N k R z =
      (((Real.sqrt (1 - Real.regularizedUpperGamma (k + 1) (N * R ^ 2)))⁻¹ : ℝ) : ℂ) *
        ginibreBasis N k z := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hNR2_pos : 0 < (N : ℝ) * R ^ 2 := by positivity
  have hGamma : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial k
  have h1Q_eq : 1 - Real.regularizedUpperGamma (k + 1) (N * R ^ 2) =
      TauCeti.lowerIncompleteGamma (k + 1) (N * R ^ 2) / (k.factorial : ℝ) := by
    rw [Real.regularizedUpperGamma_eq_one_sub hk_pos, sub_sub_cancel,
      TauCeti.regularizedGamma_eq_div, hGamma]
  have hL_pos : 0 < TauCeti.lowerIncompleteGamma (k + 1) (N * R ^ 2) := by
    have hp := TauCeti.regularizedGamma_pos hk_pos hNR2_pos
    rw [TauCeti.regularizedGamma_eq_div, hGamma] at hp
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos k))).1 hp
  have hsqrt : Real.sqrt ((N : ℝ) ^ (k + 1) /
      (Real.pi * TauCeti.lowerIncompleteGamma (k + 1) (N * R ^ 2))) =
      (Real.sqrt (1 - Real.regularizedUpperGamma (k + 1) (N * R ^ 2)))⁻¹ *
        Real.sqrt ((N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ))) := by
    rw [h1Q_eq, Real.sqrt_div hL_pos.le, inv_div, Real.sqrt_div (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_nonneg, Real.sqrt_mul Real.pi_nonneg]
    have hL_ne : Real.sqrt (TauCeti.lowerIncompleteGamma (k + 1) (N * R ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr hL_pos).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac_ne : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
    field_simp [hL_ne, hpi_ne, hfac_ne]
  rw [ginibreInnerMode_def, ginibreBasis_def, hsqrt, Complex.ofReal_mul]; ring

/-! ### 2. Polar-Coordinate Orthogonality of Ginibre Modes -/

private noncomputable def ginibreCoeff (N k : ℕ) : ℝ :=
  Real.sqrt ((N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ)))

private lemma ginibreCoeff_sq (N k : ℕ) :
    (ginibreCoeff N k) ^ 2 = (N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ)) :=
  Real.sq_sqrt (by positivity)

private lemma ginibreBasis_mul_conj_polar (N j k : ℕ) (r θ : ℝ) :
    (r : ℂ) * (ginibreBasis N j (Complex.polarCoord.symm (r, θ)) *
      starRingEnd ℂ (ginibreBasis N k (Complex.polarCoord.symm (r, θ)))) =
      ((ginibreCoeff N j * ginibreCoeff N k * r ^ (j + k + 1) * Real.exp (-(N : ℝ) * r ^ 2) : ℝ) :
        ℂ) * Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
  have hz : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hnormSq : Complex.normSq (Complex.polarCoord.symm (r, θ)) = r ^ 2 := by
    rw [hz, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]; ring
  have hpow_j : (Complex.polarCoord.symm (r, θ)) ^ j =
      ((r ^ j : ℝ) : ℂ) * Complex.exp ((j : ℤ) * (θ : ℂ) * Complex.I) := by
    rw [hz, mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hpow_k : starRingEnd ℂ ((Complex.polarCoord.symm (r, θ)) ^ k) =
      ((r ^ k : ℝ) : ℂ) * Complex.exp ((-(k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
    rw [hz, mul_pow, map_mul, map_pow, map_pow, Complex.ofReal_pow, Complex.conj_ofReal,
      ← Complex.exp_conj, ← Complex.exp_nat_mul]
    congr 2; rw [starRingEnd_apply, star_mul]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hexp_r :
      Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (Complex.polarCoord.symm (r, θ)) : ℂ)) *
        starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) *
          (Complex.normSq (Complex.polarCoord.symm (r, θ)) : ℂ))) =
        ((Real.exp (-(N : ℝ) * r ^ 2) : ℝ) : ℂ) := by
    rw [hnormSq, ← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]; congr 1
    simp only [map_mul, map_neg, map_div₀, map_natCast, map_ofNat, map_pow, Complex.conj_ofReal,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Complex.ofReal_pow]; ring
  rw [ginibreBasis_def, ginibreBasis_def]
  change (r : ℂ) * (((ginibreCoeff N j : ℂ) * (Complex.polarCoord.symm (r, θ)) ^ j *
      Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (Complex.polarCoord.symm (r, θ)) : ℂ))) *
    starRingEnd ℂ ((ginibreCoeff N k : ℂ) * (Complex.polarCoord.symm (r, θ)) ^ k *
      Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (Complex.polarCoord.symm (r, θ)) : ℂ)))) = _
  rw [map_mul, map_mul, Complex.conj_ofReal]
  have h1 :
      (r : ℂ) * (((ginibreCoeff N j : ℂ) * (Complex.polarCoord.symm (r, θ)) ^ j *
          Complex.exp (-((N : ℝ) / 2 : ℝ) *
            (Complex.normSq (Complex.polarCoord.symm (r, θ)) : ℂ))) *
        ((ginibreCoeff N k : ℂ) * starRingEnd ℂ ((Complex.polarCoord.symm (r, θ)) ^ k) *
          starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) *
            (Complex.normSq (Complex.polarCoord.symm (r, θ)) : ℂ))))) =
      ((ginibreCoeff N j : ℂ) * (ginibreCoeff N k : ℂ) * (r : ℂ) *
        ((Complex.polarCoord.symm (r, θ)) ^ j *
          starRingEnd ℂ ((Complex.polarCoord.symm (r, θ)) ^ k))) *
        (Complex.exp (-((N : ℝ) / 2 : ℝ) *
          (Complex.normSq (Complex.polarCoord.symm (r, θ)) : ℂ)) *
          starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) *
            (Complex.normSq (Complex.polarCoord.symm (r, θ)) : ℂ)))) := by ring
  rw [h1, hpow_j, hpow_k, hexp_r]
  have hexp_ang :
      Complex.exp ((j : ℤ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((-(k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) =
      Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpow_r : (r : ℂ) * ((r ^ j : ℝ) : ℂ) * ((r ^ k : ℝ) : ℂ) =
      ((r ^ (j + k + 1) : ℝ) : ℂ) := by
    push_cast; rw [pow_add, pow_add, pow_one]; ring
  calc
    ((ginibreCoeff N j : ℂ) * (ginibreCoeff N k : ℂ) * (r : ℂ) *
        (((r ^ j : ℝ) : ℂ) * Complex.exp ((j : ℤ) * (θ : ℂ) * Complex.I) *
          (((r ^ k : ℝ) : ℂ) * Complex.exp ((-(k : ℤ) : ℤ) * (θ : ℂ) * Complex.I)))) *
      ((Real.exp (-(N : ℝ) * r ^ 2) : ℝ) : ℂ)
      = ((ginibreCoeff N j : ℂ) * (ginibreCoeff N k : ℂ) *
          ((r : ℂ) * ((r ^ j : ℝ) : ℂ) * ((r ^ k : ℝ) : ℂ)) *
          ((Real.exp (-(N : ℝ) * r ^ 2) : ℝ) : ℂ)) *
        (Complex.exp ((j : ℤ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((-(k : ℤ) : ℤ) * (θ : ℂ) * Complex.I)) := by ring
    _ = ((ginibreCoeff N j * ginibreCoeff N k * r ^ (j + k + 1) * Real.exp (-(N : ℝ) * r ^ 2) : ℝ) :
          ℂ) * Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
        rw [hpow_r, hexp_ang]; push_cast; ring

private lemma hasDerivAt_radial_primitive (k : ℕ) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun x : ℝ ↦ (2 * c ^ (k + 1))⁻¹ * TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * x ^ 2))
      (r ^ (2 * k + 1) * Real.exp (-c * r ^ 2)) r := by
  have h1 := TauCeti.hasDerivAt_lowerIncompleteGamma (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    (by positivity : 0 < c * r ^ 2)
  refine ((h1.comp r ((hasDerivAt_pow 2 r).const_mul c)).const_mul
    (2 * c ^ (k + 1))⁻¹).congr_deriv ?_
  have hrpow : (c * r ^ 2) ^ ((k : ℝ) + 1 - 1) = c ^ k * r ^ (2 * k) := by
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_pow, ← pow_mul]
  rw [hrpow]; simp only [Nat.cast_ofNat]; rw [pow_succ, pow_add, pow_one]; field_simp [hc.ne']

private lemma intervalIntegral_radial_pow_exp (k : ℕ) {c : ℝ} (hc : 0 < c) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ r in a..b, r ^ (2 * k + 1) * Real.exp (-c * r ^ 2) =
      (2 * c ^ (k + 1))⁻¹ *
        (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * b ^ 2) -
          TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * a ^ 2)) := by
  let F : ℝ → ℝ :=
    fun x ↦ (2 * c ^ (k + 1))⁻¹ * TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * x ^ 2)
  have hF_cont : Continuous F :=
    continuous_const.mul ((TauCeti.continuous_lowerIncompleteGamma _).comp (by fun_prop))
  have hf_cont : Continuous (fun r : ℝ ↦ r ^ (2 * k + 1) * Real.exp (-c * r ^ 2)) := by fun_prop
  by_cases ha0 : 0 < a
  · have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F (x ^ (2 * k + 1) * Real.exp (-c * x ^ 2)) x := by
      intro x hx; rw [uIcc_of_le hab] at hx
      exact hasDerivAt_radial_primitive k hc (lt_of_lt_of_le ha0 hx.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable a b)]
    dsimp [F]; ring
  · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
    subst ha_eq
    rcases hab.eq_or_lt with rfl | hb_pos
    · simp
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb_pos
        (fun x hx ↦ hasDerivAt_radial_primitive k hc hx.1) (hf_cont.intervalIntegrable 0 b)
        hF_cont.continuousWithinAt hF_cont.continuousWithinAt]
      dsimp [F]; ring

private lemma tendsto_mul_sq_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ c * x ^ 2) Filter.atTop Filter.atTop := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop := by
    simp_rw [sq]; exact Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
  exact Filter.Tendsto.const_mul_atTop hc hsq

private lemma integrableOn_radial_pow_exp_Ioi (k : ℕ) {c : ℝ} (hc : 0 < c) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * k + 1) * Real.exp (-c * r ^ 2)) (Ioi R) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto
    ((2 * c ^ (k + 1))⁻¹ *
      (Real.Gamma ((k : ℝ) + 1) - TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * R ^ 2)))
    R (fun _ ↦ (by fun_prop : Continuous fun r : ℝ ↦
      r ^ (2 * k + 1) * Real.exp (-c * r ^ 2)).integrableOn_Ioc)
    tendsto_natCast_atTop_atTop ?_
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (2 * c ^ (k + 1))⁻¹ *
        (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * (n : ℝ) ^ 2) -
          TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * R ^ 2)))
      Filter.atTop (𝓝 _) :=
    Filter.Tendsto.const_mul _ (Filter.Tendsto.sub_const
      ((TauCeti.tendsto_lowerIncompleteGamma_atTop hk_pos).comp
        ((tendsto_mul_sq_atTop hc).comp tendsto_natCast_atTop_atTop)) _)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil R)] with n hn
  have hRn : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr hn)
  have hcongr : ∫ r in R..(n : ℝ), ‖r ^ (2 * k + 1) * Real.exp (-c * r ^ 2)‖ =
      ∫ r in R..(n : ℝ), r ^ (2 * k + 1) * Real.exp (-c * r ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hRn] at hr
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hR.trans hr.1) _) (Real.exp_nonneg _))]
  rw [hcongr, intervalIntegral_radial_pow_exp k hc hR hRn]

private lemma integral_radial_pow_exp_Ioi (k : ℕ) {c : ℝ} (hc : 0 < c) {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in Ioi R, r ^ (2 * k + 1) * Real.exp (-c * r ^ 2) =
      (2 * c ^ (k + 1))⁻¹ * Real.upperIncompleteGamma ((k : ℝ) + 1) (c * R ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlim := intervalIntegral_tendsto_integral_Ioi R (integrableOn_radial_pow_exp_Ioi k hc hR)
    (b := fun x : ℝ ↦ x) Filter.tendsto_id
  have hlim2 : Filter.Tendsto
      (fun b : ℝ ↦ (2 * c ^ (k + 1))⁻¹ *
        (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * b ^ 2) -
          TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * R ^ 2))) Filter.atTop
      (𝓝 ((2 * c ^ (k + 1))⁻¹ * Real.upperIncompleteGamma ((k : ℝ) + 1) (c * R ^ 2))) := by
    rw [Real.upperIncompleteGamma_eq_gamma_sub hk_pos]
    exact Filter.Tendsto.const_mul _ (Filter.Tendsto.sub_const
      ((TauCeti.tendsto_lowerIncompleteGamma_atTop hk_pos).comp (tendsto_mul_sq_atTop hc)) _)
  refine tendsto_nhds_unique hlim (hlim2.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop R] with b hb
  exact (intervalIntegral_radial_pow_exp k hc hR hb).symm

private lemma integral_radial_pow_exp_Ioo (k : ℕ) {c : ℝ} (hc : 0 < c) {R : ℝ} (hR : 0 < R) :
    ∫ r in Ioo (0 : ℝ) R, r ^ (2 * k + 1) * Real.exp (-c * r ^ 2) =
      (2 * c ^ (k + 1))⁻¹ * TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (c * R ^ 2) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral_radial_pow_exp k hc le_rfl hR.le]; simp

private lemma integral_angular_exp_Ioo (n : ℤ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hn : n = 0
  · subst hn; simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one, ↓reduceIte]; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hcoeff_ne : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ ((n : ℂ) * Complex.I)⁻¹ *
          Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I))
          (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℂ) * (t : ℂ) * Complex.I)
          ((n : ℂ) * (1 : ℂ) * Complex.I) θ := by
        simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt.const_mul (n : ℂ)).mul_const Complex.I
      exact (((Complex.hasDerivAt_exp _).comp θ h1).const_mul ((n : ℂ) * Complex.I)⁻¹).congr_deriv
        (by field_simp [hcoeff_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)).intervalIntegrable (-Real.pi) Real.pi)]
    have hper : Complex.exp ((n : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (n : ℂ) * (Real.pi : ℂ) * Complex.I =
          (n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [hper, sub_self]

private lemma integrableOn_radial_pow_any_Ioi (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ (m + 1) * Real.exp (-c * r ^ 2)) (Ioi 0) := by
  refine ((integrableOn_radial_pow_exp_Ioi 0 hc le_rfl).add
    (integrableOn_radial_pow_exp_Ioi m hc le_rfl)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (Real.exp_nonneg _))]
  have hpow : r ^ m ≤ 1 + r ^ (2 * m) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · linarith [pow_le_one₀ hr.le hr1 (n := m), pow_nonneg hr.le (2 * m)]
    · linarith [pow_le_pow_right₀ hr1.le (by omega : m ≤ 2 * m)]
  calc
    r ^ (m + 1) * Real.exp (-c * r ^ 2) = (r * r ^ m) * Real.exp (-c * r ^ 2) := by ring
    _ ≤ (r * (1 + r ^ (2 * m))) * Real.exp (-c * r ^ 2) := by gcongr
    _ = r ^ (2 * 0 + 1) * Real.exp (-c * r ^ 2) + r ^ (2 * m + 1) * Real.exp (-c * r ^ 2) := by
        ring

/-- Integrability of $\psi_{N, j}(z) \overline{\psi_{N, k}(z)}$ over $\mathbb{C}$ for $N > 0$. -/
theorem integrable_ginibreBasis_mul_conj {N : ℕ} (hN : 0 < N) (j k : ℕ) :
    Integrable (fun z : ℂ ↦ ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N k z)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let M : ℝ := ginibreCoeff N j * ginibreCoeff N k
  have hM_nonneg : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let g : ℂ → ℝ := fun z ↦ M * ‖z‖ ^ (j + k) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2)
  have hg_nonneg : ∀ z : ℂ, 0 ≤ g z := fun z ↦
    mul_nonneg (mul_nonneg hM_nonneg (pow_nonneg (norm_nonneg z) _)) (Real.exp_nonneg _)
  have hg_int : Integrable g := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hg_nonneg _)]
    have hg_meas : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 • ENNReal.ofReal (g (Complex.polarCoord.symm p)) := by
      have hsymm : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        simp_rw [Complex.polarCoord_symm_apply]; fun_prop
      dsimp [g]; fun_prop
    rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
      setLIntegral_prod _ hg_meas.aemeasurable]
    have hrad_eq :
        (∫⁻ r in Ioi (0 : ℝ),
          (∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • ENNReal.ofReal (g (Complex.polarCoord.symm (r, θ))))) =
        (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (M * r ^ (j + k + 1) * Real.exp (-(N : ℝ) * r ^ 2))) *
          (∫⁻ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) := by
      rw [← lintegral_mul_const _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      simp_rw [smul_eq_mul]
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
      dsimp [g]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr, mul_one, ← ENNReal.ofReal_mul hr.le]
      congr 1; rw [pow_add, pow_add, pow_one]; ring
    rw [hrad_eq]
    refine ENNReal.mul_lt_top ?_ ?_
    · have hfin := (IntegrableOn.congr_fun
        ((integrableOn_radial_pow_any_Ioi (j + k) hN_pos).const_mul M)
        (fun r _ ↦ by dsimp) measurableSet_Ioi).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hfin
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_) hfin
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    · rw [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
  refine hg_int.mono' (by simp_rw [ginibreBasis_def]; fun_prop) ?_
  filter_upwards with z
  rw [ginibreBasis_def, ginibreBasis_def]
  change ‖((ginibreCoeff N j : ℂ) * z ^ j *
      Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ))) *
    starRingEnd ℂ ((ginibreCoeff N k : ℂ) * z ^ k *
      Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)))‖ ≤ g z
  rw [norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real]
  dsimp [ginibreCoeff, g]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    norm_pow, norm_pow, Complex.norm_exp]
  have hre : (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)).re = -(N : ℝ) / 2 * ‖z‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero]; ring
  rw [hre]
  refine le_of_eq ?_
  have hexp : Real.exp (-(N : ℝ) / 2 * ‖z‖ ^ 2) * Real.exp (-(N : ℝ) / 2 * ‖z‖ ^ 2) =
      Real.exp (-(N : ℝ) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hM : Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
      Real.sqrt ((N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ))) = M := rfl
  calc
    Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) * ‖z‖ ^ j *
        Real.exp (-(N : ℝ) / 2 * ‖z‖ ^ 2) *
      (Real.sqrt ((N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ))) * ‖z‖ ^ k *
        Real.exp (-(N : ℝ) / 2 * ‖z‖ ^ 2))
      = (Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
          Real.sqrt ((N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ)))) *
          (‖z‖ ^ j * ‖z‖ ^ k) *
          (Real.exp (-(N : ℝ) / 2 * ‖z‖ ^ 2) * Real.exp (-(N : ℝ) / 2 * ‖z‖ ^ 2)) := by ring
    _ = M * ‖z‖ ^ (j + k) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2) := by
      rw [hM, hexp, pow_add]

private lemma integral_ginibreBasis_mul_conj_radial_set {N : ℕ} (hN : 0 < N) (j k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Ioi 0) :
    ∫ z in {z : ℂ | ‖z‖ ∈ A}, ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N k z) =
      (if j = k then
        ((2 * Real.pi * (ginibreCoeff N k) ^ 2 *
          ∫ r in A, r ^ (2 * k + 1) * Real.exp (-(N : ℝ) * r ^ 2) : ℝ) : ℂ)
      else 0) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  change ∫ z in norm ⁻¹' A, _ = _
  rw [← integral_indicator (measurableSet_preimage measurable_norm hA),
    ← Complex.integral_comp_polarCoord_symm]
  have hcongr :
      ∫ p : ℝ × ℝ in polarCoord.target,
        p.1 • ((norm ⁻¹' A).indicator
          (fun z ↦ ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N k z))
          (Complex.polarCoord.symm p)) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (A.indicator
          (fun r : ℝ ↦ ((ginibreCoeff N j * ginibreCoeff N k * r ^ (j + k + 1) *
            Real.exp (-(N : ℝ) * r ^ 2) : ℝ) : ℂ)) p.1) *
          Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (p.2 : ℂ) * Complex.I) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hr : 0 < p.1 := hp.1
    by_cases hpA : p.1 ∈ A
    · have hzA : Complex.polarCoord.symm p ∈ norm ⁻¹' A := by
        simpa [Complex.norm_polarCoord_symm, abs_of_pos hr] using hpA
      rw [indicator_of_mem hzA, indicator_of_mem hpA, Complex.real_smul,
        ginibreBasis_mul_conj_polar N j k p.1 p.2]
    · have hzA : Complex.polarCoord.symm p ∉ norm ⁻¹' A := by
        simpa [Complex.norm_polarCoord_symm, abs_of_pos hr] using hpA
      rw [indicator_of_notMem hzA, indicator_of_notMem hpA, smul_zero, zero_mul]
  rw [hcongr, Measure.volume_eq_prod,
    setIntegral_prod_mul
      (fun r : ℝ ↦ A.indicator (fun t : ℝ ↦ ((ginibreCoeff N j * ginibreCoeff N k *
        t ^ (j + k + 1) * Real.exp (-(N : ℝ) * t ^ 2) : ℝ) : ℂ)) r)
      (fun θ : ℝ ↦ Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I))
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi),
    integral_angular_exp_Ioo ((j : ℤ) - (k : ℤ))]
  by_cases hjk : j = k
  · subst hjk
    rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, setIntegral_indicator hA,
      inter_eq_right.mpr hA_sub]
    have hintA : Integrable (fun r : ℝ ↦ ginibreCoeff N j * ginibreCoeff N j * r ^ (j + j + 1) *
        Real.exp (-(N : ℝ) * r ^ 2)) (volume.restrict A) :=
      IntegrableOn.congr_fun
        (((integrableOn_radial_pow_exp_Ioi j hN_pos le_rfl).mono_set hA_sub).const_mul
          (ginibreCoeff N j * ginibreCoeff N j))
        (fun r _ ↦ by rw [show j + j + 1 = 2 * j + 1 by omega]; ring) hA
    have hofReal :
        (∫ r in A, ((ginibreCoeff N j * ginibreCoeff N j * r ^ (j + j + 1) *
          Real.exp (-(N : ℝ) * r ^ 2) : ℝ) : ℂ)) =
        ((∫ r in A, ginibreCoeff N j * ginibreCoeff N j * r ^ (j + j + 1) *
          Real.exp (-(N : ℝ) * r ^ 2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hintA
    have hconst :
        ∫ r in A, ginibreCoeff N j * ginibreCoeff N j * r ^ (j + j + 1) *
          Real.exp (-(N : ℝ) * r ^ 2) =
        (ginibreCoeff N j) ^ 2 * ∫ r in A, r ^ (2 * j + 1) * Real.exp (-(N : ℝ) * r ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hA fun r _ ↦ ?_
      rw [show j + j + 1 = 2 * j + 1 by omega]; ring
    rw [hofReal, hconst, ← Complex.ofReal_mul]; congr 1; ring
  · have hsub : ((j : ℤ) - (k : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
      mul_zero]

/-- Polar-coordinate orthonormality of $\psi_{N, k}$ on $\mathbb{C}$ for $N > 0$. -/
theorem integral_ginibreBasis_mul_conj {N : ℕ} (hN : 0 < N) (j k : ℕ) :
    ∫ z : ℂ, ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N k z) =
      if j = k then 1 else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hae : ({z : ℂ | ‖z‖ ∈ Ioi (0 : ℝ)} : Set ℂ) =ᵐ[volume] univ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun _ hz ↦ absurd trivial hz.2) measure_empty,
      measure_mono_null (fun z hz ↦ ?_) (measure_singleton (0 : ℂ))⟩
    simp only [mem_sdiff, mem_univ, mem_ofPred_eq, mem_Ioi, not_lt, norm_le_zero_iff,
      true_and] at hz
    exact mem_singleton_iff.mpr hz
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    integral_ginibreBasis_mul_conj_radial_set hN j k measurableSet_Ioi (Subset.refl _)]
  by_cases hjk : j = k
  · subst hjk
    have hGamma : Real.Gamma ((j : ℝ) + 1) = (j.factorial : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial j
    rw [ite_eq_left rfl, ite_eq_left rfl, integral_radial_pow_exp_Ioi j hN_pos le_rfl,
      zero_pow (by decide : 2 ≠ 0), mul_zero,
      Real.upperIncompleteGamma_zero_right (by positivity : (0 : ℝ) < (j : ℝ) + 1),
      ginibreCoeff_sq, hGamma]
    have hval : 2 * Real.pi * ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
        ((2 * (N : ℝ) ^ (j + 1))⁻¹ * (j.factorial : ℝ)) = 1 := by
      have : (N : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hN_pos.ne'
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      have : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp
    rw [hval, Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]

/-- Polar-coordinate orthogonality of $\psi_{N, k}$ on $\{z : \mathbb{C} \mid R < \|z\|\}$
for $N > 0$ and $R \ge 0$. -/
theorem integral_ginibreBasis_outer_mul_conj {N : ℕ} (hN : 0 < N) (j k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ z in {z : ℂ | R < ‖z‖}, ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N k z) =
      if j = k then (Real.regularizedUpperGamma (k + 1) (N * R ^ 2) : ℂ) else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  change ∫ z in {z : ℂ | ‖z‖ ∈ Ioi R}, _ = _
  rw [integral_ginibreBasis_mul_conj_radial_set hN j k measurableSet_Ioi (Ioi_subset_Ioi hR)]
  by_cases hjk : j = k
  · subst hjk
    have hk_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hGamma : Real.Gamma ((j : ℝ) + 1) = (j.factorial : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial j
    rw [ite_eq_left rfl, ite_eq_left rfl, integral_radial_pow_exp_Ioi j hN_pos hR, ginibreCoeff_sq]
    congr 1; rw [Real.regularizedUpperGamma_of_pos_left hk_pos, hGamma]
    have : (N : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hN_pos.ne'
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    have : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]

/-- Polar-coordinate orthogonality of $\psi_{N, k}$ on $\{z : \mathbb{C} \mid \|z\| < R\}$
for $N > 0$ and $R > 0$. -/
theorem integral_ginibreBasis_inner_mul_conj {N : ℕ} (hN : 0 < N) (j k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫ z in {z : ℂ | ‖z‖ < R}, ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N k z) =
      if j = k then ((1 - Real.regularizedUpperGamma (k + 1) (N * R ^ 2) : ℝ) : ℂ) else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hae : ({z : ℂ | ‖z‖ < R} : Set ℂ) =ᵐ[volume] {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) R} := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun z hz ↦ ?_) (measure_singleton (0 : ℂ)),
      measure_mono_null (fun _ hz ↦ absurd hz.1.2 hz.2) measure_empty⟩
    simp only [mem_sdiff, mem_ofPred_eq, mem_Ioo, norm_pos_iff, not_and_or, not_lt] at hz
    rcases hz.2 with h0 | hR'
    · exact mem_singleton_iff.mpr (Classical.not_not.mp h0)
    · exact absurd hz.1 (not_lt.mpr hR')
  rw [setIntegral_congr_set hae,
    integral_ginibreBasis_mul_conj_radial_set hN j k measurableSet_Ioo Ioo_subset_Ioi_self]
  by_cases hjk : j = k
  · subst hjk
    have hk_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hGamma : Real.Gamma ((j : ℝ) + 1) = (j.factorial : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial j
    rw [ite_eq_left rfl, ite_eq_left rfl, integral_radial_pow_exp_Ioo j hN_pos hR, ginibreCoeff_sq]
    congr 1; rw [Real.regularizedUpperGamma_eq_one_sub hk_pos, sub_sub_cancel,
      TauCeti.regularizedGamma_eq_div, hGamma]
    have : (N : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hN_pos.ne'
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    have : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]

/-- Orthonormality of the outer modes $\phi_k$ on $\{z : \mathbb{C} \mid R < \|z\|\}$
for $N > 0$ and $R > 0$. -/
theorem integral_ginibreOuterMode_mul_conj {N : ℕ} (hN : 0 < N) (j k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫ z in {z : ℂ | R < ‖z‖}, ginibreOuterMode N j R z * starRingEnd ℂ (ginibreOuterMode N k R z) =
      if j = k then 1 else 0 := by
  have hcongr :
      ∫ z in {z : ℂ | R < ‖z‖},
        ginibreOuterMode N j R z * starRingEnd ℂ (ginibreOuterMode N k R z) =
      (((Real.sqrt (Real.regularizedUpperGamma (j + 1) (N * R ^ 2)))⁻¹ *
        (Real.sqrt (Real.regularizedUpperGamma (k + 1) (N * R ^ 2)))⁻¹ : ℝ) : ℂ) *
        ∫ z in {z : ℂ | R < ‖z‖}, ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N k z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_norm) fun z _ ↦ ?_
    rw [ginibreOuterMode_eq_smul_ginibreBasis hN j hR,
      ginibreOuterMode_eq_smul_ginibreBasis hN k hR, map_mul, Complex.conj_ofReal,
      Complex.ofReal_mul]; ring
  rw [hcongr, integral_ginibreBasis_outer_mul_conj hN j k hR.le]
  by_cases hjk : j = k
  · subst hjk
    have hQ_pos : 0 < Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) :=
      Real.regularizedUpperGamma_pos (by positivity) _
    rw [ite_eq_left rfl, ite_eq_left rfl, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hQ_pos.le, inv_mul_cancel₀ hQ_pos.ne', Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
      mul_zero]

/-- Orthonormality of the inner modes $\tilde{\phi}_k$ on $\{z : \mathbb{C} \mid \|z\| < R\}$
for $N > 0$ and $R > 0$. -/
theorem integral_ginibreInnerMode_mul_conj {N : ℕ} (hN : 0 < N) (j k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫ z in {z : ℂ | ‖z‖ < R}, ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N k R z) =
      if j = k then 1 else 0 := by
  have hcongr :
      ∫ z in {z : ℂ | ‖z‖ < R},
        ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N k R z) =
      (((Real.sqrt (1 - Real.regularizedUpperGamma (j + 1) (N * R ^ 2)))⁻¹ *
        (Real.sqrt (1 - Real.regularizedUpperGamma (k + 1) (N * R ^ 2)))⁻¹ : ℝ) : ℂ) *
        ∫ z in {z : ℂ | ‖z‖ < R}, ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N k z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_lt measurable_norm measurable_const) fun z _ ↦ ?_
    rw [ginibreInnerMode_eq_smul_ginibreBasis hN j hR,
      ginibreInnerMode_eq_smul_ginibreBasis hN k hR, map_mul, Complex.conj_ofReal,
      Complex.ofReal_mul]; ring
  rw [hcongr, integral_ginibreBasis_inner_mul_conj hN j k hR]
  by_cases hjk : j = k
  · subst hjk
    have hQ_lt : Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) < 1 :=
      Real.regularizedUpperGamma_lt_one (by positivity) (by positivity)
    have h1Q_pos : 0 < 1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) := by linarith
    rw [ite_eq_left rfl, ite_eq_left rfl, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt h1Q_pos.le, inv_mul_cancel₀ h1Q_pos.ne', Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
      mul_zero]

/-! ### 3. Complex Ginibre Ensemble Measure and Vandermonde Determinant Form -/

/-- Unnormalized joint eigenvalue density
$\prod_{1 \le j < k \le N} |\lambda_k - \lambda_j|^2 \prod_{j=1}^N e^{-N|\lambda_j|^2}$
of the size-`N` complex Ginibre ensemble (Equation 1.1). -/
noncomputable def ginibreUnnormDensity (N : ℕ) (lam : Fin N → ℂ) : ℝ :=
  (∏ j : Fin N, ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j < k),
    Complex.normSq (lam k - lam j)) *
    (∏ j : Fin N, Real.exp (-(N : ℝ) * Complex.normSq (lam j)))

/-- Unfolding lemma for `ginibreUnnormDensity`. -/
theorem ginibreUnnormDensity_def (N : ℕ) (lam : Fin N → ℂ) :
    ginibreUnnormDensity N lam =
      (∏ j : Fin N, ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j < k),
        Complex.normSq (lam k - lam j)) *
        (∏ j : Fin N, Real.exp (-(N : ℝ) * Complex.normSq (lam j))) := by
  dsimp only [ginibreUnnormDensity]

/-- Normalization constant $Z_N = N! \prod_{k=0}^{N-1} \frac{\pi k!}{N^{k+1}}$
of the size-`N` complex Ginibre ensemble. -/
noncomputable def ginibreNormConst (N : ℕ) : ℝ :=
  (N.factorial : ℝ) * ∏ k ∈ Finset.range N, (Real.pi * (k.factorial : ℝ) / (N : ℝ) ^ (k + 1))

/-- Unfolding lemma for `ginibreNormConst`. -/
theorem ginibreNormConst_def (N : ℕ) :
    ginibreNormConst N =
      (N.factorial : ℝ) *
        ∏ k ∈ Finset.range N, (Real.pi * (k.factorial : ℝ) / (N : ℝ) ^ (k + 1)) := by
  dsimp only [ginibreNormConst]

/-- Normalized joint eigenvalue density $Z_N^{-1} \prod_{j < k} |\lambda_k - \lambda_j|^2
\prod_{j=1}^N e^{-N|\lambda_j|^2}$ of the complex Ginibre ensemble $\mathcal{G}_N$. -/
noncomputable def ginibreDensity (N : ℕ) (lam : Fin N → ℂ) : ℝ :=
  ginibreUnnormDensity N lam / ginibreNormConst N

/-- Unfolding lemma for `ginibreDensity`. -/
theorem ginibreDensity_def (N : ℕ) (lam : Fin N → ℂ) :
    ginibreDensity N lam = ginibreUnnormDensity N lam / ginibreNormConst N := by
  dsimp only [ginibreDensity]

/-- The complex Ginibre ensemble $\mathcal{G}_N$ as a Borel measure on $\mathbb{C}^N$. -/
noncomputable def ginibreMeasure (N : ℕ) : MeasureTheory.Measure (Fin N → ℂ) :=
  MeasureTheory.volume.withDensity fun lam ↦ ENNReal.ofReal (ginibreDensity N lam)

/-- Unfolding lemma for `ginibreMeasure`. -/
theorem ginibreMeasure_def (N : ℕ) :
    ginibreMeasure N =
      MeasureTheory.volume.withDensity fun lam ↦ ENNReal.ofReal (ginibreDensity N lam) := by
  dsimp only [ginibreMeasure]

/-- Positivity of the normalization constant $Z_N$ for all $N \in \mathbb{N}$. -/
theorem ginibreNormConst_pos (N : ℕ) : 0 < ginibreNormConst N := by
  rw [ginibreNormConst_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (Finset.prod_pos fun k _ ↦ ?_)
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity

/-- Nonnegativity of the Ginibre joint density `ginibreDensity N lam`. -/
theorem ginibreDensity_nonneg (N : ℕ) (lam : Fin N → ℂ) : 0 ≤ ginibreDensity N lam := by
  rw [ginibreDensity_def, ginibreUnnormDensity_def]
  exact div_nonneg (mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)) (ginibreNormConst_pos N).le

private lemma det_ginibreBasisMatrix (N : ℕ) (lam : Fin N → ℂ) :
    (Matrix.of fun i j : Fin N ↦ ginibreBasis N j.1 (lam i)).det =
      (∏ j : Fin N, (ginibreCoeff N j.1 : ℂ)) *
        (∏ i : Fin N, Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (lam i) : ℂ))) *
        (Matrix.vandermonde lam).det := by
  rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hterm :
      (∏ i : Fin N, (Matrix.of fun r c : Fin N ↦ ginibreBasis N c.1 (lam r)) (σ i) i) =
        (∏ j : Fin N, (ginibreCoeff N j.1 : ℂ)) *
          (∏ i : Fin N, Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (lam i) : ℂ))) *
          (∏ i : Fin N, (Matrix.vandermonde lam) (σ i) i) := by
    simp only [Matrix.of_apply, ginibreBasis_def, Matrix.vandermonde]
    change (∏ i : Fin N, (ginibreCoeff N i.1 : ℂ) * lam (σ i) ^ i.1 *
        Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (lam (σ i)) : ℂ))) = _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ
      (fun i : Fin N ↦ Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (lam i) : ℂ)))]
    ring
  rw [hterm]; simp only [Units.smul_def, zsmul_eq_mul]; ring

private lemma normSq_prod_fin {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.normSq (∏ i ∈ s, f i) = ∏ i ∈ s, Complex.normSq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.normSq_mul, ih]

/-- Slater determinant representation of the Ginibre density via the Vandermonde determinant:
$$p_N(\lambda) = \frac{1}{N!} \left| \det_{0 \le i, j < N} \psi_{N, j}(\lambda_i) \right|^2.$$ -/
theorem ginibreDensity_eq_inv_factorial_mul_normSq_det (N : ℕ) (lam : Fin N → ℂ) :
    ginibreDensity N lam =
      ((N.factorial : ℝ)⁻¹) *
        Complex.normSq (Matrix.of fun i j : Fin N ↦ ginibreBasis N j.1 (lam i)).det := by
  rw [det_ginibreBasisMatrix, Complex.normSq_mul, Complex.normSq_mul, normSq_prod_fin,
    normSq_prod_fin, Matrix.det_vandermonde, normSq_prod_fin]
  have hcoeff :
      (∏ j : Fin N, Complex.normSq (ginibreCoeff N j.1 : ℂ)) =
        (N.factorial : ℝ) / ginibreNormConst N := by
    simp only [Complex.normSq_ofReal, ← sq, ginibreCoeff_sq]
    rw [Fin.prod_univ_eq_prod_range
      (fun k : ℕ ↦ (N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ))) N,
      ginibreNormConst_def]
    have hinv :
        (∏ k ∈ Finset.range N, (N : ℝ) ^ (k + 1) / (Real.pi * (k.factorial : ℝ))) *
          (∏ k ∈ Finset.range N, (Real.pi * (k.factorial : ℝ) / (N : ℝ) ^ (k + 1))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact absurd (Finset.mem_range.mp hk) (Nat.not_lt_zero k)
      · have : (N : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
        have : Real.pi ≠ 0 := Real.pi_ne_zero
        have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
    have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [eq_div_iff (mul_ne_zero hfac_ne (by
      intro h0; rw [h0, mul_zero] at hinv; exact zero_ne_one hinv))]
    linear_combination (N.factorial : ℝ) * hinv
  have hexp :
      (∏ i : Fin N, Complex.normSq
        (Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq (lam i) : ℂ)))) =
      (∏ i : Fin N, Real.exp (-(N : ℝ) * Complex.normSq (lam i))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]; congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero, Nat.cast_ofNat]; ring
  have hvand :
      (∏ i : Fin N, Complex.normSq (∏ j ∈ Finset.Ioi i, (lam j - lam i))) =
      (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun k : Fin N ↦ i < k),
        Complex.normSq (lam j - lam i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [normSq_prod_fin]; congr 1; ext k; simp [Finset.mem_Ioi]
  rw [hcoeff, hexp, hvand, ginibreDensity_def, ginibreUnnormDensity_def]
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  field_simp [hfac_ne]


end

end Papers.arxiv_2511_12654
