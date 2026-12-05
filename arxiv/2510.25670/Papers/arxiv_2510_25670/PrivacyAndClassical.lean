module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu,
   "Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy",
   arXiv:2510.25670 (v1), https://arxiv.org/abs/2510.25670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25670.ClassicalAndMetrics
public import Papers.arxiv_2510_25670.Defs
public import Papers.arxiv_2510_25670.MainBounds
public import Papers.arxiv_2510_25670.WignerEdgeTail

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Differentially Private Low-Rank Approximation via Random Wigner Noise

This module formalizes Corollary 2.4 (`\label{lowrankcor1}`, Application to Differential Privacy)
from `arXiv:2510.25670v1` together with unnormalized Wigner noise carriers and a non-degenerate
infinite-sequence Gaussian privacy witness:

1. **Unnormalized Wigner noise carriers (`unnormWignerMatrix`, `unnormRealWignerMatrix`)**:
   the `√n`-rescaled complex Hermitian and real symmetric Wigner noise matrices `E = √n · H_n`
   matching the unnormalized noise model of Section 2, with entrywise evaluation formulas,
   Hermiticity, complexification identities, and Euclidean operator-norm scaling.
2. **High-probability DP low-rank approximation guarantees (`dp_lowrank_complexWigner_highProb`,
   `dp_lowrank_realWigner_highProb`, `dp_lowrank_complexWigner_subgaussian_highProb`,
   `dp_gaussian_mechanism_privacy_utility`, `dp_lowrank_realWigner_subgaussian_highProb`)**:
   under `8.01 · σ · √n ≤ δ_p`, the spectral-edge norm bound (`‖H_n‖ ≤ 2.0025` with probability
   `1 - o(1)` from `WignerEdgeTail`) combines with Theorem 2.1 (`psd_spectral_perturbation_bound`)
   and the Frobenius and change-in-error metric bridges to yield probability-`1 - o(1)` bounds on
   `‖Ã_p - A_p‖`, `‖Ã_p - A_p‖_F`, and `|‖A - A_p‖ - ‖A - Ã_p‖|` for both finite-all-moments
   and sub-Gaussian / Gaussian DP mechanisms.
3. **Non-degenerate DP Gaussian witness (`exists_dp_gaussian_wigner_witness`)**:
   explicit construction of an infinite-sequence standard real Gaussian Wigner ensemble on
   `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)` paired with deterministic PSD matrices
   `A_n = diag(100 √n, 1, ..., 1)` at `p = 1`, verifying independence, identical distribution,
   `HasSubgaussianMGF · 1`, unit variance, the spectral-gap lower bound for all `n ≥ 2`, and the
   `1 - o(1)` convergence of Corollary 2.4.

All probabilistic Wigner limits, deterministic perturbation bounds, and witness constructions are
proved purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2510_25670

open MeasureTheory Filter
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator NNReal

section UnnormalizedWignerCarriers

/-- Unnormalized complex Hermitian Wigner noise matrix `E_n = √n · H_n` built from upper
triangular entries `ξ` and real diagonal entries `η`. -/
noncomputable def unnormWignerMatrix {Ω : Type*} (ξ : TauCeti.StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
  (Real.sqrt n : ℝ) • TauCeti.wignerMatrix ξ η n ω

/-- Definitional formula for `unnormWignerMatrix`. -/
theorem unnormWignerMatrix_def {Ω : Type*} (ξ : TauCeti.StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    unnormWignerMatrix ξ η n ω = (Real.sqrt n : ℝ) • TauCeti.wignerMatrix ξ η n ω := by
  rfl

/-- Entrywise evaluation of `unnormWignerMatrix`. -/
@[simp]
theorem unnormWignerMatrix_apply {Ω : Type*} (ξ : TauCeti.StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) {n : ℕ} (ω : Ω) (i j : Fin n) :
    unnormWignerMatrix ξ η n ω i j =
      if h : i.val < j.val then ξ ⟨(i.val, j.val), h⟩ ω
      else if h' : j.val < i.val then star (ξ ⟨(j.val, i.val), h'⟩ ω)
      else (η i.val ω : ℂ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [unnormWignerMatrix_def, Matrix.smul_apply, Complex.real_smul]
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [TauCeti.wignerMatrix_apply_of_lt ξ η ω h, mul_inv_cancel_left₀ hsqrt, dite_eq_left h]
  · obtain rfl := Fin.ext h
    rw [TauCeti.wignerMatrix_apply_self ξ η ω i, mul_inv_cancel_left₀ hsqrt,
      dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]
  · rw [TauCeti.wignerMatrix_apply_of_gt ξ η ω h, mul_inv_cancel_left₀ hsqrt,
      dite_eq_right h.not_gt, dite_eq_left h]

/-- `unnormWignerMatrix` is Hermitian at every sample point. -/
theorem isHermitian_unnormWignerMatrix {Ω : Type*} (ξ : TauCeti.StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (unnormWignerMatrix ξ η n ω).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, unnormWignerMatrix_apply, unnormWignerMatrix_apply]
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [dite_eq_right h.not_gt, dite_eq_left h, dite_eq_left h, star_star]
  · obtain rfl := Fin.ext h
    simp [Complex.conj_ofReal]
  · rw [dite_eq_left h, dite_eq_right h.not_gt, dite_eq_left h]

/-- The Euclidean operator norm of `unnormWignerMatrix` equals `√n` times the normalized
Wigner matrix norm. -/
theorem l2_opNorm_unnormWignerMatrix {Ω : Type*} (ξ : TauCeti.StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ‖unnormWignerMatrix ξ η n ω‖ = Real.sqrt n * ‖TauCeti.wignerMatrix ξ η n ω‖ := by
  rw [unnormWignerMatrix_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n)]

/-- Unnormalized real symmetric Wigner noise matrix `E_n` with strictly upper-triangular
entries `ξ_real` and diagonal entries `η`. -/
noncomputable def unnormRealWignerMatrix {Ω : Type*} (ξ_real : TauCeti.StrictUpper → Ω → ℝ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if h : i.val < j.val then ξ_real ⟨(i.val, j.val), h⟩ ω
    else if h' : j.val < i.val then ξ_real ⟨(j.val, i.val), h'⟩ ω
    else η i.val ω

/-- Definitional formula for `unnormRealWignerMatrix`. -/
theorem unnormRealWignerMatrix_def {Ω : Type*} (ξ_real : TauCeti.StrictUpper → Ω → ℝ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    unnormRealWignerMatrix ξ_real η n ω = Matrix.of fun i j : Fin n ↦
      if h : i.val < j.val then ξ_real ⟨(i.val, j.val), h⟩ ω
      else if h' : j.val < i.val then ξ_real ⟨(j.val, i.val), h'⟩ ω
      else η i.val ω := by
  rfl

/-- Above the diagonal, `unnormRealWignerMatrix` has entry `ξ_real (i, j)`. -/
@[simp]
theorem unnormRealWignerMatrix_apply_of_lt {Ω : Type*}
    (ξ_real : TauCeti.StrictUpper → Ω → ℝ) (η : ℕ → Ω → ℝ) {n : ℕ} (ω : Ω)
    {i j : Fin n} (h : i.val < j.val) :
    unnormRealWignerMatrix ξ_real η n ω i j = ξ_real ⟨(i.val, j.val), h⟩ ω := by
  rw [unnormRealWignerMatrix_def, Matrix.of_apply, dite_eq_left h]

/-- Below the diagonal, `unnormRealWignerMatrix` has entry `ξ_real (j, i)`. -/
@[simp]
theorem unnormRealWignerMatrix_apply_of_gt {Ω : Type*}
    (ξ_real : TauCeti.StrictUpper → Ω → ℝ) (η : ℕ → Ω → ℝ) {n : ℕ} (ω : Ω)
    {i j : Fin n} (h : j.val < i.val) :
    unnormRealWignerMatrix ξ_real η n ω i j = ξ_real ⟨(j.val, i.val), h⟩ ω := by
  rw [unnormRealWignerMatrix_def, Matrix.of_apply, dite_eq_right h.not_gt, dite_eq_left h]

/-- On the diagonal, `unnormRealWignerMatrix` has entry `η i`. -/
@[simp]
theorem unnormRealWignerMatrix_apply_self {Ω : Type*}
    (ξ_real : TauCeti.StrictUpper → Ω → ℝ) (η : ℕ → Ω → ℝ) {n : ℕ} (ω : Ω) (i : Fin n) :
    unnormRealWignerMatrix ξ_real η n ω i i = η i.val ω := by
  rw [unnormRealWignerMatrix_def, Matrix.of_apply, dite_eq_right (lt_irrefl _),
    dite_eq_right (lt_irrefl _)]

/-- `unnormRealWignerMatrix` is symmetric (Hermitian over `ℝ`) at every sample point. -/
theorem isHermitian_unnormRealWignerMatrix {Ω : Type*}
    (ξ_real : TauCeti.StrictUpper → Ω → ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (unnormRealWignerMatrix ξ_real η n ω).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [unnormRealWignerMatrix_apply_of_gt ξ_real η ω h,
      unnormRealWignerMatrix_apply_of_lt ξ_real η ω h]
  · obtain rfl := Fin.ext h
    simp
  · rw [unnormRealWignerMatrix_apply_of_lt ξ_real η ω h,
      unnormRealWignerMatrix_apply_of_gt ξ_real η ω h]

/-- Complexification identifies `unnormRealWignerMatrix` with `unnormWignerMatrix` applied to the
complex-cast entries. -/
theorem toComplexMatrix_unnormRealWignerMatrix {Ω : Type*}
    (ξ_real : TauCeti.StrictUpper → Ω → ℝ) (η : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    toComplexMatrix (unnormRealWignerMatrix ξ_real η n ω) =
      unnormWignerMatrix (fun ij ω ↦ (ξ_real ij ω : ℂ)) η n ω := by
  have hsqrt : (Real.sqrt n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hre : ∀ r : ℝ, toComplexHom ℝ r = (r : ℂ) := fun r ↦ by simp [toComplexHom_apply]
  ext i j
  rw [toComplexMatrix_apply, unnormWignerMatrix_def, Matrix.smul_apply, Complex.real_smul, hre]
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [unnormRealWignerMatrix_apply_of_lt ξ_real η ω h,
      TauCeti.wignerMatrix_apply_of_lt _ η ω h,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hsqrt)]
  · obtain rfl := Fin.ext h
    rw [unnormRealWignerMatrix_apply_self,
      TauCeti.wignerMatrix_apply_self, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hsqrt)]
  · rw [unnormRealWignerMatrix_apply_of_gt ξ_real η ω h,
      TauCeti.wignerMatrix_apply_of_gt _ η ω h,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hsqrt), Complex.star_def,
      Complex.conj_ofReal]

/-- The Euclidean operator norm of `unnormRealWignerMatrix` equals `√n` times the normalized
complex-cast Wigner matrix norm. -/
theorem l2_opNorm_unnormRealWignerMatrix {Ω : Type*}
    (ξ_real : TauCeti.StrictUpper → Ω → ℝ) (η : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ‖unnormRealWignerMatrix ξ_real η n ω‖ =
      Real.sqrt n * ‖TauCeti.wignerMatrix (fun ij ω ↦ (ξ_real ij ω : ℂ)) η n ω‖ := by
  rw [← l2_opNorm_toComplexMatrix, toComplexMatrix_unnormRealWignerMatrix ξ_real η hn ω,
    l2_opNorm_unnormWignerMatrix]

end UnnormalizedWignerCarriers

section Corollary24DifferentialPrivacy

private lemma isHermitian_real_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (c : ℝ)
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma dp_perturbation_bounds_of_l2_opNorm_le
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    {σ : ℝ} (hσ : 0 < σ)
    (hgap : 8.01 * σ * Real.sqrt n ≤ eigengap hA.isHermitian p hp1 hpn)
    (hEnorm : ‖E‖ ≤ (2 + 1 / 400 : ℝ) * σ * Real.sqrt n) :
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
        13 * σ * Real.sqrt n * (eigval hA.isHermitian ⟨p - 1, by omega⟩ /
          eigengap hA.isHermitian p hp1 hpn) ∧
      frobNorm ((A + E).truncatedSVD p - A.truncatedSVD p) ≤
        19 * σ * Real.sqrt ((p : ℝ) * n) * (eigval hA.isHermitian ⟨p - 1, by omega⟩ /
          eigengap hA.isHermitian p hp1 hpn) ∧
      |‖A - A.truncatedSVD p‖ - ‖A - (A + E).truncatedSVD p‖| ≤
        13 * σ * Real.sqrt n * (eigval hA.isHermitian ⟨p - 1, by omega⟩ /
          eigengap hA.isHermitian p hp1 hpn) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt (hp1.trans_lt hpn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ_pos : 0 < eigengap hA.isHermitian p hp1 hpn := by
    have hpos8 : 0 < 8.01 * σ * Real.sqrt n := by positivity
    exact hpos8.trans_le hgap
  have hgap4 : 4 * ‖E‖ ≤ eigengap hA.isHermitian p hp1 hpn := by
    have h4 : 4 * ‖E‖ ≤ 8.01 * σ * Real.sqrt n := by linarith
    exact h4.trans hgap
  have h21 := psd_spectral_perturbation_bound hA hE hp1 hpn hδ_pos hgap4
  let ratio : ℝ := eigval hA.isHermitian ⟨p - 1, by omega⟩ / eigengap hA.isHermitian p hp1 hpn
  have hratio_nonneg : 0 ≤ ratio :=
    div_nonneg (eigval_nonneg_of_posSemidef hA _) hδ_pos.le
  have h12 : 6 * ‖E‖ * ratio ≤ 12.015 * σ * Real.sqrt n * ratio := by
    have h6 : 6 * ‖E‖ ≤ 12.015 * σ * Real.sqrt n := by linarith
    exact mul_le_mul_of_nonneg_right h6 hratio_nonneg
  have hspec_tight : ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      12.015 * σ * Real.sqrt n * ratio := h21.trans h12
  have hspec : ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      13 * σ * Real.sqrt n * ratio := by
    have hle : 12.015 * σ * Real.sqrt n * ratio ≤ 13 * σ * Real.sqrt n * ratio := by
      refine mul_le_mul_of_nonneg_right ?_ hratio_nonneg
      nlinarith [hσ, hsqrt_pos]
    exact hspec_tight.trans hle
  have hfrob : frobNorm ((A + E).truncatedSVD p - A.truncatedSVD p) ≤
      19 * σ * Real.sqrt ((p : ℝ) * n) * ratio := by
    have hbridge := frobNorm_truncatedSVD_sub_le A (A + E) p
    have hmul := hbridge.trans (mul_le_mul_of_nonneg_left hspec_tight (Real.sqrt_nonneg _))
    have hsqrt2p : Real.sqrt (2 * (p : ℝ)) = Real.sqrt 2 * Real.sqrt (p : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    have hsqrtpn : Real.sqrt (p : ℝ) * Real.sqrt n = Real.sqrt ((p : ℝ) * n) :=
      (Real.sqrt_mul (Nat.cast_nonneg p) n).symm
    have h19 : 12.015 * Real.sqrt 2 ≤ 19 := by
      have h2lt := Real.sqrt_two_lt_three_halves
      linarith
    calc frobNorm ((A + E).truncatedSVD p - A.truncatedSVD p)
        ≤ Real.sqrt (2 * (p : ℝ)) * (12.015 * σ * Real.sqrt n * ratio) := hmul
      _ = (12.015 * Real.sqrt 2) * (σ * Real.sqrt ((p : ℝ) * n) * ratio) := by
          rw [hsqrt2p, ← hsqrtpn]; ring
      _ ≤ 19 * (σ * Real.sqrt ((p : ℝ) * n) * ratio) := by
          refine mul_le_mul_of_nonneg_right h19 ?_
          positivity
      _ = 19 * σ * Real.sqrt ((p : ℝ) * n) * ratio := by ring
  have hrecon : |‖A - A.truncatedSVD p‖ - ‖A - (A + E).truncatedSVD p‖| ≤
      13 * σ * Real.sqrt n * ratio :=
    (abs_changeInError_le A (A + E) p).trans hspec
  exact ⟨hspec, hfrob, hrecon⟩

private lemma tendsto_measureReal_dp_event_of_tendsto_wigner_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦
      P.real {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + (1 / 400 : ℝ)}) Filter.atTop (nhds 1))
    {T : ℕ → Set Ω}
    (hsub : ∀ n : ℕ, {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + (1 / 400 : ℝ)} ⊆ T n) :
    Filter.Tendsto (fun n : ℕ ↦ P.real (T n)) Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds
    (fun n ↦ measureReal_mono (hsub n))
    (fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

private lemma dp_lowrank_complexWigner_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦
      P.real {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + (1 / 400 : ℝ)}) Filter.atTop (nhds 1))
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ) (hA : ∀ n : ℕ, (A n).PosSemidef)
    (p : ℕ → ℕ) (N₀ : ℕ) (hp_ge : ∀ n : ℕ, N₀ ≤ n → 1 ≤ p n) (hp_lt : ∀ n : ℕ, N₀ ≤ n → p n < n)
    (hgap : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * Real.sqrt n ≤ eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ∀ (hn : N₀ ≤ n),
      ‖(A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)‖ ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      frobNorm ((A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)) ≤
        19 * Real.sqrt ((p n : ℝ) * n) *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      |‖A n - (A n).truncatedSVD (p n)‖ -
          ‖A n - (A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n)‖| ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn))})
      Filter.atTop (nhds 1) := by
  refine tendsto_measureReal_dp_event_of_tendsto_wigner_le P htend fun n ω hω hn ↦ ?_
  have hEnorm : ‖unnormWignerMatrix ξ η n ω‖ ≤ (2 + 1 / 400 : ℝ) * 1 * Real.sqrt n := by
    rw [l2_opNorm_unnormWignerMatrix]
    calc Real.sqrt n * ‖TauCeti.wignerMatrix ξ η n ω‖
        ≤ Real.sqrt n * (2 + 1 / 400 : ℝ) :=
          mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg n)
      _ = (2 + 1 / 400 : ℝ) * 1 * Real.sqrt n := by ring
  have hgap1 : 8.01 * 1 * Real.sqrt n ≤
      eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn) := by
    simpa only [mul_one] using hgap n hn
  simpa only [mul_one] using dp_perturbation_bounds_of_l2_opNorm_le (hA n)
    (isHermitian_unnormWignerMatrix ξ η n ω) (hp_ge n hn) (hp_lt n hn) zero_lt_one hgap1 hEnorm

private lemma dp_lowrank_realWigner_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ_real : TauCeti.StrictUpper → Ω → ℝ} {η : ℕ → Ω → ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦
      P.real {ω | ‖TauCeti.wignerMatrix (fun ij ω ↦ (ξ_real ij ω : ℂ)) η n ω‖ ≤ 2 + (1 / 400 : ℝ)})
      Filter.atTop (nhds 1))
    {σ_dp : ℝ} (hσ : 0 < σ_dp)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (hA : ∀ n : ℕ, (A n).PosSemidef)
    (p : ℕ → ℕ) (N₀ : ℕ) (hp_ge : ∀ n : ℕ, N₀ ≤ n → 1 ≤ p n) (hp_lt : ∀ n : ℕ, N₀ ≤ n → p n < n)
    (hgap : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * σ_dp * Real.sqrt n ≤ eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ∀ (hn : N₀ ≤ n),
      ‖(A n + σ_dp • unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)‖ ≤
        13 * σ_dp * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      frobNorm ((A n + σ_dp • unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)) ≤
        19 * σ_dp * Real.sqrt ((p n : ℝ) * n) *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      |‖A n - (A n).truncatedSVD (p n)‖ -
          ‖A n - (A n + σ_dp • unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n)‖| ≤
        13 * σ_dp * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn))})
      Filter.atTop (nhds 1) := by
  refine tendsto_measureReal_dp_event_of_tendsto_wigner_le P htend fun n ω hω hn ↦ ?_
  have hn1 : 1 ≤ n := (hp_ge n hn).trans (hp_lt n hn).le
  have hEnorm : ‖σ_dp • unnormRealWignerMatrix ξ_real η n ω‖ ≤
      (2 + 1 / 400 : ℝ) * σ_dp * Real.sqrt n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ,
      l2_opNorm_unnormRealWignerMatrix ξ_real η hn1 ω]
    calc σ_dp * (Real.sqrt n * ‖TauCeti.wignerMatrix (fun ij ω ↦ (ξ_real ij ω : ℂ)) η n ω‖)
        ≤ σ_dp * (Real.sqrt n * (2 + 1 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg n)) hσ.le
      _ = (2 + 1 / 400 : ℝ) * σ_dp * Real.sqrt n := by ring
  exact dp_perturbation_bounds_of_l2_opNorm_le (hA n)
    (isHermitian_real_smul σ_dp (isHermitian_unnormRealWignerMatrix ξ_real η n ω))
    (hp_ge n hn) (hp_lt n hn) hσ (hgap n hn) hEnorm

/-- **Differential Privacy Low-Rank Utility (Complex Wigner Noise):**
under centered unit-variance finite-all-moments hypotheses on a complex Hermitian Wigner ensemble
`E_n = √n · H_n` and deterministic PSD matrices `A_n` satisfying `8.01 √n ≤ δ_{p(n)}` for `n ≥ N₀`,
the spectral deviation, Frobenius deviation, and change-in-reconstruction-error of
`(A_n + E_n)_{p(n)}` simultaneously hold with probability tending to `1` as `n → ∞`. -/
theorem dp_lowrank_complexWigner_highProb
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      ProbabilityTheory.IdentDistrib (ξ ij) (ξ ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (η i) (η 0) P P)
    (hξ_mean : ∫ ω, ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω ∂P = 0)
    (hη_mean : ∫ ω, η 0 ω ∂P = 0)
    (hξ_var : ∫ ω, ‖ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω‖ ^ 2 ∂P = 1)
    (hξ_mem : ∀ p : ℕ, 1 ≤ p → MemLp (ξ ⟨(0, 1), Nat.zero_lt_one⟩) p P)
    (hη_mem : ∀ p : ℕ, 1 ≤ p → MemLp (η 0) p P)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ n : ℕ, (A n).PosSemidef)
    (p : ℕ → ℕ) (N₀ : ℕ)
    (hp_ge : ∀ n : ℕ, N₀ ≤ n → 1 ≤ p n)
    (hp_lt : ∀ n : ℕ, N₀ ≤ n → p n < n)
    (hgap : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * Real.sqrt n ≤ eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ∀ (hn : N₀ ≤ n),
      ‖(A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)‖ ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      frobNorm ((A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)) ≤
        19 * Real.sqrt ((p n : ℝ) * n) *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      |‖A n - (A n).truncatedSVD (p n)‖ -
          ‖A n - (A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n)‖| ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn))})
      Filter.atTop (nhds 1) :=
  dp_lowrank_complexWigner_of_tendsto P
    (tendsto_measureReal_l2_opNorm_wignerMatrix_le P hindep hξ_ident
      hη_ident hξ_mean hη_mean hξ_var hξ_mem hη_mem (by norm_num : (0 : ℝ) < 1 / 400))
    A hA p N₀ hp_ge hp_lt hgap

/-- **Differential Privacy Low-Rank Utility (Real Symmetric Wigner Noise):**
under centered unit-variance finite-all-moments hypotheses on a real symmetric Wigner ensemble
`E_n` and deterministic real PSD matrices `A_n` satisfying `8.01 √n ≤ δ_{p(n)}` for `n ≥ N₀`, the
spectral deviation, Frobenius deviation, and change-in-reconstruction-error of `(A_n + E_n)_{p(n)}`
simultaneously hold with probability tending to `1` as `n → ∞`. -/
theorem dp_lowrank_realWigner_highProb
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ_real : TauCeti.StrictUpper → Ω → ℝ} {η : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim ξ_real η) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      ProbabilityTheory.IdentDistrib (ξ_real ij) (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (η i) (η 0) P P)
    (hξ_mean : ∫ ω, ξ_real ⟨(0, 1), Nat.zero_lt_one⟩ ω ∂P = 0)
    (hη_mean : ∫ ω, η 0 ω ∂P = 0)
    (hξ_var : ∫ ω, ξ_real ⟨(0, 1), Nat.zero_lt_one⟩ ω ^ 2 ∂P = 1)
    (hξ_mem : ∀ p : ℕ, 1 ≤ p → MemLp (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) p P)
    (hη_mem : ∀ p : ℕ, 1 ≤ p → MemLp (η 0) p P)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n : ℕ, (A n).PosSemidef)
    (p : ℕ → ℕ) (N₀ : ℕ)
    (hp_ge : ∀ n : ℕ, N₀ ≤ n → 1 ≤ p n)
    (hp_lt : ∀ n : ℕ, N₀ ≤ n → p n < n)
    (hgap : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * Real.sqrt n ≤ eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ∀ (hn : N₀ ≤ n),
      ‖(A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)‖ ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      frobNorm ((A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)) ≤
        19 * Real.sqrt ((p n : ℝ) * n) *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      |‖A n - (A n).truncatedSVD (p n)‖ -
          ‖A n - (A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n)‖| ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn))})
      Filter.atTop (nhds 1) := by
  have hgap1 : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * (1 : ℝ) * Real.sqrt n ≤
        eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn) :=
    fun n hn ↦ by simpa only [mul_one] using hgap n hn
  simpa only [one_smul, mul_one] using dp_lowrank_realWigner_of_tendsto P
    (tendsto_measureReal_l2_opNorm_realWigner_le P hindep hξ_ident hη_ident
      hξ_mean hη_mean hξ_var hξ_mem hη_mem (by norm_num : (0 : ℝ) < 1 / 400))
    zero_lt_one A hA p N₀ hp_ge hp_lt hgap1

/-- **Differential Privacy Low-Rank Utility (Sub-Gaussian Complex Wigner Noise):**
under sub-Gaussian moment-generating function bounds on the off-diagonal real/imaginary parts and
diagonal entries of a complex Hermitian Wigner ensemble `E_n = √n · H_n`, and deterministic PSD
matrices `A_n` satisfying `8.01 √n ≤ δ_{p(n)}` for `n ≥ N₀`, the spectral deviation, Frobenius
deviation, and change-in-reconstruction-error of `(A_n + E_n)_{p(n)}` simultaneously hold with
probability tending to `1` as `n → ∞`. -/
theorem dp_lowrank_complexWigner_subgaussian_highProb
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ} {c_re c_im c_diag : ℝ≥0}
    (hindep : ProbabilityTheory.iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      ProbabilityTheory.IdentDistrib (ξ ij) (ξ ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (η i) (η 0) P P)
    (hξ_re : ProbabilityTheory.HasSubgaussianMGF
      (fun ω ↦ (ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω).re) c_re P)
    (hξ_im : ProbabilityTheory.HasSubgaussianMGF
      (fun ω ↦ (ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω).im) c_im P)
    (hη_subG : ProbabilityTheory.HasSubgaussianMGF (η 0) c_diag P)
    (hξ_var : ∫ ω, ‖ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω‖ ^ 2 ∂P = 1)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ n : ℕ, (A n).PosSemidef)
    (p : ℕ → ℕ) (N₀ : ℕ)
    (hp_ge : ∀ n : ℕ, N₀ ≤ n → 1 ≤ p n)
    (hp_lt : ∀ n : ℕ, N₀ ≤ n → p n < n)
    (hgap : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * Real.sqrt n ≤ eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ∀ (hn : N₀ ≤ n),
      ‖(A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)‖ ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      frobNorm ((A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)) ≤
        19 * Real.sqrt ((p n : ℝ) * n) *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      |‖A n - (A n).truncatedSVD (p n)‖ -
          ‖A n - (A n + unnormWignerMatrix ξ η n ω).truncatedSVD (p n)‖| ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn))})
      Filter.atTop (nhds 1) :=
  dp_lowrank_complexWigner_of_tendsto P
    (tendsto_measureReal_l2_opNorm_wignerMatrix_le_of_hasSubgaussianMGF P hindep
      hξ_ident hη_ident hξ_re hξ_im hη_subG hξ_var (by norm_num : (0 : ℝ) < 1 / 400))
    A hA p N₀ hp_ge hp_lt hgap

/-- **Scaled Differential Privacy Gaussian Mechanism Utility:**
for symmetric sub-Gaussian Wigner noise scaled by sensitivity `σ_dp > 0` (`E_n = σ_dp · W_n`),
under `8.01 · σ_dp · √n ≤ δ_{p(n)}`, the spectral, Frobenius, and change-in-error utility bounds
scaled by `σ_dp` hold simultaneously with probability tending to `1` as `n → ∞`. -/
theorem dp_gaussian_mechanism_privacy_utility
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ_real : TauCeti.StrictUpper → Ω → ℝ} {η : ℕ → Ω → ℝ} {c₁ c₂ : ℝ≥0}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim ξ_real η) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      ProbabilityTheory.IdentDistrib (ξ_real ij) (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (η i) (η 0) P P)
    (hξ_subG : ProbabilityTheory.HasSubgaussianMGF (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) c₁ P)
    (hη_subG : ProbabilityTheory.HasSubgaussianMGF (η 0) c₂ P)
    (hξ_var : ∫ ω, ξ_real ⟨(0, 1), Nat.zero_lt_one⟩ ω ^ 2 ∂P = 1)
    {σ_dp : ℝ} (hσ : 0 < σ_dp)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n : ℕ, (A n).PosSemidef)
    (p : ℕ → ℕ) (N₀ : ℕ)
    (hp_ge : ∀ n : ℕ, N₀ ≤ n → 1 ≤ p n)
    (hp_lt : ∀ n : ℕ, N₀ ≤ n → p n < n)
    (hgap : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * σ_dp * Real.sqrt n ≤
        eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ∀ (hn : N₀ ≤ n),
      ‖(A n + σ_dp • unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)‖ ≤
        13 * σ_dp * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      frobNorm ((A n + σ_dp • unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)) ≤
        19 * σ_dp * Real.sqrt ((p n : ℝ) * n) *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      |‖A n - (A n).truncatedSVD (p n)‖ -
          ‖A n - (A n + σ_dp • unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n)‖| ≤
        13 * σ_dp * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn))})
      Filter.atTop (nhds 1) :=
  dp_lowrank_realWigner_of_tendsto P
    (tendsto_measureReal_l2_opNorm_realWigner_le_of_hasSubgaussianMGF P hindep
      hξ_ident hη_ident hξ_subG hη_subG hξ_var (by norm_num : (0 : ℝ) < 1 / 400))
    hσ A hA p N₀ hp_ge hp_lt hgap

/-- **Differential Privacy Low-Rank Utility (Sub-Gaussian Real Symmetric Wigner Noise):**
unscaled (`σ_dp = 1`) specialization of `dp_gaussian_mechanism_privacy_utility` for real
symmetric Wigner matrices with sub-Gaussian moment-generating functions. -/
theorem dp_lowrank_realWigner_subgaussian_highProb
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ_real : TauCeti.StrictUpper → Ω → ℝ} {η : ℕ → Ω → ℝ} {c₁ c₂ : ℝ≥0}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim ξ_real η) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      ProbabilityTheory.IdentDistrib (ξ_real ij) (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (η i) (η 0) P P)
    (hξ_subG : ProbabilityTheory.HasSubgaussianMGF (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) c₁ P)
    (hη_subG : ProbabilityTheory.HasSubgaussianMGF (η 0) c₂ P)
    (hξ_var : ∫ ω, ξ_real ⟨(0, 1), Nat.zero_lt_one⟩ ω ^ 2 ∂P = 1)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n : ℕ, (A n).PosSemidef)
    (p : ℕ → ℕ) (N₀ : ℕ)
    (hp_ge : ∀ n : ℕ, N₀ ≤ n → 1 ≤ p n)
    (hp_lt : ∀ n : ℕ, N₀ ≤ n → p n < n)
    (hgap : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * Real.sqrt n ≤ eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ∀ (hn : N₀ ≤ n),
      ‖(A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)‖ ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      frobNorm ((A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
          (A n).truncatedSVD (p n)) ≤
        19 * Real.sqrt ((p n : ℝ) * n) *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      |‖A n - (A n).truncatedSVD (p n)‖ -
          ‖A n - (A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n)‖| ≤
        13 * Real.sqrt n *
          (eigval (hA n).isHermitian ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos)
            (hp_lt n hn)⟩ /
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn))})
      Filter.atTop (nhds 1) := by
  have hgap1 : ∀ (n : ℕ) (hn : N₀ ≤ n),
      8.01 * (1 : ℝ) * Real.sqrt n ≤
        eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn) :=
    fun n hn ↦ by simpa only [mul_one] using hgap n hn
  simpa only [one_smul, mul_one] using dp_gaussian_mechanism_privacy_utility P hindep hξ_ident
    hη_ident hξ_subG hη_subG hξ_var zero_lt_one A hA p N₀ hp_ge hp_lt hgap1

end Corollary24DifferentialPrivacy

section GaussianDPWitness

private lemma hasSubgaussianMGF_id_standardGaussian :
    ProbabilityTheory.HasSubgaussianMGF id 1 (ProbabilityTheory.gaussianReal 0 1) where
  integrable_exp_mul t := ProbabilityTheory.integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp

private noncomputable def dpWitnessDiag (n : ℕ) (i : Fin n) : ℝ :=
  if i.val < 1 then 100 * Real.sqrt n else 1

private lemma dpWitnessDiag_antitone {n : ℕ} (hn : 1 ≤ n) : Antitone (dpWitnessDiag n) := by
  have hsqrt : 1 ≤ Real.sqrt n := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  intro i j hij
  dsimp [dpWitnessDiag]
  split_ifs with hj hi hi
  · exact le_rfl
  · exact (hi (Nat.lt_of_le_of_lt hij hj)).elim
  · linarith
  · exact le_rfl

/-- **Non-degenerate infinite-sequence DP Gaussian witness:**
the infinite product probability space of standard normal `N(0, 1)` entries indexed by
`TauCeti.StrictUpper ⊕ ℕ` together with `A_n = diag(100 √n, 1, ..., 1)` and `p_n = 1` jointly
satisfies mutual independence, identical distribution, `HasSubgaussianMGF · 1`, unit variance,
positive semidefiniteness, the spectral-gap lower bound `8.01 √n ≤ δ_1(A_n)` for all `n ≥ 2`,
and the `1 - o(1)` probability convergence of the high-probability DP low-rank utility bounds.
-/
theorem exists_dp_gaussian_wigner_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ_real : TauCeti.StrictUpper → Ω → ℝ) (η : ℕ → Ω → ℝ)
      (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (hA : ∀ n : ℕ, (A n).PosSemidef)
      (p : ℕ → ℕ) (hp_ge : ∀ n : ℕ, 2 ≤ n → 1 ≤ p n) (hp_lt : ∀ n : ℕ, 2 ≤ n → p n < n),
      ProbabilityTheory.iIndepFun (Sum.elim ξ_real η) P ∧
      (∀ ij : TauCeti.StrictUpper,
        ProbabilityTheory.IdentDistrib (ξ_real ij) (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) P P) ∧
      (∀ i : ℕ, ProbabilityTheory.IdentDistrib (η i) (η 0) P P) ∧
      ProbabilityTheory.HasSubgaussianMGF (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) 1 P ∧
      ProbabilityTheory.HasSubgaussianMGF (η 0) 1 P ∧
      (∫ ω, ξ_real ⟨(0, 1), Nat.zero_lt_one⟩ ω ^ 2 ∂P = 1) ∧
      (∀ (n : ℕ) (hn : 2 ≤ n),
        (A n).PosSemidef ∧ 1 ≤ p n ∧ p n < n ∧
          8.01 * Real.sqrt n ≤
            eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
      Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ∀ (hn : 2 ≤ n),
        ‖(A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
            (A n).truncatedSVD (p n)‖ ≤
          13 * Real.sqrt n *
            (eigval (hA n).isHermitian ⟨p n - 1,
              Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos) (hp_lt n hn)⟩ /
              eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
        frobNorm ((A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n) -
            (A n).truncatedSVD (p n)) ≤
          19 * Real.sqrt ((p n : ℝ) * n) *
            (eigval (hA n).isHermitian ⟨p n - 1,
              Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos) (hp_lt n hn)⟩ /
              eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn)) ∧
        |‖A n - (A n).truncatedSVD (p n)‖ -
            ‖A n - (A n + unnormRealWignerMatrix ξ_real η n ω).truncatedSVD (p n)‖| ≤
          13 * Real.sqrt n *
            (eigval (hA n).isHermitian ⟨p n - 1,
              Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos) (hp_lt n hn)⟩ /
              eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn))})
        Filter.atTop (nhds 1) := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let Ω := (TauCeti.StrictUpper ⊕ ℕ) → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : TauCeti.StrictUpper ⊕ ℕ ↦ γ)
  let ξ_real : TauCeti.StrictUpper → Ω → ℝ := fun ij ω ↦ ω (Sum.inl ij)
  let η : ℕ → Ω → ℝ := fun i ω ↦ ω (Sum.inr i)
  let ij₀ : TauCeti.StrictUpper := ⟨(0, 1), Nat.zero_lt_one⟩
  let A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ := fun n ↦ Matrix.diagonal (dpWitnessDiag n)
  let p : ℕ → ℕ := fun _ ↦ 1
  have hA : ∀ n : ℕ, (A n).PosSemidef := fun n ↦ by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    dsimp [dpWitnessDiag]
    split_ifs <;> positivity
  have hp_ge : ∀ n : ℕ, 2 ≤ n → 1 ≤ p n := fun _ _ ↦ le_rfl
  have hp_lt : ∀ n : ℕ, 2 ≤ n → p n < n := fun n hn ↦ by dsimp [p]; omega
  have heval_ident : ∀ k₁ k₂ : TauCeti.StrictUpper ⊕ ℕ,
      ProbabilityTheory.IdentDistrib (fun ω : Ω ↦ ω k₁) (fun ω : Ω ↦ ω k₂) P P := fun k₁ k₂ ↦
    { aemeasurable_fst := (measurable_pi_apply k₁).aemeasurable
      aemeasurable_snd := (measurable_pi_apply k₂).aemeasurable
      map_eq := by
        rw [Measure.infinitePi_map_eval (fun _ : TauCeti.StrictUpper ⊕ ℕ ↦ γ),
          Measure.infinitePi_map_eval (fun _ : TauCeti.StrictUpper ⊕ ℕ ↦ γ)] }
  have hindep : ProbabilityTheory.iIndepFun (Sum.elim ξ_real η) P := by
    have hpi := ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : TauCeti.StrictUpper ⊕ ℕ ↦ γ) (X := fun _ (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)
    convert hpi with k ω
    rcases k with ij | i <;> rfl
  have hξ_ident : ∀ ij : TauCeti.StrictUpper,
      ProbabilityTheory.IdentDistrib (ξ_real ij) (ξ_real ij₀) P P :=
    fun ij ↦ heval_ident (Sum.inl ij) (Sum.inl ij₀)
  have hη_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (η i) (η 0) P P :=
    fun i ↦ heval_ident (Sum.inr i) (Sum.inr 0)
  have hmap_inl : P.map (ξ_real ij₀) = γ :=
    Measure.infinitePi_map_eval (fun _ : TauCeti.StrictUpper ⊕ ℕ ↦ γ) (Sum.inl ij₀)
  have hmap_inr : P.map (η 0) = γ :=
    Measure.infinitePi_map_eval (fun _ : TauCeti.StrictUpper ⊕ ℕ ↦ γ) (Sum.inr 0)
  have hξ_subG : ProbabilityTheory.HasSubgaussianMGF (ξ_real ij₀) 1 P := by
    have hmapG : ProbabilityTheory.HasSubgaussianMGF id 1 (P.map (ξ_real ij₀)) := by
      rw [hmap_inl]
      exact hasSubgaussianMGF_id_standardGaussian
    exact hmapG.of_map (Y := ξ_real ij₀) (measurable_pi_apply (Sum.inl ij₀)).aemeasurable
  have hη_subG : ProbabilityTheory.HasSubgaussianMGF (η 0) 1 P := by
    have hmapG : ProbabilityTheory.HasSubgaussianMGF id 1 (P.map (η 0)) := by
      rw [hmap_inr]
      exact hasSubgaussianMGF_id_standardGaussian
    exact hmapG.of_map (Y := η 0) (measurable_pi_apply (Sum.inr 0)).aemeasurable
  have hξ_var : ∫ ω, ξ_real ij₀ ω ^ 2 ∂P = 1 := by
    have heq := integral_map (μ := P) (measurable_pi_apply (Sum.inl ij₀)).aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hmap_inl] at heq
    have hmom : ∫ x : ℝ, x ^ 2 ∂γ = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    exact heq.symm.trans hmom
  have hgap : ∀ (n : ℕ) (hn : 2 ≤ n),
      8.01 * Real.sqrt n ≤ eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn) := by
    intro n hn
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hA_vec : ∀ i : Fin n, (A n).toEuclideanLin (b i) = (dpWitnessDiag n i : ℝ) • b i :=
      fun i ↦ by
        ext k
        simp [A, b, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, eq_comm]
    have heig : ∀ i : Fin n, eigval (hA n).isHermitian i = dpWitnessDiag n i :=
      eigval_eq_of_eigenbasis (hA n).isHermitian b (dpWitnessDiag_antitone (by omega)) hA_vec
    have hδ_val : eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn) =
        100 * Real.sqrt n - 1 := by
      rw [eigengap_def,
        heig ⟨p n - 1, Nat.lt_trans (Nat.sub_lt (hp_ge n hn) Nat.one_pos) (hp_lt n hn)⟩,
        heig ⟨p n, hp_lt n hn⟩]
      simp [p, dpWitnessDiag]
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hsqrt1 : 1 ≤ Real.sqrt n := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1n
    rw [hδ_val]
    linarith
  have hprob_gap : ∀ (n : ℕ) (hn : 2 ≤ n),
      (A n).PosSemidef ∧ 1 ≤ p n ∧ p n < n ∧
        8.01 * Real.sqrt n ≤
          eigengap (hA n).isHermitian (p n) (hp_ge n hn) (hp_lt n hn) :=
    fun n hn ↦ ⟨hA n, hp_ge n hn, hp_lt n hn, hgap n hn⟩
  have htend := dp_lowrank_realWigner_subgaussian_highProb P hindep hξ_ident hη_ident hξ_subG
    hη_subG hξ_var A hA p 2 hp_ge hp_lt hgap
  exact ⟨Ω, inferInstance, P, inferInstance, ξ_real, η, A, hA, p, hp_ge, hp_lt, hindep,
    hξ_ident, hη_ident, hξ_subG, hη_subG, hξ_var, hprob_gap, htend⟩

end GaussianDPWitness

end Papers.arxiv_2510_25670
