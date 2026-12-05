module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Antoine Tonnoir,
   Pierre-Henri Tournier, "Modal analysis of a domain decomposition method for Maxwell's
   equations in a waveguide", arXiv:2502.15548 (v3), https://arxiv.org/abs/2502.15548v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2502_15548.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev

import TauCeti.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limiting Spectrum, Weak Scalability, and Nilpotency of the Schwarz Iteration Matrix

Spectral radius upper bound, exact Chebyshev-II eigenvector family, maximum-modulus root
existence near $\pi$, limiting spectrum as $N \to \infty$, and nilpotency at $a = 0$ for
`schwarzIterMatrix N a b` (`arXiv:2502.15548v3`, Sections 3.2.3–3.2.4).

## Main declarations

- Matrix action and spectral bound: `schwarzIterMatrix_mulVec_apply`,
  `schwarzIterMatrix_mulVec_zero_fst`, `schwarzIterMatrix_mulVec_succ_fst`,
  `schwarzIterMatrix_mulVec_last_snd`, `schwarzIterMatrix_mulVec_lt_snd`,
  `norm_le_max_add_sub_of_mem_spectrum`, `spectralRadius_schwarzIterMatrix_le`.
- Chebyshev-II eigenvectors: `chebyshev_U_convolution`, `exists_eigenvector_of_chebyshev_U_eq`,
  `mem_spectrum_of_chebyshev_U_eq`.
- Limiting spectrum, weak scalability, and nilpotency:
  `tendsto_spectralRadius_schwarzIterMatrix`, `tendsto_spectralRadius_schwarzIterMatrix_toReal`,
  `spectralRadius_schwarzIterMatrix_lt_one_of_max_lt_one`, `schwarzIterMatrix_zero_pow`,
  `spectralRadius_schwarzIterMatrix_zero`, `nonvacuity_limitingSpectrum_witness`.

## Source correspondence

Corresponds to `paper_SciComp.tex` (`arXiv:2502.15548v3`),
Sections 3.2.3–3.2.4:
- `\label{thm:spectre-limit}`: `tendsto_spectralRadius_schwarzIterMatrix`,
  `tendsto_spectralRadius_schwarzIterMatrix_toReal`,
  `spectralRadius_schwarzIterMatrix_lt_one_of_max_lt_one`.
- `\label{prop:nilpotent}` (matrix nilpotency): `schwarzIterMatrix_zero_pow`,
  `spectralRadius_schwarzIterMatrix_zero`.

## Statement notes

None for the matrix-level limiting spectrum and nilpotency results formalized here; see
`Papers/arxiv_2502_15548/README.md` (`## Formalization Notes`) for parameter-identification
notes upstream.
-/

public section

namespace Papers.arxiv_2502_15548

open scoped Matrix

/-! ### 1. Matrix-Vector Action and Universal Spectral Radius Upper Bound -/

section SpectralUpperBound

private lemma schwarzIterMatrix_entry_fst_eq_zero {N : ℕ} {a b : ℂ} {k j : Fin N}
    (hkj : (j : ℕ) + 1 ≠ (k : ℕ)) (c : Fin 2) :
    schwarzIterMatrix N a b (k, 0) (j, c) = 0 := by
  rw [schwarzIterMatrix_apply]; simp [hkj, blockKPlus_apply]

private lemma schwarzIterMatrix_entry_snd_eq_zero {N : ℕ} {a b : ℂ} {k j : Fin N}
    (hkj : (k : ℕ) + 1 ≠ (j : ℕ)) (c : Fin 2) :
    schwarzIterMatrix N a b (k, 1) (j, c) = 0 := by
  rw [schwarzIterMatrix_apply]; simp [hkj, blockKMinus_apply]

/-- Componentwise action of `schwarzIterMatrix N a b` on a block vector
`v : Fin N × Fin 2 → ℂ`. -/
theorem schwarzIterMatrix_mulVec_apply {N : ℕ} (a b : ℂ) (v : Fin N × Fin 2 → ℂ)
    (k : Fin N) (i : Fin 2) :
    (schwarzIterMatrix N a b *ᵥ v) (k, i) =
      match i with
      | 0 =>
        if 0 < (k : ℕ) then
          b * v (⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) k.isLt⟩, 0) +
            a * v (⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) k.isLt⟩, 1)
        else 0
      | 1 =>
        if hk : (k : ℕ) + 1 < N then
          a * v (⟨(k : ℕ) + 1, hk⟩, 0) + b * v (⟨(k : ℕ) + 1, hk⟩, 1)
        else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    split_ifs with hk
    · let j₀ : Fin N := ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) k.isLt⟩
      rw [Finset.sum_eq_single j₀]
      · rw [Fin.sum_univ_two, schwarzIterMatrix_apply, schwarzIterMatrix_apply]
        have hne : ¬((k : ℕ) + 1 = (j₀ : ℕ)) := by simp [j₀]; omega
        have heq : (j₀ : ℕ) + 1 = (k : ℕ) := by simp [j₀]; omega
        simp [hne, heq, blockKMinus_apply]; ring
      · intro j _ hj
        have hj' : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hj (Fin.ext (by simp [j₀]; omega))
        simp only [Fin.sum_univ_two, schwarzIterMatrix_entry_fst_eq_zero hj', zero_mul, add_zero]
      · exact fun hm ↦ absurd (Finset.mem_univ j₀) hm
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj' : (j : ℕ) + 1 ≠ (k : ℕ) := by omega
      simp only [Fin.sum_univ_two, schwarzIterMatrix_entry_fst_eq_zero hj', zero_mul, add_zero]
  · simp only [Fin.mk_one, Fin.isValue]
    split_ifs with hk
    · let j₀ : Fin N := ⟨(k : ℕ) + 1, hk⟩
      rw [Finset.sum_eq_single j₀]
      · rw [Fin.sum_univ_two, schwarzIterMatrix_apply, schwarzIterMatrix_apply]
        have heq : (k : ℕ) + 1 = (j₀ : ℕ) := by simp [j₀]
        simp [heq, blockKPlus_apply]
      · intro j _ hj
        have hk' : (k : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext (by simp [j₀]; omega))
        simp only [Fin.sum_univ_two, schwarzIterMatrix_entry_snd_eq_zero hk', zero_mul, add_zero]
      · exact fun hm ↦ absurd (Finset.mem_univ j₀) hm
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hk' : (k : ℕ) + 1 ≠ (j : ℕ) := by omega
      simp only [Fin.sum_univ_two, schwarzIterMatrix_entry_snd_eq_zero hk', zero_mul, add_zero]

/-- Boundary zeroing at the top-left component `(0, 0)` of `schwarzIterMatrix N a b *ᵥ v`. -/
theorem schwarzIterMatrix_mulVec_zero_fst {N : ℕ} (hN : 1 ≤ N) (a b : ℂ)
    (v : Fin N × Fin 2 → ℂ) :
    (schwarzIterMatrix N a b *ᵥ v) (⟨0, hN⟩, 0) = 0 := by
  simp [schwarzIterMatrix_mulVec_apply]

/-- Interior first-component update at `(k + 1, 0)` for `schwarzIterMatrix N a b *ᵥ v`. -/
theorem schwarzIterMatrix_mulVec_succ_fst {N : ℕ} (a b : ℂ) (v : Fin N × Fin 2 → ℂ)
    {k : ℕ} (hk : k + 1 < N) :
    (schwarzIterMatrix N a b *ᵥ v) (⟨k + 1, hk⟩, 0) =
      b * v (⟨k, Nat.lt_of_succ_lt hk⟩, 0) + a * v (⟨k, Nat.lt_of_succ_lt hk⟩, 1) := by
  simp [schwarzIterMatrix_mulVec_apply]

/-- Boundary zeroing at the bottom-right component `(N - 1, 1)` of
`schwarzIterMatrix N a b *ᵥ v`. -/
theorem schwarzIterMatrix_mulVec_last_snd {N : ℕ} (hN : 1 ≤ N) (a b : ℂ)
    (v : Fin N × Fin 2 → ℂ) :
    (schwarzIterMatrix N a b *ᵥ v) (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, 1) = 0 := by
  rw [schwarzIterMatrix_mulVec_apply]
  have hnot : ¬((N - 1 : ℕ) + 1 < N) := by omega
  simp [hnot]

/-- Interior second-component update at `(k, 1)` for `schwarzIterMatrix N a b *ᵥ v` when
`k + 1 < N`. -/
theorem schwarzIterMatrix_mulVec_lt_snd {N : ℕ} (a b : ℂ) (v : Fin N × Fin 2 → ℂ)
    {k : ℕ} (hk : k + 1 < N) :
    (schwarzIterMatrix N a b *ᵥ v) (⟨k, Nat.lt_of_succ_lt hk⟩, 1) =
      a * v (⟨k + 1, hk⟩, 0) + b * v (⟨k + 1, hk⟩, 1) := by
  simp [schwarzIterMatrix_mulVec_apply, hk]

private lemma parallelogram_weighted_norm_sq (a b x y : ℂ) :
    ‖a * x + b * y‖ ^ 2 + ‖b * x + a * y‖ ^ 2 =
      (1 / 2 : ℝ) * (‖a + b‖ ^ 2 * ‖x + y‖ ^ 2 + ‖a - b‖ ^ 2 * ‖x - y‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma parallelogram_weighted_norm_sq_le (a b x y : ℂ) :
    ‖a * x + b * y‖ ^ 2 + ‖b * x + a * y‖ ^ 2 ≤
      max ‖a + b‖ ‖a - b‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let M : ℝ := max ‖a + b‖ ‖a - b‖
  have hM1 : ‖a + b‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hM2 : ‖a - b‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hpara : (1 / 2 : ℝ) * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  calc
    ‖a * x + b * y‖ ^ 2 + ‖b * x + a * y‖ ^ 2
        = (1 / 2 : ℝ) * (‖a + b‖ ^ 2 * ‖x + y‖ ^ 2 + ‖a - b‖ ^ 2 * ‖x - y‖ ^ 2) :=
      parallelogram_weighted_norm_sq a b x y
    _ ≤ (1 / 2 : ℝ) * (M ^ 2 * ‖x + y‖ ^ 2 + M ^ 2 * ‖x - y‖ ^ 2) := by gcongr
    _ = M ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by rw [← mul_add, mul_left_comm, hpara]

private lemma norm_sq_le_max_add_sub_sq (a b : ℂ) :
    ‖a‖ ^ 2 ≤ max ‖a + b‖ ‖a - b‖ ^ 2 := by
  have h2a : (2 : ℝ) * ‖a‖ ≤ 2 * max ‖a + b‖ ‖a - b‖ := by
    calc
      (2 : ℝ) * ‖a‖ = ‖(2 : ℂ) * a‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ = ‖(a + b) + (a - b)‖ := by ring_nf
      _ ≤ ‖a + b‖ + ‖a - b‖ := norm_add_le _ _
      _ ≤ 2 * max ‖a + b‖ ‖a - b‖ := by
        linarith [le_max_left ‖a + b‖ ‖a - b‖, le_max_right ‖a + b‖ ‖a - b‖]
  exact pow_le_pow_left₀ (norm_nonneg a) (by linarith) 2

private lemma sum_norm_sq_schwarzIterMatrix_mulVec (K : ℕ) (a b : ℂ)
    (v : Fin (K + 2) × Fin 2 → ℂ) :
    ∑ p : Fin (K + 2) × Fin 2, ‖(schwarzIterMatrix (K + 2) a b *ᵥ v) p‖ ^ 2 =
      ‖b * v (0, 0) + a * v (0, 1)‖ ^ 2 +
        (∑ k : Fin K,
          (‖b * v (k.succ.castSucc, 0) + a * v (k.succ.castSucc, 1)‖ ^ 2 +
            ‖a * v (k.castSucc.succ, 0) + b * v (k.castSucc.succ, 1)‖ ^ 2)) +
        ‖a * v (Fin.last (K + 1), 0) + b * v (Fin.last (K + 1), 1)‖ ^ 2 := by
  let I := schwarzIterMatrix (K + 2) a b
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_two]; rw [Finset.sum_add_distrib]
  have hfst :
      ∑ k : Fin (K + 2), ‖(I *ᵥ v) (k, 0)‖ ^ 2 =
        ‖b * v (0, 0) + a * v (0, 1)‖ ^ 2 +
          ∑ k : Fin K, ‖b * v (k.succ.castSucc, 0) + a * v (k.succ.castSucc, 1)‖ ^ 2 := by
    rw [Fin.sum_univ_succ]
    have hz0 : (I *ᵥ v) (0, 0) = 0 := schwarzIterMatrix_mulVec_zero_fst (by omega) a b v
    rw [hz0, norm_zero, zero_pow two_ne_zero, zero_add, Fin.sum_univ_succ]
    have h1 : (I *ᵥ v) ((0 : Fin (K + 1)).succ, 0) = b * v (0, 0) + a * v (0, 1) := by
      simpa using schwarzIterMatrix_mulVec_succ_fst a b v (k := 0) (by omega)
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := schwarzIterMatrix_mulVec_succ_fst a b v (k := k.1 + 1) (by omega)
    rw [show (⟨k.1 + 1 + 1, by omega⟩ : Fin (K + 2)) = k.succ.succ from Fin.ext (by simp),
      show (⟨k.1 + 1, by omega⟩ : Fin (K + 2)) = k.succ.castSucc from Fin.ext (by simp)] at hk
    rw [hk]
  have hsnd :
      ∑ k : Fin (K + 2), ‖(I *ᵥ v) (k, 1)‖ ^ 2 =
        (∑ k : Fin K, ‖a * v (k.castSucc.succ, 0) + b * v (k.castSucc.succ, 1)‖ ^ 2) +
          ‖a * v (Fin.last (K + 1), 0) + b * v (Fin.last (K + 1), 1)‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hz1 : (I *ᵥ v) (Fin.last (K + 1), 1) = 0 := by
      simpa [Fin.last] using schwarzIterMatrix_mulVec_last_snd (by omega) a b v
    rw [hz1, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]
    have hlast :
        (I *ᵥ v) ((Fin.last K).castSucc, 1) =
          a * v (Fin.last (K + 1), 0) + b * v (Fin.last (K + 1), 1) := by
      have hk := schwarzIterMatrix_mulVec_lt_snd a b v (k := K) (by omega)
      rwa [show (⟨K, by omega⟩ : Fin (K + 2)) = (Fin.last K).castSucc from
          Fin.ext (by simp [Fin.last]),
        show (⟨K + 1, by omega⟩ : Fin (K + 2)) = Fin.last (K + 1) from
          Fin.ext (by simp [Fin.last])] at hk
    rw [hlast]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := schwarzIterMatrix_mulVec_lt_snd a b v (k := k.1) (by omega)
    rw [show (⟨k.1, by omega⟩ : Fin (K + 2)) = k.castSucc.castSucc from Fin.ext (by simp),
      show (⟨k.1 + 1, by omega⟩ : Fin (K + 2)) = k.castSucc.succ from Fin.ext (by simp)] at hk
    rw [hk]
  rw [hfst, hsnd, Finset.sum_add_distrib]
  ring

/-- Every eigenvalue `μ` in the complex spectrum of `schwarzIterMatrix N a b` satisfies
`‖μ‖ ≤ max ‖a + b‖ ‖a - b‖`. -/
theorem norm_le_max_add_sub_of_mem_spectrum (N : ℕ) (a b μ : ℂ)
    (hμ : μ ∈ spectrum ℂ (schwarzIterMatrix N a b)) :
    ‖μ‖ ≤ max ‖a + b‖ ‖a - b‖ := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp [le_max_iff]
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  have hN0 : N ≠ 0 := by rintro rfl; exact hv_ne (funext fun p ↦ p.1.elim0)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hv00 : v (⟨0, Nat.succ_pos M⟩, 0) = 0 := by
    have h0 := congr_fun hv_eq (⟨0, Nat.succ_pos M⟩, 0)
    rw [schwarzIterMatrix_mulVec_zero_fst, Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hμ0
  have hvlast1 : v (⟨M, Nat.lt_succ_self M⟩, 1) = 0 := by
    have h1 := congr_fun hv_eq (⟨M, Nat.lt_succ_self M⟩, 1)
    have hlast := schwarzIterMatrix_mulVec_last_snd (Nat.succ_pos M) a b v
    simp only [Nat.succ_sub_one] at hlast
    rw [hlast, Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hμ0
  cases M with
  | zero =>
    exfalso; apply hv_ne; ext ⟨k, c⟩
    have hk : k = 0 := Fin.ext (by omega)
    subst hk; fin_cases c <;> assumption
  | succ K =>
    let Mmax : ℝ := max ‖a + b‖ ‖a - b‖
    let S : ℝ := ∑ p : Fin (K + 2) × Fin 2, ‖v p‖ ^ 2
    have hS_pos : 0 < S := by
      have hex : ∃ p : Fin (K + 2) × Fin 2, v p ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (funext h)
      obtain ⟨p₀, hp₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp₀))
        (Finset.single_le_sum (fun p _ ↦ sq_nonneg ‖v p‖) (Finset.mem_univ p₀))
    have hLHS : ‖μ‖ ^ 2 * S = ∑ p : Fin (K + 2) × Fin 2,
        ‖(schwarzIterMatrix (K + 2) a b *ᵥ v) p‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← mul_pow, ← norm_mul, ← smul_eq_mul, ← Pi.smul_apply, ← hv_eq]
    have hbd0 :
        ‖b * v (0, 0) + a * v (0, 1)‖ ^ 2 ≤ Mmax ^ 2 * (‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2) := by
      have hv00' : v (0, 0) = 0 := hv00
      rw [hv00', mul_zero, zero_add, norm_mul, mul_pow, norm_zero, zero_pow two_ne_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (norm_sq_le_max_add_sub_sq a b) (sq_nonneg _)
    have hbd_last :
        ‖a * v (Fin.last (K + 1), 0) + b * v (Fin.last (K + 1), 1)‖ ^ 2 ≤
          Mmax ^ 2 * (‖v (Fin.last (K + 1), 0)‖ ^ 2 + ‖v (Fin.last (K + 1), 1)‖ ^ 2) := by
      have hvlast1' : v (Fin.last (K + 1), 1) = 0 := hvlast1
      rw [hvlast1', mul_zero, add_zero, norm_mul, mul_pow, norm_zero, zero_pow two_ne_zero,
        add_zero]
      exact mul_le_mul_of_nonneg_right (norm_sq_le_max_add_sub_sq a b) (sq_nonneg _)
    have hbd_mid :
        (∑ k : Fin K,
          (‖b * v (k.succ.castSucc, 0) + a * v (k.succ.castSucc, 1)‖ ^ 2 +
            ‖a * v (k.castSucc.succ, 0) + b * v (k.castSucc.succ, 1)‖ ^ 2)) ≤
          ∑ k : Fin K,
            Mmax ^ 2 * (‖v (k.succ.castSucc, 0)‖ ^ 2 + ‖v (k.succ.castSucc, 1)‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show k.castSucc.succ = k.succ.castSucc from Fin.ext (by simp),
        add_comm (‖b * _ + a * _‖ ^ 2)]
      exact parallelogram_weighted_norm_sq_le a b
        (v (k.succ.castSucc, 0)) (v (k.succ.castSucc, 1))
    have hS_split :
        Mmax ^ 2 * S =
          Mmax ^ 2 * (‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2) +
            (∑ k : Fin K,
              Mmax ^ 2 * (‖v (k.succ.castSucc, 0)‖ ^ 2 + ‖v (k.succ.castSucc, 1)‖ ^ 2)) +
            Mmax ^ 2 * (‖v (Fin.last (K + 1), 0)‖ ^ 2 + ‖v (Fin.last (K + 1), 1)‖ ^ 2) := by
      dsimp [S]; rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_two]
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [mul_add, Finset.mul_sum, show (Fin.last K).succ = Fin.last (K + 1) from
        Fin.ext (by simp)]
      ring
    have hsq : ‖μ‖ ^ 2 * S ≤ Mmax ^ 2 * S := by
      rw [hLHS, sum_norm_sq_schwarzIterMatrix_mulVec, hS_split]
      exact add_le_add (add_le_add hbd0 hbd_mid) hbd_last
    have hsq' : ‖μ‖ ^ 2 ≤ Mmax ^ 2 := le_of_mul_le_mul_right hsq hS_pos
    exact (sq_le_sq₀ (norm_nonneg μ) (le_trans (norm_nonneg _) (le_max_left _ _))).mp hsq'

/-- Universal upper bound on the spectral radius of `schwarzIterMatrix N a b` for all `N : ℕ`
and `a, b : ℂ`. -/
theorem spectralRadius_schwarzIterMatrix_le (N : ℕ) (a b : ℂ) :
    spectralRadius ℂ (schwarzIterMatrix N a b) ≤ ENNReal.ofReal (max ‖a + b‖ ‖a - b‖) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_max_add_sub_of_mem_spectrum N a b μ hμ)

end SpectralUpperBound

/-! ### 2. Chebyshev-II Convolution Identity and Exact Eigenvector Family -/

section ChebyshevEigenvectors

open Polynomial.Chebyshev

/-- Convolution identity for Chebyshev polynomials of the second kind over any commutative ring:
$U_{n+1} U_{m-1} + U_{n-m} = U_n U_m$ for all $n, m \in \mathbb{Z}$. -/
theorem chebyshev_U_convolution (R : Type*) [CommRing R] (n m : ℤ) :
    U R (n + 1) * U R (m - 1) + U R (n - m) = U R n * U R m := by
  induction m using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => rw [sub_self, U_zero, mul_one, U_one, U_add_one R n]; ring
  | add_two m ih1 ih2 =>
    have ih1' : U R (n + 1) * U R m + U R (n - (m + 1)) = U R n * U R (m + 1) := by
      simpa [show (m : ℤ) + 1 - 1 = m by ring] using ih1
    have h1 := U_add_two R m
    have h2 := U_add_one R m
    have h3 := U_sub_two R (n - m)
    rw [show n - m - 1 = n - (m + 1) by ring, show n - m - 2 = n - (m + 2) by ring] at h3
    rw [show (m : ℤ) + 2 - 1 = m + 1 by ring]
    linear_combination 2 * Polynomial.X * ih1' - ih2 + U R (n + 1) * h2 + h3 - U R n * h1
  | neg_add_one m ih1 ih2 =>
    have ih2' : U R (n + 1) * U R (-m) + U R (n - (-m + 1)) = U R n * U R (-m + 1) := by
      simpa [show -(m : ℤ) + 1 - 1 = -m by ring] using ih2
    have h1 := U_sub_one R (-m)
    have h2 : U R (-m - 2) = 2 * Polynomial.X * U R (-m - 1) - U R (-m) := by
      have h := U_sub_one R (-m - 1)
      rwa [show (-(m : ℤ) - 1 - 1 : ℤ) = -m - 2 by ring,
        show (-(m : ℤ) - 1 + 1 : ℤ) = -m by ring] at h
    have h3 := U_add_one R (n + m)
    rw [show n - (-m) = n + m by ring] at ih1
    rw [show n + m + 1 = n - (-m - 1) by ring, show n + m - 1 = n - (-m + 1) by ring] at h3
    rw [show -(m : ℤ) - 1 - 1 = -m - 2 by ring]
    linear_combination 2 * Polynomial.X * ih1 - ih2' + U R (n + 1) * h2 + h3 - U R n * h1

/-- Exact eigenvector construction for `schwarzIterMatrix N a b` from a Chebyshev-II parameter `z`
satisfying $U_{N-1}(z) = \sigma b / a$ with $\sigma^2 = 1$ and $a \neq 0$, yielding eigenvalue
$\mu = \sigma a U_{N-2}(z)$. -/
theorem exists_eigenvector_of_chebyshev_U_eq {N : ℕ} (hN : 2 ≤ N) {a b σ z : ℂ}
    (ha : a ≠ 0) (hσ : σ ^ 2 = 1)
    (hz : (U ℂ ((N : ℤ) - 1)).eval z = σ * b / a) :
    ∃ v : Fin N × Fin 2 → ℂ, v ≠ 0 ∧
      schwarzIterMatrix N a b *ᵥ v = (σ * a * (U ℂ ((N : ℤ) - 2)).eval z) • v := by
  let v : Fin N × Fin 2 → ℂ := fun p ↦
    match p.2 with
    | 0 => σ * (U ℂ ((p.1 : ℤ) - 1)).eval z
    | 1 => (U ℂ ((N : ℤ) - 2 - (p.1 : ℤ))).eval z
  have haU : a * (U ℂ ((N : ℤ) - 1)).eval z = σ * b := by rw [hz]; field_simp
  have hσaU : σ * a * (U ℂ ((N : ℤ) - 1)).eval z = b := by
    calc
      σ * a * (U ℂ ((N : ℤ) - 1)).eval z = σ * (a * (U ℂ ((N : ℤ) - 1)).eval z) := by ring
      _ = σ ^ 2 * b := by rw [haU]; ring
      _ = b := by rw [hσ, one_mul]
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have h1 : v (⟨1, by omega⟩, 0) = 0 := congr_fun hv0 (⟨1, by omega⟩, 0)
    have hσ0 : σ ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
    simp only [v, Nat.cast_one, sub_self, U_zero, Polynomial.eval_one, mul_one] at h1
    exact hσ0 h1
  · ext ⟨k, c⟩
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      by_cases hk0 : (k : ℕ) = 0
      · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, schwarzIterMatrix_mulVec_zero_fst]
        simp [v]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hmN : m + 1 < N := by omega
        rw [show k = ⟨m + 1, hmN⟩ from Fin.ext hm, schwarzIterMatrix_mulVec_succ_fst]
        have hconv := congr_arg (Polynomial.eval z)
          (chebyshev_U_convolution ℂ ((N : ℤ) - 2) (m : ℤ))
        simp only [Polynomial.eval_add, Polynomial.eval_mul] at hconv
        rw [show (N : ℤ) - 2 + 1 = (N : ℤ) - 1 by ring] at hconv
        have hmul := congr_arg (a * ·) hconv
        simp only [v, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        linear_combination hmul - (U ℂ ((m : ℤ) - 1)).eval z * haU -
          (a * (U ℂ ((N : ℤ) - 2)).eval z * (U ℂ (m : ℤ)).eval z) * hσ
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      by_cases hkN : (k : ℕ) + 1 = N
      · rw [show k = ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ from Fin.ext (by simp; omega),
          schwarzIterMatrix_mulVec_last_snd (by omega)]
        simp [v, show (N : ℤ) - 2 - ((N - 1 : ℕ) : ℤ) = -1 by omega]
      · have hklt : (k : ℕ) + 1 < N := by omega
        have hkf : (⟨(k : ℕ), Nat.lt_of_succ_lt hklt⟩ : Fin N) = k := Fin.ext rfl
        conv_lhs => rw [← hkf, schwarzIterMatrix_mulVec_lt_snd a b v hklt]
        have hconv := congr_arg (Polynomial.eval z)
          (chebyshev_U_convolution ℂ ((N : ℤ) - 2) ((N : ℤ) - 2 - (k : ℤ)))
        simp only [Polynomial.eval_add, Polynomial.eval_mul] at hconv
        rw [show (N : ℤ) - 2 + 1 = (N : ℤ) - 1 by ring,
          show (N : ℤ) - 2 - (k : ℤ) - 1 = (N : ℤ) - 2 - ((k : ℤ) + 1) by ring,
          show (N : ℤ) - 2 - ((N : ℤ) - 2 - (k : ℤ)) = (k : ℤ) by ring] at hconv
        have hmul := congr_arg ((σ * a) * ·) hconv
        simp only [v, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        linear_combination hmul - (U ℂ ((N : ℤ) - 2 - ((k : ℤ) + 1))).eval z * hσaU

/-- Membership in the spectrum of `schwarzIterMatrix N a b` for the Chebyshev-II eigenvalue
$\sigma a U_{N-2}(z)$ whenever $U_{N-1}(z) = \sigma b / a$. -/
theorem mem_spectrum_of_chebyshev_U_eq {N : ℕ} (hN : 2 ≤ N) {a b σ z : ℂ}
    (ha : a ≠ 0) (hσ : σ ^ 2 = 1)
    (hz : (U ℂ ((N : ℤ) - 1)).eval z = σ * b / a) :
    σ * a * (U ℂ ((N : ℤ) - 2)).eval z ∈ spectrum ℂ (schwarzIterMatrix N a b) := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  exact exists_eigenvector_of_chebyshev_U_eq hN ha hσ hz

end ChebyshevEigenvectors

/-! ### 3. Maximum-Modulus Root Existence and Eigenvalue Asymptotics -/

section RootExistenceAndAsymptotics

open Polynomial.Chebyshev

private noncomputable def chebyshevCosRatio (N : ℕ) (α : ℂ) : ℂ :=
  (U ℂ ((N : ℤ) - 1)).eval (Complex.cos (α / (N : ℂ)))

private lemma sin_div_nat_ne_zero_of_mem_closedBall {N : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hε : ε < Real.pi / 2) {α : ℂ} (hα : α ∈ Metric.closedBall (Real.pi : ℂ) ε) :
    Complex.sin (α / (N : ℂ)) ≠ 0 := by
  have hdist : ‖α - (Real.pi : ℂ)‖ ≤ ε := by
    simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hα
  have hre_sub : |α.re - Real.pi| ≤ ε := by
    have := Complex.abs_re_le_norm (α - (Real.pi : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    exact this.trans hdist
  have hre_pos : 0 < α.re := by linarith [Real.pi_pos, (abs_le.mp hre_sub).1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hre_div_pos : 0 < (α / (N : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]; exact div_pos hre_pos hN_pos
  have hnorm_le : ‖α‖ ≤ Real.pi + ε := by
    calc
      ‖α‖ = ‖(Real.pi : ℂ) + (α - (Real.pi : ℂ))‖ := by ring_nf
      _ ≤ ‖(Real.pi : ℂ)‖ + ‖α - (Real.pi : ℂ)‖ := norm_add_le _ _
      _ ≤ Real.pi + ε := by rw [Complex.norm_of_nonneg Real.pi_pos.le]; linarith
  have hπε : 0 ≤ Real.pi + ε := by linarith [Real.pi_pos, (norm_nonneg _).trans hdist]
  have hnorm_div_lt : ‖α / (N : ℂ)‖ < Real.pi := by
    rw [norm_div, Complex.norm_natCast]
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc
      ‖α‖ / (N : ℝ) ≤ (Real.pi + ε) / (N : ℝ) := div_le_div_of_nonneg_right hnorm_le hN_pos.le
      _ ≤ (Real.pi + ε) / 2 := div_le_div_of_nonneg_left hπε (by norm_num) h2N
      _ < Real.pi := by linarith [Real.pi_pos]
  intro hsin
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hkre : (α / (N : ℂ)).re = (k : ℝ) * Real.pi := by
    simpa using congr_arg Complex.re hk
  have hkpos : 0 < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℤ) ≤ k := by
      by_contra h; push Not at h
      have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
      linarith
    exact_mod_cast this
  have hre_ge : Real.pi ≤ (α / (N : ℂ)).re := by nlinarith [Real.pi_pos]
  linarith [Complex.re_le_norm (α / (N : ℂ))]

private lemma chebyshevCosRatio_mul_sin {N : ℕ} (hN : 1 ≤ N) (α : ℂ) :
    chebyshevCosRatio N α * Complex.sin (α / (N : ℂ)) = Complex.sin α := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU := U_complex_cos (α / (N : ℂ)) ((N : ℤ) - 1)
  have hexp : ((N : ℂ) - 1 + 1) * (α / (N : ℂ)) = α := by
    rw [sub_add_cancel, mul_div_cancel₀ _ hN0]
  push_cast at hU
  rwa [hexp] at hU

private lemma chebyshevCosRatio_eval_pi {N : ℕ} (hN : 2 ≤ N) :
    chebyshevCosRatio N (Real.pi : ℂ) = 0 := by
  have hsin : Complex.sin ((Real.pi : ℂ) / (N : ℂ)) ≠ 0 :=
    sin_div_nat_ne_zero_of_mem_closedBall hN (by linarith [Real.pi_pos])
      (Metric.mem_closedBall_self (le_refl 0))
  have hmul := chebyshevCosRatio_mul_sin (N := N) (by omega) (Real.pi : ℂ)
  rw [← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right hsin

private lemma differentiable_chebyshevCosRatio (N : ℕ) :
    Differentiable ℂ (chebyshevCosRatio N) :=
  (U ℂ ((N : ℤ) - 1)).differentiable.comp
    (Complex.differentiable_cos.comp (differentiable_id.div_const (N : ℂ)))

private lemma exists_pos_min_norm_sin_sphere {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < Real.pi / 2) :
    ∃ c > 0, ∀ α ∈ Metric.sphere (Real.pi : ℂ) ε, c ≤ ‖Complex.sin α‖ := by
  have hs_ne : (Metric.sphere (Real.pi : ℂ) ε).Nonempty := ⟨(Real.pi : ℂ) + (ε : ℂ), by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hε₀.le]⟩
  have hs_cpct : IsCompact (Metric.sphere (Real.pi : ℂ) ε) :=
    (isCompact_closedBall (Real.pi : ℂ) ε).of_isClosed_subset Metric.isClosed_sphere
      Metric.sphere_subset_closedBall
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ :=
    hs_cpct.exists_isMinOn hs_ne Complex.continuous_sin.norm.continuousOn
  refine ⟨‖Complex.sin α₀‖, norm_pos_iff.mpr fun hsin0 ↦ ?_, fun α hα ↦ hα₀_min hα⟩
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin0
  have hdist : ‖α₀ - (Real.pi : ℂ)‖ = ε := by
    simpa [Complex.dist_eq] using Metric.mem_sphere.mp hα₀_mem
  have hnorm : |(k : ℝ) - 1| * Real.pi = ε := by
    rw [hk] at hdist
    have hsub : ((k : ℂ) * Real.pi - Real.pi) = (((((k : ℝ) - 1) * Real.pi : ℝ)) : ℂ) := by
      push_cast; ring
    rwa [hsub, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] at hdist
  have hk_int : |k - 1| < 1 := by
    exact_mod_cast (by push_cast; nlinarith [Real.pi_pos] : ((|k - 1| : ℤ) : ℝ) < 1)
  have hk1r : (k : ℝ) - 1 = 0 := by exact_mod_cast Int.abs_lt_one_iff.mp hk_int
  rw [hk1r, abs_zero, zero_mul] at hnorm
  linarith

private lemma exists_chebyshevCosRatio_eq_eventually (w : ℂ) (hw : w ≠ 0) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < Real.pi / 2) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ α ∈ Metric.closedBall (Real.pi : ℂ) ε, chebyshevCosRatio N α = w := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_min_norm_sin_sphere hε₀ hε₁
  let δ : ℝ := c / (2 * ‖w‖ + 1)
  have hδ_pos : 0 < δ := div_pos hc_pos (by positivity)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (Complex.continuous_sin.continuousAt (x := (0 : ℂ))) δ hδ_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.pi + ε) / r)
  rw [Filter.eventually_atTop]
  refine ⟨max 2 N₀, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left 2 N₀) hN
  have hN_gt : (Real.pi + ε) / r < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right 2 N₀) hN)
  by_contra hno; push Not at hno
  let f : ℂ → ℂ := fun α ↦ (chebyshevCosRatio N α - w)⁻¹
  have hd_closed : DifferentiableOn ℂ f (Metric.closedBall (Real.pi : ℂ) ε) := fun α hα ↦
    (((differentiable_chebyshevCosRatio N α).sub_const w).inv
      (sub_ne_zero.mpr (hno α hα))).differentiableWithinAt
  have hd_cl : DiffContOnCl ℂ f (Metric.ball (Real.pi : ℂ) ε) :=
    ⟨hd_closed.mono Metric.ball_subset_closedBall, by
      rw [closure_ball _ hε₀.ne']; exact hd_closed.continuousOn⟩
  have hfrontier :
      ∀ α ∈ frontier (Metric.ball (Real.pi : ℂ) ε), ‖f α‖ ≤ (‖w‖ + 1)⁻¹ := by
    intro α hα
    rw [frontier_ball _ hε₀.ne'] at hα
    have hsin_ne : Complex.sin (α / (N : ℂ)) ≠ 0 :=
      sin_div_nat_ne_zero_of_mem_closedBall hN2 hε₁ (Metric.sphere_subset_closedBall hα)
    have hα_dist : ‖α - (Real.pi : ℂ)‖ = ε := by
      simpa [Complex.dist_eq] using Metric.mem_sphere.mp hα
    have hα_norm : ‖α‖ ≤ Real.pi + ε := by
      calc
        ‖α‖ = ‖(Real.pi : ℂ) + (α - (Real.pi : ℂ))‖ := by ring_nf
        _ ≤ ‖(Real.pi : ℂ)‖ + ‖α - (Real.pi : ℂ)‖ := norm_add_le _ _
        _ = Real.pi + ε := by rw [Complex.norm_of_nonneg Real.pi_pos.le, hα_dist]
    have hdiv_lt : ‖α / (N : ℂ)‖ < r := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [norm_div, Complex.norm_natCast]
      calc
        ‖α‖ / (N : ℝ) ≤ (Real.pi + ε) / (N : ℝ) := div_le_div_of_nonneg_right hα_norm hN_pos.le
        _ < r := (div_lt_iff₀ hN_pos).mpr (by have := (div_lt_iff₀ hr_pos).mp hN_gt; linarith)
    have hsin_div_lt : ‖Complex.sin (α / (N : ℂ))‖ < δ := by
      simpa [dist_zero_right] using hr (by simpa [dist_zero_right] using hdiv_lt)
    have hmul_eq := chebyshevCosRatio_mul_sin (N := N) (by omega) α
    have hg_gt : 2 * ‖w‖ + 1 < ‖chebyshevCosRatio N α‖ := by
      have hprod :
          (2 * ‖w‖ + 1) * ‖Complex.sin (α / (N : ℂ))‖ <
            ‖chebyshevCosRatio N α‖ * ‖Complex.sin (α / (N : ℂ))‖ := by
        calc
          (2 * ‖w‖ + 1) * ‖Complex.sin (α / (N : ℂ))‖
              < (2 * ‖w‖ + 1) * δ := mul_lt_mul_of_pos_left hsin_div_lt (by positivity)
          _ = c := by dsimp [δ]; field_simp
          _ ≤ ‖Complex.sin α‖ := hc_le α hα
          _ = ‖chebyshevCosRatio N α‖ * ‖Complex.sin (α / (N : ℂ))‖ := by rw [← norm_mul, hmul_eq]
      exact lt_of_mul_lt_mul_right hprod (norm_nonneg _)
    have hsub_ge : ‖w‖ + 1 ≤ ‖chebyshevCosRatio N α - w‖ := by
      linarith [norm_sub_norm_le (chebyshevCosRatio N α) w]
    dsimp [f]; rw [norm_inv]
    exact inv_anti₀ (by positivity) hsub_ge
  have hpi_mem : (Real.pi : ℂ) ∈ closure (Metric.ball (Real.pi : ℂ) ε) := by
    rw [closure_ball _ hε₀.ne']; exact Metric.mem_closedBall_self hε₀.le
  have hmax :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd_cl hfrontier hpi_mem
  have hf_pi : ‖f (Real.pi : ℂ)‖ = ‖w‖⁻¹ := by simp [f, chebyshevCosRatio_eval_pi hN2]
  rw [hf_pi] at hmax
  have hlt : (‖w‖ + 1)⁻¹ < ‖w‖⁻¹ :=
    (inv_lt_inv₀ (by positivity) (norm_pos_iff.mpr hw)).mpr (by linarith)
  linarith

private lemma exists_seq_chebyshevCosRatio_eq (w : ℂ) (hw : w ≠ 0) :
    ∃ α : ℕ → ℂ, Filter.Tendsto α Filter.atTop (nhds (Real.pi : ℂ)) ∧
      ∀ᶠ N : ℕ in Filter.atTop, chebyshevCosRatio N (α N) = w := by
  classical
  let eps : ℕ → ℝ := fun k ↦ Real.pi / (4 * ((k : ℝ) + 1))
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ div_pos Real.pi_pos (by positivity)
  have heps_lt : ∀ k : ℕ, eps k < Real.pi / 2 := fun k ↦
    div_lt_div_of_pos_left Real.pi_pos (by norm_num)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  let P : ℕ → ℕ → Prop := fun N k ↦
    ∃ α ∈ Metric.closedBall (Real.pi : ℂ) (eps k), chebyshevCosRatio N α = w
  have hev : ∀ k : ℕ, ∀ᶠ N : ℕ in Filter.atTop, P N k := fun k ↦
    exists_chebyshevCosRatio_eq_eventually w hw (heps_pos k) (heps_lt k)
  let s : ℕ → Finset ℕ := fun N ↦ (Finset.range (N + 1)).filter (fun k ↦ P N k)
  let α : ℕ → ℂ := fun N ↦
    if h : (s N).Nonempty then
      Classical.choose ((Finset.mem_filter.mp ((s N).max'_mem h)).2)
    else (Real.pi : ℂ)
  refine ⟨α, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Real.pi / (4 * δ))
    have heps_k₀ : eps k₀ < δ := by
      have hmul : Real.pi < ((k₀ : ℝ) + 1) * (4 * δ) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp (lt_trans hk₀ (by linarith))
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ((k₀ : ℝ) + 1))).mpr (by linarith)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hev k₀)
    refine ⟨max N₁ k₀, fun N hN ↦ ?_⟩
    have hk₀_mem : k₀ ∈ s N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_max_right _ _) hN)),
        hN₁ N (le_trans (le_max_left _ _) hN)⟩
    have hne : (s N).Nonempty := ⟨k₀, hk₀_mem⟩
    have hspec := Classical.choose_spec ((Finset.mem_filter.mp ((s N).max'_mem hne)).2)
    have heps_mono : eps ((s N).max' hne) ≤ eps k₀ := by
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
      have hk_r : (k₀ : ℝ) ≤ ((s N).max' hne : ℝ) :=
        by exact_mod_cast Finset.le_max' (s N) k₀ hk₀_mem
      linarith
    have hdist : dist (α N) (Real.pi : ℂ) ≤ eps ((s N).max' hne) := by
      simpa [α, hne] using Metric.mem_closedBall.mp hspec.1
    exact lt_of_le_of_lt (hdist.trans heps_mono) heps_k₀
  · filter_upwards [hev 0] with N hN0
    have hne : (s N).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), hN0⟩⟩
    have hspec := Classical.choose_spec ((Finset.mem_filter.mp ((s N).max'_mem hne)).2)
    simpa [α, hne] using hspec.2

private lemma eigval_chebyshevCosRatio_eq {N : ℕ} (hN : 2 ≤ N) {a b σ α : ℂ}
    (ha : a ≠ 0) (hσ : σ ^ 2 = 1) (hsin : Complex.sin (α / (N : ℂ)) ≠ 0)
    (hα : chebyshevCosRatio N α = σ * b / a) :
    σ * a * (U ℂ ((N : ℤ) - 2)).eval (Complex.cos (α / (N : ℂ))) =
      b * Complex.cos (α / (N : ℂ)) - σ * a * Complex.cos α := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU1 := chebyshevCosRatio_mul_sin (N := N) (by omega) α
  rw [hα] at hU1
  have hU2 := U_complex_cos (α / (N : ℂ)) ((N : ℤ) - 2)
  have hexp : ((N : ℂ) - 2 + 1) * (α / (N : ℂ)) = α - α / (N : ℂ) := by
    calc
      ((N : ℂ) - 2 + 1) * (α / (N : ℂ)) = (N : ℂ) * (α / (N : ℂ)) - α / (N : ℂ) := by ring
      _ = α - α / (N : ℂ) := by rw [mul_div_cancel₀ _ hN0]
  push_cast at hU2
  rw [hexp, Complex.sin_sub, ← hU1] at hU2
  have hU2' :
      (U ℂ ((N : ℤ) - 2)).eval (Complex.cos (α / (N : ℂ))) * Complex.sin (α / (N : ℂ)) =
        ((σ * b / a) * Complex.cos (α / (N : ℂ)) - Complex.cos α) *
          Complex.sin (α / (N : ℂ)) := by
    linear_combination hU2
  rw [mul_right_cancel₀ hsin hU2']
  calc
    σ * a * ((σ * b / a) * Complex.cos (α / (N : ℂ)) - Complex.cos α)
        = σ ^ 2 * (a / a) * b * Complex.cos (α / (N : ℂ)) - σ * a * Complex.cos α := by ring
    _ = b * Complex.cos (α / (N : ℂ)) - σ * a * Complex.cos α := by
      rw [hσ, div_self ha, one_mul, one_mul]

private lemma tendsto_eigenvalue_norm_of_sign {a b σ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hσ : σ ^ 2 = 1) :
    ∃ μ : ℕ → ℂ,
      (∀ᶠ N : ℕ in Filter.atTop, μ N ∈ spectrum ℂ (schwarzIterMatrix N a b)) ∧
      Filter.Tendsto (fun N ↦ ENNReal.ofReal ‖μ N‖) Filter.atTop
        (nhds (ENNReal.ofReal ‖b + σ * a‖)) := by
  have hσ0 : σ ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hw : σ * b / a ≠ 0 := div_ne_zero (mul_ne_zero hσ0 hb) ha
  obtain ⟨α, hα_lim, hα_root⟩ := exists_seq_chebyshevCosRatio_eq (σ * b / a) hw
  let μ : ℕ → ℂ := fun N ↦ b * Complex.cos (α N / (N : ℂ)) - σ * a * Complex.cos (α N)
  refine ⟨μ, ?_, ?_⟩
  · have h_ball : ∀ᶠ N : ℕ in Filter.atTop, α N ∈ Metric.closedBall (Real.pi : ℂ) (Real.pi / 4) :=
      hα_lim.eventually (Metric.closedBall_mem_nhds _ (by positivity))
    filter_upwards [Filter.eventually_ge_atTop 2, hα_root, h_ball] with N hN hroot hball
    have hsin : Complex.sin (α N / (N : ℂ)) ≠ 0 :=
      sin_div_nat_ne_zero_of_mem_closedBall hN (by linarith [Real.pi_pos]) hball
    have heig := eigval_chebyshevCosRatio_eq hN ha hσ hsin hroot
    have hmem := mem_spectrum_of_chebyshev_U_eq hN ha hσ hroot
    simpa [μ, heig] using hmem
  · have hinvR : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹)) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinvC : Filter.Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹)) Filter.atTop (nhds (0 : ℂ)) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hinvR
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ α N / (N : ℂ)) Filter.atTop (nhds (0 : ℂ)) := by
      simpa [div_eq_mul_inv] using hα_lim.mul hinvC
    have hcos_div :
        Filter.Tendsto (fun N : ℕ ↦ Complex.cos (α N / (N : ℂ))) Filter.atTop (nhds (1 : ℂ)) := by
      simpa [Function.comp_def] using Complex.continuous_cos.continuousAt.tendsto.comp hdiv
    have hcos_α :
        Filter.Tendsto (fun N : ℕ ↦ Complex.cos (α N)) Filter.atTop (nhds (-1 : ℂ)) := by
      have hpi : Complex.cos (Real.pi : ℂ) = -1 := by
        rw [← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one]
      simpa [Function.comp_def, hpi] using Complex.continuous_cos.continuousAt.tendsto.comp hα_lim
    have hμ_lim : Filter.Tendsto μ Filter.atTop (nhds (b + σ * a)) := by
      simpa [μ] using (tendsto_const_nhds.mul hcos_div).sub (tendsto_const_nhds.mul hcos_α)
    exact (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hμ_lim

end RootExistenceAndAsymptotics

/-! ### 4. Main Limiting Spectrum Theorem, Weak Scalability, and Nilpotency -/

section MainTheorems

/-- Limiting spectrum theorem (`thm:spectre-limit`): if $a \neq 0$ and $b \neq 0$, then
$\lim_{N \to \infty} \rho(I^{\rm T}(i)) = \max(\|a + b\|, \|a - b\|)$ in `ℝ≥0∞`. -/
theorem tendsto_spectralRadius_schwarzIterMatrix {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ spectralRadius ℂ (schwarzIterMatrix N a b))
      Filter.atTop (nhds (ENNReal.ofReal (max ‖a + b‖ ‖a - b‖))) := by
  obtain ⟨μ₁, hμ₁_mem, hμ₁_lim⟩ :=
    tendsto_eigenvalue_norm_of_sign (σ := (1 : ℂ)) ha hb (by norm_num)
  obtain ⟨μ₂, hμ₂_mem, hμ₂_lim⟩ :=
    tendsto_eigenvalue_norm_of_sign (σ := (-1 : ℂ)) ha hb (by norm_num)
  have hμ₁_lim' :
      Filter.Tendsto (fun N ↦ ENNReal.ofReal ‖μ₁ N‖) Filter.atTop
        (nhds (ENNReal.ofReal ‖a + b‖)) := by
    simpa [add_comm] using hμ₁_lim
  have hμ₂_lim' :
      Filter.Tendsto (fun N ↦ ENNReal.ofReal ‖μ₂ N‖) Filter.atTop
        (nhds (ENNReal.ofReal ‖a - b‖)) := by
    have hnorm : ‖b + (-1 : ℂ) * a‖ = ‖a - b‖ := by
      rw [show b + (-1 : ℂ) * a = -(a - b) by ring, norm_neg]
    rwa [hnorm] at hμ₂_lim
  have hmax_lim :
      Filter.Tendsto (fun N ↦ max (ENNReal.ofReal ‖μ₁ N‖) (ENNReal.ofReal ‖μ₂ N‖))
        Filter.atTop (nhds (ENNReal.ofReal (max ‖a + b‖ ‖a - b‖))) := by
    have h := hμ₁_lim'.max hμ₂_lim'
    rwa [← ENNReal.ofReal_max] at h
  have hle_lower :
      ∀ᶠ N : ℕ in Filter.atTop,
        max (ENNReal.ofReal ‖μ₁ N‖) (ENNReal.ofReal ‖μ₂ N‖) ≤
          spectralRadius ℂ (schwarzIterMatrix N a b) := by
    filter_upwards [hμ₁_mem, hμ₂_mem] with N h1 h2
    refine max_le ?_ ?_
    · rw [spectralRadius_eq_of_unital, ofReal_norm, eNorm_eq_nnNorm]
      exact le_iSup_of_le (μ₁ N) (le_iSup_of_le h1 le_rfl)
    · rw [spectralRadius_eq_of_unital, ofReal_norm, eNorm_eq_nnNorm]
      exact le_iSup_of_le (μ₂ N) (le_iSup_of_le h2 le_rfl)
  have hle_upper :
      ∀ᶠ N : ℕ in Filter.atTop,
        spectralRadius ℂ (schwarzIterMatrix N a b) ≤
          ENNReal.ofReal (max ‖a + b‖ ‖a - b‖) :=
    Filter.Eventually.of_forall fun N ↦ spectralRadius_schwarzIterMatrix_le N a b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax_lim tendsto_const_nhds hle_lower hle_upper

/-- Real-valued limiting spectrum theorem (`thm:spectre-limit`): if $a \neq 0$ and $b \neq 0$,
then $\lim_{N \to \infty} \rho(I^{\rm T}(i)).\mathrm{toReal} = \max(\|a + b\|, \|a - b\|)$. -/
theorem tendsto_spectralRadius_schwarzIterMatrix_toReal {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (spectralRadius ℂ (schwarzIterMatrix N a b)).toReal)
      Filter.atTop (nhds (max ‖a + b‖ ‖a - b‖)) := by
  have hlim := (ENNReal.tendsto_toReal (ENNReal.ofReal_ne_top (r := max ‖a + b‖ ‖a - b‖))).comp
    (tendsto_spectralRadius_schwarzIterMatrix ha hb)
  have hnonneg : 0 ≤ max ‖a + b‖ ‖a - b‖ := le_trans (norm_nonneg _) (le_max_left _ _)
  rwa [Function.comp_def, ENNReal.toReal_ofReal hnonneg] at hlim

/-- Weak scalability criterion: if $\max(\|a + b\|, \|a - b\|) < 1$, then the spectral radius of
`schwarzIterMatrix N a b` is uniformly strictly less than $1$ for every $N \in \mathbb{N}$. -/
theorem spectralRadius_schwarzIterMatrix_lt_one_of_max_lt_one (N : ℕ) {a b : ℂ}
    (h : max ‖a + b‖ ‖a - b‖ < 1) :
    spectralRadius ℂ (schwarzIterMatrix N a b) < 1 :=
  (spectralRadius_schwarzIterMatrix_le N a b).trans_lt (ENNReal.ofReal_lt_one.mpr h)

/-- Matrix nilpotency (`prop:nilpotent`): when $a = 0$, the iteration matrix satisfies
`(schwarzIterMatrix N 0 b) ^ N = 0` for every `N : ℕ` and `b : ℂ`. -/
theorem schwarzIterMatrix_zero_pow (N : ℕ) (b : ℂ) :
    (schwarzIterMatrix N 0 b) ^ N = 0 := by
  have hpow :
      ∀ m : ℕ, ∀ v : Fin N × Fin 2 → ℂ,
        (∀ k : Fin N, (k : ℕ) < m → (((schwarzIterMatrix N 0 b) ^ m) *ᵥ v) (k, 0) = 0) ∧
        (∀ k : Fin N, N ≤ (k : ℕ) + m → (((schwarzIterMatrix N 0 b) ^ m) *ᵥ v) (k, 1) = 0) := by
    intro m
    induction m with
    | zero =>
      intro v
      exact ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun k hk ↦ absurd k.isLt (not_lt.mpr hk)⟩
    | succ m ih =>
      intro v
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      obtain ⟨ih0, ih1⟩ := ih v
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · simp only [schwarzIterMatrix_mulVec_apply]
        split_ifs with hk0
        · rw [ih0 ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) k.isLt⟩ (by simp; omega)]
          ring
        · rfl
      · simp only [schwarzIterMatrix_mulVec_apply]
        split_ifs with hk1
        · rw [ih1 ⟨(k : ℕ) + 1, hk1⟩ (by simp; omega)]
          ring
        · rfl
  ext p q
  obtain ⟨hN0, hN1⟩ := hpow N (Pi.single q 1)
  have hvec : (((schwarzIterMatrix N 0 b) ^ N) *ᵥ (Pi.single q 1)) p = 0 := by
    rcases p with ⟨k, c⟩
    fin_cases c
    · exact hN0 k k.isLt
    · exact hN1 k (Nat.le_add_left N (k : ℕ))
  have hcol : (((schwarzIterMatrix N 0 b) ^ N) *ᵥ (Pi.single q 1)) p =
      ((schwarzIterMatrix N 0 b) ^ N) p q := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hcol]
  exact hvec

/-- Spectral radius vanishing (`prop:nilpotent`): when $a = 0$, every complex eigenvalue of
`schwarzIterMatrix N 0 b` is zero, so `spectralRadius ℂ (schwarzIterMatrix N 0 b) = 0`. -/
theorem spectralRadius_schwarzIterMatrix_zero (N : ℕ) (b : ℂ) :
    spectralRadius ℂ (schwarzIterMatrix N 0 b) = 0 := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) zero_le
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  have hpow_smul : ∀ m : ℕ, ((schwarzIterMatrix N 0 b) ^ m) *ᵥ v = (μ ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eq, smul_smul,
        ← pow_succ]
  have hzero : (μ ^ N) • v = 0 := by
    rw [← hpow_smul N, schwarzIterMatrix_zero_pow, Matrix.zero_mulVec]
  have hμN : μ ^ N = 0 := (smul_eq_zero.mp hzero).resolve_right hv_ne
  have hμz : μ = 0 := eq_zero_of_pow_eq_zero hμN
  simp [hμz]

/-- Concrete non-vacuity witness: for $a = 1/2$ and $b = 1/4$, we have
$\max(\|a + b\|, \|a - b\|) = 3/4 < 1$, uniform weak scalability across all $N$, limiting
real spectral radius $3/4$, and exact nilpotency $(I_2(0, 1/4))^2 = 0$. -/
theorem nonvacuity_limitingSpectrum_witness :
    let a : ℂ := 1 / 2
    let b : ℂ := 1 / 4
    max ‖a + b‖ ‖a - b‖ = 3 / 4 ∧
      (∀ N : ℕ, spectralRadius ℂ (schwarzIterMatrix N a b) < 1) ∧
      Filter.Tendsto (fun N : ℕ ↦ (spectralRadius ℂ (schwarzIterMatrix N a b)).toReal)
        Filter.atTop (nhds (3 / 4 : ℝ)) ∧
      (schwarzIterMatrix 2 0 b) ^ 2 = 0 ∧
      spectralRadius ℂ (schwarzIterMatrix 2 0 b) = 0 := by
  intro a b
  have ha : a ≠ 0 := by dsimp [a]; norm_num
  have hb : b ≠ 0 := by dsimp [b]; norm_num
  have hab_plus : ‖a + b‖ = (3 / 4 : ℝ) := by
    rw [show a + b = ((3 / 4 : ℝ) : ℂ) by dsimp [a, b]; norm_num,
      Complex.norm_of_nonneg (by norm_num)]
  have hab_minus : ‖a - b‖ = (1 / 4 : ℝ) := by
    rw [show a - b = ((1 / 4 : ℝ) : ℂ) by dsimp [a, b]; norm_num,
      Complex.norm_of_nonneg (by norm_num)]
  have hmax : max ‖a + b‖ ‖a - b‖ = (3 / 4 : ℝ) := by rw [hab_plus, hab_minus]; norm_num
  refine ⟨hmax, fun N ↦ ?_, ?_, ?_, ?_⟩
  · exact spectralRadius_schwarzIterMatrix_lt_one_of_max_lt_one N (by rw [hmax]; norm_num)
  · rw [← hmax]; exact tendsto_spectralRadius_schwarzIterMatrix_toReal ha hb
  · exact schwarzIterMatrix_zero_pow 2 b
  · exact spectralRadius_schwarzIterMatrix_zero 2 b

end MainTheorems

end Papers.arxiv_2502_15548
