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

public import Papers.arxiv_2504_16599.Model

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Thin Phase Wave Equilibria and Rainbow Order Parameters

Formalization of the thin phase wave equilibrium configurations and rainbow order-parameter
signatures for the identical zero-drift zero-frequency 2D higher-order swarmalator model
(Section 3.2.3 of Anwar–Sar–Carletti–Ghosh, `arXiv:2504.16599`).

Linearized spectral analysis, characteristic polynomial factorization, transverse stability
equivalence, and $N = 4$ / $N = 3$ source-errata counterexamples are in
`Papers.arxiv_2504_16599.ThinPhaseWaveSpectrum` and
`Papers.arxiv_2504_16599.ThinPhaseWave`.

## Main declarations

- `Papers.arxiv_2504_16599.thinWaveCoord`, `thinPhaseWaveConfig`, `thinPhaseWaveNegConfig`:
  uniformly spaced thin phase wave configurations of both chiralities.
- `Papers.arxiv_2504_16599.isEquilibrium_thinPhaseWaveConfig`,
  `isEquilibrium_thinPhaseWaveNegConfig`: equilibrium verification for every $N \in \mathbb{N}$.
- `Papers.arxiv_2504_16599.isThinPhaseWaveOrderParams_thinPhaseWaveConfig`,
  `isThinPhaseWaveOrderParams_thinPhaseWaveNegConfig`: exact $(0, 1, 0, 1)$ and $(1, 0, 1, 0)$
  rainbow order-parameter signatures for every $N \ge 3$.
- `Papers.arxiv_2504_16599.isFullSyncOrderParams_thinPhaseWaveConfig_two`: degenerate
  $(1, 1, 1, 1)$ signature at $N = 2$.
- `Papers.arxiv_2504_16599.sum_exp_two_pi_mul_int_div`: $N$-th root-of-unity orthogonality sum.

## Source correspondence

- Section 3.2.3, Eq. (8): `thinWaveCoord`, `thinPhaseWaveConfig`, `thinPhaseWaveNegConfig`,
  `isEquilibrium_thinPhaseWaveConfig`, `isEquilibrium_thinPhaseWaveNegConfig`,
  `isThinPhaseWaveOrderParams_thinPhaseWaveConfig`,
  `isThinPhaseWaveOrderParams_thinPhaseWaveNegConfig`.

## Formalization Notes

- None in Eq. (8) itself; at $N = 2$ the formula degenerates to a $\pi$-separated full-sync
  configuration (`isFullSyncOrderParams_thinPhaseWaveConfig_two`), so thin-phase-wave order
  parameters require $N \ge 3$.
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics

/-- Uniformly spaced angular coordinate $\frac{2\pi}{N} i + C$ on $\mathrm{Fin}\,N$
(matching the $1$-based formula $\frac{2\pi}{N}(i - 1) + C$). -/
noncomputable def thinWaveCoord (N : ℕ) (C : ℝ) (i : Fin N) : ℝ :=
  (2 * Real.pi / (N : ℝ)) * (i : ℝ) + C

theorem thinWaveCoord_def (N : ℕ) (C : ℝ) (i : Fin N) :
    thinWaveCoord N C i = (2 * Real.pi / (N : ℝ)) * (i : ℝ) + C := rfl

@[simp, grind =] theorem thinWaveCoord_zero_offset (N : ℕ) (i : Fin N) :
    thinWaveCoord N 0 i = (2 * Real.pi / (N : ℝ)) * (i : ℝ) := by simp [thinWaveCoord_def]

/-- Positive-chirality thin phase wave configuration $(x_i, y_i, \theta_i)$ with uniform offsets
$(C_1, C_2, C_3)$. -/
noncomputable def thinPhaseWaveConfig (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  (thinWaveCoord N C₁, thinWaveCoord N C₂, thinWaveCoord N C₃)

/-- Negative-chirality thin phase wave configuration $(x_i, y_i, \theta_i)$ with reversed phase
$\theta_i = -\frac{2\pi}{N} i + C_3$. -/
noncomputable def thinPhaseWaveNegConfig (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  (thinWaveCoord N C₁, thinWaveCoord N C₂,
    fun i : Fin N ↦ -(2 * Real.pi / (N : ℝ)) * (i : ℝ) + C₃)

theorem thinPhaseWaveConfig_def (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    thinPhaseWaveConfig N C₁ C₂ C₃ =
      (thinWaveCoord N C₁, thinWaveCoord N C₂, thinWaveCoord N C₃) := rfl

theorem thinPhaseWaveNegConfig_def (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    thinPhaseWaveNegConfig N C₁ C₂ C₃ =
      (thinWaveCoord N C₁, thinWaveCoord N C₂,
        fun i : Fin N ↦ -(2 * Real.pi / (N : ℝ)) * (i : ℝ) + C₃) := rfl

@[simp, grind =] theorem thinPhaseWaveConfig_fst (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    (thinPhaseWaveConfig N C₁ C₂ C₃).1 = thinWaveCoord N C₁ := rfl
@[simp, grind =] theorem thinPhaseWaveConfig_snd_fst (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    (thinPhaseWaveConfig N C₁ C₂ C₃).2.1 = thinWaveCoord N C₂ := rfl
@[simp, grind =] theorem thinPhaseWaveConfig_snd_snd (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    (thinPhaseWaveConfig N C₁ C₂ C₃).2.2 = thinWaveCoord N C₃ := rfl
@[simp, grind =] theorem thinPhaseWaveNegConfig_fst (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    (thinPhaseWaveNegConfig N C₁ C₂ C₃).1 = thinWaveCoord N C₁ := rfl
@[simp, grind =] theorem thinPhaseWaveNegConfig_snd_fst (N : ℕ) (C₁ C₂ C₃ : ℝ) :
    (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.1 = thinWaveCoord N C₂ := rfl
@[simp, grind =] theorem thinPhaseWaveNegConfig_snd_snd (N : ℕ) (C₁ C₂ C₃ : ℝ) (i : Fin N) :
    (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 i =
      -(2 * Real.pi / (N : ℝ)) * (i : ℝ) + C₃ := rfl

private lemma exp_two_pi_mul_int_div_eq_one_iff {N : ℕ} (hN : N ≠ 0) (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) = 1 ↔ (N : ℤ) ∣ k := by
  rw [Complex.exp_eq_one_iff]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  constructor
  · rintro ⟨m, hm⟩
    have hm' : (k : ℂ) = (m : ℂ) * (N : ℂ) := by
      field_simp [hN0] at hm
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hscaled : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) =
          (2 : ℂ) * Real.pi * Complex.I * ((m : ℂ) * (N : ℂ)) := by
        calc
          (2 : ℂ) * Real.pi * Complex.I * (k : ℂ)
              = (2 : ℂ) * Real.pi * Complex.I * ((N : ℂ) * (m : ℂ)) := by rw [hm]
          _ = (2 : ℂ) * Real.pi * Complex.I * ((m : ℂ) * (N : ℂ)) := by ring
      exact mul_left_cancel₀ hpi hscaled
    have hk : k = m * (N : ℤ) := by exact_mod_cast hm'
    exact ⟨m, by rw [hk, mul_comm]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hN0]

/-- Discrete orthogonality identity for $N$-th roots of unity:
$\sum_{j \in \mathrm{Fin}\,N} e^{2\pi i k j / N} = N$ if $N \mid k$ and $0$ otherwise. -/
theorem sum_exp_two_pi_mul_int_div (N : ℕ) [NeZero N] (k : ℤ) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  have hterm : ∀ j : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) = z ^ (j : ℕ) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  by_cases hdvd : (N : ℤ) ∣ k
  · have hz1 : z = 1 := (exp_two_pi_mul_int_div_eq_one_iff (NeZero.ne N) k).mpr hdvd
    simp [hdvd, hz1]
  · have hzne : z ≠ 1 := mt (exp_two_pi_mul_int_div_eq_one_iff (NeZero.ne N) k).mp hdvd
    have hzN : z ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
          (k : ℤ) * (2 * Real.pi * Complex.I) := by
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hdvd, geom_sum_eq hzne, hzN]

private lemma not_dvd_two_of_three_le {N : ℕ} (hN : 3 ≤ N) : ¬ (N : ℤ) ∣ 2 := by
  intro ⟨m, hm⟩
  have hpos : 0 < m := by nlinarith
  nlinarith

private lemma rainbowWPlus_thinWaveCoord {N : ℕ} (hN : 0 < N) (m : ℕ) (C₁ C₂ : ℝ) :
    rainbowWPlus N m (thinWaveCoord N C₁) (thinWaveCoord N C₂) =
      if (N : ℤ) ∣ (2 * (m : ℤ)) then
        Complex.exp (Complex.I * (((m : ℝ) * (C₁ + C₂) : ℝ) : ℂ))
      else 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [rainbowWPlus_def, kuramotoMeanField_def]
  have harg : ∀ j : Fin N, Complex.I * (((m : ℝ) *
      (thinWaveCoord N C₁ j + thinWaveCoord N C₂ j) : ℝ) : ℂ) =
      Complex.I * (((m : ℝ) * (C₁ + C₂) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((2 * (m : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ) := by
    intro j
    simp only [thinWaveCoord_def]
    push_cast
    ring
  simp_rw [harg, Complex.exp_add, ← Finset.mul_sum, sum_exp_two_pi_mul_int_div]
  split_ifs with hdvd
  · have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Complex.ofReal_natCast]
    rw [mul_left_comm, inv_mul_cancel₀ hN0, mul_one]
  · simp

private lemma rainbowWMinus_thinWaveCoord {N : ℕ} (hN : 0 < N) (m : ℕ) (C₁ C₂ : ℝ) :
    rainbowWMinus N m (thinWaveCoord N C₁) (thinWaveCoord N C₂) =
      Complex.exp (Complex.I * (((m : ℝ) * (C₁ - C₂) : ℝ) : ℂ)) := by
  rw [rainbowWMinus_def, show (fun j : Fin N ↦ (m : ℝ) *
      (thinWaveCoord N C₁ j - thinWaveCoord N C₂ j)) = fun _ ↦ (m : ℝ) * (C₁ - C₂) by
        funext j; simp only [thinWaveCoord_def]; ring]
  exact kuramotoMeanField_const hN _

private lemma rainbowWPlus_thinWaveCoord_neg {N : ℕ} (hN : 0 < N) (m : ℕ) (C₁ C₂ C₃ : ℝ) :
    rainbowWPlus N m (thinWaveCoord N C₁) (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 =
      Complex.exp (Complex.I * (((m : ℝ) * (C₁ + C₃) : ℝ) : ℂ)) := by
  rw [rainbowWPlus_def, show (fun j : Fin N ↦ (m : ℝ) *
      (thinWaveCoord N C₁ j + (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 j)) =
      fun _ ↦ (m : ℝ) * (C₁ + C₃) by
        funext j; simp only [thinWaveCoord_def, thinPhaseWaveNegConfig_snd_snd]; ring]
  exact kuramotoMeanField_const hN _

private lemma rainbowWMinus_thinWaveCoord_neg {N : ℕ} (hN : 0 < N) (m : ℕ) (C₁ C₂ C₃ : ℝ) :
    rainbowWMinus N m (thinWaveCoord N C₁) (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 =
      if (N : ℤ) ∣ (2 * (m : ℤ)) then
        Complex.exp (Complex.I * (((m : ℝ) * (C₁ - C₃) : ℝ) : ℂ))
      else 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [rainbowWMinus_def, kuramotoMeanField_def]
  have harg : ∀ j : Fin N, Complex.I * (((m : ℝ) *
      (thinWaveCoord N C₁ j - (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 j) : ℝ) : ℂ) =
      Complex.I * (((m : ℝ) * (C₁ - C₃) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((2 * (m : ℤ) : ℤ) : ℂ) * (j : ℂ) / (N : ℂ) := by
    intro j
    simp only [thinWaveCoord_def, thinPhaseWaveNegConfig_snd_snd]
    push_cast
    ring
  simp_rw [harg, Complex.exp_add, ← Finset.mul_sum, sum_exp_two_pi_mul_int_div]
  split_ifs with hdvd
  · have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Complex.ofReal_natCast]
    rw [mul_left_comm, inv_mul_cancel₀ hN0, mul_one]
  · simp

private lemma im_exp_cancel (a b : ℝ) :
    (Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (b : ℂ))).im =
      Real.sin (a - b) := by
  rw [← Complex.exp_add, show Complex.I * (a : ℂ) + -Complex.I * (b : ℂ) =
    ((a - b : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]

private lemma sin_neg_four_pi_mul_fin_div_eq_zero {N : ℕ} (hN : 0 < N)
    (hdvd : (N : ℤ) ∣ 2) (i : Fin N) :
    Real.sin (-(2 * (2 * Real.pi / (N : ℝ)) * (i : ℝ))) = 0 := by
  have hle : N ≤ 2 := by
    have := Int.le_of_dvd (by norm_num) hdvd
    exact_mod_cast this
  have hcases : N = 1 ∨ N = 2 := by omega
  rcases hcases with rfl | rfl
  · fin_cases i; simp
  · fin_cases i
    · simp
    · change Real.sin (-(2 * (2 * Real.pi / ((2 : ℕ) : ℝ)) * (((1 : ℕ) : ℝ)))) = 0
      rw [show -(2 * (2 * Real.pi / ((2 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ)) = -(2 * Real.pi) by norm_num,
        Real.sin_neg, Real.sin_two_pi, neg_zero]

private lemma plus_one_im_zero_for_thinWave {N : ℕ} (hN : 0 < N) (C₁ C₂ : ℝ) (i : Fin N) :
    (rainbowWPlus N 1 (thinWaveCoord N C₁) (thinWaveCoord N C₂) *
      Complex.exp (-Complex.I *
        ((thinWaveCoord N C₁ i + thinWaveCoord N C₂ i : ℝ) : ℂ))).im = 0 := by
  rw [rainbowWPlus_thinWaveCoord hN 1 C₁ C₂]
  split_ifs with hdvd
  · simp only [Nat.cast_one, one_mul]
    rw [im_exp_cancel]
    have harg : C₁ + C₂ - (thinWaveCoord N C₁ i + thinWaveCoord N C₂ i) =
        -(2 * (2 * Real.pi / (N : ℝ)) * (i : ℝ)) := by
      simp only [thinWaveCoord_def]; ring
    rw [harg]
    exact sin_neg_four_pi_mul_fin_div_eq_zero hN (by simpa using hdvd) i
  · simp

private lemma minus_one_im_zero_for_thinWave {N : ℕ} (hN : 0 < N) (C₁ C₂ : ℝ) (i : Fin N) :
    (rainbowWMinus N 1 (thinWaveCoord N C₁) (thinWaveCoord N C₂) *
      Complex.exp (-Complex.I *
        ((thinWaveCoord N C₁ i - thinWaveCoord N C₂ i : ℝ) : ℂ))).im = 0 := by
  rw [rainbowWMinus_thinWaveCoord hN 1 C₁ C₂]
  simp only [Nat.cast_one, one_mul]
  rw [im_exp_cancel]
  have harg : C₁ - C₂ - (thinWaveCoord N C₁ i - thinWaveCoord N C₂ i) = 0 := by
    simp only [thinWaveCoord_def]; ring
  rw [harg, Real.sin_zero]

private lemma triadic_plus_im_zero_for_thinWave {N : ℕ} (hN : 0 < N) (C₁ C₂ : ℝ) (i : Fin N) :
    (rainbowWPlus N 2 (thinWaveCoord N C₁) (thinWaveCoord N C₂) *
      star (rainbowWPlus N 1 (thinWaveCoord N C₁) (thinWaveCoord N C₂)) *
      Complex.exp (-Complex.I *
        ((thinWaveCoord N C₁ i + thinWaveCoord N C₂ i : ℝ) : ℂ))).im = 0 := by
  rw [rainbowWPlus_thinWaveCoord hN 2 C₁ C₂, rainbowWPlus_thinWaveCoord hN 1 C₁ C₂]
  split_ifs with hdvd4 hdvd2
  · simp only [Nat.cast_ofNat, Nat.cast_one, one_mul]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, ← Complex.exp_add]
    have hexp : Complex.I * (((2 : ℝ) * (C₁ + C₂) : ℝ) : ℂ) +
        (-Complex.I * ((C₁ + C₂ : ℝ) : ℂ)) +
        -Complex.I * ((thinWaveCoord N C₁ i + thinWaveCoord N C₂ i : ℝ) : ℂ) =
        ((-(2 * (2 * Real.pi / (N : ℝ)) * (i : ℝ)) : ℝ) : ℂ) * Complex.I := by
      simp only [thinWaveCoord_def]
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_im]
    exact sin_neg_four_pi_mul_fin_div_eq_zero hN (by simpa using hdvd2) i
  · simp
  · simp
  · simp

private lemma triadic_minus_im_zero_for_thinWave {N : ℕ} (hN : 0 < N) (C₁ C₂ : ℝ) (i : Fin N) :
    (rainbowWMinus N 2 (thinWaveCoord N C₁) (thinWaveCoord N C₂) *
      star (rainbowWMinus N 1 (thinWaveCoord N C₁) (thinWaveCoord N C₂)) *
      Complex.exp (-Complex.I *
        ((thinWaveCoord N C₁ i - thinWaveCoord N C₂ i : ℝ) : ℂ))).im = 0 := by
  rw [rainbowWMinus_thinWaveCoord hN 2 C₁ C₂, rainbowWMinus_thinWaveCoord hN 1 C₁ C₂]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have hexp : Complex.I * (((2 : ℝ) * (C₁ - C₂) : ℝ) : ℂ) +
      (-Complex.I * ((C₁ - C₂ : ℝ) : ℂ)) +
      -Complex.I * ((thinWaveCoord N C₁ i - thinWaveCoord N C₂ i : ℝ) : ℂ) = 0 := by
    simp only [thinWaveCoord_def]
    push_cast
    ring
  rw [hexp, Complex.exp_zero, Complex.one_im]

/-- Every positive-chirality thin phase wave configuration is an equilibrium of the identical
zero-drift zero-frequency swarmalator system for every population size $N \in \mathbb{N}$. -/
theorem isEquilibrium_thinPhaseWaveConfig (N : ℕ) (J K₁ K₂ C₁ C₂ C₃ : ℝ) :
    IsEquilibrium J K₁ K₂ 0 0 0
      (thinPhaseWaveConfig N C₁ C₂ C₃).1
      (thinPhaseWaveConfig N C₁ C₂ C₃).2.1
      (thinPhaseWaveConfig N C₁ C₂ C₃).2.2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [isEquilibrium_iff_forall]
    intro i
    exact i.elim0
  · rw [isEquilibrium_iff_forall]
    intro i
    simp only [thinPhaseWaveConfig_fst, thinPhaseWaveConfig_snd_fst, thinPhaseWaveConfig_snd_snd]
    refine ⟨?_, ?_, ?_⟩
    · rw [velX_eq_rainbowOrderParam, plus_one_im_zero_for_thinWave hN C₁ C₃ i,
        minus_one_im_zero_for_thinWave hN C₁ C₃ i]
      simp
    · rw [velY_eq_rainbowOrderParam]
      change (0 : Fin N → ℝ) i + (J / 2) *
          ((rainbowWPlus N 1 (thinWaveCoord N C₂) (thinWaveCoord N C₃) *
              Complex.exp (-Complex.I *
                ((thinWaveCoord N C₂ i + thinWaveCoord N C₃ i : ℝ) : ℂ))).im +
           (rainbowWMinus N 1 (thinWaveCoord N C₂) (thinWaveCoord N C₃) *
              Complex.exp (-Complex.I *
                ((thinWaveCoord N C₂ i - thinWaveCoord N C₃ i : ℝ) : ℂ))).im) = 0
      rw [plus_one_im_zero_for_thinWave hN C₂ C₃ i, minus_one_im_zero_for_thinWave hN C₂ C₃ i]
      simp
    · rw [velTheta_eq_rainbowOrderParam]
      have hz1p : (rainbowZPlus N 1 (thinWaveCoord N C₂) (thinWaveCoord N C₃) *
          Complex.exp (-Complex.I *
            ((thinWaveCoord N C₂ i + thinWaveCoord N C₃ i : ℝ) : ℂ))).im = 0 :=
        plus_one_im_zero_for_thinWave hN C₂ C₃ i
      have hz1m : (rainbowZMinus N 1 (thinWaveCoord N C₂) (thinWaveCoord N C₃) *
          Complex.exp (-Complex.I *
            ((thinWaveCoord N C₂ i - thinWaveCoord N C₃ i : ℝ) : ℂ))).im = 0 :=
        minus_one_im_zero_for_thinWave hN C₂ C₃ i
      have hz2p : (rainbowZPlus N 2 (thinWaveCoord N C₂) (thinWaveCoord N C₃) *
          star (rainbowZPlus N 1 (thinWaveCoord N C₂) (thinWaveCoord N C₃)) *
          Complex.exp (-Complex.I *
            ((thinWaveCoord N C₂ i + thinWaveCoord N C₃ i : ℝ) : ℂ))).im = 0 :=
        triadic_plus_im_zero_for_thinWave hN C₂ C₃ i
      have hz2m : (rainbowZMinus N 2 (thinWaveCoord N C₂) (thinWaveCoord N C₃) *
          star (rainbowZMinus N 1 (thinWaveCoord N C₂) (thinWaveCoord N C₃)) *
          Complex.exp (-Complex.I *
            ((thinWaveCoord N C₂ i - thinWaveCoord N C₃ i : ℝ) : ℂ))).im = 0 :=
        triadic_minus_im_zero_for_thinWave hN C₂ C₃ i
      rw [plus_one_im_zero_for_thinWave hN C₁ C₃ i, minus_one_im_zero_for_thinWave hN C₁ C₃ i,
        hz1p, hz1m, triadic_plus_im_zero_for_thinWave hN C₁ C₃ i,
        triadic_minus_im_zero_for_thinWave hN C₁ C₃ i, hz2p, hz2m]
      simp

private lemma velTheta_neg_sign {N : ℕ} (K₁ K₂ : ℝ) (x y θ : Fin N → ℝ) :
    velTheta K₁ K₂ 0 x y (fun j ↦ -θ j) = fun i ↦ -velTheta K₁ K₂ 0 x y θ i := by
  ext i
  simp only [velTheta_def, Pi.zero_apply, zero_add]
  have h1 : ∑ j : Fin N, Real.sin (-θ j - -θ i) * (Real.cos (x j - x i) + Real.cos (y j - y i)) =
      -∑ j : Fin N, Real.sin (θ j - θ i) * (Real.cos (x j - x i) + Real.cos (y j - y i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -θ j - -θ i = -(θ j - θ i) by ring, Real.sin_neg]
    ring
  have h2 : ∑ j : Fin N, ∑ k : Fin N, Real.sin (2 * (-θ j) - -θ k - -θ i) *
      (Real.cos (2 * x j - x k - x i) + Real.cos (2 * y j - y k - y i)) =
      -∑ j : Fin N, ∑ k : Fin N, Real.sin (2 * θ j - θ k - θ i) *
        (Real.cos (2 * x j - x k - x i) + Real.cos (2 * y j - y k - y i)) := by
    have hinner : ∀ j : Fin N, (∑ k : Fin N, Real.sin (2 * (-θ j) - -θ k - -θ i) *
        (Real.cos (2 * x j - x k - x i) + Real.cos (2 * y j - y k - y i))) =
        -(∑ k : Fin N, Real.sin (2 * θ j - θ k - θ i) *
          (Real.cos (2 * x j - x k - x i) + Real.cos (2 * y j - y k - y i))) := by
      intro j
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 * (-θ j) - -θ k - -θ i = -(2 * θ j - θ k - θ i) by ring, Real.sin_neg]
      ring
    simp_rw [hinner, Finset.sum_neg_distrib]
  rw [h1, h2]
  ring

private lemma velX_neg_theta {N : ℕ} (J : ℝ) (x θ : Fin N → ℝ) :
    velX J 0 x (fun j ↦ -θ j) = velX J 0 x θ := by
  ext i
  simp only [velX_def, Pi.zero_apply, zero_add]
  have hsum : ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (-θ j - -θ i) =
      ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -θ j - -θ i = -(θ j - θ i) by ring, Real.cos_neg]
  rw [hsum]

private lemma velY_neg_theta {N : ℕ} (J : ℝ) (y θ : Fin N → ℝ) :
    velY J 0 y (fun j ↦ -θ j) = velY J 0 y θ :=
  velX_neg_theta J y θ

/-- Every negative-chirality thin phase wave configuration is an equilibrium of the identical
zero-drift zero-frequency swarmalator system for every population size $N \in \mathbb{N}$. -/
theorem isEquilibrium_thinPhaseWaveNegConfig (N : ℕ) (J K₁ K₂ C₁ C₂ C₃ : ℝ) :
    IsEquilibrium J K₁ K₂ 0 0 0
      (thinPhaseWaveNegConfig N C₁ C₂ C₃).1
      (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.1
      (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 := by
  have heq := isEquilibrium_thinPhaseWaveConfig N J K₁ K₂ C₁ C₂ (-C₃)
  have hθ : (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 =
      fun j ↦ -(thinPhaseWaveConfig N C₁ C₂ (-C₃)).2.2 j := by
    funext j
    simp only [thinPhaseWaveNegConfig_snd_snd, thinPhaseWaveConfig_snd_snd, thinWaveCoord_def]
    ring
  rw [isEquilibrium_iff] at heq ⊢
  simp only [thinPhaseWaveNegConfig_fst, thinPhaseWaveNegConfig_snd_fst]
  simp only [thinPhaseWaveConfig_fst, thinPhaseWaveConfig_snd_fst,
    thinPhaseWaveConfig_snd_snd] at heq
  rw [hθ, velX_neg_theta, velY_neg_theta, velTheta_neg_sign]
  refine ⟨heq.1, heq.2.1, ?_⟩
  ext i
  change -(velTheta K₁ K₂ 0 (thinWaveCoord N C₁) (thinWaveCoord N C₂) (thinWaveCoord N (-C₃)) i) =
    (0 : Fin N → ℝ) i
  rw [congrFun heq.2.2 i]
  simp

/-- For every $N \ge 3$, the positive-chirality thin phase wave configuration realizes the thin
phase wave rainbow order-parameter signature with $(S_1^+, S_1^-, T_1^+, T_1^-) = (0, 1, 0, 1)$. -/
theorem isThinPhaseWaveOrderParams_thinPhaseWaveConfig {N : ℕ} (hN : 3 ≤ N) (C₁ C₂ C₃ : ℝ) :
    let z := thinPhaseWaveConfig N C₁ C₂ C₃
    rainbowSPlus N 1 z.1 z.2.2 = 0 ∧
    rainbowSMinus N 1 z.1 z.2.2 = 1 ∧
    rainbowTPlus N 1 z.2.1 z.2.2 = 0 ∧
    rainbowTMinus N 1 z.2.1 z.2.2 = 1 ∧
    IsThinPhaseWaveOrderParams (rainbowSPlus N 1 z.1 z.2.2) (rainbowSMinus N 1 z.1 z.2.2)
      (rainbowTPlus N 1 z.2.1 z.2.2) (rainbowTMinus N 1 z.2.1 z.2.2) := by
  have hpos : 0 < N := by omega
  have hndvd : ¬ (N : ℤ) ∣ (2 * ((1 : ℕ) : ℤ)) := by
    simpa using not_dvd_two_of_three_le hN
  have hsp : rainbowSPlus N 1 (thinWaveCoord N C₁) (thinWaveCoord N C₃) = 0 := by
    rw [← norm_rainbowWPlus, rainbowWPlus_thinWaveCoord hpos 1 C₁ C₃,
      ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, norm_zero]
  have hsm : rainbowSMinus N 1 (thinWaveCoord N C₁) (thinWaveCoord N C₃) = 1 := by
    rw [← norm_rainbowWMinus, rainbowWMinus_thinWaveCoord hpos 1 C₁ C₃,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have htp : rainbowTPlus N 1 (thinWaveCoord N C₂) (thinWaveCoord N C₃) = 0 := by
    rw [← norm_rainbowZPlus, rainbowZPlus_def, ← rainbowWPlus_def,
      rainbowWPlus_thinWaveCoord hpos 1 C₂ C₃,
      ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, norm_zero]
  have htm : rainbowTMinus N 1 (thinWaveCoord N C₂) (thinWaveCoord N C₃) = 1 := by
    rw [← norm_rainbowZMinus, rainbowZMinus_def, ← rainbowWMinus_def,
      rainbowWMinus_thinWaveCoord hpos 1 C₂ C₃, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  dsimp only
  simp only [thinPhaseWaveConfig_fst, thinPhaseWaveConfig_snd_fst, thinPhaseWaveConfig_snd_snd]
  exact ⟨hsp, hsm, htp, htm, 1, one_pos, Or.inr ⟨hsp, hsm⟩, Or.inr ⟨htp, htm⟩⟩

/-- For every $N \ge 3$, the negative-chirality thin phase wave configuration realizes the thin
phase wave rainbow order-parameter signature with $(S_1^+, S_1^-, T_1^+, T_1^-) = (1, 0, 1, 0)$. -/
theorem isThinPhaseWaveOrderParams_thinPhaseWaveNegConfig {N : ℕ} (hN : 3 ≤ N) (C₁ C₂ C₃ : ℝ) :
    let z := thinPhaseWaveNegConfig N C₁ C₂ C₃
    rainbowSPlus N 1 z.1 z.2.2 = 1 ∧
    rainbowSMinus N 1 z.1 z.2.2 = 0 ∧
    rainbowTPlus N 1 z.2.1 z.2.2 = 1 ∧
    rainbowTMinus N 1 z.2.1 z.2.2 = 0 ∧
    IsThinPhaseWaveOrderParams (rainbowSPlus N 1 z.1 z.2.2) (rainbowSMinus N 1 z.1 z.2.2)
      (rainbowTPlus N 1 z.2.1 z.2.2) (rainbowTMinus N 1 z.2.1 z.2.2) := by
  have hpos : 0 < N := by omega
  have hndvd : ¬ (N : ℤ) ∣ (2 * ((1 : ℕ) : ℤ)) := by
    simpa using not_dvd_two_of_three_le hN
  have hsp : rainbowSPlus N 1 (thinWaveCoord N C₁) (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 = 1 := by
    rw [← norm_rainbowWPlus, rainbowWPlus_thinWaveCoord_neg hpos 1 C₁ C₂ C₃,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hsm :
      rainbowSMinus N 1 (thinWaveCoord N C₁) (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 = 0 := by
    rw [← norm_rainbowWMinus, rainbowWMinus_thinWaveCoord_neg hpos 1 C₁ C₂ C₃,
      ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, norm_zero]
  have htp : rainbowTPlus N 1 (thinWaveCoord N C₂) (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 = 1 := by
    rw [← norm_rainbowZPlus, rainbowZPlus_def, ← rainbowWPlus_def,
      show (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 =
        (thinPhaseWaveNegConfig N C₂ C₂ C₃).2.2 by funext j; rfl,
      rainbowWPlus_thinWaveCoord_neg hpos 1 C₂ C₂ C₃,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have htm :
      rainbowTMinus N 1 (thinWaveCoord N C₂) (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 = 0 := by
    rw [← norm_rainbowZMinus, rainbowZMinus_def, ← rainbowWMinus_def,
      show (thinPhaseWaveNegConfig N C₁ C₂ C₃).2.2 =
        (thinPhaseWaveNegConfig N C₂ C₂ C₃).2.2 by funext j; rfl,
      rainbowWMinus_thinWaveCoord_neg hpos 1 C₂ C₂ C₃,
      ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, norm_zero]
  dsimp only
  simp only [thinPhaseWaveNegConfig_fst, thinPhaseWaveNegConfig_snd_fst]
  exact ⟨hsp, hsm, htp, htm, 1, one_pos, Or.inl ⟨hsp, hsm⟩, Or.inl ⟨htp, htm⟩⟩

/-- At $N = 2$, the thin phase wave configuration degenerates to a $\pi$-separated full-sync
state with order-parameter signature $(1, 1, 1, 1)$. -/
theorem isFullSyncOrderParams_thinPhaseWaveConfig_two (C₁ C₂ C₃ : ℝ) :
    let z := thinPhaseWaveConfig 2 C₁ C₂ C₃
    IsFullSyncOrderParams (rainbowSPlus 2 1 z.1 z.2.2) (rainbowSMinus 2 1 z.1 z.2.2)
      (rainbowTPlus 2 1 z.2.1 z.2.2) (rainbowTMinus 2 1 z.2.1 z.2.2) := by
  have hdvd : ((2 : ℕ) : ℤ) ∣ (2 * ((1 : ℕ) : ℤ)) := ⟨1, by norm_num⟩
  have hsp : rainbowSPlus 2 1 (thinWaveCoord 2 C₁) (thinWaveCoord 2 C₃) = 1 := by
    rw [← norm_rainbowWPlus, rainbowWPlus_thinWaveCoord (by norm_num) 1 C₁ C₃,
      ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hsm : rainbowSMinus 2 1 (thinWaveCoord 2 C₁) (thinWaveCoord 2 C₃) = 1 := by
    rw [← norm_rainbowWMinus, rainbowWMinus_thinWaveCoord (by norm_num) 1 C₁ C₃,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have htp : rainbowTPlus 2 1 (thinWaveCoord 2 C₂) (thinWaveCoord 2 C₃) = 1 := by
    rw [← norm_rainbowZPlus, rainbowZPlus_def, ← rainbowWPlus_def,
      rainbowWPlus_thinWaveCoord (by norm_num) 1 C₂ C₃,
      ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have htm : rainbowTMinus 2 1 (thinWaveCoord 2 C₂) (thinWaveCoord 2 C₃) = 1 := by
    rw [← norm_rainbowZMinus, rainbowZMinus_def, ← rainbowWMinus_def,
      rainbowWMinus_thinWaveCoord (by norm_num) 1 C₂ C₃,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  exact ⟨hsp, hsm, htp, htm⟩

end Papers.arxiv_2504_16599
