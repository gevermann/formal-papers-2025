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

public import Papers.arxiv_2504_16599.Identical
public import Papers.arxiv_2504_16599.ThinPhaseWave

/-!
# Thick Phase Wave Torus-Grid Equilibria and Spectral Bistability Analysis

Formalization of the 2D torus-lattice stationary thick phase wave equilibria (Section 3.1 and
Section 3.2.4) and the identical-swarmalator spectral bistability, multistability, and
pairwise no-bistability theory (Sections 3.2.2–3.2.4 and Appendix A) of
Anwar–Sar–Carletti–Ghosh (`arXiv:2504.16599`).

## Main declarations

- **2D torus-grid thick phase wave equilibria**:
  `Papers.arxiv_2504_16599.thickPhaseWaveXGrid`, `thickPhaseWaveYGrid`,
  `isEquilibrium_thickPhaseWaveXGrid`, `isEquilibrium_thickPhaseWaveYGrid`,
  `isThickPhaseWaveOrderParams_thickPhaseWaveXGrid`,
  `isThickPhaseWaveOrderParams_thickPhaseWaveYGrid`.
- **Async + sync bistability**:
  `Papers.arxiv_2504_16599.async_and_sync_bistable_iff`,
  `repulsive_pairwise_of_async_and_sync_bistable`, `async_sync_bistable_benchmark`.
- **Async + thin phase wave bistability**:
  `Papers.arxiv_2504_16599.async_and_thinWave_bistable_iff`,
  `repulsive_pairwise_of_async_and_thinWave_bistable`, `async_thinWave_bistable_benchmark`.
- **Thin phase wave + sync bistability**:
  `Papers.arxiv_2504_16599.thinWave_and_sync_bistable_iff`,
  `repulsive_pairwise_of_thinWave_and_sync_bistable`, `thinWave_sync_bistable_benchmark`.
- **Thick phase wave coexistence benchmarks**:
  `Papers.arxiv_2504_16599.async_thickWave_bistable_benchmark`,
  `thickWave_thinWave_bistable_benchmark`.
- **Pairwise no-bistability and triple multistability**:
  `Papers.arxiv_2504_16599.pairwise_only_no_bistability`,
  `triple_multistability_witness`.

## Source correspondence

- Section 3.1 (thick phase wave) and Section 3.2.4: `thickPhaseWaveXGrid`, `thickPhaseWaveYGrid`,
  `isEquilibrium_thickPhaseWaveXGrid`, `isEquilibrium_thickPhaseWaveYGrid`,
  `isThickPhaseWaveOrderParams_thickPhaseWaveXGrid`,
  `isThickPhaseWaveOrderParams_thickPhaseWaveYGrid`.
- Section 3.2.2 and Appendix A.1 (Fig. 5):
  `async_and_sync_bistable_iff`, `repulsive_pairwise_of_async_and_sync_bistable`,
  `async_sync_bistable_benchmark`.
- Section 3.2.3 and Appendix A.2 (Figs. 6–7): `async_and_thinWave_bistable_iff`,
  `repulsive_pairwise_of_async_and_thinWave_bistable`, `async_thinWave_bistable_benchmark`,
  `thinWave_and_sync_bistable_iff`, `repulsive_pairwise_of_thinWave_and_sync_bistable`,
  `thinWave_sync_bistable_benchmark`.
- Appendix A.3 (Figs. 8–9): `async_thickWave_bistable_benchmark`,
  `thickWave_thinWave_bistable_benchmark`.
- Appendix A conclusion: `pairwise_only_no_bistability`,
  `triple_multistability_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics

/-! ### 1. 2D Torus-Grid Stationary Thick Phase Wave Equilibria -/

section ThickPhaseWaveGrid

/-- Two-dimensional $M \times M$ torus-grid thick phase wave configuration with phases correlated
to $x$: $x_{a,b} = \frac{2\pi a}{M} + C_1$, $y_{a,b} = \frac{2\pi b}{M} + C_2$,
$\theta_{a,b} = \frac{2\pi a}{M} + C_3$. -/
noncomputable def thickPhaseWaveXGrid (M : ℕ) (C₁ C₂ C₃ : ℝ) :
    (Fin (M * M) → ℝ) × (Fin (M * M) → ℝ) × (Fin (M * M) → ℝ) :=
  (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1,
   fun i ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm i).2,
   fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1)

/-- Two-dimensional $M \times M$ torus-grid thick phase wave configuration with phases correlated
to $y$: $x_{a,b} = \frac{2\pi a}{M} + C_1$, $y_{a,b} = \frac{2\pi b}{M} + C_2$,
$\theta_{a,b} = \frac{2\pi b}{M} + C_3$. -/
noncomputable def thickPhaseWaveYGrid (M : ℕ) (C₁ C₂ C₃ : ℝ) :
    (Fin (M * M) → ℝ) × (Fin (M * M) → ℝ) × (Fin (M * M) → ℝ) :=
  (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1,
   fun i ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm i).2,
   fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).2)

/-- Definitional expansion of `thickPhaseWaveXGrid`. -/
theorem thickPhaseWaveXGrid_def (M : ℕ) (C₁ C₂ C₃ : ℝ) :
    thickPhaseWaveXGrid M C₁ C₂ C₃ =
      (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1,
       fun i ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm i).2,
       fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) := rfl

/-- Definitional expansion of `thickPhaseWaveYGrid`. -/
theorem thickPhaseWaveYGrid_def (M : ℕ) (C₁ C₂ C₃ : ℝ) :
    thickPhaseWaveYGrid M C₁ C₂ C₃ =
      (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1,
       fun i ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm i).2,
       fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).2) := rfl

@[simp, grind =] theorem thickPhaseWaveXGrid_fst (M : ℕ) (C₁ C₂ C₃ : ℝ) (i : Fin (M * M)) :
    (thickPhaseWaveXGrid M C₁ C₂ C₃).1 i =
      thinWaveCoord M C₁ (finProdFinEquiv.symm i).1 := rfl

@[simp, grind =] theorem thickPhaseWaveXGrid_snd_fst (M : ℕ) (C₁ C₂ C₃ : ℝ) (i : Fin (M * M)) :
    (thickPhaseWaveXGrid M C₁ C₂ C₃).2.1 i =
      thinWaveCoord M C₂ (finProdFinEquiv.symm i).2 := rfl

@[simp, grind =] theorem thickPhaseWaveXGrid_snd_snd (M : ℕ) (C₁ C₂ C₃ : ℝ) (i : Fin (M * M)) :
    (thickPhaseWaveXGrid M C₁ C₂ C₃).2.2 i =
      thinWaveCoord M C₃ (finProdFinEquiv.symm i).1 := rfl

@[simp, grind =] theorem thickPhaseWaveYGrid_fst (M : ℕ) (C₁ C₂ C₃ : ℝ) (i : Fin (M * M)) :
    (thickPhaseWaveYGrid M C₁ C₂ C₃).1 i =
      thinWaveCoord M C₁ (finProdFinEquiv.symm i).1 := rfl

@[simp, grind =] theorem thickPhaseWaveYGrid_snd_fst (M : ℕ) (C₁ C₂ C₃ : ℝ) (i : Fin (M * M)) :
    (thickPhaseWaveYGrid M C₁ C₂ C₃).2.1 i =
      thinWaveCoord M C₂ (finProdFinEquiv.symm i).2 := rfl

@[simp, grind =] theorem thickPhaseWaveYGrid_snd_snd (M : ℕ) (C₁ C₂ C₃ : ℝ) (i : Fin (M * M)) :
    (thickPhaseWaveYGrid M C₁ C₂ C₃).2.2 i =
      thinWaveCoord M C₃ (finProdFinEquiv.symm i).2 := rfl

private lemma not_dvd_one_or_two_of_three_le {M : ℕ} (hM : 3 ≤ M) {m : ℕ}
    (hm : m = 1 ∨ m = 2) : ¬ (M : ℤ) ∣ (m : ℤ) := by
  intro ⟨k, hk⟩
  have hM0 : (0 : ℤ) < M := by omega
  have hm_pos : (0 : ℤ) < (m : ℤ) := by rcases hm with rfl | rfl <;> omega
  have hkpos : 0 < k := by nlinarith
  have hk_ge : (1 : ℤ) ≤ k := by omega
  have hle : (3 : ℤ) ≤ (m : ℤ) := by nlinarith
  rcases hm with rfl | rfl <;> omega

private lemma not_dvd_two_of_three_le' {M : ℕ} (hM : 3 ≤ M) : ¬ (M : ℤ) ∣ 2 :=
  not_dvd_one_or_two_of_three_le hM (Or.inr rfl)

private lemma kuramotoMeanField_grid_reparam {M : ℕ} (f : Fin M × Fin M → ℝ) :
    kuramotoMeanField (M * M) (fun j ↦ f (finProdFinEquiv.symm j)) =
      (((M : ℝ) * (M : ℝ))⁻¹ : ℂ) *
        ∑ a : Fin M, ∑ b : Fin M, Complex.exp (Complex.I * (f (a, b) : ℂ)) := by
  rw [kuramotoMeanField_def]
  have hcast : (((M * M : ℕ) : ℝ)⁻¹ : ℂ) = (((M : ℝ) * (M : ℝ))⁻¹ : ℂ) := by
    push_cast; rfl
  rw [hcast]
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ (fun p ↦ Complex.exp (Complex.I * (f p : ℂ)))
    (fun _ ↦ rfl)

private lemma rainbowWPlus_grid_same {M : ℕ} (hM : 3 ≤ M) (m : ℕ) (C₁ C₃ : ℝ) :
    rainbowWPlus (M * M) m (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) =
      if (M : ℤ) ∣ (2 * (m : ℤ)) then
        Complex.exp (Complex.I * (((m : ℝ) * (C₁ + C₃) : ℝ) : ℂ))
      else 0 := by
  have hM0 : 0 < M := by omega
  have : NeZero M := ⟨hM0.ne'⟩
  rw [rainbowWPlus_def, kuramotoMeanField_grid_reparam (fun p ↦ (m : ℝ) *
    (thinWaveCoord M C₁ p.1 + thinWaveCoord M C₃ p.1))]
  have hconst : ∀ a : Fin M, ∑ _b : Fin M,
      Complex.exp (Complex.I * (((m : ℝ) * (thinWaveCoord M C₁ a +
        thinWaveCoord M C₃ a) : ℝ) : ℂ)) =
      (M : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * (C₁ + C₃) : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((2 * (m : ℤ) : ℤ) : ℂ) * (a : ℂ) / (M : ℂ)) :=
    fun a ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    simp only [thinWaveCoord_def]
    push_cast
    ring
  simp_rw [hconst, ← Finset.mul_sum, sum_exp_two_pi_mul_int_div]
  split_ifs with hdvd
  · have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0.ne'
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp [hMC]
  · simp

private lemma rainbowWMinus_grid_same {M : ℕ} (hM : 0 < M) (m : ℕ) (C₁ C₃ : ℝ) :
    rainbowWMinus (M * M) m (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) =
      Complex.exp (Complex.I * (((m : ℝ) * (C₁ - C₃) : ℝ) : ℂ)) := by
  have hM2 : 0 < M * M := Nat.mul_pos hM hM
  rw [rainbowWMinus_def, show (fun i : Fin (M * M) ↦ (m : ℝ) *
      (thinWaveCoord M C₁ (finProdFinEquiv.symm i).1 -
        thinWaveCoord M C₃ (finProdFinEquiv.symm i).1)) =
      fun _ ↦ (m : ℝ) * (C₁ - C₃) by
        funext i; simp only [thinWaveCoord_def]; ring]
  exact kuramotoMeanField_const hM2 _

private lemma rainbowZPlus_thickX_eq_zero {M : ℕ} (hM : 3 ≤ M) {m : ℕ} (hm : m = 1 ∨ m = 2)
    (C₂ C₃ : ℝ) :
    rainbowZPlus (M * M) m (fun i ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm i).2)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) = 0 := by
  have hM0 : 0 < M := by omega
  have : NeZero M := ⟨hM0.ne'⟩
  have hndvd : ¬ (M : ℤ) ∣ (m : ℤ) := not_dvd_one_or_two_of_three_le hM hm
  rw [rainbowZPlus_def, kuramotoMeanField_grid_reparam (fun p ↦ (m : ℝ) *
    (thinWaveCoord M C₂ p.2 + thinWaveCoord M C₃ p.1))]
  have hrow : ∀ a : Fin M, ∑ b : Fin M,
      Complex.exp (Complex.I * (((m : ℝ) * (thinWaveCoord M C₂ b +
        thinWaveCoord M C₃ a) : ℝ) : ℂ)) = 0 := fun a ↦ by
    have harg : ∀ b : Fin M, Complex.I * (((m : ℝ) * (thinWaveCoord M C₂ b +
        thinWaveCoord M C₃ a) : ℝ) : ℂ) =
        Complex.I * (((m : ℝ) * (C₂ + thinWaveCoord M C₃ a) : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (b : ℂ) / (M : ℂ) := fun b ↦ by
      simp only [thinWaveCoord_def]; push_cast; ring
    simp_rw [harg, Complex.exp_add, ← Finset.mul_sum, sum_exp_two_pi_mul_int_div,
      ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, mul_zero]
  have hsum0 : ∑ a : Fin M, ∑ b : Fin M, Complex.exp (Complex.I *
      (((m : ℝ) * (thinWaveCoord M C₂ b + thinWaveCoord M C₃ a) : ℝ) : ℂ)) = 0 := by
    simp only [hrow, Finset.sum_const_zero]
  rw [hsum0, mul_zero]

private lemma rainbowZMinus_thickX_eq_zero {M : ℕ} (hM : 3 ≤ M) {m : ℕ} (hm : m = 1 ∨ m = 2)
    (C₂ C₃ : ℝ) :
    rainbowZMinus (M * M) m (fun i ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm i).2)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) = 0 := by
  have hM0 : 0 < M := by omega
  have : NeZero M := ⟨hM0.ne'⟩
  have hndvd : ¬ (M : ℤ) ∣ (m : ℤ) := not_dvd_one_or_two_of_three_le hM hm
  rw [rainbowZMinus_def, kuramotoMeanField_grid_reparam (fun p ↦ (m : ℝ) *
    (thinWaveCoord M C₂ p.2 - thinWaveCoord M C₃ p.1))]
  have hrow : ∀ a : Fin M, ∑ b : Fin M,
      Complex.exp (Complex.I * (((m : ℝ) * (thinWaveCoord M C₂ b -
        thinWaveCoord M C₃ a) : ℝ) : ℂ)) = 0 := fun a ↦ by
    have harg : ∀ b : Fin M, Complex.I * (((m : ℝ) * (thinWaveCoord M C₂ b -
        thinWaveCoord M C₃ a) : ℝ) : ℂ) =
        Complex.I * (((m : ℝ) * (C₂ - thinWaveCoord M C₃ a) : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (b : ℂ) / (M : ℂ) := fun b ↦ by
      simp only [thinWaveCoord_def]; push_cast; ring
    simp_rw [harg, Complex.exp_add, ← Finset.mul_sum, sum_exp_two_pi_mul_int_div,
      ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, mul_zero]
  have hsum0 : ∑ a : Fin M, ∑ b : Fin M, Complex.exp (Complex.I *
      (((m : ℝ) * (thinWaveCoord M C₂ b - thinWaveCoord M C₃ a) : ℝ) : ℂ)) = 0 := by
    simp only [hrow, Finset.sum_const_zero]
  rw [hsum0, mul_zero]

private lemma wPlus_one_thickX_eq_zero {M : ℕ} (hM : 3 ≤ M) (C₁ C₃ : ℝ) :
    rainbowWPlus (M * M) 1 (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) = 0 := by
  rw [rainbowWPlus_grid_same hM 1 C₁ C₃]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) (not_dvd_two_of_three_le' hM)

private lemma wPlus_two_im_zero_thickX {M : ℕ} (hM : 3 ≤ M) (C₁ C₃ : ℝ) (i : Fin (M * M)) :
    (rainbowWPlus (M * M) 2 (fun j ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm j).1)
        (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1) *
      star (rainbowWPlus (M * M) 1 (fun j ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm j).1)
        (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1)) *
      Complex.exp (-Complex.I *
        ((thinWaveCoord M C₁ (finProdFinEquiv.symm i).1 +
          thinWaveCoord M C₃ (finProdFinEquiv.symm i).1 : ℝ) : ℂ))).im = 0 := by
  rw [wPlus_one_thickX_eq_zero hM C₁ C₃]
  simp

private lemma wMinus_one_im_zero_thickX {M : ℕ} (hM : 0 < M) (C₁ C₃ : ℝ) (i : Fin (M * M)) :
    (rainbowWMinus (M * M) 1 (fun j ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm j).1)
        (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1) *
      Complex.exp (-Complex.I *
        ((thinWaveCoord M C₁ (finProdFinEquiv.symm i).1 -
          thinWaveCoord M C₃ (finProdFinEquiv.symm i).1 : ℝ) : ℂ))).im = 0 := by
  rw [rainbowWMinus_grid_same hM 1 C₁ C₃]
  simp only [Nat.cast_one, one_mul, ← Complex.exp_add]
  have harg : Complex.I * ((C₁ - C₃ : ℝ) : ℂ) + -Complex.I *
      ((thinWaveCoord M C₁ (finProdFinEquiv.symm i).1 -
        thinWaveCoord M C₃ (finProdFinEquiv.symm i).1 : ℝ) : ℂ) = 0 := by
    simp only [thinWaveCoord_def]; push_cast; ring
  rw [harg, Complex.exp_zero, Complex.one_im]

private lemma wMinus_two_im_zero_thickX {M : ℕ} (hM : 0 < M) (C₁ C₃ : ℝ) (i : Fin (M * M)) :
    (rainbowWMinus (M * M) 2 (fun j ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm j).1)
        (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1) *
      star (rainbowWMinus (M * M) 1 (fun j ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm j).1)
        (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1)) *
      Complex.exp (-Complex.I *
        ((thinWaveCoord M C₁ (finProdFinEquiv.symm i).1 -
          thinWaveCoord M C₃ (finProdFinEquiv.symm i).1 : ℝ) : ℂ))).im = 0 := by
  rw [rainbowWMinus_grid_same hM 2 C₁ C₃, rainbowWMinus_grid_same hM 1 C₁ C₃]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have harg : Complex.I * (((2 : ℝ) * (C₁ - C₃) : ℝ) : ℂ) +
      (-Complex.I * ((C₁ - C₃ : ℝ) : ℂ)) +
      -Complex.I * ((thinWaveCoord M C₁ (finProdFinEquiv.symm i).1 -
        thinWaveCoord M C₃ (finProdFinEquiv.symm i).1 : ℝ) : ℂ) = 0 := by
    simp only [thinWaveCoord_def]; push_cast; ring
  rw [harg, Complex.exp_zero, Complex.one_im]

/-- Every $M \times M$ torus-grid $x$-correlated thick phase wave configuration (`3 ≤ M`) is an
equilibrium of the zero-drift zero-frequency identical swarmalator system for all couplings
`(J, K₁, K₂)`. -/
theorem isEquilibrium_thickPhaseWaveXGrid {M : ℕ} (hM : 3 ≤ M) (J K₁ K₂ C₁ C₂ C₃ : ℝ) :
    let z := thickPhaseWaveXGrid M C₁ C₂ C₃
    IsEquilibrium J K₁ K₂ 0 0 0 z.1 z.2.1 z.2.2 := by
  dsimp only
  rw [isEquilibrium_iff_forall]
  intro i
  simp only [thickPhaseWaveXGrid_def]
  have hz1p : rainbowZPlus (M * M) 1 (fun j ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm j).2)
      (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1) = 0 :=
    rainbowZPlus_thickX_eq_zero hM (Or.inl rfl) C₂ C₃
  have hz1m : rainbowZMinus (M * M) 1 (fun j ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm j).2)
      (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1) = 0 :=
    rainbowZMinus_thickX_eq_zero hM (Or.inl rfl) C₂ C₃
  have hz2p : rainbowZPlus (M * M) 2 (fun j ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm j).2)
      (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1) = 0 :=
    rainbowZPlus_thickX_eq_zero hM (Or.inr rfl) C₂ C₃
  have hz2m : rainbowZMinus (M * M) 2 (fun j ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm j).2)
      (fun j ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm j).1) = 0 :=
    rainbowZMinus_thickX_eq_zero hM (Or.inr rfl) C₂ C₃
  have hw1p := wPlus_one_thickX_eq_zero hM C₁ C₃
  have hM0 : 0 < M := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [velX_eq_rainbowOrderParam, hw1p, wMinus_one_im_zero_thickX hM0 C₁ C₃ i]
    simp
  · rw [velY_eq_rainbowOrderParam, hz1p, hz1m]
    simp
  · have hw2p := wPlus_two_im_zero_thickX hM C₁ C₃ i
    have hw1m := wMinus_one_im_zero_thickX hM0 C₁ C₃ i
    have hw2m := wMinus_two_im_zero_thickX hM0 C₁ C₃ i
    rw [velTheta_eq_rainbowOrderParam, hw2p, hw1m, hw2m, hw1p,
      hz1p, hz1m, hz2p, hz2m]
    simp

/-- For every `3 ≤ M`, `thickPhaseWaveXGrid` realizes the thick phase wave rainbow order-parameter
signature with `(S₁⁺, S₁⁻, T₁⁺, T₁⁻) = (0, 1, 0, 0)`. -/
theorem isThickPhaseWaveOrderParams_thickPhaseWaveXGrid {M : ℕ} (hM : 3 ≤ M) (C₁ C₂ C₃ : ℝ) :
    let z := thickPhaseWaveXGrid M C₁ C₂ C₃
    rainbowSPlus (M * M) 1 z.1 z.2.2 = 0 ∧
    rainbowSMinus (M * M) 1 z.1 z.2.2 = 1 ∧
    rainbowTPlus (M * M) 1 z.2.1 z.2.2 = 0 ∧
    rainbowTMinus (M * M) 1 z.2.1 z.2.2 = 0 ∧
    IsThickPhaseWaveOrderParams (rainbowSPlus (M * M) 1 z.1 z.2.2)
      (rainbowSMinus (M * M) 1 z.1 z.2.2) (rainbowTPlus (M * M) 1 z.2.1 z.2.2)
      (rainbowTMinus (M * M) 1 z.2.1 z.2.2) := by
  dsimp only
  simp only [thickPhaseWaveXGrid_def]
  have hM0 : 0 < M := by omega
  have hsp : rainbowSPlus (M * M) 1 (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) = 0 := by
    rw [← norm_rainbowWPlus, wPlus_one_thickX_eq_zero hM C₁ C₃, norm_zero]
  have hsm : rainbowSMinus (M * M) 1 (fun i ↦ thinWaveCoord M C₁ (finProdFinEquiv.symm i).1)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) = 1 := by
    rw [← norm_rainbowWMinus, rainbowWMinus_grid_same hM0 1 C₁ C₃, Nat.cast_one, one_mul,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have htp : rainbowTPlus (M * M) 1 (fun i ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm i).2)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) = 0 := by
    rw [← norm_rainbowZPlus, rainbowZPlus_thickX_eq_zero hM (Or.inl rfl) C₂ C₃, norm_zero]
  have htm : rainbowTMinus (M * M) 1 (fun i ↦ thinWaveCoord M C₂ (finProdFinEquiv.symm i).2)
      (fun i ↦ thinWaveCoord M C₃ (finProdFinEquiv.symm i).1) = 0 := by
    rw [← norm_rainbowZMinus, rainbowZMinus_thickX_eq_zero hM (Or.inl rfl) C₂ C₃, norm_zero]
  exact ⟨hsp, hsm, htp, htm, 1, one_pos, Or.inr (Or.inl ⟨hsp, hsm, htp, htm⟩)⟩

private def gridSwapEquiv (M : ℕ) : Fin (M * M) ≃ Fin (M * M) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin M) (Fin M)).trans finProdFinEquiv)

private lemma gridSwap_fst_eq {M : ℕ} (i : Fin (M * M)) :
    (finProdFinEquiv.symm (gridSwapEquiv M i)).1 = (finProdFinEquiv.symm i).2 := by
  dsimp [gridSwapEquiv]
  rw [Equiv.symm_apply_apply]
  rfl

private lemma gridSwap_snd_eq {M : ℕ} (i : Fin (M * M)) :
    (finProdFinEquiv.symm (gridSwapEquiv M i)).2 = (finProdFinEquiv.symm i).1 := by
  dsimp [gridSwapEquiv]
  rw [Equiv.symm_apply_apply]
  rfl

private lemma thickY_eq_thickX_comp_swap (M : ℕ) (C₁ C₂ C₃ : ℝ) :
    (thickPhaseWaveYGrid M C₁ C₂ C₃).1 =
      (thickPhaseWaveXGrid M C₂ C₁ C₃).2.1 ∘ gridSwapEquiv M ∧
    (thickPhaseWaveYGrid M C₁ C₂ C₃).2.1 =
      (thickPhaseWaveXGrid M C₂ C₁ C₃).1 ∘ gridSwapEquiv M ∧
    (thickPhaseWaveYGrid M C₁ C₂ C₃).2.2 =
      (thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simp only [thickPhaseWaveYGrid_fst, Function.comp_apply, thickPhaseWaveXGrid_snd_fst,
      gridSwap_snd_eq]
  · simp only [thickPhaseWaveYGrid_snd_fst, Function.comp_apply, thickPhaseWaveXGrid_fst,
      gridSwap_fst_eq]
  · simp only [thickPhaseWaveYGrid_snd_snd, Function.comp_apply, thickPhaseWaveXGrid_snd_snd,
      gridSwap_fst_eq]

private lemma velX_comp_equiv {N : ℕ} (J : ℝ) (x θ : Fin N → ℝ) (e : Fin N ≃ Fin N) (i : Fin N) :
    velX J 0 (x ∘ e) (θ ∘ e) i = velX J 0 x θ (e i) := by
  simp only [velX_def, Pi.zero_apply, zero_add, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv e _ (fun j ↦ Real.sin (x j - x (e i)) * Real.cos (θ j - θ (e i)))
    (fun _ ↦ rfl)

private lemma velTheta_swap_comp_equiv {N : ℕ} (K₁ K₂ : ℝ) (x y θ : Fin N → ℝ)
    (e : Fin N ≃ Fin N) (i : Fin N) :
    velTheta K₁ K₂ 0 (y ∘ e) (x ∘ e) (θ ∘ e) i = velTheta K₁ K₂ 0 x y θ (e i) := by
  simp only [velTheta_def, Pi.zero_apply, zero_add, Function.comp_apply]
  congr 1
  · congr 1
    exact Fintype.sum_equiv e _ (fun j ↦ Real.sin (θ j - θ (e i)) *
      (Real.cos (x j - x (e i)) + Real.cos (y j - y (e i)))) (fun _ ↦ by rw [add_comm])
  · congr 1
    refine Fintype.sum_equiv e _ (fun j ↦ ∑ k : Fin N, Real.sin (2 * θ j - θ k - θ (e i)) *
      (Real.cos (2 * x j - x k - x (e i)) + Real.cos (2 * y j - y k - y (e i)))) fun j ↦ ?_
    exact Fintype.sum_equiv e _ (fun k ↦ Real.sin (2 * θ (e j) - θ k - θ (e i)) *
      (Real.cos (2 * x (e j) - x k - x (e i)) + Real.cos (2 * y (e j) - y k - y (e i))))
      fun k ↦ by rw [add_comm (Real.cos (2 * x (e j) - x (e k) - x (e i)))]

private lemma kuramotoMeanField_comp_equiv {N : ℕ} (ϕ : Fin N → ℝ) (e : Fin N ≃ Fin N) :
    kuramotoMeanField N (ϕ ∘ e) = kuramotoMeanField N ϕ := by
  rw [kuramotoMeanField_def, kuramotoMeanField_def]
  congr 1
  exact Fintype.sum_equiv e _ (fun j ↦ Complex.exp (Complex.I * (ϕ j : ℂ))) (fun _ ↦ rfl)

/-- Every $M \times M$ torus-grid $y$-correlated thick phase wave configuration (`3 ≤ M`) is an
equilibrium of the zero-drift zero-frequency identical swarmalator system for all couplings
`(J, K₁, K₂)`. -/
theorem isEquilibrium_thickPhaseWaveYGrid {M : ℕ} (hM : 3 ≤ M) (J K₁ K₂ C₁ C₂ C₃ : ℝ) :
    let z := thickPhaseWaveYGrid M C₁ C₂ C₃
    IsEquilibrium J K₁ K₂ 0 0 0 z.1 z.2.1 z.2.2 := by
  have heq := isEquilibrium_thickPhaseWaveXGrid hM J K₁ K₂ C₂ C₁ C₃
  dsimp only at heq ⊢
  rcases thickY_eq_thickX_comp_swap M C₁ C₂ C₃ with ⟨hx, hy, hθ⟩
  rw [isEquilibrium_iff_forall] at heq ⊢
  intro i
  rw [hx, hy, hθ]
  have hi := heq (gridSwapEquiv M i)
  refine ⟨?_, ?_, ?_⟩
  · rw [velX_comp_equiv]; exact hi.2.1
  · rw [velY_eq_velX, velX_comp_equiv]; exact hi.1
  · rw [velTheta_swap_comp_equiv]; exact hi.2.2

/-- For every `3 ≤ M`, `thickPhaseWaveYGrid` realizes the thick phase wave rainbow order-parameter
signature with `(S₁⁺, S₁⁻, T₁⁺, T₁⁻) = (0, 0, 0, 1)`. -/
theorem isThickPhaseWaveOrderParams_thickPhaseWaveYGrid {M : ℕ} (hM : 3 ≤ M) (C₁ C₂ C₃ : ℝ) :
    let z := thickPhaseWaveYGrid M C₁ C₂ C₃
    rainbowSPlus (M * M) 1 z.1 z.2.2 = 0 ∧
    rainbowSMinus (M * M) 1 z.1 z.2.2 = 0 ∧
    rainbowTPlus (M * M) 1 z.2.1 z.2.2 = 0 ∧
    rainbowTMinus (M * M) 1 z.2.1 z.2.2 = 1 ∧
    IsThickPhaseWaveOrderParams (rainbowSPlus (M * M) 1 z.1 z.2.2)
      (rainbowSMinus (M * M) 1 z.1 z.2.2) (rainbowTPlus (M * M) 1 z.2.1 z.2.2)
      (rainbowTMinus (M * M) 1 z.2.1 z.2.2) := by
  have hop := isThickPhaseWaveOrderParams_thickPhaseWaveXGrid hM C₂ C₁ C₃
  dsimp only at hop ⊢
  rcases thickY_eq_thickX_comp_swap M C₁ C₂ C₃ with ⟨hx, hy, hθ⟩
  rw [hx, hy, hθ]
  have hsp : rainbowSPlus (M * M) 1 ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.1 ∘ gridSwapEquiv M)
      ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M) = 0 := by
    rw [rainbowSPlus_def, kuramotoOrderParam_def, show (fun j ↦ ((1 : ℕ) : ℝ) *
        (((thickPhaseWaveXGrid M C₂ C₁ C₃).2.1 ∘ gridSwapEquiv M) j +
          ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M) j)) =
        (fun j ↦ ((1 : ℕ) : ℝ) * ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.1 j +
          (thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 j)) ∘ gridSwapEquiv M by rfl,
      kuramotoMeanField_comp_equiv, ← kuramotoOrderParam_def, ← rainbowTPlus_def]
    exact hop.2.2.1
  have hsm : rainbowSMinus (M * M) 1 ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.1 ∘ gridSwapEquiv M)
      ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M) = 0 := by
    rw [rainbowSMinus_def, kuramotoOrderParam_def, show (fun j ↦ ((1 : ℕ) : ℝ) *
        (((thickPhaseWaveXGrid M C₂ C₁ C₃).2.1 ∘ gridSwapEquiv M) j -
          ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M) j)) =
        (fun j ↦ ((1 : ℕ) : ℝ) * ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.1 j -
          (thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 j)) ∘ gridSwapEquiv M by rfl,
      kuramotoMeanField_comp_equiv, ← kuramotoOrderParam_def, ← rainbowTMinus_def]
    exact hop.2.2.2.1
  have htp : rainbowTPlus (M * M) 1 ((thickPhaseWaveXGrid M C₂ C₁ C₃).1 ∘ gridSwapEquiv M)
      ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M) = 0 := by
    rw [rainbowTPlus_def, kuramotoOrderParam_def, show (fun j ↦ ((1 : ℕ) : ℝ) *
        (((thickPhaseWaveXGrid M C₂ C₁ C₃).1 ∘ gridSwapEquiv M) j +
          ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M) j)) =
        (fun j ↦ ((1 : ℕ) : ℝ) * ((thickPhaseWaveXGrid M C₂ C₁ C₃).1 j +
          (thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 j)) ∘ gridSwapEquiv M by rfl,
      kuramotoMeanField_comp_equiv, ← kuramotoOrderParam_def, ← rainbowSPlus_def]
    exact hop.1
  have htm : rainbowTMinus (M * M) 1 ((thickPhaseWaveXGrid M C₂ C₁ C₃).1 ∘ gridSwapEquiv M)
      ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M) = 1 := by
    rw [rainbowTMinus_def, kuramotoOrderParam_def, show (fun j ↦ ((1 : ℕ) : ℝ) *
        (((thickPhaseWaveXGrid M C₂ C₁ C₃).1 ∘ gridSwapEquiv M) j -
          ((thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 ∘ gridSwapEquiv M) j)) =
        (fun j ↦ ((1 : ℕ) : ℝ) * ((thickPhaseWaveXGrid M C₂ C₁ C₃).1 j -
          (thickPhaseWaveXGrid M C₂ C₁ C₃).2.2 j)) ∘ gridSwapEquiv M by rfl,
      kuramotoMeanField_comp_equiv, ← kuramotoOrderParam_def, ← rainbowSMinus_def]
    exact hop.2.1
  exact ⟨hsp, hsm, htp, htm, 1, one_pos, Or.inr (Or.inr (Or.inr ⟨hsp, hsm, htp, htm⟩))⟩

end ThickPhaseWaveGrid

/-! ### 2. Spectral Bistability, Pairwise No-Bistability, and Triple Multistability -/

section Bistability

/-- Exact parameter characterization of simultaneous stability of the continuum async state and
the transverse sync state (`2 ≤ N`): `0 < J ∧ J + K₁ < 0 ∧ 0 < K₁ + K₂`. -/
theorem async_and_sync_bistable_iff {N : ℕ} (hN : 2 ≤ N) (J K₁ K₂ : ℝ) :
    IsContinuumAsyncStable J K₁ K₂ ∧ IsSyncTransverselyStable N J K₁ K₂ ↔
      0 < J ∧ J + K₁ < 0 ∧ 0 < K₁ + K₂ := by
  rw [isContinuumAsyncStable_iff, isSyncTransverselyStable_iff hN]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Simultaneous async and sync stability forces repulsive pairwise phase coupling `K₁ < 0` and
dominating attractive higher-order phase coupling `0 < K₂` with `|K₁| < |K₂|`. -/
theorem repulsive_pairwise_of_async_and_sync_bistable {N : ℕ} (hN : 2 ≤ N) {J K₁ K₂ : ℝ}
    (hasync : IsContinuumAsyncStable J K₁ K₂) (hsync : IsSyncTransverselyStable N J K₁ K₂) :
    K₁ < 0 ∧ 0 < K₂ ∧ |K₁| < |K₂| := by
  obtain ⟨hJ, hJK1, hK12⟩ := (async_and_sync_bistable_iff hN J K₁ K₂).mp ⟨hasync, hsync⟩
  have hK1 : K₁ < 0 := by linarith
  have hK2 : 0 < K₂ := by linarith
  rw [abs_of_neg hK1, abs_of_pos hK2]
  exact ⟨hK1, hK2, by linarith⟩

/-- Concrete benchmark for async + sync bistability at `(J, K₁, K₂) = (1, -2, 3)`. -/
theorem async_sync_bistable_benchmark :
    IsContinuumAsyncStable 1 (-2) 3 ∧ ∀ N : ℕ, 2 ≤ N → IsSyncTransverselyStable N 1 (-2) 3 := by
  refine ⟨(isContinuumAsyncStable_iff 1 (-2) 3).mpr (by norm_num), fun N hN ↦ ?_⟩
  exact ((async_and_sync_bistable_iff hN 1 (-2) 3).mpr (by norm_num)).2

/-- Exact parameter characterization of simultaneous stability of the continuum async state and
the thin phase wave state (`5 ≤ N`). -/
theorem async_and_thinWave_bistable_iff {N : ℕ} (hN : 5 ≤ N) (J K₁ K₂ : ℝ) :
    IsContinuumAsyncStable J K₁ K₂ ∧ IsThinWaveSpectrallyStable N J K₁ K₂ ↔
      0 < J ∧ J + K₁ < 0 ∧ -J < 2 * (K₁ + K₂) ∧ 2 * K₁ + K₂ < 0 ∧ -J < 2 * (K₁ + 2 * K₂) := by
  rw [isContinuumAsyncStable_iff, isThinWaveSpectrallyStable_iff hN]
  tauto

/-- Simultaneous async and thin phase wave stability (`5 ≤ N`) forces repulsive pairwise phase
coupling `K₁ < 0` and attractive higher-order phase coupling `0 < K₂`. -/
theorem repulsive_pairwise_of_async_and_thinWave_bistable {N : ℕ} (hN : 5 ≤ N) {J K₁ K₂ : ℝ}
    (hasync : IsContinuumAsyncStable J K₁ K₂) (hthin : IsThinWaveSpectrallyStable N J K₁ K₂) :
    K₁ < 0 ∧ 0 < K₂ := by
  obtain ⟨hJ, hJK1, _, _, h56⟩ := (async_and_thinWave_bistable_iff hN J K₁ K₂).mp ⟨hasync, hthin⟩
  exact ⟨by linarith, by linarith⟩

/-- Concrete benchmark for async + thin phase wave bistability at
`(J, K₁, K₂) = (1 / 2, -1, 4 / 5)`. -/
theorem async_thinWave_bistable_benchmark :
    IsContinuumAsyncStable (1 / 2) (-1) (4 / 5) ∧
      ∀ N : ℕ, 5 ≤ N → IsThinWaveSpectrallyStable N (1 / 2) (-1) (4 / 5) := by
  refine ⟨(isContinuumAsyncStable_iff (1 / 2) (-1) (4 / 5)).mpr (by norm_num), fun N hN ↦ ?_⟩
  exact ((async_and_thinWave_bistable_iff hN (1 / 2) (-1) (4 / 5)).mpr (by norm_num)).2

/-- Exact parameter characterization of simultaneous stability of the thin phase wave state and
the transverse sync state (`5 ≤ N`): `0 < J ∧ 0 < K₁ + K₂ ∧ 2 * K₁ + K₂ < 0`. -/
theorem thinWave_and_sync_bistable_iff {N : ℕ} (hN : 5 ≤ N) (J K₁ K₂ : ℝ) :
    IsThinWaveSpectrallyStable N J K₁ K₂ ∧ IsSyncTransverselyStable N J K₁ K₂ ↔
      0 < J ∧ 0 < K₁ + K₂ ∧ 2 * K₁ + K₂ < 0 := by
  have hN2 : 2 ≤ N := by omega
  rw [isThinWaveSpectrallyStable_iff hN, isSyncTransverselyStable_iff hN2]
  constructor
  · rintro ⟨⟨hJ, _, h212, _⟩, ⟨_, hK12⟩⟩
    exact ⟨hJ, hK12, h212⟩
  · rintro ⟨hJ, hK12, h212⟩
    have hK1 : K₁ < 0 := by linarith
    have hK2 : 0 < K₂ := by linarith
    exact ⟨⟨hJ, by linarith, h212, by linarith⟩, ⟨hJ, hK12⟩⟩

/-- Simultaneous thin phase wave and sync stability (`5 ≤ N`) forces repulsive pairwise phase
coupling `K₁ < 0` and dominating attractive higher-order phase coupling `0 < K₂` with
`|K₁| < |K₂|`. -/
theorem repulsive_pairwise_of_thinWave_and_sync_bistable {N : ℕ} (hN : 5 ≤ N) {J K₁ K₂ : ℝ}
    (hthin : IsThinWaveSpectrallyStable N J K₁ K₂)
    (hsync : IsSyncTransverselyStable N J K₁ K₂) : K₁ < 0 ∧ 0 < K₂ ∧ |K₁| < |K₂| := by
  obtain ⟨_, hK12, h212⟩ := (thinWave_and_sync_bistable_iff hN J K₁ K₂).mp ⟨hthin, hsync⟩
  have hK1 : K₁ < 0 := by linarith
  have hK2 : 0 < K₂ := by linarith
  rw [abs_of_neg hK1, abs_of_pos hK2]
  exact ⟨hK1, hK2, by linarith⟩

/-- Concrete benchmark for thin phase wave + sync bistability at `(J, K₁, K₂) = (3, -1, 6 / 5)`. -/
theorem thinWave_sync_bistable_benchmark :
    ∀ N : ℕ, 5 ≤ N →
      IsThinWaveSpectrallyStable N 3 (-1) (6 / 5) ∧
      IsSyncTransverselyStable N 3 (-1) (6 / 5) :=
  fun _ hN ↦ (thinWave_and_sync_bistable_iff hN 3 (-1) (6 / 5)).mpr (by norm_num)

/-- Coexistence benchmark at `(J, K₁, K₂) = (-1, 4 / 5, 2)`: the continuum async state is stable
simultaneously with stationary 2D torus-grid thick phase wave equilibria for all `3 ≤ M`. -/
theorem async_thickWave_bistable_benchmark :
    IsContinuumAsyncStable (-1) (4 / 5) 2 ∧
      ∀ (M : ℕ), 3 ≤ M → ∀ (C₁ C₂ C₃ : ℝ),
        let z := thickPhaseWaveXGrid M C₁ C₂ C₃
        IsEquilibrium (-1) (4 / 5) 2 0 0 0 z.1 z.2.1 z.2.2 ∧
        IsThickPhaseWaveOrderParams (rainbowSPlus (M * M) 1 z.1 z.2.2)
          (rainbowSMinus (M * M) 1 z.1 z.2.2) (rainbowTPlus (M * M) 1 z.2.1 z.2.2)
          (rainbowTMinus (M * M) 1 z.2.1 z.2.2) := by
  refine ⟨(isContinuumAsyncStable_iff (-1) (4 / 5) 2).mpr (by norm_num), fun M hM C₁ C₂ C₃ ↦ ?_⟩
  exact ⟨isEquilibrium_thickPhaseWaveXGrid hM (-1) (4 / 5) 2 C₁ C₂ C₃,
    (isThickPhaseWaveOrderParams_thickPhaseWaveXGrid hM C₁ C₂ C₃).2.2.2.2⟩

/-- Coexistence benchmark at `(J, K₁, K₂) = (3 / 2, -1, 3 / 10)`: the thin phase wave state is
spectrally stable for all `5 ≤ N` simultaneously with stationary 2D torus-grid thick phase wave
equilibria for all `3 ≤ M`. -/
theorem thickWave_thinWave_bistable_benchmark :
    (∀ N : ℕ, 5 ≤ N → IsThinWaveSpectrallyStable N (3 / 2) (-1) (3 / 10)) ∧
      ∀ (M : ℕ), 3 ≤ M → ∀ (C₁ C₂ C₃ : ℝ),
        let z := thickPhaseWaveXGrid M C₁ C₂ C₃
        IsEquilibrium (3 / 2) (-1) (3 / 10) 0 0 0 z.1 z.2.1 z.2.2 ∧
        IsThickPhaseWaveOrderParams (rainbowSPlus (M * M) 1 z.1 z.2.2)
          (rainbowSMinus (M * M) 1 z.1 z.2.2) (rainbowTPlus (M * M) 1 z.2.1 z.2.2)
          (rainbowTMinus (M * M) 1 z.2.1 z.2.2) := by
  refine ⟨fun N hN ↦ (isThinWaveSpectrallyStable_iff hN (3 / 2) (-1) (3 / 10)).mpr (by norm_num),
    fun M hM C₁ C₂ C₃ ↦ ?_⟩
  exact ⟨isEquilibrium_thickPhaseWaveXGrid hM (3 / 2) (-1) (3 / 10) C₁ C₂ C₃,
    (isThickPhaseWaveOrderParams_thickPhaseWaveXGrid hM C₁ C₂ C₃).2.2.2.2⟩

/-- Complete absence of spectral bistability in the purely pairwise model (`K₂ = 0`): for all
couplings `(J, K₁)`, no pair among continuum async, thin phase wave, and transverse sync can be
simultaneously stable. -/
theorem pairwise_only_no_bistability (J K₁ : ℝ) :
    (∀ {N : ℕ}, 2 ≤ N → ¬ (IsContinuumAsyncStable J K₁ 0 ∧ IsSyncTransverselyStable N J K₁ 0)) ∧
    (∀ {N : ℕ}, 5 ≤ N → ¬ (IsContinuumAsyncStable J K₁ 0 ∧ IsThinWaveSpectrallyStable N J K₁ 0)) ∧
    (∀ {N : ℕ}, 5 ≤ N →
      ¬ (IsThinWaveSpectrallyStable N J K₁ 0 ∧ IsSyncTransverselyStable N J K₁ 0)) := by
  refine ⟨fun {N} hN ⟨ha, hs⟩ ↦ ?_, fun {N} hN ⟨ha, ht⟩ ↦ ?_, fun {N} hN ⟨ht, hs⟩ ↦ ?_⟩
  · have h := (repulsive_pairwise_of_async_and_sync_bistable hN ha hs).2.1
    linarith
  · have h := (repulsive_pairwise_of_async_and_thinWave_bistable hN ha ht).2
    linarith
  · have h := (repulsive_pairwise_of_thinWave_and_sync_bistable hN ht hs).2.1
    linarith

/-- Higher-order triple multistability witness: at `(J, K₁, K₂) = (1, -2, 5 / 2)`, the continuum
async state, the thin phase wave state, and the transverse sync state are all simultaneously
spectrally stable for every `5 ≤ N`. -/
theorem triple_multistability_witness :
    ∀ N : ℕ, 5 ≤ N →
      IsContinuumAsyncStable 1 (-2) (5 / 2) ∧
      IsThinWaveSpectrallyStable N 1 (-2) (5 / 2) ∧
      IsSyncTransverselyStable N 1 (-2) (5 / 2) := by
  intro N hN
  have hN2 : 2 ≤ N := by omega
  refine ⟨(isContinuumAsyncStable_iff 1 (-2) (5 / 2)).mpr (by norm_num),
    (isThinWaveSpectrallyStable_iff hN 1 (-2) (5 / 2)).mpr (by norm_num),
    (isSyncTransverselyStable_iff hN2 1 (-2) (5 / 2)).mpr (by norm_num)⟩

end Bistability

end Papers.arxiv_2504_16599
