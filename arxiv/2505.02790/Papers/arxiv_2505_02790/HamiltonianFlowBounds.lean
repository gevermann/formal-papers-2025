module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.Mollification
public import Mathlib.Analysis.ODE.Gronwall
public import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Cutoff Hamiltonian Vector Fields, Bounds, and Grönwall Estimates

This module defines the local coordinate sub-Riemannian Hamiltonian vector field `hamVF` on
`(ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)` and derives the uniform bounds, Lipschitz estimates, cutoff
bounds, and two-sided Grönwall stability estimates needed for the mollification-flow proof of
`Lemma \ref{lem_esistenzacalibrazione}`.

## Main declarations

- `Papers.arxiv_2505_02790.hamVF`, `Papers.arxiv_2505_02790.contDiff_hamVF`.
- `Papers.arxiv_2505_02790.norm_hamVF_le`,
  `Papers.arxiv_2505_02790.norm_hamVF_sub_le`,
  `Papers.arxiv_2505_02790.norm_hamVF_frame_sub_le`,
  `Papers.arxiv_2505_02790.cutoff_hamVF_bound_and_lip`.
- `Papers.arxiv_2505_02790.lipschitzWith_sum_fst_sq`,
  `Papers.arxiv_2505_02790.abs_inv_sqrt_sub_le`,
  `Papers.arxiv_2505_02790.dist_globalSolution_approx_le`.

## Source correspondence

- `QUINQUIES.tex:275-320` (`Appendix A`)
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff NNReal Real Topology

namespace Papers.arxiv_2505_02790

section CutoffHamiltonian

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Coordinate Hamiltonian vector field on `T^*(ℝ × E') ≃ (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)`
associated to a frame `Y : Fin m → (ℝ × E') → (ℝ × E')`. -/
def hamVF {m : ℕ} (Y : Fin m → (ℝ × E') → (ℝ × E')) :
    ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) → ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) :=
  fun z ↦
    (∑ i : Fin m, z.2 (Y i z.1) • Y i z.1,
     -∑ i : Fin m, z.2 (Y i z.1) • z.2.comp (fderiv ℝ (Y i) z.1))

@[simp, grind =]
theorem hamVF_apply {m : ℕ} (Y : Fin m → (ℝ × E') → (ℝ × E'))
    (z : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) :
    hamVF Y z =
      (∑ i : Fin m, z.2 (Y i z.1) • Y i z.1,
       -∑ i : Fin m, z.2 (Y i z.1) • z.2.comp (fderiv ℝ (Y i) z.1)) := by rfl

/-- Smoothness of `hamVF Y` when all frame fields `Y i` are `C^∞`. -/
theorem contDiff_hamVF {m : ℕ} {Y : Fin m → (ℝ × E') → (ℝ × E')}
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) : ContDiff ℝ ∞ (hamVF Y) :=
  ContDiff.prodMk
    (ContDiff.sum fun i _ ↦
      (contDiff_snd.clm_apply ((hY i).comp contDiff_fst)).smul ((hY i).comp contDiff_fst))
    (ContDiff.neg (ContDiff.sum fun i _ ↦
      (contDiff_snd.clm_apply ((hY i).comp contDiff_fst)).smul
        (contDiff_snd.clm_comp (((hY i).fderiv_right (by norm_num)).comp contDiff_fst))))

/-- Uniform norm bound on `hamVF Y z` in the slab `‖z.2‖ ≤ 2`. -/
theorem norm_hamVF_le {m : ℕ} {Y : Fin m → (ℝ × E') → (ℝ × E')}
    {M₀ M₁ : ℝ} (_hM₀ : 0 ≤ M₀)
    (hY0 : ∀ i q, ‖Y i q‖ ≤ M₀) (hY1 : ∀ i q, ‖fderiv ℝ (Y i) q‖ ≤ M₁)
    {z : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)} (hz : ‖z.2‖ ≤ 2) :
    ‖hamVF Y z‖ ≤ (m : ℝ) * max (2 * M₀ ^ 2) (4 * M₀ * M₁) := by
  have h1 : ‖(hamVF Y z).1‖ ≤ (m : ℝ) * (2 * M₀ ^ 2) := by
    dsimp only [hamVF]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ 2 * M₀ ^ 2)
      fun i _ ↦ ?_).trans ?_
    · rw [norm_smul]
      calc ‖z.2 (Y i z.1)‖ * ‖Y i z.1‖
          ≤ (‖z.2‖ * ‖Y i z.1‖) * ‖Y i z.1‖ :=
            mul_le_mul_of_nonneg_right (z.2.le_opNorm _) (norm_nonneg _)
        _ ≤ (2 * M₀) * M₀ :=
            mul_le_mul (mul_le_mul hz (hY0 i z.1) (norm_nonneg _) (by norm_num))
              (hY0 i z.1) (norm_nonneg _) (by positivity)
        _ = 2 * M₀ ^ 2 := by ring
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ‖(hamVF Y z).2‖ ≤ (m : ℝ) * (4 * M₀ * M₁) := by
    rw [hamVF, norm_neg]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ 4 * M₀ * M₁)
      fun i _ ↦ ?_).trans ?_
    · rw [norm_smul]
      calc ‖z.2 (Y i z.1)‖ * ‖z.2.comp (fderiv ℝ (Y i) z.1)‖
          ≤ (‖z.2‖ * ‖Y i z.1‖) * (‖z.2‖ * ‖fderiv ℝ (Y i) z.1‖) :=
            mul_le_mul (z.2.le_opNorm _) (opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (2 * M₀) * (2 * M₁) :=
            mul_le_mul
              (mul_le_mul hz (hY0 i z.1) (norm_nonneg _) (by norm_num))
              (mul_le_mul hz (hY1 i z.1) (norm_nonneg _) (by norm_num))
              (by positivity) (by positivity)
        _ = 4 * M₀ * M₁ := by ring
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Prod.norm_def]
  exact max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg m)))
    (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg m)))

/-- Lipschitz estimate on `hamVF Y` in the slab `‖z.2‖ ≤ 2`. -/
theorem norm_hamVF_sub_le {m : ℕ} {Y : Fin m → (ℝ × E') → (ℝ × E')}
    {M₀ M₁ : ℝ} {L₀ L₁ : ℝ≥0} (_hM₀ : 0 ≤ M₀) (_hM₁ : 0 ≤ M₁)
    (hY0 : ∀ i q, ‖Y i q‖ ≤ M₀) (hY1 : ∀ i q, ‖fderiv ℝ (Y i) q‖ ≤ M₁)
    (hLip0 : ∀ i, LipschitzWith L₀ (Y i)) (hLip1 : ∀ i, LipschitzWith L₁ (fderiv ℝ (Y i)))
    {z₁ z₂ : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)} (hz₁ : ‖z₁.2‖ ≤ 2) (hz₂ : ‖z₂.2‖ ≤ 2) :
    ‖hamVF Y z₁ - hamVF Y z₂‖ ≤
      (m : ℝ) * max ((M₀ + 2 * (L₀ : ℝ)) * M₀ + 2 * M₀ * (L₀ : ℝ))
        ((M₀ + 2 * (L₀ : ℝ)) * (2 * M₁) + 2 * M₀ * (M₁ + 2 * (L₁ : ℝ))) * ‖z₁ - z₂‖ := by
  have hq : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ := norm_fst_le (z₁ - z₂)
  have hp : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ := norm_snd_le (z₁ - z₂)
  have hYdiff : ∀ i, ‖Y i z₁.1 - Y i z₂.1‖ ≤ (L₀ : ℝ) * ‖z₁ - z₂‖ := fun i ↦
    calc ‖Y i z₁.1 - Y i z₂.1‖ ≤ (L₀ : ℝ) * ‖z₁.1 - z₂.1‖ := by
          simpa only [dist_eq_norm] using (hLip0 i).dist_le_mul z₁.1 z₂.1
      _ ≤ (L₀ : ℝ) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left hq L₀.coe_nonneg
  have hval : ∀ i, |z₁.2 (Y i z₁.1) - z₂.2 (Y i z₂.1)| ≤ (M₀ + 2 * (L₀ : ℝ)) * ‖z₁ - z₂‖ :=
    fun i ↦ by
      rw [← Real.norm_eq_abs]
      calc ‖z₁.2 (Y i z₁.1) - z₂.2 (Y i z₂.1)‖
          ≤ ‖z₁.2 - z₂.2‖ * ‖Y i z₁.1‖ + ‖z₂.2‖ * ‖Y i z₁.1 - Y i z₂.1‖ :=
            norm_clm_apply_sub_le _ _ _ _
        _ ≤ ‖z₁ - z₂‖ * M₀ + 2 * ((L₀ : ℝ) * ‖z₁ - z₂‖) :=
            add_le_add
              (mul_le_mul hp (hY0 i z₁.1) (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul hz₂ (hYdiff i) (norm_nonneg _) (by norm_num))
        _ = (M₀ + 2 * (L₀ : ℝ)) * ‖z₁ - z₂‖ := by ring
  let C₁ : ℝ := (M₀ + 2 * (L₀ : ℝ)) * M₀ + 2 * M₀ * (L₀ : ℝ)
  let C₂ : ℝ := (M₀ + 2 * (L₀ : ℝ)) * (2 * M₁) + 2 * M₀ * (M₁ + 2 * (L₁ : ℝ))
  have h1 : ‖(hamVF Y z₁).1 - (hamVF Y z₂).1‖ ≤ (m : ℝ) * C₁ * ‖z₁ - z₂‖ := by
    rw [hamVF, hamVF, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (norm_smul_sub_smul_le _ _ _ _).trans <| by
        calc |z₁.2 (Y i z₁.1) - z₂.2 (Y i z₂.1)| * ‖Y i z₁.1‖ +
              |z₂.2 (Y i z₂.1)| * ‖Y i z₁.1 - Y i z₂.1‖
            ≤ ((M₀ + 2 * (L₀ : ℝ)) * ‖z₁ - z₂‖) * M₀ + (2 * M₀) * ((L₀ : ℝ) * ‖z₁ - z₂‖) := by
              gcongr
              · exact hval i
              · exact hY0 i z₁.1
              · rw [← Real.norm_eq_abs]
                exact (z₂.2.le_opNorm _).trans (mul_le_mul hz₂ (hY0 i z₂.1) (norm_nonneg _)
                  (by norm_num))
              · exact hYdiff i
          _ = C₁ * ‖z₁ - z₂‖ := by dsimp only [C₁]; ring).trans <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have h2 : ‖(hamVF Y z₁).2 - (hamVF Y z₂).2‖ ≤ (m : ℝ) * C₂ * ‖z₁ - z₂‖ := by
    have hneg : (hamVF Y z₁).2 - (hamVF Y z₂).2 =
        -(∑ i : Fin m, (z₁.2 (Y i z₁.1) • z₁.2.comp (fderiv ℝ (Y i) z₁.1) -
          z₂.2 (Y i z₂.1) • z₂.2.comp (fderiv ℝ (Y i) z₂.1))) := by
      dsimp only [hamVF]
      rw [neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by abel
    rw [hneg, norm_neg]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
      have hdYdiff : ‖fderiv ℝ (Y i) z₁.1 - fderiv ℝ (Y i) z₂.1‖ ≤ (L₁ : ℝ) * ‖z₁ - z₂‖ :=
        calc ‖fderiv ℝ (Y i) z₁.1 - fderiv ℝ (Y i) z₂.1‖ ≤ (L₁ : ℝ) * ‖z₁.1 - z₂.1‖ := by
              simpa only [dist_eq_norm] using (hLip1 i).dist_le_mul z₁.1 z₂.1
          _ ≤ (L₁ : ℝ) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left hq L₁.coe_nonneg
      have hcomp : ‖z₁.2.comp (fderiv ℝ (Y i) z₁.1) - z₂.2.comp (fderiv ℝ (Y i) z₂.1)‖ ≤
          (M₁ + 2 * (L₁ : ℝ)) * ‖z₁ - z₂‖ :=
        (norm_clm_comp_sub_le _ _ _ _).trans <| by
          calc ‖z₁.2 - z₂.2‖ * ‖fderiv ℝ (Y i) z₁.1‖ +
                ‖z₂.2‖ * ‖fderiv ℝ (Y i) z₁.1 - fderiv ℝ (Y i) z₂.1‖
              ≤ ‖z₁ - z₂‖ * M₁ + 2 * ((L₁ : ℝ) * ‖z₁ - z₂‖) := by
                gcongr
                · exact hY1 i z₁.1
            _ = (M₁ + 2 * (L₁ : ℝ)) * ‖z₁ - z₂‖ := by ring
      exact (norm_smul_sub_smul_le _ _ _ _).trans <| by
        calc |z₁.2 (Y i z₁.1) - z₂.2 (Y i z₂.1)| * ‖z₁.2.comp (fderiv ℝ (Y i) z₁.1)‖ +
              |z₂.2 (Y i z₂.1)| *
                ‖z₁.2.comp (fderiv ℝ (Y i) z₁.1) - z₂.2.comp (fderiv ℝ (Y i) z₂.1)‖
            ≤ ((M₀ + 2 * (L₀ : ℝ)) * ‖z₁ - z₂‖) * (2 * M₁) +
              (2 * M₀) * ((M₁ + 2 * (L₁ : ℝ)) * ‖z₁ - z₂‖) := by
              gcongr
              · exact hval i
              · exact (opNorm_comp_le _ _).trans (mul_le_mul hz₁ (hY1 i z₁.1) (norm_nonneg _)
                  (by norm_num))
              · rw [← Real.norm_eq_abs]
                exact (z₂.2.le_opNorm _).trans (mul_le_mul hz₂ (hY0 i z₂.1) (norm_nonneg _)
                  (by norm_num))
          _ = C₂ * ‖z₁ - z₂‖ := by dsimp only [C₂]; ring).trans <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [Prod.norm_def]
  exact max_le (h1.trans (by gcongr; exact le_max_left C₁ C₂))
    (h2.trans (by gcongr; exact le_max_right C₁ C₂))

/-- Pointwise stability of `hamVF Y z` under `C¹`-close frames `Y` and `Y'`. -/
theorem norm_hamVF_frame_sub_le {m : ℕ}
    {Y Y' : Fin m → (ℝ × E') → (ℝ × E')} {M₀ M₁ ε₀ ε₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (_hM₁ : 0 ≤ M₁) (hε₀ : 0 ≤ ε₀) (_hε₁ : 0 ≤ ε₁)
    (hY0 : ∀ i q, ‖Y i q‖ ≤ M₀) (hY'0 : ∀ i q, ‖Y' i q‖ ≤ M₀)
    (hY1 : ∀ i q, ‖fderiv ℝ (Y i) q‖ ≤ M₁)
    (hd0 : ∀ i q, ‖Y i q - Y' i q‖ ≤ ε₀)
    (hd1 : ∀ i q, ‖fderiv ℝ (Y i) q - fderiv ℝ (Y' i) q‖ ≤ ε₁)
    {z : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)} (hz : ‖z.2‖ ≤ 2) :
    ‖hamVF Y z - hamVF Y' z‖ ≤
      (m : ℝ) * max (4 * M₀ * ε₀) (4 * M₁ * ε₀ + 4 * M₀ * ε₁) := by
  have h1 : ‖(hamVF Y z).1 - (hamVF Y' z).1‖ ≤ (m : ℝ) * (4 * M₀ * ε₀) := by
    rw [hamVF, hamVF, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (norm_smul_sub_smul_le _ _ _ _).trans <| by
        calc |z.2 (Y i z.1) - z.2 (Y' i z.1)| * ‖Y i z.1‖ +
              |z.2 (Y' i z.1)| * ‖Y i z.1 - Y' i z.1‖
            ≤ (2 * ε₀) * M₀ + (2 * M₀) * ε₀ := by
              gcongr
              · rw [← map_sub, ← Real.norm_eq_abs]
                exact (z.2.le_opNorm _).trans (mul_le_mul hz (hd0 i z.1) (norm_nonneg _)
                  (by norm_num))
              · exact hY0 i z.1
              · rw [← Real.norm_eq_abs]
                exact (z.2.le_opNorm _).trans (mul_le_mul hz (hY'0 i z.1) (norm_nonneg _)
                  (by norm_num))
              · exact hd0 i z.1
          _ = 4 * M₀ * ε₀ := by ring).trans <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ‖(hamVF Y z).2 - (hamVF Y' z).2‖ ≤ (m : ℝ) * (4 * M₁ * ε₀ + 4 * M₀ * ε₁) := by
    have hneg : (hamVF Y z).2 - (hamVF Y' z).2 =
        -(∑ i : Fin m, (z.2 (Y i z.1) • z.2.comp (fderiv ℝ (Y i) z.1) -
          z.2 (Y' i z.1) • z.2.comp (fderiv ℝ (Y' i) z.1))) := by
      dsimp only [hamVF]
      rw [neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by abel
    rw [hneg, norm_neg]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (norm_smul_sub_smul_le _ _ _ _).trans <| by
        calc |z.2 (Y i z.1) - z.2 (Y' i z.1)| * ‖z.2.comp (fderiv ℝ (Y i) z.1)‖ +
              |z.2 (Y' i z.1)| * ‖z.2.comp (fderiv ℝ (Y i) z.1) - z.2.comp (fderiv ℝ (Y' i) z.1)‖
            ≤ (2 * ε₀) * (2 * M₁) + (2 * M₀) * (2 * ε₁) := by
              gcongr
              · rw [← map_sub, ← Real.norm_eq_abs]
                exact (z.2.le_opNorm _).trans (mul_le_mul hz (hd0 i z.1) (norm_nonneg _)
                  (by norm_num))
              · exact (opNorm_comp_le _ _).trans (mul_le_mul hz (hY1 i z.1) (norm_nonneg _)
                  (by norm_num))
              · rw [← Real.norm_eq_abs]
                exact (z.2.le_opNorm _).trans (mul_le_mul hz (hY'0 i z.1) (norm_nonneg _)
                  (by norm_num))
              · have hs : z.2.comp (fderiv ℝ (Y i) z.1) - z.2.comp (fderiv ℝ (Y' i) z.1) =
                    z.2.comp (fderiv ℝ (Y i) z.1 - fderiv ℝ (Y' i) z.1) := by
                  apply ContinuousLinearMap.ext; intro v; simp
                rw [hs]
                exact (opNorm_comp_le _ _).trans (mul_le_mul hz (hd1 i z.1) (norm_nonneg _)
                  (by norm_num))
          _ = 4 * M₁ * ε₀ + 4 * M₀ * ε₁ := by ring).trans <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Prod.norm_def]
  exact max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg m)))
    (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg m)))

/-- Global boundedness and global Lipschitz property of `η • hamVF Y` when `η` is a smooth
cutoff supported in `ball z₀ Rη`. -/
theorem cutoff_hamVF_bound_and_lip {m : ℕ}
    {Y : Fin m → (ℝ × E') → (ℝ × E')}
    {η : ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) → ℝ}
    {z₀ : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)} {Rη : ℝ} {Lη : ℝ≥0}
    {M₀ M₁ : ℝ} {L₀ L₁ : ℝ≥0} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hη_range : range η ⊆ Icc 0 1) (hη_lip : LipschitzWith Lη η)
    (hη_supp : tsupport η ⊆ ball z₀ Rη)
    (hz₀ : ∀ z ∈ ball z₀ Rη, ‖z.2‖ ≤ 2)
    (hY0 : ∀ i q, ‖Y i q‖ ≤ M₀) (hY1 : ∀ i q, ‖fderiv ℝ (Y i) q‖ ≤ M₁)
    (hLip0 : ∀ i, LipschitzWith L₀ (Y i)) (hLip1 : ∀ i, LipschitzWith L₁ (fderiv ℝ (Y i))) :
    let M_H : ℝ := (m : ℝ) * max (2 * M₀ ^ 2) (4 * M₀ * M₁)
    let L_H : ℝ := (m : ℝ) * max ((M₀ + 2 * (L₀ : ℝ)) * M₀ + 2 * M₀ * (L₀ : ℝ))
      ((M₀ + 2 * (L₀ : ℝ)) * (2 * M₁) + 2 * M₀ * (M₁ + 2 * (L₁ : ℝ)))
    (∀ z, ‖η z • hamVF Y z‖ ≤ M_H) ∧
      LipschitzWith ⟨(Lη : ℝ) * M_H + L_H, by positivity⟩ (fun z ↦ η z • hamVF Y z) := by
  intro M_H L_H
  have hM_H0 : 0 ≤ M_H := by positivity
  have hL_H0 : 0 ≤ L_H := by positivity
  have hη0 : ∀ z, z ∉ ball z₀ Rη → η z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hη_supp hm)
  have hη_abs : ∀ z, |η z| ≤ 1 := fun z ↦ by
    have hm := hη_range ⟨z, rfl⟩; exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have hcross : ∀ z₁ z₂, z₁ ∈ ball z₀ Rη → z₂ ∉ ball z₀ Rη →
      ‖η z₁ • hamVF Y z₁ - η z₂ • hamVF Y z₂‖ ≤ ((Lη : ℝ) * M_H + L_H) * ‖z₁ - z₂‖ :=
    fun z₁ z₂ hz₁ hz₂ ↦ by
      rw [hη0 z₂ hz₂, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
      have hdiff : |η z₁| = dist (η z₁) (η z₂) := by rw [hη0 z₂ hz₂, Real.dist_eq, sub_zero]
      rw [hdiff]
      exact (mul_le_mul (by simpa only [dist_eq_norm] using hη_lip.dist_le_mul z₁ z₂)
        (norm_hamVF_le hM₀ hY0 hY1 (hz₀ z₁ hz₁)) (norm_nonneg _) (by positivity)).trans
        (by nlinarith [norm_nonneg (z₁ - z₂)])
  refine ⟨fun z ↦ ?_, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  · by_cases hz : z ∈ ball z₀ Rη
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hη_abs z) (norm_hamVF_le hM₀ hY0 hY1 (hz₀ z hz)) (norm_nonneg _)
        zero_le_one).trans (by rw [one_mul])
    · simp only [hη0 z hz, zero_smul, norm_zero]; exact hM_H0
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖η z₁ • hamVF Y z₁ - η z₂ • hamVF Y z₂‖ ≤ ((Lη : ℝ) * M_H + L_H) * ‖z₁ - z₂‖
    by_cases hz₁ : z₁ ∈ ball z₀ Rη
    · by_cases hz₂ : z₂ ∈ ball z₀ Rη
      · exact (norm_smul_sub_smul_le _ _ _ _).trans <| by
          calc |η z₁ - η z₂| * ‖hamVF Y z₁‖ + |η z₂| * ‖hamVF Y z₁ - hamVF Y z₂‖
              ≤ ((Lη : ℝ) * ‖z₁ - z₂‖) * M_H + 1 * (L_H * ‖z₁ - z₂‖) := by
                gcongr
                · simpa only [dist_eq_norm, Real.norm_eq_abs] using hη_lip.dist_le_mul z₁ z₂
                · exact norm_hamVF_le hM₀ hY0 hY1 (hz₀ z₁ hz₁)
                · exact hη_abs z₂
                · exact norm_hamVF_sub_le hM₀ hM₁ hY0 hY1 hLip0 hLip1 (hz₀ z₁ hz₁) (hz₀ z₂ hz₂)
            _ = ((Lη : ℝ) * M_H + L_H) * ‖z₁ - z₂‖ := by ring
      · exact hcross z₁ z₂ hz₁ hz₂
    · by_cases hz₂ : z₂ ∈ ball z₀ Rη
      · rw [norm_sub_rev, norm_sub_rev z₁ z₂]; exact hcross z₂ z₁ hz₂ hz₁
      · simp only [hη0 z₁ hz₁, hη0 z₂ hz₂, zero_smul, sub_self, norm_zero]; positivity

omit [NormedSpace ℝ E'] in
/-- Lipschitz bound on `x' ↦ ∑ i, (Y i (0, x')).1 ^ 2`. -/
theorem lipschitzWith_sum_fst_sq {m : ℕ} {Y : Fin m → (ℝ × E') → (ℝ × E')}
    {M₀ : ℝ} {L₀ : ℝ≥0} (hM₀ : 0 ≤ M₀)
    (hY0 : ∀ i q, ‖Y i q‖ ≤ M₀) (hLip0 : ∀ i, LipschitzWith L₀ (Y i)) :
    LipschitzWith ⟨2 * (m : ℝ) * M₀ * (L₀ : ℝ), by positivity⟩
      (fun x' : E' ↦ ∑ i : Fin m, (Y i (0, x')).1 ^ 2) :=
  LipschitzWith.of_dist_le_mul fun x₁' x₂' ↦ by
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ (2 * M₀) * ((L₀ : ℝ) * dist x₁' x₂')) fun i _ ↦ by
        have hf : (Y i (0, x₁')).1 ^ 2 - (Y i (0, x₂')).1 ^ 2 =
            ((Y i (0, x₁')).1 + (Y i (0, x₂')).1) * ((Y i (0, x₁')).1 - (Y i (0, x₂')).1) := by ring
        rw [hf, abs_mul]
        have ha : |(Y i (0, x₁')).1| ≤ M₀ := by
          rw [← Real.norm_eq_abs]; exact (norm_fst_le (Y i (0, x₁'))).trans (hY0 i _)
        have hb : |(Y i (0, x₂')).1| ≤ M₀ := by
          rw [← Real.norm_eq_abs]; exact (norm_fst_le (Y i (0, x₂'))).trans (hY0 i _)
        have h2 : |(Y i (0, x₁')).1 - (Y i (0, x₂')).1| ≤ (L₀ : ℝ) * dist x₁' x₂' := by
          calc |(Y i (0, x₁')).1 - (Y i (0, x₂')).1|
              ≤ ‖Y i (0, x₁') - Y i (0, x₂')‖ := by
                rw [← Real.norm_eq_abs]; exact norm_fst_le (Y i (0, x₁') - Y i (0, x₂'))
            _ ≤ (L₀ : ℝ) * dist ((0 : ℝ), x₁') (0, x₂') := by
                simpa only [dist_eq_norm] using (hLip0 i).dist_le_mul (0, x₁') (0, x₂')
            _ = (L₀ : ℝ) * dist x₁' x₂' := by simp [Prod.dist_eq]
        exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) h2 (abs_nonneg _)
          (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (m : ℝ) * (2 * M₀ * ((L₀ : ℝ) * dist x₁' x₂')) ≤
      (2 * (m : ℝ) * M₀ * (L₀ : ℝ)) * dist x₁' x₂'
    linarith

/-- Lipschitz bound on `a ↦ (Real.sqrt a)⁻¹` away from zero (`1 / 4 ≤ a`). -/
theorem abs_inv_sqrt_sub_le {a b : ℝ} (ha : 1 / 4 ≤ a) (hb : 1 / 4 ≤ b) :
    |(Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹| ≤ 4 * |a - b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hsa : 1 / 2 ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) ha0.le).mpr (by norm_num; linarith)
  have hsb : 1 / 2 ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hb0.le).mpr (by norm_num; linarith)
  have hprod : 1 / 4 ≤ Real.sqrt a * Real.sqrt b := by nlinarith
  have hsum : 1 ≤ Real.sqrt a + Real.sqrt b := by linarith
  have hden : 1 / 4 ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by nlinarith
  have hden_pos : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by linarith
  have hEq : (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    have h1 : Real.sqrt a ≠ 0 := by linarith
    have h2 : Real.sqrt b ≠ 0 := by linarith
    have h3 : Real.sqrt a + Real.sqrt b ≠ 0 := by linarith
    field_simp
    have hsq : Real.sqrt b ^ 2 - Real.sqrt a ^ 2 = b - a := by
      rw [Real.sq_sqrt hb0.le, Real.sq_sqrt ha0.le]
    nlinarith
  rw [hEq, abs_div, abs_of_pos hden_pos, abs_sub_comm, div_le_iff₀ hden_pos]
  nlinarith [abs_nonneg (a - b)]

private theorem dist_globalSolution_approx_le_nonneg {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {v₁ v₂ : Z → Z} {K₁ K₂ : ℝ≥0}
    (hv₁ : LipschitzWith K₁ v₁) (hv₂ : LipschitzWith K₂ v₂)
    {ε : ℝ} (hε : ∀ z, dist (v₁ z) (v₂ z) ≤ ε) (z₁ z₂ : Z) {t : ℝ} (ht : 0 ≤ t) :
    dist (ODE.globalSolution v₁ hv₁ z₁ t) (ODE.globalSolution v₂ hv₂ z₂ t) ≤
      gronwallBound (dist z₁ z₂) K₂ ε t := by
  simpa only [add_zero, sub_zero] using
    dist_le_of_approx_trajectories_ODE (K := K₂) (v := fun _ ↦ v₂)
      (f := ODE.globalSolution v₁ hv₁ z₁) (f' := fun s ↦ v₁ (ODE.globalSolution v₁ hv₁ z₁ s))
      (g := ODE.globalSolution v₂ hv₂ z₂) (g' := fun s ↦ v₂ (ODE.globalSolution v₂ hv₂ z₂ s))
      (a := 0) (b := t) (εf := ε) (εg := 0) (δ := dist z₁ z₂) (fun _ ↦ hv₂)
      (ODE.continuous_globalSolution_apply v₁ hv₁ z₁).continuousOn
      (fun s _ ↦ (ODE.hasDerivAt_globalSolution v₁ hv₁ z₁ s).hasDerivWithinAt) (fun s _ ↦ hε _)
      (ODE.continuous_globalSolution_apply v₂ hv₂ z₂).continuousOn
      (fun s _ ↦ (ODE.hasDerivAt_globalSolution v₂ hv₂ z₂ s).hasDerivWithinAt) (fun s _ ↦ by simp)
      (by simp [ODE.globalSolution_zero]) t ⟨ht, le_rfl⟩

/-- Two-sided Grönwall estimate comparing `ODE.globalSolution` trajectories of two Lipschitz vector
fields `v₁, v₂` for all `t : ℝ`. -/
theorem dist_globalSolution_approx_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {v₁ v₂ : Z → Z} {K₁ K₂ : ℝ≥0}
    (hv₁ : LipschitzWith K₁ v₁) (hv₂ : LipschitzWith K₂ v₂)
    {ε : ℝ} (hε : ∀ z, dist (v₁ z) (v₂ z) ≤ ε) (z₁ z₂ : Z) (t : ℝ) :
    dist (ODE.globalSolution v₁ hv₁ z₁ t) (ODE.globalSolution v₂ hv₂ z₂ t) ≤
      gronwallBound (dist z₁ z₂) K₂ ε |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]; exact dist_globalSolution_approx_le_nonneg hv₁ hv₂ hε z₁ z₂ ht
  · push Not at ht; rw [abs_of_neg ht]
    have h1 : ODE.globalSolution v₁ hv₁ z₁ t =
        ODE.globalSolution (fun z ↦ -v₁ z) hv₁.neg z₁ (-t) := by
      simpa using ODE.globalSolution_neg v₁ hv₁ z₁ (-t)
    have h2 : ODE.globalSolution v₂ hv₂ z₂ t =
        ODE.globalSolution (fun z ↦ -v₂ z) hv₂.neg z₂ (-t) := by
      simpa using ODE.globalSolution_neg v₂ hv₂ z₂ (-t)
    rw [h1, h2]
    have hε' : ∀ z, dist (-v₁ z) (-v₂ z) ≤ ε := fun z ↦ by
      rw [dist_neg_neg]; exact hε z
    exact dist_globalSolution_approx_le_nonneg hv₁.neg hv₂.neg hε' z₁ z₂ (by linarith)

end CutoffHamiltonian

end Papers.arxiv_2505_02790
