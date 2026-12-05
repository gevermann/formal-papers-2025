module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bixuan Liu, "Identifiability of VAR(1) model in a stationary setting", arXiv:2504.03466,
https://arxiv.org/abs/2504.03466. Original paper copyright (c) 2026 Bixuan Liu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_03466.SchurSupport

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Model Dimension for Digraphs Without Multi-Edges (`arXiv:2504.03466`, Section 5.2)

This module completes the proof of the generic Jacobian-rank formula
(`\mathrm{rank}(J_G) = \min(n_r, n_c')`) for stationary `VAR(1)` models associated with directed
graphs without multi-edges, building on `Papers.arxiv_2504_03466.SchurSupport`:

1. **Generic full rank in Case 1 (`lem:B_G_rank_nr`)**: 1-parameter nilpotent-perturbation curves
   along directed triplets (`k → a → l` and `k ← a → l`), exact `3 × 3` polynomial Lyapunov
   solutions, block-diagonal decoupling `det(B_G) = det(A) * det(D)`, explicit non-vanishing
   witnesses, and Lebesgue measure-zero vanishing of `det(B_G)` on `edgeSpaceOpen G`.
2. **Model dimension without multi-edges (`thm:rank_no_multi_edges`) and witnesses**: almost
   everywhere equality `rank(J_G) = min(n_r, n_c')` on `edgeSpaceOpen G`, explicit parameter
   witnesses, and concrete verifications on `exampleVeeFinThree` and `exampleFinSix`.

## Main declarations

- `Papers.arxiv_2504_03466.exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero_of_triplet`
- `Papers.arxiv_2504_03466.measure_setOf_bGMatrix_det_eq_zero_of_triplet`
- `Papers.arxiv_2504_03466.exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero`
- `Papers.arxiv_2504_03466.measure_setOf_bGMatrix_det_eq_zero`
- `Papers.arxiv_2504_03466.exists_mem_edgeSpaceOpen_min_le_rank_jacobianMatrix`
- `Papers.arxiv_2504_03466.exists_mem_edgeSpaceOpen_rank_jacobianMatrix_eq_min`
- `Papers.arxiv_2504_03466.measure_setOf_rank_jacobianMatrix_lt_min_eq_zero`
- `Papers.arxiv_2504_03466.ae_min_le_rank_jacobianMatrix`
- `Papers.arxiv_2504_03466.measure_setOf_rank_jacobianMatrix_ne_min_eq_zero`
- `Papers.arxiv_2504_03466.ae_rank_jacobianMatrix_eq_min`
- `Papers.arxiv_2504_03466.exists_rank_jacobianMatrix_exampleVeeFinThree`
- `Papers.arxiv_2504_03466.exists_rank_jacobianMatrix_exampleFinSix`

## Source correspondence

- `main.tex` (`arXiv:2504.03466`):
  - `\label{lem:B_G_rank_nr}`:
    `exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero_of_triplet`,
    `measure_setOf_bGMatrix_det_eq_zero_of_triplet`,
    `exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero`,
    `measure_setOf_bGMatrix_det_eq_zero`.
  - `\label{thm:rank_no_multi_edges}`:
    `exists_mem_edgeSpaceOpen_min_le_rank_jacobianMatrix`,
    `exists_mem_edgeSpaceOpen_rank_jacobianMatrix_eq_min`,
    `measure_setOf_rank_jacobianMatrix_lt_min_eq_zero`,
    `ae_min_le_rank_jacobianMatrix`,
    `measure_setOf_rank_jacobianMatrix_ne_min_eq_zero`,
    `ae_rank_jacobianMatrix_eq_min`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Kronecker ENNReal NNReal Topology

namespace Papers.arxiv_2504_03466

/-! ### 1. Case 1 Generic Full Rank (`lem:B_G_rank_nr`) via Triplet Subspace -/

section GenericFullRankBG

variable {V : Type*} [Fintype V] [DecidableEq V]

private def embedFin3 (ι : Fin 3 ↪ V) (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑ p : Fin 3, ∑ q : Fin 3, if u = ι p ∧ v = ι q then M p q else 0

omit [Fintype V] in
private lemma embedFin3_apply_image (ι : Fin 3 ↪ V) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (p₀ q₀ : Fin 3) : embedFin3 ι M (ι p₀) (ι q₀) = M p₀ q₀ := by
  simp only [embedFin3, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ by simp [hp.symm]) (by simp),
    Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [hq.symm]) (by simp)]
  simp

omit [Fintype V] in
private lemma embedFin3_apply_of_not_mem (ι : Fin 3 ↪ V) (M : Matrix (Fin 3) (Fin 3) ℝ)
    {u v : V} (hnot : ¬ (u ∈ Set.range ι ∧ v ∈ Set.range ι)) : embedFin3 ι M u v = 0 := by
  simp only [embedFin3, Matrix.of_apply]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  have hne : ¬ (u = ι p ∧ v = ι q) := by rintro ⟨rfl, rfl⟩; exact hnot ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
  simp [hne]

omit [Fintype V] in
private lemma embedFin3_zero (ι : Fin 3 ↪ V) : embedFin3 ι 0 = 0 := by ext u v; simp [embedFin3]

omit [Fintype V] in
private lemma embedFin3_add (ι : Fin 3 ↪ V) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    embedFin3 ι (A + B) = embedFin3 ι A + embedFin3 ι B := by
  ext u v; simp only [embedFin3, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs <;> simp

omit [Fintype V] in
private lemma embedFin3_smul (ι : Fin 3 ↪ V) (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    embedFin3 ι (c • A) = c • embedFin3 ι A := by
  ext u v; simp only [embedFin3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs <;> ring

omit [Fintype V] in
private lemma embedFin3_transpose (ι : Fin 3 ↪ V) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (embedFin3 ι A)ᵀ = embedFin3 ι Aᵀ := by
  ext u v; simp only [embedFin3, Matrix.transpose_apply, Matrix.of_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; simp [and_comm]

private lemma embedFin3_mul (ι : Fin 3 ↪ V) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    embedFin3 ι A * embedFin3 ι B = embedFin3 ι (A * B) := by
  ext u w
  by_cases huw : u ∈ Set.range ι ∧ w ∈ Set.range ι
  · rcases huw with ⟨⟨p₀, rfl⟩, ⟨s₀, rfl⟩⟩
    rw [embedFin3_apply_image, Matrix.mul_apply, Matrix.mul_apply]
    have hmap : ∑ v ∈ Finset.univ.map ι, embedFin3 ι A (ι p₀) v * embedFin3 ι B v (ι s₀) =
        ∑ q : Fin 3, A p₀ q * B q s₀ := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [embedFin3_apply_image, embedFin3_apply_image]
    rw [← hmap]
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun v _ hv ↦ ?_).symm
    have hv_not : v ∉ Set.range ι := by
      rintro ⟨q, rfl⟩; exact hv (Finset.mem_map.mpr ⟨q, Finset.mem_univ q, rfl⟩)
    rw [embedFin3_apply_of_not_mem ι A (fun h ↦ hv_not h.2), zero_mul]
  · rw [embedFin3_apply_of_not_mem ι (A * B) huw, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ Set.range ι
    · by_cases hu : u ∈ Set.range ι
      · exact mul_eq_zero_of_right _ (embedFin3_apply_of_not_mem ι B
          (fun h ↦ (fun hw ↦ huw ⟨hu, hw⟩) h.2))
      · rw [embedFin3_apply_of_not_mem ι A (fun h ↦ hu h.1), zero_mul]
    · rw [embedFin3_apply_of_not_mem ι A (fun h ↦ hv h.2), zero_mul]

private lemma embedFin3_pow (ι : Fin 3 ↪ V) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ k : ℕ, 0 < k → embedFin3 ι A ^ k = embedFin3 ι (A ^ k)
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, embedFin3_pow ι A (k + 1) (Nat.succ_pos _), embedFin3_mul, ← pow_succ]

private lemma sigmaOf_block_fin3 (ι : Fin 3 ↪ V) {Λ₃ S₃ : Matrix (Fin 3) (Fin 3) ℝ}
    (hlyap₃ : S₃ = Λ₃ᵀ * S₃ * Λ₃ + 1)
    (hρ : realSpectralRadius (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
      embedFin3 ι (Λ₃ - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) < 1) :
    sigmaOf (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
        embedFin3 ι (Λ₃ - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 1 =
      ((4 / 3 : ℝ) • (1 : Matrix V V ℝ)) +
        embedFin3 ι (S₃ - (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  let ΔΛ := Λ₃ - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let ΔS := S₃ - (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Λ : Matrix V V ℝ := (1 / 2 : ℝ) • (1 : Matrix V V ℝ) + embedFin3 ι ΔΛ
  let S : Matrix V V ℝ := (4 / 3 : ℝ) • (1 : Matrix V V ℝ) + embedFin3 ι ΔS
  symm
  refine (sigmaOf_unique (isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hρ)).mp ?_
  have hlyapΔ : ΔS = (2 / 3 : ℝ) • ΔΛ + (2 / 3 : ℝ) • ΔΛᵀ + (1 / 4 : ℝ) • ΔS +
      (1 / 2 : ℝ) • (ΔΛᵀ * ΔS) + (1 / 2 : ℝ) • (ΔS * ΔΛ) +
      (4 / 3 : ℝ) • (ΔΛᵀ * ΔΛ) + ΔΛᵀ * ΔS * ΔΛ := by
    have hΛ₃ : Λ₃ = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ΔΛ := by simp [ΔΛ]
    have hS₃ : S₃ = (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ΔS := by simp [ΔS]
    have h := hlyap₃; nth_rw 1 [hS₃] at h; rw [hΛ₃, hS₃] at h
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add, smul_smul] at h
    ext p q; have hpq := congrArg (fun M ↦ M p q) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hpq ⊢
    linarith
  have hmul : Λᵀ * S * Λ + (1 : ℝ) • (1 : Matrix V V ℝ) = (4 / 3 : ℝ) • (1 : Matrix V V ℝ) +
      embedFin3 ι ((2 / 3 : ℝ) • ΔΛ + (2 / 3 : ℝ) • ΔΛᵀ + (1 / 4 : ℝ) • ΔS +
        (1 / 2 : ℝ) • (ΔΛᵀ * ΔS) + (1 / 2 : ℝ) • (ΔS * ΔΛ) +
        (4 / 3 : ℝ) • (ΔΛᵀ * ΔΛ) + ΔΛᵀ * ΔS * ΔΛ) := by
    have hΛT : Λᵀ = (1 / 2 : ℝ) • (1 : Matrix V V ℝ) + embedFin3 ι ΔΛᵀ := by
      simp [Λ, Matrix.transpose_add, Matrix.transpose_smul, embedFin3_transpose]
    rw [hΛT]; dsimp only [Λ, S]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, embedFin3_mul, ← embedFin3_smul, ← embedFin3_add, smul_add, smul_smul]
    have hcoeff1 : (1 / 2 : ℝ) * (4 / 3) = 2 / 3 := by norm_num
    have hcoeff2 : (4 / 3 : ℝ) * (1 / 2) = 2 / 3 := by norm_num
    have hcoeff3 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
    have hcoeff4 : (1 / 2 : ℝ) * (2 / 3) = 1 / 3 := by norm_num
    have hcoeff5 : (1 / 3 : ℝ) + 1 = 4 / 3 := by norm_num
    rw [hcoeff1, hcoeff2, hcoeff3, hcoeff4]
    have hsum_eq : (2 / 3 : ℝ) • ΔΛᵀ + ((1 / 4 : ℝ) • ΔS + (1 / 2 : ℝ) • (ΔΛᵀ * ΔS)) +
        ((2 / 3 : ℝ) • ΔΛ + (4 / 3 : ℝ) • (ΔΛᵀ * ΔΛ) +
          ((1 / 2 : ℝ) • (ΔS * ΔΛ) + ΔΛᵀ * ΔS * ΔΛ)) =
        (2 / 3 : ℝ) • ΔΛ + (2 / 3 : ℝ) • ΔΛᵀ + (1 / 4 : ℝ) • ΔS +
          (1 / 2 : ℝ) • (ΔΛᵀ * ΔS) + (1 / 2 : ℝ) • (ΔS * ΔΛ) +
          (4 / 3 : ℝ) • (ΔΛᵀ * ΔΛ) + ΔΛᵀ * ΔS * ΔΛ := by abel
    have hcombine :
        (1 / 3 : ℝ) • (1 : Matrix V V ℝ) + embedFin3 ι ((2 / 3 : ℝ) • ΔΛᵀ) +
          embedFin3 ι ((1 / 4 : ℝ) • ΔS + (1 / 2 : ℝ) • (ΔΛᵀ * ΔS)) +
          embedFin3 ι ((2 / 3 : ℝ) • ΔΛ + (4 / 3 : ℝ) • (ΔΛᵀ * ΔΛ) +
            ((1 / 2 : ℝ) • (ΔS * ΔΛ) + ΔΛᵀ * ΔS * ΔΛ)) +
          (1 : ℝ) • (1 : Matrix V V ℝ) =
        ((1 / 3 : ℝ) • (1 : Matrix V V ℝ) + (1 : ℝ) • (1 : Matrix V V ℝ)) +
          (embedFin3 ι ((2 / 3 : ℝ) • ΔΛᵀ) +
            embedFin3 ι ((1 / 4 : ℝ) • ΔS + (1 / 2 : ℝ) • (ΔΛᵀ * ΔS)) +
            embedFin3 ι ((2 / 3 : ℝ) • ΔΛ + (4 / 3 : ℝ) • (ΔΛᵀ * ΔΛ) +
              ((1 / 2 : ℝ) • (ΔS * ΔΛ) + ΔΛᵀ * ΔS * ΔΛ))) := by abel
    rw [hcombine, ← embedFin3_add, ← embedFin3_add, hsum_eq, ← add_smul, hcoeff5]
  rw [hmul, ← hlyapΔ]

private lemma sigmaOf_mul_block_fin3 (ι : Fin 3 ↪ V) {Λ₃ S₃ : Matrix (Fin 3) (Fin 3) ℝ}
    (hlyap₃ : S₃ = Λ₃ᵀ * S₃ * Λ₃ + 1)
    (hρ : realSpectralRadius (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
      embedFin3 ι (Λ₃ - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) < 1) :
    sigmaOf (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
        embedFin3 ι (Λ₃ - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 1 *
      (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
        embedFin3 ι (Λ₃ - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) =
      ((2 / 3 : ℝ) • (1 : Matrix V V ℝ)) +
        embedFin3 ι (S₃ * Λ₃ - (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [sigmaOf_block_fin3 ι hlyap₃ hρ]
  let ΔΛ := Λ₃ - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let ΔS := S₃ - (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hprod₃ : S₃ * Λ₃ - (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (4 / 3 : ℝ) • ΔΛ + (1 / 2 : ℝ) • ΔS + ΔS * ΔΛ := by
    have hΛ₃ : Λ₃ = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ΔΛ := by simp [ΔΛ]
    have hS₃ : S₃ = (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ΔS := by simp [ΔS]
    nth_rw 1 [hS₃, hΛ₃]; ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hprod₃]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, embedFin3_mul, ← embedFin3_smul, ← embedFin3_add, smul_add, smul_smul]
  have h2 : (1 / 2 : ℝ) * (4 / 3) = 2 / 3 := by norm_num
  have h3 : (1 / 2 : ℝ) • (S₃ - (4 / 3 : ℝ) • 1) +
      ((4 / 3 : ℝ) • (Λ₃ - (1 / 2 : ℝ) • 1) +
        (S₃ - (4 / 3 : ℝ) • 1) * (Λ₃ - (1 / 2 : ℝ) • 1)) =
      (4 / 3 : ℝ) • ΔΛ + (1 / 2 : ℝ) • ΔS + ΔS * ΔΛ := by
    dsimp only [ΔΛ, ΔS]; abel
  rw [h2, add_assoc ((2 / 3 : ℝ) • (1 : Matrix V V ℝ)), ← embedFin3_add, h3]

private noncomputable def case1Lam3 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then (1 / 2 : ℝ) else 0) + (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then t else 0)

private noncomputable def case1Sig3 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 / 3 | 0, 1 => (8 / 9) * t | 0, 2 => (16 / 27) * t ^ 2
    | 1, 0 => (8 / 9) * t | 1, 1 => 4 / 3 + (80 / 27) * t ^ 2
    | 1, 2 => (8 / 9) * t + (32 / 9) * t ^ 3
    | 2, 0 => (16 / 27) * t ^ 2 | 2, 1 => (8 / 9) * t + (32 / 9) * t ^ 3
    | 2, 2 => 4 / 3 + (80 / 27) * t ^ 2 + (704 / 81) * t ^ 4

private lemma case1_nilpotent (t : ℝ) :
    (case1Lam3 t - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 = 0 := by
  ext i j; simp only [pow_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, case1Lam3, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma case1_lyapunov (t : ℝ) :
    case1Sig3 t = (case1Lam3 t)ᵀ * case1Sig3 t * case1Lam3 t + 1 := by
  ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    case1Lam3, case1Sig3, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

private noncomputable def case2Lam3 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then (1 / 2 : ℝ) else 0) + (if i = 0 ∧ (j = 1 ∨ j = 2) then t else 0)

private noncomputable def case2Sig3 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 / 3 | 0, 1 => (8 / 9) * t | 0, 2 => (8 / 9) * t
    | 1, 0 => (8 / 9) * t | 1, 1 => 4 / 3 + (80 / 27) * t ^ 2 | 1, 2 => (80 / 27) * t ^ 2
    | 2, 0 => (8 / 9) * t | 2, 1 => (80 / 27) * t ^ 2 | 2, 2 => 4 / 3 + (80 / 27) * t ^ 2

private lemma case2_nilpotent (t : ℝ) :
    (case2Lam3 t - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 = 0 := by
  ext i j; simp only [pow_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, case2Lam3, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma case2_lyapunov (t : ℝ) :
    case2Sig3 t = (case2Lam3 t)ᵀ * case2Sig3 t * case2Lam3 t + 1 := by
  ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    case2Lam3, case2Sig3, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

omit [Fintype V] in
private lemma bGMatrix_off_zero_of_out (SL : Matrix V V ℝ) (ι : Fin 3 ↪ V)
    (hSL : ∀ u v : V, u ≠ v → (u ∉ Set.range ι ∨ v ∉ Set.range ι) → SL u v = 0)
    (r c : V × V) (hr : r.1 ∈ Set.range ι ∧ r.2 ∈ Set.range ι)
    (hc : c.1 ∉ Set.range ι ∨ c.2 ∉ Set.range ι) :
    (if r.2 = c.1 then SL r.1 c.2 * SL r.2 r.2 - SL r.1 r.2 * SL r.2 c.2 else 0) +
      (if r.2 = c.2 then SL r.1 c.1 * SL r.2 r.2 - SL r.1 r.2 * SL r.2 c.1 else 0) = 0 := by
  have hterm : ∀ x y : V, (x ∉ Set.range ι ∨ y ∉ Set.range ι) →
      (if r.2 = x then SL r.1 y * SL r.2 r.2 - SL r.1 r.2 * SL r.2 y else 0) = 0 := by
    intro x y hxy; split_ifs with he
    · have hnot : y ∉ Set.range ι := by
        rcases hxy with hx | hy; exacts [absurd (he ▸ hr.2) hx, hy]
      rw [hSL r.1 y (fun h ↦ hnot (h ▸ hr.1)) (.inr hnot),
        hSL r.2 y (fun h ↦ hnot (h ▸ hr.2)) (.inr hnot)]; ring
    · rfl
  rcases hc with hc1 | hc2
  · rw [hterm c.1 c.2 (.inl hc1), hterm c.2 c.1 (.inr hc1), add_zero]
  · rw [hterm c.1 c.2 (.inr hc2), hterm c.2 c.1 (.inl hc2), add_zero]

omit [Fintype V] in
private lemma bGMatrix_col_off_zero_of_out (SL : Matrix V V ℝ) (ι : Fin 3 ↪ V)
    (hSL : ∀ u v : V, u ≠ v → (u ∉ Set.range ι ∨ v ∉ Set.range ι) → SL u v = 0)
    (r c : V × V) (hr_ne : r.1 ≠ r.2) (hr : r.1 ∉ Set.range ι ∨ r.2 ∉ Set.range ι)
    (hc : c.1 ∈ Set.range ι ∧ c.2 ∈ Set.range ι) :
    (if r.2 = c.1 then SL r.1 c.2 * SL r.2 r.2 - SL r.1 r.2 * SL r.2 c.2 else 0) +
      (if r.2 = c.2 then SL r.1 c.1 * SL r.2 r.2 - SL r.1 r.2 * SL r.2 c.1 else 0) = 0 := by
  rcases hr with hr1 | hr2
  · have h1 : (if r.2 = c.1 then SL r.1 c.2 * SL r.2 r.2 - SL r.1 r.2 * SL r.2 c.2 else 0) = 0 := by
      split_ifs
      · rw [hSL r.1 c.2 (fun h ↦ hr1 (h ▸ hc.2)) (.inl hr1), hSL r.1 r.2 hr_ne (.inl hr1)]; ring
      · rfl
    have h2 : (if r.2 = c.2 then SL r.1 c.1 * SL r.2 r.2 - SL r.1 r.2 * SL r.2 c.1 else 0) = 0 := by
      split_ifs
      · rw [hSL r.1 c.1 (fun h ↦ hr1 (h ▸ hc.1)) (.inl hr1), hSL r.1 r.2 hr_ne (.inl hr1)]; ring
      · rfl
    rw [h1, h2, add_zero]
  · simp [show r.2 ≠ c.1 from fun h ↦ hr2 (h ▸ hc.1), show r.2 ≠ c.2 from fun h ↦ hr2 (h ▸ hc.2)]

private lemma det_bGMatrix_triplet_nonzero_aux {G : Digraph V} [Fintype (EdgeIdx G)]
    (hno : NoMultiEdges G) {k₀ l₀ : V} (ι : Fin 3 ↪ V)
    (Λ₃ : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S₃ : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hnilp : ∀ t : ℝ, (Λ₃ t - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 = 0)
    (hlyap : ∀ t : ℝ, S₃ t = (Λ₃ t)ᵀ * S₃ t * Λ₃ t + 1)
    (e1 e2 : NonLoopEdgeIdx G) (he12_ne : e1 ≠ e2)
    (hsupp : ∀ t : ℝ, SupportedOn G (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
      embedFin3 ι (Λ₃ t - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))))
    (hSL_diag3_pos : ∀ t : ℝ, ∀ p : Fin 3, 0 < (S₃ t * Λ₃ t) p p)
    (hpair_range : ∀ c : Fin 3,
      (bGColPair k₀ l₀ (match c with | 0 => Sum.inl e1 | 1 => Sum.inl e2 | 2 => Sum.inr ())).1
        ∈ Set.range ι ∧
      (bGColPair k₀ l₀ (match c with | 0 => Sum.inl e1 | 1 => Sum.inl e2 | 2 => Sum.inr ())).2
        ∈ Set.range ι)
    (hrest_out : ∀ e : NonLoopEdgeIdx G, e ≠ e1 → e ≠ e2 →
      e.1.1 ∉ Set.range ι ∨ e.1.2 ∉ Set.range ι)
    (han_S : ∀ p r : Fin 3, AnalyticOnNhd ℝ (fun t : ℝ ↦ S₃ t p r) Set.univ)
    (han_L : ∀ r q : Fin 3, AnalyticOnNhd ℝ (fun t : ℝ ↦ Λ₃ t r q) Set.univ)
    (h0_eq : S₃ 0 * Λ₃ 0 = (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hA12_det :
      (Matrix.of fun p q : Fin 3 ↦
        bGMatrix G k₀ l₀ (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
          embedFin3 ι (Λ₃ (1 / 2) - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 1
          (match p with | 0 => Sum.inl e1 | 1 => Sum.inl e2 | 2 => Sum.inr ())
          (match q with | 0 => Sum.inl e1 | 1 => Sum.inl e2 | 2 => Sum.inr ())).det ≠ 0) :
    ∃ x ∈ edgeSpaceOpen G,
      (∀ u : V, (sigmaOf (matrixOfEdgeVec G x) 1 * matrixOfEdgeVec G x) u u ≠ 0) ∧
      (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) 1).det ≠ 0 := by
  let Λ : ℝ → Matrix V V ℝ := fun t ↦ (1 / 2 : ℝ) • (1 : Matrix V V ℝ) +
    embedFin3 ι (Λ₃ t - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  have hρ : ∀ t : ℝ, realSpectralRadius (Λ t) < 1 := fun t ↦ by
    refine realSpectralRadius_half_add_of_pow_three_eq_zero ?_
    rw [embedFin3_pow ι _ 3 (by omega), hnilp t, embedFin3_zero]
  let xCurve : ℝ → EdgeIdx G → ℝ := fun t ↦ edgeVecOfMatrix G (Λ t)
  have hxCurve_mat : ∀ t : ℝ, matrixOfEdgeVec G (xCurve t) = Λ t := fun t ↦
    matrixOfEdgeVec_edgeVecOfMatrix G (hsupp t)
  let SL : ℝ → Matrix V V ℝ := fun t ↦ sigmaOf (Λ t) 1 * Λ t
  have hSL : ∀ t : ℝ, SL t = (2 / 3 : ℝ) • (1 : Matrix V V ℝ) +
      embedFin3 ι (S₃ t * Λ₃ t - (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
    fun t ↦ sigmaOf_mul_block_fin3 ι (hlyap t) (hρ t)
  have hSL_diag_pos : ∀ t : ℝ, ∀ u : V, 0 < SL t u u := fun t u ↦ by
    rw [hSL t]
    by_cases hu : u ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := hu
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul,
        mul_one, embedFin3_apply_image, Matrix.sub_apply]; linarith [hSL_diag3_pos t p]
    · rw [Matrix.add_apply, embedFin3_apply_of_not_mem ι _ (fun h ↦ hu h.1)]
      simp only [Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one, add_zero]
      norm_num
  have han_SL : ∀ u v : V, AnalyticOnNhd ℝ (fun t : ℝ ↦ SL t u v) Set.univ := fun u v t₀ _ ↦ by
    have hfun : (fun t : ℝ ↦ SL t u v) = fun t ↦ ((2 / 3 : ℝ) • (1 : Matrix V V ℝ)) u v +
        ∑ p : Fin 3, ∑ q : Fin 3, if u = ι p ∧ v = ι q then
          (S₃ t * Λ₃ t) p q - ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q else 0 := by
      funext t; rw [hSL t]; simp [embedFin3]
    rw [hfun]
    have hsum1 : AnalyticAt ℝ (fun t : ℝ ↦ ∑ p : Fin 3, ∑ q : Fin 3,
        if u = ι p ∧ v = ι q then
          (S₃ t * Λ₃ t) p q - ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q else 0) t₀ := by
      have hterm : ∀ p q : Fin 3, AnalyticAt ℝ (fun t : ℝ ↦
          if u = ι p ∧ v = ι q then
            (S₃ t * Λ₃ t) p q - ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q else 0) t₀ := by
        intro p q
        by_cases hpq : u = ι p ∧ v = ι q
        · simp only [hpq, and_self, ite_true]
          have hprod : AnalyticAt ℝ (fun t : ℝ ↦ (S₃ t * Λ₃ t) p q) t₀ := by
            have hs := Finset.analyticAt_sum (𝕜 := ℝ) (Finset.univ : Finset (Fin 3))
              (f := fun (r : Fin 3) (t : ℝ) ↦ S₃ t p r * Λ₃ t r q) fun r _ ↦
                (han_S p r t₀ trivial).mul (han_L r q t₀ trivial)
            convert hs using 1; ext t; simp [Matrix.mul_apply]
          exact hprod.sub analyticAt_const
        · simp only [hpq, ite_false]; exact analyticAt_const
      have houter := Finset.analyticAt_sum (𝕜 := ℝ) (Finset.univ : Finset (Fin 3))
        (f := fun (p : Fin 3) (t : ℝ) ↦ ∑ q : Fin 3,
          if u = ι p ∧ v = ι q then
            (S₃ t * Λ₃ t) p q - ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q else 0)
        fun p _ ↦ by
          have hinner := Finset.analyticAt_sum (𝕜 := ℝ) (Finset.univ : Finset (Fin 3))
            (f := fun (q : Fin 3) (t : ℝ) ↦
              if u = ι p ∧ v = ι q then
                (S₃ t * Λ₃ t) p q - ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q else 0)
            fun q _ ↦ hterm p q
          convert hinner using 1; ext t; simp
      convert houter using 1; ext t; simp
    exact analyticAt_const.add hsum1
  let Core := Fin 3; let Rest := {e : NonLoopEdgeIdx G // e ≠ e1 ∧ e ≠ e2}
  let toIdx : Core ⊕ Rest → NonLoopEdgeIdx G ⊕ Unit
    | Sum.inl 0 => Sum.inl e1 | Sum.inl 1 => Sum.inl e2 | Sum.inl 2 => Sum.inr ()
    | Sum.inr e => Sum.inl e.1
  have htoIdx_bij : Function.Bijective toIdx := by
    constructor
    · intro x y h; rcases x with i | ⟨ex, hx⟩ <;> rcases y with j | ⟨ey, hy⟩
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (Sum.inl.inj h) he12_ne
        · nomatch h
        · exact absurd (Sum.inl.inj h).symm he12_ne
        · rfl
        · nomatch h
        · nomatch h
        · nomatch h
        · rfl
      · fin_cases i
        · exact absurd (Sum.inl.inj h).symm hy.1
        · exact absurd (Sum.inl.inj h).symm hy.2
        · nomatch h
      · fin_cases j
        · exact absurd (Sum.inl.inj h) hx.1
        · exact absurd (Sum.inl.inj h) hx.2
        · nomatch h
      · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj h))
    · rintro (e | ⟨⟩)
      · by_cases h1 : e = e1
        · subst h1; exact ⟨Sum.inl 0, rfl⟩
        · by_cases h2 : e = e2
          · subst h2; exact ⟨Sum.inl 1, rfl⟩
          · exact ⟨Sum.inr ⟨e, h1, h2⟩, rfl⟩
      · exact ⟨Sum.inl 2, rfl⟩
  let equivIdx : Core ⊕ Rest ≃ NonLoopEdgeIdx G ⊕ Unit := Equiv.ofBijective toIdx htoIdx_bij
  have hSL_off_zero : ∀ t : ℝ, ∀ u v : V, u ≠ v → (u ∉ Set.range ι ∨ v ∉ Set.range ι) →
      SL t u v = 0 := fun t u v huv hnot ↦ by
    have hnot_and : ¬ (u ∈ Set.range ι ∧ v ∈ Set.range ι) := by
      rintro ⟨hu, hv⟩; rcases hnot with hnu | hnv; exacts [hnu hu, hnv hv]
    rw [hSL t, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h huv), smul_zero, zero_add,
      embedFin3_apply_of_not_mem ι _ hnot_and]
  have hpair_mem_range : ∀ c : Core,
      (bGColPair k₀ l₀ (equivIdx (Sum.inl c))).1 ∈ Set.range ι ∧
      (bGColPair k₀ l₀ (equivIdx (Sum.inl c))).2 ∈ Set.range ι := fun c ↦ by
    fin_cases c
    · change (bGColPair k₀ l₀ (Sum.inl e1)).1 ∈ Set.range ι ∧
        (bGColPair k₀ l₀ (Sum.inl e1)).2 ∈ Set.range ι
      exact hpair_range 0
    · change (bGColPair k₀ l₀ (Sum.inl e2)).1 ∈ Set.range ι ∧
        (bGColPair k₀ l₀ (Sum.inl e2)).2 ∈ Set.range ι
      exact hpair_range 1
    · change (bGColPair k₀ l₀ (Sum.inr ())).1 ∈ Set.range ι ∧
        (bGColPair k₀ l₀ (Sum.inr ())).2 ∈ Set.range ι
      exact hpair_range 2
  have hrest_not_subset : ∀ e : Rest,
      e.1.1.1 ∉ Set.range ι ∨ e.1.1.2 ∉ Set.range ι := fun e ↦ hrest_out e.1 e.2.1 e.2.2
  let M : ℝ → Matrix (Core ⊕ Rest) (Core ⊕ Rest) ℝ := fun t ↦
    (bGMatrix G k₀ l₀ (Λ t) 1).submatrix equivIdx equivIdx
  let Ablk : ℝ → Matrix Core Core ℝ := fun t ↦ (M t).toBlocks₁₁
  let Dblk : ℝ → Matrix Rest Rest ℝ := fun t ↦ (M t).toBlocks₂₂
  have hM_diag : ∀ t : ℝ, M t = Matrix.fromBlocks (Ablk t) 0 0 (Dblk t) := fun t ↦ by
    have hB0 : (M t).toBlocks₁₂ = 0 := by
      ext r c
      change bGMatrix G k₀ l₀ (Λ t) 1 (equivIdx (Sum.inl r)) (equivIdx (Sum.inr c)) = 0
      have heqv_c : equivIdx (Sum.inr c) = Sum.inl c.1 := rfl
      fin_cases r
      · change bGMatrix G k₀ l₀ (Λ t) 1 (Sum.inl e1) (Sum.inl c.1) = 0
        rw [bGMatrix_inl_apply, bGColPair_inl]
        exact bGMatrix_off_zero_of_out (SL t) ι (hSL_off_zero t) e1.1 c.1.1
          (hpair_mem_range 0) (hrest_not_subset c)
      · change bGMatrix G k₀ l₀ (Λ t) 1 (Sum.inl e2) (Sum.inl c.1) = 0
        rw [bGMatrix_inl_apply, bGColPair_inl]
        exact bGMatrix_off_zero_of_out (SL t) ι (hSL_off_zero t) e2.1 c.1.1
          (hpair_mem_range 1) (hrest_not_subset c)
      · change bGMatrix G k₀ l₀ (Λ t) 1 (Sum.inr ()) (Sum.inl c.1) = 0
        rw [bGMatrix_inr_apply, bGColPair_inl]
        rcases hrest_not_subset c with hc1 | hc2
        · change SL t c.1.1.1 c.1.1.2 * (SL t c.1.1.1 c.1.1.1)⁻¹ +
            SL t c.1.1.2 c.1.1.1 * (SL t c.1.1.2 c.1.1.2)⁻¹ = 0
          rw [hSL_off_zero t c.1.1.1 c.1.1.2 c.1.2.1 (.inl hc1),
            hSL_off_zero t c.1.1.2 c.1.1.1 c.1.2.1.symm (.inr hc1)]; ring
        · change SL t c.1.1.1 c.1.1.2 * (SL t c.1.1.1 c.1.1.1)⁻¹ +
            SL t c.1.1.2 c.1.1.1 * (SL t c.1.1.2 c.1.1.2)⁻¹ = 0
          rw [hSL_off_zero t c.1.1.1 c.1.1.2 c.1.2.1 (.inr hc2),
            hSL_off_zero t c.1.1.2 c.1.1.1 c.1.2.1.symm (.inl hc2)]; ring
    have hC0 : (M t).toBlocks₂₁ = 0 := by
      ext r c; change bGMatrix G k₀ l₀ (Λ t) 1 (Sum.inl r.1) (equivIdx (Sum.inl c)) = 0
      rw [bGMatrix_inl_apply]
      exact bGMatrix_col_off_zero_of_out (SL t) ι (hSL_off_zero t) r.1.1
        (bGColPair k₀ l₀ (equivIdx (Sum.inl c))) r.1.2.1 (hrest_not_subset r) (hpair_mem_range c)
    rw [← Matrix.fromBlocks_toBlocks (M t), hB0, hC0]
  have hD0_ne : (Dblk 0).det ≠ 0 := by
    have hSL0 : SL 0 = (2 / 3 : ℝ) • (1 : Matrix V V ℝ) := by
      rw [hSL 0, h0_eq, sub_self, embedFin3_zero, add_zero]
    have hD0 : Dblk 0 = Matrix.diagonal (fun _ : Rest ↦ (4 / 9 : ℝ)) := by
      ext r₁ r₂; change bGMatrix G k₀ l₀ (Λ 0) 1 (Sum.inl r₁.1) (Sum.inl r₂.1) =
        Matrix.diagonal (fun _ : Rest ↦ (4 / 9 : ℝ)) r₁ r₂
      simp only [bGMatrix_inl_apply, bGColPair_inl, Matrix.diagonal_apply]
      change (if r₁.1.1.2 = r₂.1.1.1 then SL 0 r₁.1.1.1 r₂.1.1.2 * SL 0 r₁.1.1.2 r₁.1.1.2 -
          SL 0 r₁.1.1.1 r₁.1.1.2 * SL 0 r₁.1.1.2 r₂.1.1.2 else 0) +
        (if r₁.1.1.2 = r₂.1.1.2 then SL 0 r₁.1.1.1 r₂.1.1.1 * SL 0 r₁.1.1.2 r₁.1.1.2 -
          SL 0 r₁.1.1.1 r₁.1.1.2 * SL 0 r₁.1.1.2 r₂.1.1.1 else 0) = _
      rw [hSL0]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases heq : r₁ = r₂
      · subst heq; simp only [r₁.1.2.1.symm, ite_false, ite_true, r₁.1.2.1]; norm_num
      · simp only [heq, ite_false, ite_true]
        exact bGPrime_diag_half_two_thirds hno r₁.1 r₂.1 (fun h ↦ heq (Subtype.ext h))
    rw [hD0, Matrix.det_diagonal, Finset.prod_const]; exact pow_ne_zero _ (by norm_num)
  have hA12_ne : (Ablk (1 / 2)).det ≠ 0 := by
    have hEq : Ablk (1 / 2) = Matrix.of fun p q : Fin 3 ↦
        bGMatrix G k₀ l₀ (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
          embedFin3 ι (Λ₃ (1 / 2) - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 1
          (match p with | 0 => Sum.inl e1 | 1 => Sum.inl e2 | 2 => Sum.inr ())
          (match q with | 0 => Sum.inl e1 | 1 => Sum.inl e2 | 2 => Sum.inr ()) := by
      ext p q; fin_cases p <;> fin_cases q <;> rfl
    rw [hEq]; exact hA12_det
  have han_bG_entry : ∀ r c : NonLoopEdgeIdx G ⊕ Unit,
      AnalyticOnNhd ℝ (fun t : ℝ ↦ bGMatrix G k₀ l₀ (Λ t) 1 r c) Set.univ := fun r c t _ ↦ by
    rcases r with e | ⟨⟩
    · simp only [bGMatrix_inl_apply]
      change AnalyticAt ℝ (fun t : ℝ ↦
        (if e.1.2 = (bGColPair k₀ l₀ c).1 then SL t e.1.1 (bGColPair k₀ l₀ c).2 *
          SL t e.1.2 e.1.2 - SL t e.1.1 e.1.2 * SL t e.1.2 (bGColPair k₀ l₀ c).2 else 0) +
        (if e.1.2 = (bGColPair k₀ l₀ c).2 then SL t e.1.1 (bGColPair k₀ l₀ c).1 *
          SL t e.1.2 e.1.2 - SL t e.1.1 e.1.2 * SL t e.1.2 (bGColPair k₀ l₀ c).1 else 0)) t
      refine AnalyticAt.add ?_ ?_
      · split_ifs
        · exact ((han_SL _ _ t trivial).mul (han_SL _ _ t trivial)).sub
            ((han_SL _ _ t trivial).mul (han_SL _ _ t trivial))
        · exact analyticAt_const
      · split_ifs
        · exact ((han_SL _ _ t trivial).mul (han_SL _ _ t trivial)).sub
            ((han_SL _ _ t trivial).mul (han_SL _ _ t trivial))
        · exact analyticAt_const
    · simp only [bGMatrix_inr_apply]
      change AnalyticAt ℝ (fun t : ℝ ↦ SL t (bGColPair k₀ l₀ c).1 (bGColPair k₀ l₀ c).2 *
          (SL t (bGColPair k₀ l₀ c).1 (bGColPair k₀ l₀ c).1)⁻¹ +
        SL t (bGColPair k₀ l₀ c).2 (bGColPair k₀ l₀ c).1 *
          (SL t (bGColPair k₀ l₀ c).2 (bGColPair k₀ l₀ c).2)⁻¹) t
      refine AnalyticAt.add
        ((han_SL _ _ t trivial).mul ((han_SL _ _ t trivial).inv (hSL_diag_pos t _).ne'))
        ((han_SL _ _ t trivial).mul ((han_SL _ _ t trivial).inv (hSL_diag_pos t _).ne'))
  have han_A : AnalyticOnNhd ℝ (fun t : ℝ ↦ (Ablk t).det) Set.univ := fun t _ ↦
    analyticAt_matrix_det fun p q ↦
      han_bG_entry (equivIdx (Sum.inl p)) (equivIdx (Sum.inl q)) t trivial
  have han_D : AnalyticOnNhd ℝ (fun t : ℝ ↦ (Dblk t).det) Set.univ := fun t _ ↦
    analyticAt_matrix_det fun r₁ r₂ ↦
      han_bG_entry (equivIdx (Sum.inr r₁)) (equivIdx (Sum.inr r₂)) t trivial
  have hunion_null : (volume : Measure ℝ) ({t ∈ (Set.univ : Set ℝ) | (Ablk t).det = 0} ∪
        {t ∈ (Set.univ : Set ℝ) | (Dblk t).det = 0}) = 0 :=
    measure_union_null (han_A.measure_setOf_eq_zero isPreconnected_univ ⟨1 / 2, trivial, hA12_ne⟩)
      (han_D.measure_setOf_eq_zero isPreconnected_univ ⟨0, trivial, hD0_ne⟩)
  have hex_t : ∃ t : ℝ, (Ablk t).det ≠ 0 ∧ (Dblk t).det ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hvol : (volume : Measure ℝ) Set.univ = 0 := by
      have hEq : ({t ∈ (Set.univ : Set ℝ) | (Ablk t).det = 0} ∪
          {t ∈ (Set.univ : Set ℝ) | (Dblk t).det = 0}) = Set.univ := by
        ext t; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, true_and, iff_true]
        exact Classical.or_iff_not_imp_left.mpr fun hA ↦ hnone t hA
      exact hEq ▸ hunion_null
    simp at hvol
  obtain ⟨t_star, hAt, hDt⟩ := hex_t
  refine ⟨xCurve t_star, ?_, ?_, ?_⟩
  · rw [mem_edgeSpaceOpen_iff, hxCurve_mat t_star]; exact hρ t_star
  · intro u; rw [hxCurve_mat t_star]; exact (hSL_diag_pos t_star u).ne'
  · rw [hxCurve_mat t_star]; intro h0
    have hM0 : (M t_star).det = 0 := by
      change ((bGMatrix G k₀ l₀ (Λ t_star) 1).submatrix equivIdx equivIdx).det = 0
      rw [Matrix.det_submatrix_equiv_self, h0]
    rw [hM_diag t_star, Matrix.det_fromBlocks_zero₁₂] at hM0
    exact mul_ne_zero hAt hDt hM0

private lemma det_bGMatrix_triplet_nonzero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {k₀ a₀ l₀ : V}
    (hka : k₀ ≠ a₀) (hal : a₀ ≠ l₀) (hkl : k₀ ≠ l₀)
    (hnkl : ¬ G.Adj k₀ l₀) (hnlk : ¬ G.Adj l₀ k₀)
    (htrip : (G.Adj k₀ a₀ ∧ G.Adj a₀ l₀) ∨ (G.Adj a₀ k₀ ∧ G.Adj a₀ l₀)) :
    ∃ x ∈ edgeSpaceOpen G,
      (∀ u : V, (sigmaOf (matrixOfEdgeVec G x) 1 * matrixOfEdgeVec G x) u u ≠ 0) ∧
      (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) 1).det ≠ 0 := by
  rcases htrip with ⟨hka_adj, hal_adj⟩ | ⟨hak_adj, hal_adj⟩
  · let ι : Fin 3 ↪ V :=
      { toFun := ![k₀, a₀, l₀], inj' := fun p q h ↦ by fin_cases p <;> fin_cases q <;> simp_all }
    let e1 : NonLoopEdgeIdx G := ⟨(k₀, a₀), hka, hka_adj⟩
    let e2 : NonLoopEdgeIdx G := ⟨(a₀, l₀), hal, hal_adj⟩
    refine det_bGMatrix_triplet_nonzero_aux hno ι case1Lam3 case1Sig3 case1_nilpotent
      case1_lyapunov e1 e2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; exact hkl ((Prod.mk.inj (congrArg (fun z : NonLoopEdgeIdx G ↦ z.1) h)).1.trans
        (Prod.mk.inj (congrArg (fun z : NonLoopEdgeIdx G ↦ z.1) h)).2)
    · intro t; rw [supportedOn_iff]; intro u v hnadj
      have hne : u ≠ v := fun h ↦ hnadj (h ▸ hloop.adj u)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hne, ite_false, smul_zero,
        zero_add]
      by_cases huv : u ∈ Set.range ι ∧ v ∈ Set.range ι
      · rcases huv with ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩; rw [embedFin3_apply_image]
        simp only [case1Lam3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul]
        fin_cases p <;> fin_cases q <;> dsimp
        exacts [absurd rfl hne, absurd hka_adj hnadj, by norm_num, by norm_num, absurd rfl hne,
          absurd hal_adj hnadj, by norm_num, by norm_num, absurd rfl hne]
      · exact embedFin3_apply_of_not_mem ι _ huv
    · intro t p; simp only [Matrix.mul_apply, case1Sig3, case1Lam3, Matrix.of_apply,
        Fin.sum_univ_three]
      fin_cases p <;> norm_num <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    · intro c; fin_cases c
      exacts [⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩]
    · rintro ⟨⟨u, v⟩, hne, hadj⟩ hne1 hne2; by_contra hboth; push Not at hboth
      rcases hboth with ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩; fin_cases p <;> fin_cases q
      exacts [hne rfl, hne1 (Subtype.ext rfl), hnkl hadj,
        noMultiEdges_iff.mp hno k₀ a₀ hka hka_adj hadj, hne rfl, hne2 (Subtype.ext rfl),
        hnlk hadj, noMultiEdges_iff.mp hno a₀ l₀ hal hal_adj hadj, hne rfl]
    · intro p r t _; simp only [case1Sig3, Matrix.of_apply]
      fin_cases p <;> fin_cases r <;> dsimp <;> fun_prop
    · intro r q t _; simp only [case1Lam3, Matrix.of_apply]
      fin_cases r <;> fin_cases q <;> dsimp
      exacts [analyticAt_const, analyticAt_const.add analyticAt_id, analyticAt_const,
        analyticAt_const, analyticAt_const, analyticAt_const.add analyticAt_id,
        analyticAt_const, analyticAt_const, analyticAt_const]
    · ext p q; simp only [Matrix.mul_apply, case1Sig3, case1Lam3, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
      fin_cases p <;> fin_cases q <;> norm_num
    · have hρhalf : realSpectralRadius (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
          embedFin3 ι (case1Lam3 (1 / 2) - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) < 1 := by
        refine realSpectralRadius_half_add_of_pow_three_eq_zero ?_
        rw [embedFin3_pow ι _ 3 (by omega), case1_nilpotent, embedFin3_zero]
      have hSL_img : ∀ p q : Fin 3,
          (sigmaOf (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
            embedFin3 ι (case1Lam3 (1 / 2) - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 1 *
            (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
            embedFin3 ι (case1Lam3 (1 / 2) - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))))
            (ι p) (ι q) = (case1Sig3 (1 / 2) * case1Lam3 (1 / 2)) p q := fun p q ↦ by
        rw [sigmaOf_mul_block_fin3 ι (case1_lyapunov (1 / 2)) hρhalf]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          EmbeddingLike.apply_eq_iff_eq, smul_eq_mul, embedFin3_apply_image, Matrix.sub_apply]
        ring
      have hι0 : ι 0 = k₀ := rfl; have hι2 : ι 2 = l₀ := rfl
      have he1_eq : e1.1 = (ι 0, ι 1) := rfl; have he2_eq : e2.1 = (ι 1, ι 2) := rfl
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, bGMatrix_inl_apply, bGMatrix_inr_apply, bGColPair_inl,
        bGColPair_inr, he1_eq, he2_eq, ← hι0, ← hι2, hSL_img, EmbeddingLike.apply_eq_iff_eq]
      simp only [case1Sig3, case1Lam3, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
      norm_num
  · let ι : Fin 3 ↪ V :=
      { toFun := ![a₀, k₀, l₀], inj' := fun p q h ↦ by fin_cases p <;> fin_cases q <;> simp_all }
    let e1 : NonLoopEdgeIdx G := ⟨(a₀, k₀), hka.symm, hak_adj⟩
    let e2 : NonLoopEdgeIdx G := ⟨(a₀, l₀), hal, hal_adj⟩
    refine det_bGMatrix_triplet_nonzero_aux hno ι case2Lam3 case2Sig3 case2_nilpotent
      case2_lyapunov e1 e2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; exact hkl (Prod.mk.inj (congrArg (fun z : NonLoopEdgeIdx G ↦ z.1) h)).2
    · intro t; rw [supportedOn_iff]; intro u v hnadj
      have hne : u ≠ v := fun h ↦ hnadj (h ▸ hloop.adj u)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hne, ite_false, smul_zero,
        zero_add]
      by_cases huv : u ∈ Set.range ι ∧ v ∈ Set.range ι
      · rcases huv with ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩; rw [embedFin3_apply_image]
        simp only [case2Lam3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul]
        fin_cases p <;> fin_cases q <;> dsimp
        exacts [absurd rfl hne, absurd hak_adj hnadj, absurd hal_adj hnadj, by norm_num,
          absurd rfl hne, by norm_num, by norm_num, by norm_num, absurd rfl hne]
      · exact embedFin3_apply_of_not_mem ι _ huv
    · intro t p; simp only [Matrix.mul_apply, case2Sig3, case2Lam3, Matrix.of_apply,
        Fin.sum_univ_three]
      fin_cases p <;> norm_num <;> nlinarith [sq_nonneg t]
    · intro c; fin_cases c
      exacts [⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩]
    · rintro ⟨⟨u, v⟩, hne, hadj⟩ hne1 hne2; by_contra hboth; push Not at hboth
      rcases hboth with ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩; fin_cases p <;> fin_cases q
      exacts [hne rfl, hne1 (Subtype.ext rfl), hne2 (Subtype.ext rfl),
        noMultiEdges_iff.mp hno a₀ k₀ hka.symm hak_adj hadj, hne rfl, hnkl hadj,
        noMultiEdges_iff.mp hno a₀ l₀ hal hal_adj hadj, hnlk hadj, hne rfl]
    · intro p r t _; simp only [case2Sig3, Matrix.of_apply]
      fin_cases p <;> fin_cases r <;> dsimp <;> fun_prop
    · intro r q t _; simp only [case2Lam3, Matrix.of_apply]
      fin_cases r <;> fin_cases q <;> dsimp
      exacts [analyticAt_const, analyticAt_const.add analyticAt_id,
        analyticAt_const.add analyticAt_id, analyticAt_const, analyticAt_const,
        analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_const]
    · ext p q; simp only [Matrix.mul_apply, case2Sig3, case2Lam3, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
      fin_cases p <;> fin_cases q <;> norm_num
    · have hρhalf : realSpectralRadius (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
          embedFin3 ι (case2Lam3 (1 / 2) - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) < 1 := by
        refine realSpectralRadius_half_add_of_pow_three_eq_zero ?_
        rw [embedFin3_pow ι _ 3 (by omega), case2_nilpotent, embedFin3_zero]
      have hSL_img : ∀ p q : Fin 3,
          (sigmaOf (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
            embedFin3 ι (case2Lam3 (1 / 2) - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 1 *
            (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) +
            embedFin3 ι (case2Lam3 (1 / 2) - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))))
            (ι p) (ι q) = (case2Sig3 (1 / 2) * case2Lam3 (1 / 2)) p q := fun p q ↦ by
        rw [sigmaOf_mul_block_fin3 ι (case2_lyapunov (1 / 2)) hρhalf]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          EmbeddingLike.apply_eq_iff_eq, smul_eq_mul, embedFin3_apply_image, Matrix.sub_apply]
        ring
      have hι1 : ι 1 = k₀ := rfl; have hι2 : ι 2 = l₀ := rfl
      have he1_eq : e1.1 = (ι 0, ι 1) := rfl; have he2_eq : e2.1 = (ι 0, ι 2) := rfl
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, bGMatrix_inl_apply, bGMatrix_inr_apply, bGColPair_inl,
        bGColPair_inr, he1_eq, he2_eq, ← hι1, ← hι2, hSL_img, EmbeddingLike.apply_eq_iff_eq]
      simp only [case2Sig3, case2Lam3, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
      norm_num

/-- Given a triplet `(k₀, a₀, l₀)` as in `exists_triplet_of_nrCount_le_ncPrime`, there exists an
explicit witness `x ∈ edgeSpaceOpen G` at which every diagonal entry of
`sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x` is nonzero and `det(B_G) ≠ 0`. -/
theorem exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero_of_triplet {G : Digraph V}
    [Fintype (EdgeIdx G)] (hloop : HasSelfLoops G) (hno : NoMultiEdges G)
    {k₀ a₀ l₀ : V} (hka : k₀ ≠ a₀) (hal : a₀ ≠ l₀) (hkl : k₀ ≠ l₀)
    (hnkl : ¬ G.Adj k₀ l₀) (hnlk : ¬ G.Adj l₀ k₀)
    (htrip : (G.Adj k₀ a₀ ∧ G.Adj a₀ l₀) ∨ (G.Adj a₀ k₀ ∧ G.Adj a₀ l₀))
    {ω : ℝ} (hω : ω ≠ 0) :
    ∃ x ∈ edgeSpaceOpen G,
      (∀ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u ≠ 0) ∧
        (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω).det ≠ 0 := by
  obtain ⟨x, hx, hdiag1, hdet1⟩ :=
    det_bGMatrix_triplet_nonzero hloop hno hka hal hkl hnkl hnlk htrip
  refine ⟨x, hx, ?_, ?_⟩
  · intro u; rw [sigmaOf_smul_omega, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero hω (hdiag1 u)
  · rw [det_bGMatrix_omega G k₀ l₀ _ hω]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hω)) hdet1

/-- **Lemma `lem:B_G_rank_nr` (for a triplet pair)**: under `HasSelfLoops G`, `NoMultiEdges G`,
and `ω ≠ 0`, for any triplet `(k₀, a₀, l₀)` as above, the set of `x ∈ edgeSpaceOpen G` at which
`det(B_G(k₀, l₀)) = 0` has Lebesgue measure zero. -/
theorem measure_setOf_bGMatrix_det_eq_zero_of_triplet {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G)
    {k₀ a₀ l₀ : V} (hka : k₀ ≠ a₀) (hal : a₀ ≠ l₀) (hkl : k₀ ≠ l₀)
    (hnkl : ¬ G.Adj k₀ l₀) (hnlk : ¬ G.Adj l₀ k₀)
    (htrip : (G.Adj k₀ a₀ ∧ G.Adj a₀ l₀) ∨ (G.Adj a₀ k₀ ∧ G.Adj a₀ l₀))
    {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G | (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω).det = 0} = 0 := by
  let diagProd : (EdgeIdx G → ℝ) → ℝ := fun x ↦ ∏ u : V, polySL G ω x u u
  let offDiagProd : (EdgeIdx G → ℝ) → V → ℝ := fun x v ↦ ∏ u ∈ Finset.univ.erase v, polySL G ω x u u
  let polyMat : (EdgeIdx G → ℝ) →
      Matrix (NonLoopEdgeIdx G ⊕ Unit) (NonLoopEdgeIdx G ⊕ Unit) ℝ := fun x ↦
    Matrix.of fun r c ↦ let ab := bGColPair k₀ l₀ c
      match r with
      | Sum.inl e =>
        (if e.1.2 = ab.1 then polySL G ω x e.1.1 ab.2 * polySL G ω x e.1.2 e.1.2 -
          polySL G ω x e.1.1 e.1.2 * polySL G ω x e.1.2 ab.2 else 0) +
        (if e.1.2 = ab.2 then polySL G ω x e.1.1 ab.1 * polySL G ω x e.1.2 e.1.2 -
          polySL G ω x e.1.1 e.1.2 * polySL G ω x e.1.2 ab.1 else 0)
      | Sum.inr () => polySL G ω x ab.1 ab.2 * offDiagProd x ab.1 +
          polySL G ω x ab.2 ab.1 * offDiagProd x ab.2
  have hrel : ∀ {x : EdgeIdx G → ℝ} (hx : x ∈ edgeSpaceOpen G)
      (hdiag : ∀ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u ≠ 0),
      ∃ s : NonLoopEdgeIdx G ⊕ Unit → ℝ, (∀ r, s r ≠ 0) ∧
        polyMat x = Matrix.diagonal s * bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω := by
    intro x hx hdiag
    let d := MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) ω) (sigmaDenomPoly G)
    have hd_ne : d ≠ 0 := eval_sigmaDenomPoly_ne_zero_of_mem_edgeSpaceOpen hx ω
    have hpoly_sl : ∀ u v : V,
        polySL G ω x u v = d * (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u v := by
      intro u v; have h := congr_fun₂ (sigmaOf_mul_eq_inv_smul_polySL hx ω) u v
      simp only [Matrix.smul_apply, smul_eq_mul] at h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
    let s : NonLoopEdgeIdx G ⊕ Unit → ℝ := Sum.elim (fun _ ↦ d ^ 2) (fun _ ↦ diagProd x)
    refine ⟨s, ?_, ?_⟩
    · rintro (e | ⟨⟩)
      · exact pow_ne_zero 2 hd_ne
      · refine Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_
        rw [hpoly_sl u u]; exact mul_ne_zero hd_ne (hdiag u)
    · ext r c; rw [Matrix.diagonal_mul]
      rcases r with e | ⟨⟩
      · simp only [polyMat, Matrix.of_apply, s, Sum.elim_inl, bGMatrix_inl_apply]
        simp_rw [hpoly_sl]; split_ifs <;> ring
      · simp only [polyMat, Matrix.of_apply, s, Sum.elim_inr, bGMatrix_inr_apply]
        have hdiag_split : ∀ v : V, diagProd x = polySL G ω x v v * offDiagProd x v := fun v ↦
          (Finset.mul_prod_erase Finset.univ (fun u ↦ polySL G ω x u u) (Finset.mem_univ v)).symm
        let a := (bGColPair k₀ l₀ c).1; let b := (bGColPair k₀ l₀ c).2
        have hterm : ∀ v : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v v ≠ 0 →
            ∀ w : V, (d * (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v w) *
              offDiagProd x v =
              diagProd x * ((sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v w *
                ((sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v v)⁻¹) := by
          intro v hv w; rw [hdiag_split v, hpoly_sl v v]
          have hinv : (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v v *
              ((sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v v)⁻¹ = 1 :=
            mul_inv_cancel₀ hv
          calc (d * (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v w) * offDiagProd x v
              = d * ((sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v v *
                  ((sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v v)⁻¹) *
                  (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v w *
                  offDiagProd x v := by rw [hinv]; ring
            _ = (d * (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v v *
                  offDiagProd x v) * ((sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v w *
                  ((sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) v v)⁻¹) := by ring
        rw [hpoly_sl a b, hpoly_sl b a, hterm a (hdiag a) b, hterm b (hdiag b) a]; ring
  have hsub : {x ∈ edgeSpaceOpen G | (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω).det = 0} ⊆
      {x ∈ edgeSpaceOpen G |
        ∃ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u = 0} ∪
      {x ∈ (Set.univ : Set (EdgeIdx G → ℝ)) | (polyMat x).det = 0} := by
    rintro x ⟨hx, hdet0⟩
    by_cases hdiag : ∀ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u ≠ 0
    · right; obtain ⟨s, _, hs⟩ := hrel hx hdiag
      refine ⟨trivial, ?_⟩; rw [hs, Matrix.det_mul, hdet0, mul_zero]
    · left; push Not at hdiag; exact ⟨hx, hdiag⟩
  have han : AnalyticOnNhd ℝ (fun x : EdgeIdx G → ℝ ↦ (polyMat x).det) Set.univ := fun x _ ↦
    analyticAt_matrix_det fun r c ↦ by
      have han_off : ∀ v : V, AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦ offDiagProd y v) x := fun v ↦ by
        have hprod := Finset.analyticAt_prod (𝕜 := ℝ) (Finset.univ.erase v)
          (f := fun (u : V) (y : EdgeIdx G → ℝ) ↦ polySL G ω y u u)
          fun u _ ↦ analyticAt_polySL_entry G ω u u x
        convert hprod using 1; ext y; simp [offDiagProd]
      rcases r with e | ⟨⟩
      · simp only [polyMat, Matrix.of_apply]; refine AnalyticAt.add ?_ ?_
        · split_ifs
          · exact ((analyticAt_polySL_entry G ω _ _ x).mul (analyticAt_polySL_entry G ω _ _ x)).sub
              ((analyticAt_polySL_entry G ω _ _ x).mul (analyticAt_polySL_entry G ω _ _ x))
          · exact analyticAt_const
        · split_ifs
          · exact ((analyticAt_polySL_entry G ω _ _ x).mul (analyticAt_polySL_entry G ω _ _ x)).sub
              ((analyticAt_polySL_entry G ω _ _ x).mul (analyticAt_polySL_entry G ω _ _ x))
          · exact analyticAt_const
      · simp only [polyMat, Matrix.of_apply]
        exact ((analyticAt_polySL_entry G ω _ _ x).mul (han_off _)).add
          ((analyticAt_polySL_entry G ω _ _ x).mul (han_off _))
  obtain ⟨x₀, hx₀, hdiag₀, hdet₀⟩ :=
    exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero_of_triplet
      hloop hno hka hal hkl hnkl hnlk htrip hω
  obtain ⟨s₀, hs₀, hmat₀⟩ := hrel hx₀ hdiag₀
  have hP₀ : (polyMat x₀).det ≠ 0 := by
    rw [hmat₀, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hs₀ r) hdet₀
  refine measure_mono_null hsub (measure_union_null
    (measure_setOf_sigmaOf_mul_diag_eq_zero hloop hω)
    (han.measure_setOf_eq_zero isPreconnected_univ ⟨x₀, trivial, hP₀⟩))

/-- **Lemma `lem:B_G_rank_nr` (existence of non-vanishing pair & witness)**: under `HasSelfLoops G`,
`NoMultiEdges G`, `nrCount G ≤ ncPrime G`, and `ω ≠ 0`, there exist `k₀ l₀` with
`s(k₀, l₀) ∈ nonAdjacentSameMCPairs G` and a parameter `x ∈ edgeSpaceOpen G` at which all
diagonal entries of `sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x` are nonzero and
`det(bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω) ≠ 0`. -/
theorem exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) (hle : nrCount G ≤ ncPrime G)
    {ω : ℝ} (hω : ω ≠ 0) :
    ∃ k₀ l₀ : V, s(k₀, l₀) ∈ nonAdjacentSameMCPairs G ∧
      ∃ x ∈ edgeSpaceOpen G,
        (∀ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u ≠ 0) ∧
          (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω).det ≠ 0 := by
  obtain ⟨k₀, a₀, l₀, hka, hal, hkl, hnkl, hnlk, htrip⟩ :=
    exists_triplet_of_nrCount_le_ncPrime hloop hno hle
  have hmc : SameMaximalClass G k₀ l₀ := by
    rcases htrip with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact sameMaximalClass_iff_exists_common_ancestor.mpr ⟨k₀, Relation.ReflTransGen.refl,
        (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)⟩
    · exact sameMaximalClass_iff_exists_common_ancestor.mpr
        ⟨a₀, Relation.ReflTransGen.single h1, Relation.ReflTransGen.single h2⟩
  refine ⟨k₀, l₀, mem_nonAdjacentSameMCPairs_mk.mpr ⟨hkl, hnkl, hnlk, hmc⟩,
    exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero_of_triplet
      hloop hno hka hal hkl hnkl hnlk htrip hω⟩

/-- **Lemma `lem:B_G_rank_nr`**: under `HasSelfLoops G`,
`NoMultiEdges G`, `nrCount G ≤ ncPrime G`, and `ω ≠ 0`, there exists a pair
`s(k₀, l₀) ∈ nonAdjacentSameMCPairs G` for which
`{x ∈ edgeSpaceOpen G | (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω).det = 0}` has Lebesgue measure
zero. -/
theorem measure_setOf_bGMatrix_det_eq_zero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) (hle : nrCount G ≤ ncPrime G)
    {ω : ℝ} (hω : ω ≠ 0) :
    ∃ k₀ l₀ : V, s(k₀, l₀) ∈ nonAdjacentSameMCPairs G ∧
      (volume : Measure (EdgeIdx G → ℝ))
        {x ∈ edgeSpaceOpen G | (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω).det = 0} = 0 := by
  obtain ⟨k₀, a₀, l₀, hka, hal, hkl, hnkl, hnlk, htrip⟩ :=
    exists_triplet_of_nrCount_le_ncPrime hloop hno hle
  have hmc : SameMaximalClass G k₀ l₀ := by
    rcases htrip with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact sameMaximalClass_iff_exists_common_ancestor.mpr ⟨k₀, Relation.ReflTransGen.refl,
        (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)⟩
    · exact sameMaximalClass_iff_exists_common_ancestor.mpr
        ⟨a₀, Relation.ReflTransGen.single h1, Relation.ReflTransGen.single h2⟩
  exact ⟨k₀, l₀, mem_nonAdjacentSameMCPairs_mk.mpr ⟨hkl, hnkl, hnlk, hmc⟩,
    measure_setOf_bGMatrix_det_eq_zero_of_triplet hloop hno hka hal hkl hnkl hnlk htrip hω⟩

end GenericFullRankBG

/-! ### 2. Theorem `thm:rank_no_multi_edges` and Concrete Witnesses -/

section MainTheoremAndWitnesses

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma rank_jacobianMatrix_le_min {G : Digraph V} {Λ : Matrix V V ℝ}
    (hρ : realSpectralRadius Λ < 1) (hΛ : SupportedOn G Λ) (ω : ℝ) :
    (jacobianMatrix G Λ ω).rank ≤ min (nrCount G) (ncPrime G) := by
  classical
  refine le_min ?_ (rank_jacobianMatrix_le_ncPrime hρ hΛ ω)
  rw [← card_paramIdx_eq G]
  exact Matrix.rank_le_card_height (jacobianMatrix G Λ ω)

/-- Explicit parameter witness in `edgeSpaceOpen G` at which the Jacobian rank is at least
`min (nrCount G) (ncPrime G)`. -/
theorem exists_mem_edgeSpaceOpen_min_le_rank_jacobianMatrix {G : Digraph V}
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ x ∈ edgeSpaceOpen G,
      min (nrCount G) (ncPrime G) ≤ (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank := by
  classical
  by_cases hle : nrCount G ≤ ncPrime G
  · obtain ⟨k₀, l₀, hpair, x, hx, hdiag, hdet⟩ :=
      exists_mem_edgeSpaceOpen_bGMatrix_det_ne_zero hloop hno hle hω
    have hu := isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one (mem_edgeSpaceOpen_iff.mp hx)
    refine ⟨x, hx, ?_⟩; rw [min_eq_left hle]
    exact nrCount_le_rank_jacobianMatrix_of_bGMatrix_det_ne_zero hloop
      (mem_nonAdjacentSameMCPairs_mk.mp hpair).1 hu hdiag hdet
  · have hlt : ncPrime G < nrCount G := Nat.lt_of_not_le hle
    obtain ⟨x, hx, hdiag, hdet⟩ := exists_mem_edgeSpaceOpen_bGPrimeMatrix_det_ne_zero hloop hno hω
    have hu := isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one (mem_edgeSpaceOpen_iff.mp hx)
    refine ⟨x, hx, ?_⟩
    rw [min_eq_right hlt.le, (ncPrime_eq_edgeCount_of_ncPrime_lt_nrCount hloop hno hlt).1]
    exact edgeCount_le_rank_jacobianMatrix_of_bGPrimeMatrix_det_ne_zero hloop hu hdiag hdet

/-- Explicit parameter witness in `edgeSpaceOpen G` at which
`(jacobianMatrix G (matrixOfEdgeVec G x) ω).rank = min (nrCount G) (ncPrime G)`. -/
theorem exists_mem_edgeSpaceOpen_rank_jacobianMatrix_eq_min {G : Digraph V}
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ x ∈ edgeSpaceOpen G,
      (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank = min (nrCount G) (ncPrime G) := by
  obtain ⟨x, hx, hge⟩ := exists_mem_edgeSpaceOpen_min_le_rank_jacobianMatrix hloop hno hω
  exact ⟨x, hx, le_antisymm
    (rank_jacobianMatrix_le_min (mem_edgeSpaceOpen_iff.mp hx) (supportedOn_matrixOfEdgeVec G x) ω)
    hge⟩

/-- **Theorem `thm:rank_no_multi_edges` (lower-bound null set)**: under `HasSelfLoops G`,
`NoMultiEdges G`, and `ω ≠ 0`, the set of edge-weight vectors `x ∈ edgeSpaceOpen G` at which
`(jacobianMatrix G (matrixOfEdgeVec G x) ω).rank < min (nrCount G) (ncPrime G)` has Lebesgue
measure zero. -/
theorem measure_setOf_rank_jacobianMatrix_lt_min_eq_zero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G |
        (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank < min (nrCount G) (ncPrime G)} = 0 := by
  by_cases hle : nrCount G ≤ ncPrime G
  · obtain ⟨k₀, l₀, hpair, hnull_det⟩ := measure_setOf_bGMatrix_det_eq_zero hloop hno hle hω
    have hsub : {x ∈ edgeSpaceOpen G |
          (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank < min (nrCount G) (ncPrime G)} ⊆
        {x ∈ edgeSpaceOpen G |
          ∃ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u = 0} ∪
        {x ∈ edgeSpaceOpen G | (bGMatrix G k₀ l₀ (matrixOfEdgeVec G x) ω).det = 0} := by
      rintro x ⟨hx, hlt⟩
      by_cases hdiag : ∀ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u ≠ 0
      · right; refine ⟨hx, ?_⟩; by_contra hdet
        have hu :=
          isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one (mem_edgeSpaceOpen_iff.mp hx)
        have hge := nrCount_le_rank_jacobianMatrix_of_bGMatrix_det_ne_zero hloop
          (mem_nonAdjacentSameMCPairs_mk.mp hpair).1 hu hdiag hdet
        rw [min_eq_left hle] at hlt; omega
      · left; push Not at hdiag; exact ⟨hx, hdiag⟩
    exact measure_mono_null hsub
      (measure_union_null (measure_setOf_sigmaOf_mul_diag_eq_zero hloop hω) hnull_det)
  · have hlt : ncPrime G < nrCount G := Nat.lt_of_not_le hle
    have hnc_eq : ncPrime G = edgeCount G :=
      (ncPrime_eq_edgeCount_of_ncPrime_lt_nrCount hloop hno hlt).1
    have hsub : {x ∈ edgeSpaceOpen G |
          (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank < min (nrCount G) (ncPrime G)} ⊆
        {x ∈ edgeSpaceOpen G |
          ∃ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u = 0} ∪
        {x ∈ edgeSpaceOpen G | (bGPrimeMatrix G (matrixOfEdgeVec G x) ω).det = 0} := by
      rintro x ⟨hx, hlt_rank⟩
      by_cases hdiag : ∀ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u ≠ 0
      · right; refine ⟨hx, ?_⟩; by_contra hdet
        have hu :=
          isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one (mem_edgeSpaceOpen_iff.mp hx)
        have hge := edgeCount_le_rank_jacobianMatrix_of_bGPrimeMatrix_det_ne_zero
          hloop hu hdiag hdet
        rw [min_eq_right hlt.le, hnc_eq] at hlt_rank; omega
      · left; push Not at hdiag; exact ⟨hx, hdiag⟩
    exact measure_mono_null hsub
      (measure_union_null (measure_setOf_sigmaOf_mul_diag_eq_zero hloop hω)
        (measure_setOf_bGPrimeMatrix_det_eq_zero hloop hno hω))

/-- Almost everywhere on `edgeSpaceOpen G`, `(jacobianMatrix G (matrixOfEdgeVec G x) ω).rank ≥
min (nrCount G) (ncPrime G)`. -/
theorem ae_min_le_rank_jacobianMatrix {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {ω : ℝ} (hω : ω ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (EdgeIdx G → ℝ)),
      x ∈ edgeSpaceOpen G →
        min (nrCount G) (ncPrime G) ≤ (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank := by
  have hnull := measure_setOf_rank_jacobianMatrix_lt_min_eq_zero hloop hno hω
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hnull; push Not at hx; exact hx

/-- **Theorem `thm:rank_no_multi_edges`**: under
`HasSelfLoops G`, `NoMultiEdges G`, and `ω ≠ 0`, the set of edge-weight vectors
`x ∈ edgeSpaceOpen G` at which
`(jacobianMatrix G (matrixOfEdgeVec G x) ω).rank ≠ min (nrCount G) (ncPrime G)` has Lebesgue
measure zero. -/
theorem measure_setOf_rank_jacobianMatrix_ne_min_eq_zero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G |
        (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank ≠ min (nrCount G) (ncPrime G)} = 0 := by
  have heq : {x ∈ edgeSpaceOpen G |
        (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank ≠ min (nrCount G) (ncPrime G)} =
      {x ∈ edgeSpaceOpen G |
        (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank < min (nrCount G) (ncPrime G)} := by
    ext x; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hx
    have hle := rank_jacobianMatrix_le_min (mem_edgeSpaceOpen_iff.mp hx)
      (supportedOn_matrixOfEdgeVec G x) ω
    omega
  rw [heq]; exact measure_setOf_rank_jacobianMatrix_lt_min_eq_zero hloop hno hω

/-- Almost everywhere on `edgeSpaceOpen G`,
`(jacobianMatrix G (matrixOfEdgeVec G x) ω).rank = min (nrCount G) (ncPrime G)`. -/
theorem ae_rank_jacobianMatrix_eq_min {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {ω : ℝ} (hω : ω ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (EdgeIdx G → ℝ)),
      x ∈ edgeSpaceOpen G →
        (jacobianMatrix G (matrixOfEdgeVec G x) ω).rank = min (nrCount G) (ncPrime G) := by
  have hnull := measure_setOf_rank_jacobianMatrix_ne_min_eq_zero hloop hno hω
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hnull; push Not at hx; exact hx

/-- Concrete Case 2 (`ncPrime < nrCount`) witness on `exampleVeeFinThree`: there exists a
parameter `x ∈ edgeSpaceOpen exampleVeeFinThree` with Jacobian rank `5 = min 6 5`. -/
theorem exists_rank_jacobianMatrix_exampleVeeFinThree :
    ∃ x ∈ edgeSpaceOpen exampleVeeFinThree,
      (jacobianMatrix exampleVeeFinThree (matrixOfEdgeVec exampleVeeFinThree x) 1).rank = 5 := by
  classical
  obtain ⟨hnc, hnr, _⟩ := ncPrime_lt_nrCount_exampleVeeFinThree
  obtain ⟨x, hx, hrank⟩ := exists_mem_edgeSpaceOpen_rank_jacobianMatrix_eq_min
    hasSelfLoops_exampleVeeFinThree noMultiEdges_exampleVeeFinThree (ω := 1) one_ne_zero
  rw [hnc, hnr] at hrank; exact ⟨x, hx, hrank⟩

/-- Concrete Case 1 (`nrCount ≤ ncPrime`) witness on `exampleFinSix`: there exists a parameter
`x ∈ edgeSpaceOpen exampleFinSix` with Jacobian rank `nrCount exampleFinSix`. -/
theorem exists_rank_jacobianMatrix_exampleFinSix :
    ∃ x ∈ edgeSpaceOpen exampleFinSix,
      (jacobianMatrix exampleFinSix (matrixOfEdgeVec exampleFinSix x) 1).rank =
        nrCount exampleFinSix := by
  classical
  have hle := nrCount_le_ncPrime_exampleFinSix.1
  obtain ⟨x, hx, hrank⟩ := exists_mem_edgeSpaceOpen_rank_jacobianMatrix_eq_min
    hasSelfLoops_exampleFinSix noMultiEdges_exampleFinSix (ω := 1) one_ne_zero
  rw [min_eq_left hle] at hrank; exact ⟨x, hx, hrank⟩

end MainTheoremAndWitnesses

end Papers.arxiv_2504_03466
