/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawang Nie, Xindong Tang, Jinling Zhou,
   "Robust Completion for Rank-1 Tensors with Noises", arXiv:2504.00398,
   https://arxiv.org/abs/2504.00398, DOI: https://doi.org/10.1007/s10915-026-03306-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00398.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hessian, Augmented Jacobian `Z`, and Least-Squares Tensor Retrieval

Formalizes the Hessian `H(aHat, bHat)`, augmented Jacobian `Z = [Ẑ ; D̂]`, full-column-rank
condition `rank Z = n₁ + n₂`, singular/nonsingular pairs `(a, b)`, closed-form least-squares
retrieval `c*`, and Algorithm `\ref{alg:r1tc}` for Nie–Tang–Zhou, *Robust Completion for Rank-1
Tensors with Noises* (`arXiv:2504.00398`).

## Main declarations

- `zVec`, `inner_zVec_sumElim`, `hessianMat`, `posSemidef_hessianMat`,
  `hessianMat_dotProduct_mulVec`, `hessianMat_dotProduct_mulVec_eq_zero_iff`,
  `zMatrix`, `HasFullRankZ`, `hasFullRankZ_iff`.
- `sliceProdNormSq`, `IsSingularPair`, `IsNonsingularPair`,
  `isNonsingularPair_iff_not_isSingularPair`,
  `isNonsingularPair_iff_pos_sliceProdNormSq`.
- `lsSliceObj`, `lsObjective`, `lsObjective_eq_tensorNormOn_sq`, `leastSquaresC`,
  `leastSquaresC_rankOneTensor`, `leastSquaresC_isUniqueMinimizer_of_isNonsingularPair`,
  `rankOneTensor_leastSquaresC_neg_left`, `rankOneTensor_leastSquaresC_neg_right`.
- `algR1TC`, `mem_algR1TC_iff`, `algR1TC_sound`, `algR1TC_exact_of_rankOneTensor`.

## Source correspondence

Anchored to `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_00398

/-! ### 1. Hessian `H(aHat, bHat)` and Augmented Jacobian `Z` -/

section JacobianZ
variable {n₁ n₂ n₃ : ℕ}

private theorem sum_mulVec_apply {α ι : Type*} [Fintype α] (s : Finset ι)
    (M : ι → Matrix α α ℝ) (x : α → ℝ) : (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  ext r; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem dotProduct_sum_sum_vecMulVec {α ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype α]
    (t : ι₁ → Finset ι₂) (u : ι₁ → ι₂ → α → ℝ) (x : α → ℝ) :
    x ⬝ᵥ (∑ i : ι₁, ∑ j ∈ t i, Matrix.vecMulVec (u i j) (u i j)) *ᵥ x =
      ∑ i : ι₁, ∑ j ∈ t i, (u i j ⬝ᵥ x) ^ 2 := by
  rw [sum_mulVec_apply, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_mulVec_apply, dotProduct_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm, sq]

section
variable (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
  (cHat : EuclideanSpace ℝ (Fin n₃))

/-- Gradient vector `ẑ_{p,q,k} ∈ ℝ^{n₁ + n₂}` (`main.tex` lines 853–857). -/
noncomputable def zVec (p q : Fin n₁ × Fin n₂) (k : Fin n₃) :
    EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂) :=
  WithLp.toLp 2 <| Sum.elim
    ((√2 * cHat.ofLp k) • ((aHat.ofLp p.1 * bHat.ofLp p.2 * bHat.ofLp q.2) •
      (Pi.single q.1 1 : Fin n₁ → ℝ) - (aHat.ofLp q.1 * bHat.ofLp q.2 * bHat.ofLp p.2) •
        (Pi.single p.1 1 : Fin n₁ → ℝ)))
    ((√2 * cHat.ofLp k) • ((aHat.ofLp p.1 * bHat.ofLp p.2 * aHat.ofLp q.1) •
      (Pi.single q.2 1 : Fin n₂ → ℝ) - (aHat.ofLp q.1 * bHat.ofLp q.2 * aHat.ofLp p.1) •
        (Pi.single p.2 1 : Fin n₂ → ℝ)))

@[simp, grind =] theorem zVec_apply_inl (p q : Fin n₁ × Fin n₂) (k : Fin n₃) (i : Fin n₁) :
    (zVec aHat bHat cHat p q k).ofLp (Sum.inl i) = √2 * cHat.ofLp k *
      (aHat.ofLp p.1 * bHat.ofLp p.2 * bHat.ofLp q.2 * (Pi.single q.1 (1 : ℝ) : Fin n₁ → ℝ) i -
        aHat.ofLp q.1 * bHat.ofLp q.2 * bHat.ofLp p.2 *
          (Pi.single p.1 (1 : ℝ) : Fin n₁ → ℝ) i) := by rfl

@[simp, grind =] theorem zVec_apply_inr (p q : Fin n₁ × Fin n₂) (k : Fin n₃) (j : Fin n₂) :
    (zVec aHat bHat cHat p q k).ofLp (Sum.inr j) = √2 * cHat.ofLp k *
      (aHat.ofLp p.1 * bHat.ofLp p.2 * aHat.ofLp q.1 * (Pi.single q.2 (1 : ℝ) : Fin n₂ → ℝ) j -
        aHat.ofLp q.1 * bHat.ofLp q.2 * aHat.ofLp p.1 *
          (Pi.single p.2 (1 : ℝ) : Fin n₂ → ℝ) j) := by rfl

@[simp] theorem zVec_self (p : Fin n₁ × Fin n₂) (k : Fin n₃) : zVec aHat bHat cHat p p k = 0 := by
  ext x; rcases x with i | j <;> simp [zVec_apply_inl, zVec_apply_inr]

theorem zVec_swap (p q : Fin n₁ × Fin n₂) (k : Fin n₃) :
    zVec aHat bHat cHat q p k = -zVec aHat bHat cHat p q k := by
  ext x; rcases x with i | j <;>
    simp only [PiLp.neg_apply, zVec_apply_inl, zVec_apply_inr] <;> ring

/-- Inner product of `zVec aHat bHat cHat p q k` with a block pair `(u, v)`. -/
theorem inner_zVec_sumElim (p q : Fin n₁ × Fin n₂) (k : Fin n₃)
    (u : EuclideanSpace ℝ (Fin n₁)) (v : EuclideanSpace ℝ (Fin n₂)) :
    ⟪zVec aHat bHat cHat p q k, WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)⟫_ℝ =
      √2 * cHat.ofLp k *
        ((aHat.ofLp p.1 * bHat.ofLp p.2 * bHat.ofLp q.2 * u.ofLp q.1 -
            aHat.ofLp q.1 * bHat.ofLp q.2 * bHat.ofLp p.2 * u.ofLp p.1) +
          (aHat.ofLp p.1 * bHat.ofLp p.2 * aHat.ofLp q.1 * v.ofLp q.2 -
            aHat.ofLp q.1 * bHat.ofLp q.2 * aHat.ofLp p.1 * v.ofLp p.2)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, zVec_apply_inl, zVec_apply_inr]
  have hu (i₀ : Fin n₁) : ∑ i, u.ofLp i * (Pi.single i₀ (1 : ℝ) : Fin n₁ → ℝ) i = u.ofLp i₀ :=
    by simpa [dotProduct] using dotProduct_single_one u.ofLp i₀
  have hv (j₀ : Fin n₂) : ∑ j, v.ofLp j * (Pi.single j₀ (1 : ℝ) : Fin n₂ → ℝ) j = v.ofLp j₀ :=
    by simpa [dotProduct] using dotProduct_single_one v.ofLp j₀
  simp_rw [mul_sub, mul_left_comm (u.ofLp _), mul_left_comm (v.ofLp _), Finset.sum_sub_distrib,
    ← Finset.mul_sum, hu, hv]; ring

end

section
variable (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (aHat : EuclideanSpace ℝ (Fin n₁))
  (bHat : EuclideanSpace ℝ (Fin n₂)) (cHat : EuclideanSpace ℝ (Fin n₃))

/-- Hessian `H(aHat, bHat)` of `\hat{\phi}` at `(aHat, bHat)` (`\eqref{eq:Hab}`). -/
noncomputable def hessianMat : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k,
    Matrix.vecMulVec (zVec aHat bHat cHat pq.1 pq.2 k).ofLp
      (zVec aHat bHat cHat pq.1 pq.2 k).ofLp

theorem hessianMat_def : hessianMat Ω aHat bHat cHat =
    ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k, Matrix.vecMulVec
      (zVec aHat bHat cHat pq.1 pq.2 k).ofLp (zVec aHat bHat cHat pq.1 pq.2 k).ofLp := by rfl

/-- `hessianMat Ω aHat bHat cHat` is positive semidefinite. -/
theorem posSemidef_hessianMat : (hessianMat Ω aHat bHat cHat).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun k _ ↦ Matrix.posSemidef_sum _ fun pq _ ↦ ?_
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (zVec aHat bHat cHat pq.1 pq.2 k).ofLp

theorem isSymm_hessianMat : (hessianMat Ω aHat bHat cHat).IsSymm :=
  (posSemidef_hessianMat Ω aHat bHat cHat).isHermitian.isSymm

/-- Quadratic-form formula `w ⬝ᵥ (H w) = ∑_k ∑_{p < q} ((z_{p,q,k}) ⬝ᵥ w)^2`. -/
theorem hessianMat_dotProduct_mulVec (w : Fin n₁ ⊕ Fin n₂ → ℝ) :
    w ⬝ᵥ (hessianMat Ω aHat bHat cHat *ᵥ w) = ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k,
      ((zVec aHat bHat cHat pq.1 pq.2 k).ofLp ⬝ᵥ w) ^ 2 := by
  rw [hessianMat_def, dotProduct_sum_sum_vecMulVec]

/-- Null-quadratic vectors of `hessianMat` are orthogonal to every `zVec`. -/
theorem hessianMat_dotProduct_mulVec_eq_zero_iff {w : Fin n₁ ⊕ Fin n₂ → ℝ} :
    w ⬝ᵥ (hessianMat Ω aHat bHat cHat *ᵥ w) = 0 ↔
      ∀ k : Fin n₃, ∀ pq ∈ sliceOrderedPairs Ω k,
        (zVec aHat bHat cHat pq.1 pq.2 k).ofLp ⬝ᵥ w = 0 := by
  rw [hessianMat_dotProduct_mulVec, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h k pq hpq ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ sq_nonneg _)).mp (h k (Finset.mem_univ k)) pq hpq),
    fun h k _ ↦ Finset.sum_eq_zero fun pq hpq ↦ by simp [h k pq hpq]⟩

/-- Augmented Jacobian matrix `Z = [Ẑ ; D̂]` (`\eqref{matZ}`). -/
noncomputable def zMatrix :
    Matrix ((Σ k : Fin n₃, {pq // pq ∈ sliceOrderedPairs Ω k}) ⊕ Fin 2) (Fin n₁ ⊕ Fin n₂) ℝ :=
  Matrix.of <| Sum.elim (fun r ↦ (zVec aHat bHat cHat r.2.1.1 r.2.1.2 r.1).ofLp)
    (fun r ↦ if r = 0 then Sum.elim aHat.ofLp 0 else Sum.elim 0 bHat.ofLp)

theorem zMatrix_def : zMatrix Ω aHat bHat cHat = Matrix.of (Sum.elim
    (fun r ↦ (zVec aHat bHat cHat r.2.1.1 r.2.1.2 r.1).ofLp)
    (fun r ↦ if r = 0 then Sum.elim aHat.ofLp 0 else Sum.elim 0 bHat.ofLp)) := by rfl

theorem zMatrix_mulVec_inl (r : Σ k : Fin n₃, {pq // pq ∈ sliceOrderedPairs Ω k})
    (u : EuclideanSpace ℝ (Fin n₁)) (v : EuclideanSpace ℝ (Fin n₂)) :
    (zMatrix Ω aHat bHat cHat *ᵥ Sum.elim u.ofLp v.ofLp) (Sum.inl r) =
      ⟪zVec aHat bHat cHat r.2.1.1 r.2.1.2 r.1, WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)⟫_ℝ := by
  simp only [Matrix.mulVec, zMatrix_def, Matrix.of_apply, Sum.elim_inl, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, dotProduct, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem zMatrix_mulVec_inr_zero (u : EuclideanSpace ℝ (Fin n₁)) (v : EuclideanSpace ℝ (Fin n₂)) :
    (zMatrix Ω aHat bHat cHat *ᵥ Sum.elim u.ofLp v.ofLp) (Sum.inr 0) = ⟪aHat, u⟫_ℝ := by
  simp [Matrix.mulVec, zMatrix_def, dotProduct, PiLp.inner_apply, mul_comm]

theorem zMatrix_mulVec_inr_one (u : EuclideanSpace ℝ (Fin n₁)) (v : EuclideanSpace ℝ (Fin n₂)) :
    (zMatrix Ω aHat bHat cHat *ᵥ Sum.elim u.ofLp v.ofLp) (Sum.inr 1) = ⟪bHat, v⟫_ℝ := by
  simp [Matrix.mulVec, zMatrix_def, dotProduct, PiLp.inner_apply, mul_comm]

/-- Full-column-rank condition `rank Z = n₁ + n₂` (`main.tex` lines 919 and 1207). -/
def HasFullRankZ : Prop := (zMatrix Ω aHat bHat cHat).rank = n₁ + n₂

theorem hasFullRankZ_def :
    HasFullRankZ Ω aHat bHat cHat = ((zMatrix Ω aHat bHat cHat).rank = n₁ + n₂) := by rfl

theorem hasFullRankZ_iff_mulVec_injective :
    HasFullRankZ Ω aHat bHat cHat ↔ Function.Injective (zMatrix Ω aHat bHat cHat).mulVec := by
  rw [hasFullRankZ_def]; simpa only [Fintype.card_sum, Fintype.card_fin] using
    Matrix.rank_eq_card_iff_mulVec_injective (zMatrix Ω aHat bHat cHat)

/-- Kernel characterization of `HasFullRankZ` in terms of orthogonal pairs `(u, v)`. -/
theorem hasFullRankZ_iff : HasFullRankZ Ω aHat bHat cHat ↔
    ∀ (u : EuclideanSpace ℝ (Fin n₁)) (v : EuclideanSpace ℝ (Fin n₂)),
      (∀ k : Fin n₃, ∀ pq ∈ sliceOrderedPairs Ω k,
        ⟪zVec aHat bHat cHat pq.1 pq.2 k, WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)⟫_ℝ = 0) →
      ⟪aHat, u⟫_ℝ = 0 → ⟪bHat, v⟫_ℝ = 0 → u = 0 ∧ v = 0 := by
  rw [hasFullRankZ_iff_mulVec_injective]
  change Function.Injective (zMatrix Ω aHat bHat cHat).mulVecLin ↔ _
  rw [injective_iff_map_eq_zero]
  refine ⟨fun hinj u v hz hu hv ↦ ?_, fun hker w hw ↦ ?_⟩
  · have h0 := hinj (Sum.elim u.ofLp v.ofLp) (by
      ext row; rcases row with ⟨k, pq, hpq⟩ | r
      · simpa only [Matrix.mulVecLin_apply, Pi.zero_apply, zMatrix_mulVec_inl] using hz k pq hpq
      · fin_cases r <;> simp [zMatrix_mulVec_inr_zero, zMatrix_mulVec_inr_one, hu, hv])
    exact ⟨by ext i; exact congrFun h0 (Sum.inl i), by ext j; exact congrFun h0 (Sum.inr j)⟩
  · let u := WithLp.toLp 2 (w ∘ Sum.inl); let v := WithLp.toLp 2 (w ∘ Sum.inr)
    have heq : w = Sum.elim u.ofLp v.ofLp := by ext x; rcases x with i | j <;> rfl
    rw [heq] at hw; have huv := hker u v
      (fun k pq hpq ↦ by simpa [zMatrix_mulVec_inl] using congrFun hw (Sum.inl ⟨k, ⟨pq, hpq⟩⟩))
      (by simpa [zMatrix_mulVec_inr_zero] using congrFun hw (Sum.inr 0))
      (by simpa [zMatrix_mulVec_inr_one] using congrFun hw (Sum.inr 1))
    rw [heq, huv.1, huv.2]; ext x; rcases x with i | j <;> rfl

end
end JacobianZ

/-! ### 2. Singular/Nonsingular Pairs & Least-Squares Retrieval of `c*` -/

section LeastSquaresRetrieval
variable {n₁ n₂ n₃ : ℕ}

section
variable (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))

section
variable (k : Fin n₃) (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂))

/-- Sum of squared slice entries `∑ p ∈ slicePairs Ω k, (a_{p.1} b_{p.2})^2`. -/
noncomputable def sliceProdNormSq : ℝ := ∑ p ∈ slicePairs Ω k, (a.ofLp p.1 * b.ofLp p.2) ^ 2

theorem sliceProdNormSq_def :
    sliceProdNormSq Ω k a b = ∑ p ∈ slicePairs Ω k, (a.ofLp p.1 * b.ofLp p.2) ^ 2 := by rfl

theorem sliceProdNormSq_nonneg : 0 ≤ sliceProdNormSq Ω k a b :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem sliceProdNormSq_neg_left :
    sliceProdNormSq Ω k (-a) b = sliceProdNormSq Ω k a b := by simp [sliceProdNormSq_def]

@[simp] theorem sliceProdNormSq_neg_right :
    sliceProdNormSq Ω k a (-b) = sliceProdNormSq Ω k a b := by simp [sliceProdNormSq_def]

end

/-- Singular pair predicate (`main.tex` line 1171): `a ≠ 0 ∧ b ≠ 0` and some slice `k` has
`a_{p.1} b_{p.2} = 0` for all `p ∈ slicePairs Ω k`. -/
def IsSingularPair (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ ∃ k : Fin n₃, ∀ p ∈ slicePairs Ω k, a.ofLp p.1 * b.ofLp p.2 = 0

/-- Nonsingular pair predicate (`main.tex` line 1178): `a ≠ 0 ∧ b ≠ 0` and every slice `k` has
at least one observed `p ∈ slicePairs Ω k` with `a_{p.1} b_{p.2} ≠ 0`. -/
def IsNonsingularPair (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ ∀ k : Fin n₃, ∃ p ∈ slicePairs Ω k, a.ofLp p.1 * b.ofLp p.2 ≠ 0

end

section
variable {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {k : Fin n₃}
  {a : EuclideanSpace ℝ (Fin n₁)} {b : EuclideanSpace ℝ (Fin n₂)}

theorem sliceProdNormSq_eq_zero_iff :
    sliceProdNormSq Ω k a b = 0 ↔ ∀ p ∈ slicePairs Ω k, a.ofLp p.1 * b.ofLp p.2 = 0 := by
  rw [sliceProdNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff]

theorem sliceProdNormSq_pos_iff :
    0 < sliceProdNormSq Ω k a b ↔ ∃ p ∈ slicePairs Ω k, a.ofLp p.1 * b.ofLp p.2 ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (sliceProdNormSq_nonneg Ω k a b), ne_comm,
    ne_eq, sliceProdNormSq_eq_zero_iff]; push Not; rfl

@[grind =] theorem isSingularPair_iff : IsSingularPair Ω a b ↔
    a ≠ 0 ∧ b ≠ 0 ∧ ∃ k : Fin n₃, ∀ p ∈ slicePairs Ω k, a.ofLp p.1 * b.ofLp p.2 = 0 := Iff.rfl

@[simp] theorem isSingularPair_neg_left :
    IsSingularPair Ω (-a) b ↔ IsSingularPair Ω a b := by simp [isSingularPair_iff]

@[simp] theorem isSingularPair_neg_right :
    IsSingularPair Ω a (-b) ↔ IsSingularPair Ω a b := by simp [isSingularPair_iff]

@[grind =] theorem isNonsingularPair_iff : IsNonsingularPair Ω a b ↔
    a ≠ 0 ∧ b ≠ 0 ∧ ∀ k : Fin n₃, ∃ p ∈ slicePairs Ω k, a.ofLp p.1 * b.ofLp p.2 ≠ 0 := Iff.rfl

@[simp] theorem isNonsingularPair_neg_left :
    IsNonsingularPair Ω (-a) b ↔ IsNonsingularPair Ω a b := by simp [isNonsingularPair_iff]

@[simp] theorem isNonsingularPair_neg_right :
    IsNonsingularPair Ω a (-b) ↔ IsNonsingularPair Ω a b := by simp [isNonsingularPair_iff]

/-- On nonzero pairs `(a, b)`, `IsNonsingularPair` is the negation of `IsSingularPair`. -/
theorem isNonsingularPair_iff_not_isSingularPair (ha : a ≠ 0) (hb : b ≠ 0) :
    IsNonsingularPair Ω a b ↔ ¬ IsSingularPair Ω a b := by
  simp [isNonsingularPair_iff, isSingularPair_iff, ha, hb]

/-- Nonsingularity is equivalent to `0 < sliceProdNormSq Ω k a b` on every slice `k`. -/
theorem isNonsingularPair_iff_pos_sliceProdNormSq :
    IsNonsingularPair Ω a b ↔ a ≠ 0 ∧ b ≠ 0 ∧ ∀ k : Fin n₃, 0 < sliceProdNormSq Ω k a b := by
  simp only [isNonsingularPair_iff, sliceProdNormSq_pos_iff]

end

section
variable (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
  (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂))

/-- Slicewise least-squares objective `g_k(c_k)` (`main.tex` line 1189). -/
noncomputable def lsSliceObj (k : Fin n₃) (ck : ℝ) : ℝ :=
  ∑ p ∈ slicePairs Ω k, (𝒜.ofLp (p.1, p.2, k) - a.ofLp p.1 * b.ofLp p.2 * ck) ^ 2

theorem lsSliceObj_def (k : Fin n₃) (ck : ℝ) : lsSliceObj Ω 𝒜 a b k ck =
    ∑ p ∈ slicePairs Ω k, (𝒜.ofLp (p.1, p.2, k) - a.ofLp p.1 * b.ofLp p.2 * ck) ^ 2 := by rfl

theorem lsSliceObj_nonneg (k : Fin n₃) (ck : ℝ) : 0 ≤ lsSliceObj Ω 𝒜 a b k ck :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Full least-squares objective `g(c) = ∑ k, g_k(c_k)` (`\eqref{eq-find-c}`). -/
noncomputable def lsObjective (c : EuclideanSpace ℝ (Fin n₃)) : ℝ :=
  ∑ k : Fin n₃, lsSliceObj Ω 𝒜 a b k (c.ofLp k)

theorem lsObjective_def (c : EuclideanSpace ℝ (Fin n₃)) :
    lsObjective Ω 𝒜 a b c = ∑ k : Fin n₃, lsSliceObj Ω 𝒜 a b k (c.ofLp k) := by rfl

theorem lsObjective_nonneg (c : EuclideanSpace ℝ (Fin n₃)) : 0 ≤ lsObjective Ω 𝒜 a b c :=
  Finset.sum_nonneg fun k _ ↦ lsSliceObj_nonneg Ω 𝒜 a b k (c.ofLp k)

/-- Equality `lsObjective Ω 𝒜 a b c = ‖𝒜 - a ⊗ b ⊗ c‖_Ω ^ 2`. -/
theorem lsObjective_eq_tensorNormOn_sq (c : EuclideanSpace ℝ (Fin n₃)) :
    lsObjective Ω 𝒜 a b c = (tensorNormOn Ω (𝒜 - rankOneTensor a b c)) ^ 2 := by
  rw [lsObjective_def, tensorNormOn_sq]; simp only [lsSliceObj_def, slicePairs_def,
    Finset.sum_filter]
  rw [show ∑ t ∈ Ω, ((𝒜 - rankOneTensor a b c).ofLp t) ^ 2 = ∑ t : Fin n₁ × Fin n₂ × Fin n₃,
      if t ∈ Ω then (𝒜.ofLp t - a.ofLp t.1 * b.ofLp t.2.1 * c.ofLp t.2.2) ^ 2 else 0 by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [PiLp.sub_apply, rankOneTensor_apply],
    Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

/-- Closed-form least-squares solution `c*` (`\eqref{ck*}-\eqref{cstar}`). -/
noncomputable def leastSquaresC : EuclideanSpace ℝ (Fin n₃) :=
  WithLp.toLp 2 fun k ↦
    (∑ p ∈ slicePairs Ω k, 𝒜.ofLp (p.1, p.2, k) * (a.ofLp p.1 * b.ofLp p.2)) /
      sliceProdNormSq Ω k a b

theorem leastSquaresC_def : leastSquaresC Ω 𝒜 a b = WithLp.toLp 2 fun k ↦
    (∑ p ∈ slicePairs Ω k, 𝒜.ofLp (p.1, p.2, k) * (a.ofLp p.1 * b.ofLp p.2)) /
      sliceProdNormSq Ω k a b := by rfl

@[simp, grind =] theorem leastSquaresC_apply (k : Fin n₃) : (leastSquaresC Ω 𝒜 a b).ofLp k =
    (∑ p ∈ slicePairs Ω k, 𝒜.ofLp (p.1, p.2, k) * (a.ofLp p.1 * b.ofLp p.2)) /
      sliceProdNormSq Ω k a b := by rfl

@[simp] theorem leastSquaresC_neg_left : leastSquaresC Ω 𝒜 (-a) b = -leastSquaresC Ω 𝒜 a b := by
  ext k; simp [leastSquaresC_apply, mul_neg, Finset.sum_neg_distrib, neg_div]

@[simp] theorem leastSquaresC_neg_right : leastSquaresC Ω 𝒜 a (-b) = -leastSquaresC Ω 𝒜 a b := by
  ext k; simp [leastSquaresC_apply, mul_neg, Finset.sum_neg_distrib, neg_div]

/-- Sign invariance of the retrieved rank-1 tensor `a ⊗ b ⊗ c*(a, b)` under negating `a` or `b`. -/
theorem rankOneTensor_leastSquaresC_neg_left :
    rankOneTensor (-a) b (leastSquaresC Ω 𝒜 (-a) b) =
      rankOneTensor a b (leastSquaresC Ω 𝒜 a b) := by
  simp

theorem rankOneTensor_leastSquaresC_neg_right :
    rankOneTensor a (-b) (leastSquaresC Ω 𝒜 a (-b)) =
      rankOneTensor a b (leastSquaresC Ω 𝒜 a b) := by
  simp

end

/-- Exact recovery of `c` from `rankOneTensor a b c` when `(a, b)` is nonsingular. -/
theorem leastSquaresC_rankOneTensor {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)}
    {a : EuclideanSpace ℝ (Fin n₁)} {b : EuclideanSpace ℝ (Fin n₂)}
    (hab : IsNonsingularPair Ω a b) (c : EuclideanSpace ℝ (Fin n₃)) :
    leastSquaresC Ω (rankOneTensor a b c) a b = c := by
  have hpos := (isNonsingularPair_iff_pos_sliceProdNormSq.mp hab).2.2
  ext k; simp only [leastSquaresC_apply, rankOneTensor_apply]
  rw [show ∑ p ∈ slicePairs Ω k, a.ofLp p.1 * b.ofLp p.2 * c.ofLp k *
      (a.ofLp p.1 * b.ofLp p.2) = c.ofLp k * sliceProdNormSq Ω k a b by
      rw [sliceProdNormSq_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    mul_div_cancel_right₀ _ (hpos k).ne']

/-- Completing-the-square identity for `lsSliceObj` around `c_k^*` when `sliceProdNormSq > 0`. -/
theorem lsSliceObj_eq_add_sq_of_pos {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)}
    (𝒜 : CubicTensor n₁ n₂ n₃) {a : EuclideanSpace ℝ (Fin n₁)} {b : EuclideanSpace ℝ (Fin n₂)}
    {k : Fin n₃} (hk : 0 < sliceProdNormSq Ω k a b) (ck : ℝ) :
    lsSliceObj Ω 𝒜 a b k ck =
      lsSliceObj Ω 𝒜 a b k ((leastSquaresC Ω 𝒜 a b).ofLp k) +
        sliceProdNormSq Ω k a b * (ck - (leastSquaresC Ω 𝒜 a b).ofLp k) ^ 2 := by
  set cStar := (leastSquaresC Ω 𝒜 a b).ofLp k
  have hcross : ∑ p ∈ slicePairs Ω k,
      (𝒜.ofLp (p.1, p.2, k) - a.ofLp p.1 * b.ofLp p.2 * cStar) * (a.ofLp p.1 * b.ofLp p.2) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [show ∑ p ∈ slicePairs Ω k, a.ofLp p.1 * b.ofLp p.2 * cStar * (a.ofLp p.1 * b.ofLp p.2) =
        cStar * sliceProdNormSq Ω k a b by
        rw [sliceProdNormSq_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [cStar, leastSquaresC_apply, div_mul_cancel₀ _ hk.ne', sub_self]
  simp only [lsSliceObj_def]
  rw [Finset.sum_congr rfl (fun p _ ↦ show
      (𝒜.ofLp (p.1, p.2, k) - a.ofLp p.1 * b.ofLp p.2 * ck) ^ 2 =
        (𝒜.ofLp (p.1, p.2, k) - a.ofLp p.1 * b.ofLp p.2 * cStar) ^ 2 -
          2 * (ck - cStar) * ((𝒜.ofLp (p.1, p.2, k) - a.ofLp p.1 * b.ofLp p.2 * cStar) *
            (a.ofLp p.1 * b.ofLp p.2)) + (ck - cStar) ^ 2 * (a.ofLp p.1 * b.ofLp p.2) ^ 2
      by ring), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
    mul_zero, sub_zero, ← Finset.mul_sum, ← sliceProdNormSq_def Ω k a b,
    mul_comm ((ck - cStar) ^ 2)]

/-- When `(a, b)` is nonsingular, `leastSquaresC Ω 𝒜 a b` is the unique global minimizer of
`lsObjective Ω 𝒜 a b`. -/
theorem leastSquaresC_isUniqueMinimizer_of_isNonsingularPair
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} (𝒜 : CubicTensor n₁ n₂ n₃)
    {a : EuclideanSpace ℝ (Fin n₁)} {b : EuclideanSpace ℝ (Fin n₂)}
    (hab : IsNonsingularPair Ω a b) :
    (∀ c : EuclideanSpace ℝ (Fin n₃),
      lsObjective Ω 𝒜 a b (leastSquaresC Ω 𝒜 a b) ≤ lsObjective Ω 𝒜 a b c) ∧
    (∀ c : EuclideanSpace ℝ (Fin n₃),
      lsObjective Ω 𝒜 a b c ≤ lsObjective Ω 𝒜 a b (leastSquaresC Ω 𝒜 a b) →
        c = leastSquaresC Ω 𝒜 a b) := by
  have hpos := (isNonsingularPair_iff_pos_sliceProdNormSq.mp hab).2.2
  have hexpand (c : EuclideanSpace ℝ (Fin n₃)) : lsObjective Ω 𝒜 a b c =
      lsObjective Ω 𝒜 a b (leastSquaresC Ω 𝒜 a b) + ∑ k : Fin n₃, sliceProdNormSq Ω k a b *
        (c.ofLp k - (leastSquaresC Ω 𝒜 a b).ofLp k) ^ 2 := by
    simp only [lsObjective_def]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ lsSliceObj_eq_add_sq_of_pos 𝒜 (hpos k) (c.ofLp k)
  refine ⟨fun c ↦ (hexpand c).symm ▸ le_add_of_nonneg_right <| Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hpos k).le (sq_nonneg _), fun c hc ↦ ?_⟩
  have hsum : ∑ k : Fin n₃, sliceProdNormSq Ω k a b *
      (c.ofLp k - (leastSquaresC Ω 𝒜 a b).ofLp k) ^ 2 = 0 := le_antisymm (by linarith [hexpand c])
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hpos k).le (sq_nonneg _))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hpos k).le (sq_nonneg _)] at hsum
  ext k; rcases mul_eq_zero.mp (hsum k (Finset.mem_univ k)) with h0 | h0
  exacts [absurd h0 (hpos k).ne', sub_eq_zero.mp (sq_eq_zero_iff.mp h0)]

end LeastSquaresRetrieval

/-! ### 3. Algorithm `\ref{alg:r1tc}` for Rank-1 Tensor Completion -/

section AlgorithmR1TC
variable {n₁ n₂ n₃ : ℕ}

/-- Algorithm `\ref{alg:r1tc}` (`main.tex` lines 1315–1335): given a partial tensor `(Ω, 𝒜)` and a
list `U` of biquadratic minimizer pairs `(a*, b*)`, filter to nonsingular pairs and retrieve the
rank-1 tensor completions `a* ⊗ b* ⊗ leastSquaresC Ω 𝒜 a* b*`. -/
noncomputable def algR1TC (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (U : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    List (CubicTensor n₁ n₂ n₃) := by
  classical
  exact U.filterMap fun p ↦
    if IsNonsingularPair Ω p.1 p.2 then
      some (rankOneTensor p.1 p.2 (leastSquaresC Ω 𝒜 p.1 p.2))
    else none

theorem mem_algR1TC_iff {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {U : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {𝒯 : CubicTensor n₁ n₂ n₃} :
    𝒯 ∈ algR1TC Ω 𝒜 U ↔
      ∃ p ∈ U, IsNonsingularPair Ω p.1 p.2 ∧
        𝒯 = rankOneTensor p.1 p.2 (leastSquaresC Ω 𝒜 p.1 p.2) := by
  simp only [algR1TC, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hsome⟩
    split_ifs at hsome with hns
    exact ⟨p, hp, hns, (Option.some.inj hsome).symm⟩
  · rintro ⟨p, hp, hns, rfl⟩
    exact ⟨p, hp, by simp [hns]⟩

/-- Soundness of Algorithm `\ref{alg:r1tc}`: every returned rank-1 completion comes from a global
minimizer `(a*, b*)` of `\eqref{pri-find-ab}` and achieves minimal subtensor error
`tensorNormOn Ω (𝒜 - rankOneTensor a* b* c)` among all `c`. -/
theorem algR1TC_sound {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {U : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hU : ∀ p ∈ U, IsBiquadMinimizer Ω 𝒜 p.1 p.2) {𝒯 : CubicTensor n₁ n₂ n₃}
    (h𝒯 : 𝒯 ∈ algR1TC Ω 𝒜 U) :
    ∃ aStar bStar cStar,
      IsBiquadMinimizer Ω 𝒜 aStar bStar ∧
      IsNonsingularPair Ω aStar bStar ∧
      𝒯 = rankOneTensor aStar bStar cStar ∧
      ∀ c : EuclideanSpace ℝ (Fin n₃),
        tensorNormOn Ω (𝒜 - rankOneTensor aStar bStar cStar) ≤
          tensorNormOn Ω (𝒜 - rankOneTensor aStar bStar c) := by
  obtain ⟨⟨aStar, bStar⟩, hp, hns, rfl⟩ := mem_algR1TC_iff.mp h𝒯
  refine ⟨aStar, bStar, leastSquaresC Ω 𝒜 aStar bStar, hU _ hp, hns, rfl, fun c ↦ ?_⟩
  rw [← sq_le_sq₀ (tensorNormOn_nonneg Ω _) (tensorNormOn_nonneg Ω _),
    ← lsObjective_eq_tensorNormOn_sq, ← lsObjective_eq_tensorNormOn_sq]
  exact (leastSquaresC_isUniqueMinimizer_of_isNonsingularPair 𝒜 hns).1 c

/-- Noiseless exactness of Algorithm `\ref{alg:r1tc}` when `(aHat, bHat) ∈ U` is nonsingular. -/
theorem algR1TC_exact_of_rankOneTensor {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)}
    {aHat : EuclideanSpace ℝ (Fin n₁)} {bHat : EuclideanSpace ℝ (Fin n₂)}
    {cHat : EuclideanSpace ℝ (Fin n₃)}
    {U : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmem : (aHat, bHat) ∈ U) (hns : IsNonsingularPair Ω aHat bHat) :
    rankOneTensor aHat bHat cHat ∈ algR1TC Ω (rankOneTensor aHat bHat cHat) U :=
  mem_algR1TC_iff.mpr ⟨(aHat, bHat), hmem, hns, by rw [leastSquaresC_rankOneTensor hns]⟩

end AlgorithmR1TC

/-! ### 4. Biquadratic Objective Coefficient Representation (`\mathbb{R}^\Gamma`) -/

section BiquadCoeff
variable {n₁ n₂ n₃ : ℕ}

/-- Coefficient vector `f ∈ ℝ^Γ` (`main.tex` line 1386) representing `biquadObj Ω 𝒜`. -/
noncomputable def biquadObjCoeff (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) : Matrix.BiquadTriIdx n₁ n₂ → ℝ :=
  Matrix.biquadFormOfSymm
    (Matrix.SymmFrobenius.ofIsSymm (biquadObjMatrix Ω 𝒜) (isSymm_biquadObjMatrix Ω 𝒜))

/-- Evaluating `biquadObjCoeff Ω 𝒜` as a biquadratic form equals `biquadObj Ω 𝒜`. -/
theorem biquadFormEval_biquadObjCoeff (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) a b = biquadObj Ω 𝒜 a b := by
  rw [biquadObjCoeff, Matrix.biquadFormEval_biquadFormOfSymm,
    Matrix.SymmFrobenius.inner_outerSelf_left, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    biquadObj_eq_dotProduct_mulVec]

end BiquadCoeff

end Papers.arxiv_2504_00398
