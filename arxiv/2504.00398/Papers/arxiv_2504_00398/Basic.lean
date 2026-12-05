/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawang Nie, Xindong Tang, Jinling Zhou,
   "Robust Completion for Rank-1 Tensors with Noises", arXiv:2504.00398v2,
   https://arxiv.org/abs/2504.00398v2, DOI: https://doi.org/10.1007/s10915-026-03306-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SeparableMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Basic Definitions for Robust Rank-1 Cubic Tensor Completion

Core carriers, partial-observation norms, biquadratic objective, unit-sphere minimizers, and
common-zero predicates for Nie–Tang–Zhou, *Robust Completion for Rank-1 Tensors with Noises*
(`arXiv:2504.00398v2`).

## Main declarations

- `CubicTensor`, `mkCubicTensor`, `rankOneTensor`, `kronOuterVec_sub_kronOuterVec_norm_le`,
  `norm_rankOneTensor`, `norm_rankOneTensor_sub_le`.
- `restrictTensor`, `tensorNormOn`, `slicePairs`, `sliceNormOn`, `prodLexLT`, `sliceOrderedPairs`,
  `sum_sliceOrderedPairs_two_mul`.
- `phiVal`, `biquadObjMatrix`, `posSemidef_biquadObjMatrix`, `biquadObj`,
  `biquadObj_eq_dotProduct_mulVec`, `biquadObj_eq_half_sum`, `biquadObj_eq_restrictTensor`,
  `continuous_biquadObj`, `continuous_biquadObj_pair`.
- `unitSphereProd`, `isCompact_unitSphereProd`, `IsBiquadMinimizer`, `biquadOptVal`,
  `exists_isBiquadMinimizer`.
- `FourSignOrbit`, `IsCommonZeroPhi`, `IsUniqueCommonZeroPhiOnSphere`,
  `IsUnrestrictedUniqueCommonZeroPhi`, `not_isUnrestrictedUniqueCommonZeroPhi`.

## Source correspondence

Anchored to `TCRoubst_arXiv_2nd.tex` (Section 2, Section 3, Eq. (3.5), Eq. (3.6), and Eq. (3.13)).

## Formalization notes

In Theorems 3.1 and 3.5 (`TCRoubst_arXiv_2nd.tex` lines 990 and 1314), the source statement asks
for `(±aHat, ±bHat)` to be the only common zeros of `Ψ̂`, whereas `(0, 0)` and
`(α aHat, β bHat)` are always common zeros by homogeneity; the proof of Theorem 3.1 restricts to
`unitSphereProd n₁ n₂` (`IsUniqueCommonZeroPhiOnSphere`, `not_isUnrestrictedUniqueCommonZeroPhi`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_00398

/-! ### 1. Euclidean Cubic Tensors & Rank-1 Outer Products -/

section OuterProd
variable {n₁ n₂ : ℕ} (a a' : EuclideanSpace ℝ (Fin n₁)) (b b' : EuclideanSpace ℝ (Fin n₂))

/-- Telescoping perturbation bound for `Matrix.kronOuterVec`. -/
theorem kronOuterVec_sub_kronOuterVec_norm_le :
    ‖Matrix.kronOuterVec a b - Matrix.kronOuterVec a' b'‖ ≤
      ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ :=
  (show Matrix.kronOuterVec a b - Matrix.kronOuterVec a' b' =
      Matrix.kronOuterVec (a - a') b + Matrix.kronOuterVec a' (b - b') by ext p; simp; ring) ▸
    (norm_add_le _ _).trans_eq (by rw [Matrix.norm_kronOuterVec, Matrix.norm_kronOuterVec])

end OuterProd

section CubicTensor
variable {n₁ n₂ n₃ : ℕ}

/-- Real cubic tensor of shape `n₁ × n₂ × n₃` equipped with the Hilbert–Schmidt norm. -/
abbrev CubicTensor (n₁ n₂ n₃ : ℕ) := EuclideanSpace ℝ (Fin n₁ × Fin n₂ × Fin n₃)

/-- Constructs a `CubicTensor n₁ n₂ n₃` from an entry function `Fin n₁ → Fin n₂ → Fin n₃ → ℝ`. -/
noncomputable def mkCubicTensor (f : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : CubicTensor n₁ n₂ n₃ :=
  WithLp.toLp 2 (fun t ↦ f t.1 t.2.1 t.2.2)

@[simp, grind =] theorem mkCubicTensor_apply (f : Fin n₁ → Fin n₂ → Fin n₃ → ℝ)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) : (mkCubicTensor f).ofLp (i, j, k) = f i j k := by rfl

section
variable (a a' : EuclideanSpace ℝ (Fin n₁)) (b b' : EuclideanSpace ℝ (Fin n₂))
  (c c' : EuclideanSpace ℝ (Fin n₃))

/-- Rank-1 cubic tensor `a ⊗ b ⊗ c` in `CubicTensor n₁ n₂ n₃`. -/
noncomputable def rankOneTensor : CubicTensor n₁ n₂ n₃ :=
  WithLp.toLp 2 (fun t ↦ a.ofLp t.1 * b.ofLp t.2.1 * c.ofLp t.2.2)

theorem rankOneTensor_def :
    rankOneTensor a b c = WithLp.toLp 2 (fun t ↦ a.ofLp t.1 * b.ofLp t.2.1 * c.ofLp t.2.2) := by rfl

@[simp, grind =] theorem rankOneTensor_apply (t : Fin n₁ × Fin n₂ × Fin n₃) :
    (rankOneTensor a b c).ofLp t = a.ofLp t.1 * b.ofLp t.2.1 * c.ofLp t.2.2 := by rfl

@[simp] theorem rankOneTensor_zero_left :
    rankOneTensor (0 : EuclideanSpace ℝ (Fin n₁)) b c = 0 := by ext t; simp

@[simp] theorem rankOneTensor_zero_mid :
    rankOneTensor a (0 : EuclideanSpace ℝ (Fin n₂)) c = 0 := by ext t; simp

@[simp] theorem rankOneTensor_zero_right :
    rankOneTensor a b (0 : EuclideanSpace ℝ (Fin n₃)) = 0 := by ext t; simp

@[simp] theorem rankOneTensor_neg_left :
    rankOneTensor (-a) b c = -rankOneTensor a b c := by ext t; simp

@[simp] theorem rankOneTensor_neg_mid :
    rankOneTensor a (-b) c = -rankOneTensor a b c := by ext t; simp

@[simp] theorem rankOneTensor_neg_right :
    rankOneTensor a b (-c) = -rankOneTensor a b c := by ext t; simp

theorem rankOneTensor_sub_right :
    rankOneTensor a b c - rankOneTensor a b c' = rankOneTensor a b (c - c') := by
  ext t; simp [mul_sub]

/-- Hilbert–Schmidt inner product of two rank-1 cubic tensors factors across all three modes. -/
theorem inner_rankOneTensor :
    ⟪rankOneTensor a b c, rankOneTensor a' b' c'⟫_ℝ = ⟪a, a'⟫_ℝ * ⟪b, b'⟫_ℝ * ⟪c, c'⟫_ℝ := by
  simp only [PiLp.inner_apply, rankOneTensor_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type]
  rw [mul_assoc, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Hilbert–Schmidt norm of a rank-1 cubic tensor `a ⊗ b ⊗ c`. -/
theorem norm_rankOneTensor : ‖rankOneTensor a b c‖ = ‖a‖ * ‖b‖ * ‖c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)),
    mul_pow, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rankOneTensor]

/-- Norm of the difference of two rank-1 tensors sharing the third factor `c`. -/
theorem norm_rankOneTensor_sub_same_right :
    ‖rankOneTensor a b c - rankOneTensor a' b' c‖ =
      ‖Matrix.kronOuterVec a b - Matrix.kronOuterVec a' b'‖ * ‖c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, rankOneTensor_apply, Matrix.kronOuterVec_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Telescoping perturbation estimate for rank-1 cubic tensors (proof of Theorem 3.5 in
`TCRoubst_arXiv_2nd.tex`). -/
theorem norm_rankOneTensor_sub_le :
    ‖rankOneTensor a b c - rankOneTensor a' b' c'‖ ≤
      ‖Matrix.kronOuterVec a b - Matrix.kronOuterVec a' b'‖ * ‖c‖ +
        ‖Matrix.kronOuterVec a' b'‖ * ‖c - c'‖ := by
  have h : rankOneTensor a b c - rankOneTensor a' b' c' =
      (rankOneTensor a b c - rankOneTensor a' b' c) +
        (rankOneTensor a' b' c - rankOneTensor a' b' c') := by abel_nf
  rw [h]; exact (norm_add_le _ _).trans_eq (by
    rw [norm_rankOneTensor_sub_same_right, rankOneTensor_sub_right, norm_rankOneTensor,
      Matrix.norm_kronOuterVec])

end
end CubicTensor

/-! ### 2. Observed Index Set `Ω`, Subtensor Norms, and Slice Ordering -/

section ObservedSet
variable {n₁ n₂ n₃ : ℕ}

section
variable (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 ℬ : CubicTensor n₁ n₂ n₃)

/-- Restriction of a cubic tensor `𝒜` to an observed index set `Ω`, zero-padded outside `Ω`. -/
noncomputable def restrictTensor : CubicTensor n₁ n₂ n₃ :=
  WithLp.toLp 2 (fun t ↦ if t ∈ Ω then 𝒜.ofLp t else 0)

theorem restrictTensor_def :
    restrictTensor Ω 𝒜 = WithLp.toLp 2 (fun t ↦ if t ∈ Ω then 𝒜.ofLp t else 0) := by rfl

@[simp, grind =] theorem restrictTensor_apply (t : Fin n₁ × Fin n₂ × Fin n₃) :
    (restrictTensor Ω 𝒜).ofLp t = if t ∈ Ω then 𝒜.ofLp t else 0 := by rfl

@[simp] theorem restrictTensor_zero :
    restrictTensor Ω (0 : CubicTensor n₁ n₂ n₃) = 0 := by ext t; simp

theorem restrictTensor_add :
    restrictTensor Ω (𝒜 + ℬ) = restrictTensor Ω 𝒜 + restrictTensor Ω ℬ := by
  ext t; by_cases ht : t ∈ Ω <;> simp [ht]

@[simp] theorem restrictTensor_neg : restrictTensor Ω (-𝒜) = -restrictTensor Ω 𝒜 := by
  ext t; by_cases ht : t ∈ Ω <;> simp [ht]

theorem restrictTensor_sub :
    restrictTensor Ω (𝒜 - ℬ) = restrictTensor Ω 𝒜 - restrictTensor Ω ℬ := by
  ext t; by_cases ht : t ∈ Ω <;> simp [ht]

/-- Subtensor Hilbert–Schmidt norm `‖𝒜‖_Ω = √(∑ t ∈ Ω, 𝒜_t ^ 2)`. -/
noncomputable def tensorNormOn : ℝ := √(∑ t ∈ Ω, (𝒜.ofLp t) ^ 2)

theorem tensorNormOn_def : tensorNormOn Ω 𝒜 = √(∑ t ∈ Ω, (𝒜.ofLp t) ^ 2) := by rfl

theorem tensorNormOn_nonneg : 0 ≤ tensorNormOn Ω 𝒜 := Real.sqrt_nonneg _

theorem tensorNormOn_sq : (tensorNormOn Ω 𝒜) ^ 2 = ∑ t ∈ Ω, (𝒜.ofLp t) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `tensorNormOn Ω 𝒜` equals the Euclidean norm of `restrictTensor Ω 𝒜`. -/
theorem tensorNormOn_eq_norm_restrictTensor : tensorNormOn Ω 𝒜 = ‖restrictTensor Ω 𝒜‖ := by
  rw [← sq_eq_sq₀ (tensorNormOn_nonneg Ω 𝒜) (norm_nonneg _), tensorNormOn_sq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.univ_inter Ω, ← Finset.sum_ite_mem]
  exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : t ∈ Ω <;> simp [restrictTensor_apply, ht]

/-- Subtensor norm is bounded above by the full tensor norm. -/
theorem tensorNormOn_le_norm : tensorNormOn Ω 𝒜 ≤ ‖𝒜‖ := by
  rw [← sq_le_sq₀ (tensorNormOn_nonneg Ω 𝒜) (norm_nonneg _), tensorNormOn_sq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Triangle inequality for `tensorNormOn`. -/
theorem tensorNormOn_add_le : tensorNormOn Ω (𝒜 + ℬ) ≤ tensorNormOn Ω 𝒜 + tensorNormOn Ω ℬ := by
  simpa only [tensorNormOn_eq_norm_restrictTensor, restrictTensor_add] using
    norm_add_le (restrictTensor Ω 𝒜) (restrictTensor Ω ℬ)

/-- Slice pair set `Ω_k = {(i, j) | (i, j, k) ∈ Ω}` for fixed `k : Fin n₃`. -/
def slicePairs (k : Fin n₃) : Finset (Fin n₁ × Fin n₂) :=
  Finset.univ.filter fun p ↦ (p.1, p.2, k) ∈ Ω

theorem slicePairs_def (k : Fin n₃) :
    slicePairs Ω k = Finset.univ.filter fun p ↦ (p.1, p.2, k) ∈ Ω := by rfl

/-- Slice subtensor norm `√(∑ p ∈ slicePairs Ω k, 𝒜_{p.1, p.2, k} ^ 2)`. -/
noncomputable def sliceNormOn (k : Fin n₃) (𝒜 : CubicTensor n₁ n₂ n₃) : ℝ :=
  √(∑ p ∈ slicePairs Ω k, (𝒜.ofLp (p.1, p.2, k)) ^ 2)

theorem sliceNormOn_def (k : Fin n₃) :
    sliceNormOn Ω k 𝒜 = √(∑ p ∈ slicePairs Ω k, (𝒜.ofLp (p.1, p.2, k)) ^ 2) := by rfl

theorem sliceNormOn_nonneg (k : Fin n₃) : 0 ≤ sliceNormOn Ω k 𝒜 := Real.sqrt_nonneg _

theorem sliceNormOn_sq (k : Fin n₃) :
    (sliceNormOn Ω k 𝒜) ^ 2 = ∑ p ∈ slicePairs Ω k, (𝒜.ofLp (p.1, p.2, k)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Each slice norm is bounded above by `tensorNormOn Ω 𝒜`. -/
theorem sliceNormOn_le_tensorNormOn (k : Fin n₃) : sliceNormOn Ω k 𝒜 ≤ tensorNormOn Ω 𝒜 := by
  rw [← sq_le_sq₀ (sliceNormOn_nonneg Ω 𝒜 k) (tensorNormOn_nonneg Ω 𝒜), sliceNormOn_sq,
    tensorNormOn_sq]
  have hle : ∑ p ∈ slicePairs Ω k, (𝒜.ofLp (p.1, p.2, k)) ^ 2 =
      ∑ t ∈ (slicePairs Ω k).image (fun p ↦ (p.1, p.2, k)), (𝒜.ofLp t) ^ 2 := by
    rw [Finset.sum_image]; intro ⟨p₁, p₂⟩ _ ⟨q₁, q₂⟩ _ hpq; cases hpq; rfl
  rw [hle]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩; simpa [slicePairs] using hp)
    fun _ _ _ ↦ sq_nonneg _

end

/-- Every observed entry `|𝒜_t|` (`t ∈ Ω`) is bounded by `tensorNormOn Ω 𝒜`. -/
theorem abs_entry_le_tensorNormOn {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)}
    {𝒜 : CubicTensor n₁ n₂ n₃} {t : Fin n₁ × Fin n₂ × Fin n₃} (ht : t ∈ Ω) :
    |𝒜.ofLp t| ≤ tensorNormOn Ω 𝒜 := by
  rw [← sq_le_sq₀ (abs_nonneg _) (tensorNormOn_nonneg Ω 𝒜), sq_abs, tensorNormOn_sq]
  exact Finset.single_le_sum (fun s _ ↦ sq_nonneg (𝒜.ofLp s)) ht

@[simp, grind =] theorem mem_slicePairs_iff {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {k : Fin n₃}
    {p : Fin n₁ × Fin n₂} : p ∈ slicePairs Ω k ↔ (p.1, p.2, k) ∈ Ω := by simp [slicePairs]

/-- Strict lexicographic order on `Fin n₁ × Fin n₂`, giving a canonical enumeration of `Ω_k`. -/
def prodLexLT (p q : Fin n₁ × Fin n₂) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

instance instDecidableProdLexLT : DecidableRel (prodLexLT (n₁ := n₁) (n₂ := n₂)) :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

private theorem prodLexLT_irrefl (p : Fin n₁ × Fin n₂) : ¬ prodLexLT p p :=
  fun h ↦ h.elim (lt_irrefl _) fun ⟨_, h⟩ ↦ lt_irrefl _ h

private theorem prodLexLT_asymm {p q : Fin n₁ × Fin n₂} (h : prodLexLT p q) : ¬ prodLexLT q p := by
  rcases h with h1 | ⟨h1, h2⟩ <;> rintro (h' | ⟨h', h''⟩) <;>
    first | exact lt_asymm h1 h' | exact h1.ne h'.symm | exact h'.ne h1.symm | exact lt_asymm h2 h''

private theorem prodLexLT_trichotomous (p q : Fin n₁ × Fin n₂) :
    prodLexLT p q ∨ p = q ∨ prodLexLT q p := by
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- Ordered pairs `(p, q)` in `slicePairs Ω k` with `prodLexLT p q`. -/
def sliceOrderedPairs (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (k : Fin n₃) :
    Finset ((Fin n₁ × Fin n₂) × (Fin n₁ × Fin n₂)) :=
  (slicePairs Ω k ×ˢ slicePairs Ω k).filter fun pq ↦ prodLexLT pq.1 pq.2

@[simp, grind =] theorem mem_sliceOrderedPairs_iff {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)}
    {k : Fin n₃} {pq : (Fin n₁ × Fin n₂) × (Fin n₁ × Fin n₂)} :
    pq ∈ sliceOrderedPairs Ω k ↔
      pq.1 ∈ slicePairs Ω k ∧ pq.2 ∈ slicePairs Ω k ∧ prodLexLT pq.1 pq.2 := by
  simp [sliceOrderedPairs, and_assoc]

/-- Twice the ordered sum over `sliceOrderedPairs Ω k` equals the full double sum over
`slicePairs Ω k` for symmetric `g` vanishing on the diagonal. -/
theorem sum_sliceOrderedPairs_two_mul (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (k : Fin n₃)
    (g : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂) → ℝ)
    (hsym : ∀ p q, g p q = g q p) (hdiag : ∀ p, g p p = 0) :
    2 * ∑ pq ∈ sliceOrderedPairs Ω k, g pq.1 pq.2 =
      ∑ p ∈ slicePairs Ω k, ∑ q ∈ slicePairs Ω k, g p q := by
  classical
  let S := slicePairs Ω k; let A := sliceOrderedPairs Ω k
  let B := (S ×ˢ S).filter fun pq ↦ prodLexLT pq.2 pq.1
  let D := (S ×ˢ S).filter fun pq ↦ pq.1 = pq.2
  have hAB : Disjoint A B := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ prodLexLT_asymm h1 h2
  have hABD : Disjoint (A ∪ B) D := Finset.disjoint_union_left.2
    ⟨Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ prodLexLT_irrefl _ (h2 ▸ h1),
      Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ prodLexLT_irrefl _ (h2 ▸ h1)⟩
  have huniv : A ∪ B ∪ D = S ×ˢ S := by
    ext pq; simp only [A, B, D, sliceOrderedPairs, S, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product]
    refine ⟨fun h ↦ by rcases h with ((h | h) | h) <;> exact h.1, fun hpq ↦ ?_⟩
    rcases prodLexLT_trichotomous pq.1 pq.2 with h | h | h
    exacts [Or.inl (Or.inl ⟨hpq, h⟩), Or.inr ⟨hpq, h⟩, Or.inl (Or.inr ⟨hpq, h⟩)]
  have hBA : ∑ pq ∈ B, g pq.1 pq.2 = ∑ pq ∈ A, g pq.1 pq.2 := Finset.sum_bij (fun pq _ ↦
      (pq.2, pq.1)) (fun _ hpq ↦ by simp_all [A, B, S]) (fun _ _ _ _ h ↦ Prod.ext
      (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun pq hpq ↦ ⟨(pq.2, pq.1), by
      simp_all [A, B, S], rfl⟩) (fun pq _ ↦ hsym pq.1 pq.2)
  have hD : ∑ pq ∈ D, g pq.1 pq.2 = 0 :=
    Finset.sum_eq_zero fun pq hpq ↦ by simp only [D, Finset.mem_filter] at hpq; rw [hpq.2, hdiag]
  rw [← Finset.sum_product', ← huniv, Finset.sum_union hABD, Finset.sum_union hAB, hBA, hD,
    add_zero, two_mul]

end ObservedSet

/-! ### 3. Biquadratic Objective, Matrix Form, and Unit-Sphere Minimizers -/

section BiquadraticObjective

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
variable {n₁ n₂ n₃ : ℕ}

section
variable (𝒜 : CubicTensor n₁ n₂ n₃) (p q : Fin n₁ × Fin n₂) (k : Fin n₃)
  (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂))

/-- Single bilinear polynomial `𝒜_{p,k} a_{q.1} b_{q.2} - 𝒜_{q,k} a_{p.1} b_{p.2}` (`Φ`, Eq.
(3.5)). -/
noncomputable def phiVal : ℝ :=
  𝒜.ofLp (p.1, p.2, k) * (a.ofLp q.1 * b.ofLp q.2) -
    𝒜.ofLp (q.1, q.2, k) * (a.ofLp p.1 * b.ofLp p.2)

theorem phiVal_def : phiVal 𝒜 p q k a b =
    𝒜.ofLp (p.1, p.2, k) * (a.ofLp q.1 * b.ofLp q.2) -
      𝒜.ofLp (q.1, q.2, k) * (a.ofLp p.1 * b.ofLp p.2) := by rfl

@[simp] theorem phiVal_self : phiVal 𝒜 p p k a b = 0 := sub_self _

theorem phiVal_swap : phiVal 𝒜 q p k a b = -phiVal 𝒜 p q k a b := by simp [phiVal_def]

@[simp] theorem phiVal_neg_left :
    phiVal 𝒜 p q k (-a) b = -phiVal 𝒜 p q k a b := by simp [phiVal_def]; ring

@[simp] theorem phiVal_neg_right :
    phiVal 𝒜 p q k a (-b) = -phiVal 𝒜 p q k a b := by simp [phiVal_def]; ring

@[simp] theorem phiVal_rankOneTensor (c : EuclideanSpace ℝ (Fin n₃)) :
    phiVal (rankOneTensor a b c) p q k a b = 0 := by simp [phiVal_def]; ring

/-- Dot-product representation of `phiVal` against `Matrix.kronOuterVec a b`. -/
theorem phiVal_eq_dotProduct : phiVal 𝒜 p q k a b = (Matrix.kronOuterVec a b).ofLp ⬝ᵥ
    (𝒜.ofLp (p.1, p.2, k) • Pi.single q 1 - 𝒜.ofLp (q.1, q.2, k) • Pi.single p 1) := by
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
    Matrix.kronOuterVec_apply, phiVal_def]

end

section
variable (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)

/-- Symmetric positive-semidefinite Gram matrix `B` representing `biquadObj Ω 𝒜 a b`. -/
noncomputable def biquadObjMatrix : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k, Matrix.vecMulVec
    (𝒜.ofLp (pq.1.1, pq.1.2, k) • Pi.single pq.2 1 -
      𝒜.ofLp (pq.2.1, pq.2.2, k) • Pi.single pq.1 1)
    (𝒜.ofLp (pq.1.1, pq.1.2, k) • Pi.single pq.2 1 -
      𝒜.ofLp (pq.2.1, pq.2.2, k) • Pi.single pq.1 1)

theorem biquadObjMatrix_def : biquadObjMatrix Ω 𝒜 =
    ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k, Matrix.vecMulVec
      (𝒜.ofLp (pq.1.1, pq.1.2, k) • Pi.single pq.2 1 -
        𝒜.ofLp (pq.2.1, pq.2.2, k) • Pi.single pq.1 1)
      (𝒜.ofLp (pq.1.1, pq.1.2, k) • Pi.single pq.2 1 -
        𝒜.ofLp (pq.2.1, pq.2.2, k) • Pi.single pq.1 1) := by rfl

/-- `biquadObjMatrix Ω 𝒜` is positive semidefinite. -/
theorem posSemidef_biquadObjMatrix : (biquadObjMatrix Ω 𝒜).PosSemidef :=
  Matrix.posSemidef_sum _ fun k _ ↦ Matrix.posSemidef_sum _ fun pq _ ↦ by
    let v : Fin n₁ × Fin n₂ → ℝ := 𝒜.ofLp (pq.1.1, pq.1.2, k) • Pi.single pq.2 1 -
      𝒜.ofLp (pq.2.1, pq.2.2, k) • Pi.single pq.1 1
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

theorem isSymm_biquadObjMatrix : (biquadObjMatrix Ω 𝒜).IsSymm :=
  (posSemidef_biquadObjMatrix Ω 𝒜).isHermitian.isSymm

section
variable (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂))

/-- Biquadratic objective `f(a, b) = F(a, b, 𝒜_Ω)` of problem (3.6). -/
noncomputable def biquadObj : ℝ :=
  ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k, (phiVal 𝒜 pq.1 pq.2 k a b) ^ 2

theorem biquadObj_def : biquadObj Ω 𝒜 a b =
    ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k, (phiVal 𝒜 pq.1 pq.2 k a b) ^ 2 := by rfl

/-- Quadratic-form formula `biquadObj Ω 𝒜 a b = (a ⊗ b)ᵀ (biquadObjMatrix Ω 𝒜) (a ⊗ b)`. -/
theorem biquadObj_eq_dotProduct_mulVec : biquadObj Ω 𝒜 a b =
    (Matrix.kronOuterVec a b).ofLp ⬝ᵥ
      (biquadObjMatrix Ω 𝒜 *ᵥ (Matrix.kronOuterVec a b).ofLp) := by
  rw [biquadObj_def, biquadObjMatrix_def, dotProduct_sum_sum_vecMulVec]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [phiVal_eq_dotProduct, dotProduct_comm (Matrix.kronOuterVec a b).ofLp]

theorem biquadObj_nonneg : 0 ≤ biquadObj Ω 𝒜 a b :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem biquadObj_neg_left :
    biquadObj Ω 𝒜 (-a) b = biquadObj Ω 𝒜 a b := by simp [biquadObj_def]

@[simp] theorem biquadObj_neg_right :
    biquadObj Ω 𝒜 a (-b) = biquadObj Ω 𝒜 a b := by simp [biquadObj_def]

theorem biquadObj_smul (r : ℝ) : biquadObj Ω (r • 𝒜) a b = r ^ 2 * biquadObj Ω 𝒜 a b := by
  simp only [biquadObj_def, phiVal_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem biquadObj_smul_left (r : ℝ) : biquadObj Ω 𝒜 (r • a) b = r ^ 2 * biquadObj Ω 𝒜 a b := by
  simp only [biquadObj_def, phiVal_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem biquadObj_smul_right (r : ℝ) : biquadObj Ω 𝒜 a (r • b) = r ^ 2 * biquadObj Ω 𝒜 a b := by
  simp only [biquadObj_def, phiVal_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem biquadObj_rankOneTensor_eq_zero (c : EuclideanSpace ℝ (Fin n₃)) :
    biquadObj Ω (rankOneTensor a b c) a b = 0 := by simp [biquadObj_def]

/-- Half-double-sum formula showing `biquadObj` is independent of the ordering of `Ω_k`. -/
theorem biquadObj_eq_half_sum : biquadObj Ω 𝒜 a b = (1 / 2 : ℝ) * ∑ k : Fin n₃,
    ∑ p ∈ slicePairs Ω k, ∑ q ∈ slicePairs Ω k, (phiVal 𝒜 p q k a b) ^ 2 := by
  rw [biquadObj_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  linarith [sum_sliceOrderedPairs_two_mul Ω k (fun p q ↦ (phiVal 𝒜 p q k a b) ^ 2)
    (fun p q ↦ by rw [phiVal_swap, neg_sq]) (fun p ↦ by simp)]

/-- `biquadObj Ω 𝒜 a b` depends only on the restricted tensor `restrictTensor Ω 𝒜`. -/
theorem biquadObj_eq_restrictTensor :
    biquadObj Ω 𝒜 a b = biquadObj Ω (restrictTensor Ω 𝒜) a b :=
  Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun pq hpq ↦ by
    have h1 := mem_slicePairs_iff.mp (mem_sliceOrderedPairs_iff.mp hpq).1
    have h2 := mem_slicePairs_iff.mp (mem_sliceOrderedPairs_iff.mp hpq).2.1
    simp [phiVal_def, restrictTensor_apply, h1, h2]

end

/-- Joint continuity of `(𝒜, a, b) ↦ biquadObj Ω 𝒜 a b`. -/
@[fun_prop] theorem continuous_biquadObj :
    Continuous fun x : CubicTensor n₁ n₂ n₃ ×
        EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦ biquadObj Ω x.1 x.2.1 x.2.2 := by
  simp only [biquadObj_def, phiVal_def]
  exact continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun pq _ ↦
    ((((PiLp.continuous_apply 2 _ (pq.1.1, pq.1.2, k)).comp continuous_fst).mul
        (((PiLp.continuous_apply 2 _ pq.2.1).comp (continuous_fst.comp continuous_snd)).mul
          ((PiLp.continuous_apply 2 _ pq.2.2).comp (continuous_snd.comp continuous_snd)))).sub
      (((PiLp.continuous_apply 2 _ (pq.2.1, pq.2.2, k)).comp continuous_fst).mul
        (((PiLp.continuous_apply 2 _ pq.1.1).comp (continuous_fst.comp continuous_snd)).mul
          ((PiLp.continuous_apply 2 _ pq.1.2).comp (continuous_snd.comp continuous_snd))))).pow 2

/-- Continuity of `(a, b) ↦ biquadObj Ω 𝒜 a b` for fixed `𝒜`. -/
@[fun_prop] theorem continuous_biquadObj_pair :
    Continuous fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      biquadObj Ω 𝒜 x.1 x.2 := by
  simp only [biquadObj_def, phiVal_def]
  exact continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun pq _ ↦
    ((continuous_const.mul (((PiLp.continuous_apply 2 _ pq.2.1).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ pq.2.2).comp continuous_snd))).sub
      (continuous_const.mul (((PiLp.continuous_apply 2 _ pq.1.1).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ pq.1.2).comp continuous_snd)))).pow 2

end
end
end BiquadraticObjective

section UnitSphereAndMin
variable {n₁ n₂ n₃ : ℕ}

/-- Feasible set `S = {(a, b) : ‖a‖ = 1 ∧ ‖b‖ = 1}` of the biquadratic problem. -/
def unitSphereProd (n₁ n₂ : ℕ) :
    Set (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ = 1}

@[simp, grind =] theorem mem_unitSphereProd_iff
    {x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)} :
    x ∈ unitSphereProd n₁ n₂ ↔ ‖x.1‖ = 1 ∧ ‖x.2‖ = 1 := Iff.rfl

theorem mem_unitSphereProd_iff_norm_sq
    {x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)} :
    x ∈ unitSphereProd n₁ n₂ ↔ ‖x.1‖ ^ 2 = 1 ∧ ‖x.2‖ ^ 2 = 1 := by
  simp only [mem_unitSphereProd_iff, sq_eq_one_iff,
    (by linarith [norm_nonneg x.1] : ‖x.1‖ ≠ -1), (by linarith [norm_nonneg x.2] : ‖x.2‖ ≠ -1),
    or_false]

theorem unitSphereProd_eq_sphere_prod (n₁ n₂ : ℕ) :
    unitSphereProd n₁ n₂ = Metric.sphere (0 : EuclideanSpace ℝ (Fin n₁)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 := by ext x; simp

theorem isCompact_unitSphereProd (n₁ n₂ : ℕ) : IsCompact (unitSphereProd n₁ n₂) := by
  rw [unitSphereProd_eq_sphere_prod]; exact (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)

theorem nonempty_unitSphereProd (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) : (unitSphereProd n₁ n₂).Nonempty :=
  ⟨(EuclideanSpace.single ⟨0, hn₁⟩ (1 : ℝ), EuclideanSpace.single ⟨0, hn₂⟩ (1 : ℝ)), by simp⟩

section
variable (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)

/-- Predicate that `(aStar, bStar)` minimizes `biquadObj Ω 𝒜` on `unitSphereProd`. -/
def IsBiquadMinimizer (aStar : EuclideanSpace ℝ (Fin n₁)) (bStar : EuclideanSpace ℝ (Fin n₂)) :
    Prop := (aStar, bStar) ∈ unitSphereProd n₁ n₂ ∧
  ∀ a b, (a, b) ∈ unitSphereProd n₁ n₂ → biquadObj Ω 𝒜 aStar bStar ≤ biquadObj Ω 𝒜 a b

/-- Optimal value `f*` of the biquadratic optimization problem (3.6). -/
noncomputable def biquadOptVal : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
    biquadObj Ω 𝒜 x.1 x.2) '' unitSphereProd n₁ n₂)

theorem biquadOptVal_def : biquadOptVal Ω 𝒜 = sInf ((fun x : EuclideanSpace ℝ (Fin n₁) ×
    EuclideanSpace ℝ (Fin n₂) ↦ biquadObj Ω 𝒜 x.1 x.2) '' unitSphereProd n₁ n₂) := by rfl

theorem biquadOptVal_nonneg : 0 ≤ biquadOptVal Ω 𝒜 := by
  by_cases hne : (unitSphereProd n₁ n₂).Nonempty
  · exact le_csInf (hne.image _) (by rintro _ ⟨x, _, rfl⟩; exact biquadObj_nonneg Ω 𝒜 x.1 x.2)
  · rw [biquadOptVal_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]

/-- Existence of a global minimizer on `unitSphereProd n₁ n₂` for positive dimensions. -/
theorem exists_isBiquadMinimizer (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    ∃ aStar bStar, IsBiquadMinimizer Ω 𝒜 aStar bStar := by
  have hcomp := (isCompact_unitSphereProd n₁ n₂).image (continuous_biquadObj_pair Ω 𝒜)
  obtain ⟨⟨aStar, bStar⟩, hmem, hval⟩ := hcomp.sInf_mem ((nonempty_unitSphereProd hn₁ hn₂).image _)
  exact ⟨aStar, bStar, hmem, fun a b hab ↦
    (show biquadObj Ω 𝒜 aStar bStar = sInf _ from hval).symm ▸
      csInf_le hcomp.bddBelow ⟨(a, b), hab, rfl⟩⟩

end

section
variable {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
  {aStar : EuclideanSpace ℝ (Fin n₁)} {bStar : EuclideanSpace ℝ (Fin n₂)}

@[grind =] theorem isBiquadMinimizer_iff : IsBiquadMinimizer Ω 𝒜 aStar bStar ↔
    (aStar, bStar) ∈ unitSphereProd n₁ n₂ ∧ ∀ a b, (a, b) ∈ unitSphereProd n₁ n₂ →
      biquadObj Ω 𝒜 aStar bStar ≤ biquadObj Ω 𝒜 a b := Iff.rfl

theorem biquadOptVal_le {a : EuclideanSpace ℝ (Fin n₁)} {b : EuclideanSpace ℝ (Fin n₂)}
    (hab : (a, b) ∈ unitSphereProd n₁ n₂) : biquadOptVal Ω 𝒜 ≤ biquadObj Ω 𝒜 a b :=
  csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact biquadObj_nonneg Ω 𝒜 x.1 x.2⟩ ⟨(a, b), hab, rfl⟩

theorem isBiquadMinimizer_iff_biquadOptVal_eq : IsBiquadMinimizer Ω 𝒜 aStar bStar ↔
    (aStar, bStar) ∈ unitSphereProd n₁ n₂ ∧ biquadObj Ω 𝒜 aStar bStar = biquadOptVal Ω 𝒜 := by
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ⟨hmem, le_antisymm ?_ (biquadOptVal_le hmem)⟩,
    fun ⟨hmem, heq⟩ ↦ ⟨hmem, fun a b hab ↦ heq.symm ▸ biquadOptVal_le hab⟩⟩
  exact le_csInf ⟨_, ⟨(aStar, bStar), hmem, rfl⟩⟩ fun _ ⟨⟨a, b⟩, hab, h⟩ ↦ h ▸ hmin a b hab

@[simp] theorem isBiquadMinimizer_neg_left :
    IsBiquadMinimizer Ω 𝒜 (-aStar) bStar ↔ IsBiquadMinimizer Ω 𝒜 aStar bStar := by
  simp [isBiquadMinimizer_iff]

@[simp] theorem isBiquadMinimizer_neg_right :
    IsBiquadMinimizer Ω 𝒜 aStar (-bStar) ↔ IsBiquadMinimizer Ω 𝒜 aStar bStar := by
  simp [isBiquadMinimizer_iff]

end
end UnitSphereAndMin

/-! ### 4. Four-Sign Orbit and Common Zeros of `Φ` -/

section FourSignAndZeros
variable {n₁ n₂ n₃ : ℕ}

/-- Four-sign orbit `{ (±aHat, ±bHat) }` of a reference pair `(aHat, bHat)`. -/
def FourSignOrbit (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  (a = aHat ∧ b = bHat) ∨ (a = aHat ∧ b = -bHat) ∨
    (a = -aHat ∧ b = bHat) ∨ (a = -aHat ∧ b = -bHat)

@[simp, grind =] theorem fourSignOrbit_iff {aHat : EuclideanSpace ℝ (Fin n₁)}
    {bHat : EuclideanSpace ℝ (Fin n₂)} {a : EuclideanSpace ℝ (Fin n₁)}
    {b : EuclideanSpace ℝ (Fin n₂)} : FourSignOrbit aHat bHat a b ↔
      (a = aHat ∧ b = bHat) ∨ (a = aHat ∧ b = -bHat) ∨
        (a = -aHat ∧ b = bHat) ∨ (a = -aHat ∧ b = -bHat) := Iff.rfl

theorem kronOuterVec_eq_or_eq_neg_of_fourSignOrbit {aHat : EuclideanSpace ℝ (Fin n₁)}
    {bHat : EuclideanSpace ℝ (Fin n₂)} {a : EuclideanSpace ℝ (Fin n₁)}
    {b : EuclideanSpace ℝ (Fin n₂)} (h : FourSignOrbit aHat bHat a b) :
    Matrix.kronOuterVec a b = Matrix.kronOuterVec aHat bHat ∨
      Matrix.kronOuterVec a b = -Matrix.kronOuterVec aHat bHat := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Matrix.kronOuterVec_neg_left, Matrix.kronOuterVec_neg_right]

theorem biquadObj_fourSignOrbit (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) {aHat : EuclideanSpace ℝ (Fin n₁)}
    {bHat : EuclideanSpace ℝ (Fin n₂)} {a : EuclideanSpace ℝ (Fin n₁)}
    {b : EuclideanSpace ℝ (Fin n₂)} (h : FourSignOrbit aHat bHat a b) :
    biquadObj Ω 𝒜 a b = biquadObj Ω 𝒜 aHat bHat := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

section
variable (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)

/-- Predicate that `(a, b)` is a common zero of `phiVal 𝒜 p q k` for `p, q ∈ slicePairs Ω k`. -/
def IsCommonZeroPhi (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  ∀ k : Fin n₃, ∀ p ∈ slicePairs Ω k, ∀ q ∈ slicePairs Ω k, phiVal 𝒜 p q k a b = 0

/-- Sphere-restricted uniqueness of common zeros: `(±aHat, ±bHat)` are the only common zeros of
`Φ` on `unitSphereProd n₁ n₂`. -/
def IsUniqueCommonZeroPhiOnSphere (aHat : EuclideanSpace ℝ (Fin n₁))
    (bHat : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  ∀ a b, (a, b) ∈ unitSphereProd n₁ n₂ → IsCommonZeroPhi Ω 𝒜 a b → FourSignOrbit aHat bHat a b

/-- Literal unrestricted uniqueness claim (Theorems 3.1 and 3.5, `TCRoubst_arXiv_2nd.tex` lines 990
and 1314) without sphere constraints, which is always false for unit vectors because `(0, 0)` is a
common zero. -/
def IsUnrestrictedUniqueCommonZeroPhi (aHat : EuclideanSpace ℝ (Fin n₁))
    (bHat : EuclideanSpace ℝ (Fin n₂)) : Prop :=
  ∀ a b, IsCommonZeroPhi Ω 𝒜 a b → FourSignOrbit aHat bHat a b

/-- Counterexample witness for Theorems 3.1 and 3.5 (`TCRoubst_arXiv_2nd.tex` lines 990 and 1314):
unrestricted uniqueness fails for every unit `aHat` because `(0, 0)` is always a common zero
outside the four-sign orbit. -/
theorem not_isUnrestrictedUniqueCommonZeroPhi {aHat : EuclideanSpace ℝ (Fin n₁)}
    (bHat : EuclideanSpace ℝ (Fin n₂)) (ha : ‖aHat‖ = 1) :
    ¬ IsUnrestrictedUniqueCommonZeroPhi Ω 𝒜 aHat bHat := by
  intro h
  have ha0 : aHat = 0 := by
    rcases h 0 0 (fun k p _ q _ ↦ by simp [phiVal_def]) with h1 | h1 | h1 | h1 <;>
      simpa using h1.1.symm
  simp [ha0] at ha

end

theorem isCommonZeroPhi_rankOneTensor (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂))
    (c : EuclideanSpace ℝ (Fin n₃)) : IsCommonZeroPhi Ω (rankOneTensor a b c) a b :=
  fun k p _ q _ ↦ by simp [phiVal_def]; ring

section
variable {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}

@[simp, grind =] theorem isCommonZeroPhi_iff {a : EuclideanSpace ℝ (Fin n₁)}
    {b : EuclideanSpace ℝ (Fin n₂)} : IsCommonZeroPhi Ω 𝒜 a b ↔
      ∀ k : Fin n₃, ∀ p ∈ slicePairs Ω k, ∀ q ∈ slicePairs Ω k, phiVal 𝒜 p q k a b = 0 := Iff.rfl

@[simp, grind =] theorem isUniqueCommonZeroPhiOnSphere_iff
    {aHat : EuclideanSpace ℝ (Fin n₁)} {bHat : EuclideanSpace ℝ (Fin n₂)} :
    IsUniqueCommonZeroPhiOnSphere Ω 𝒜 aHat bHat ↔ ∀ a b, (a, b) ∈ unitSphereProd n₁ n₂ →
      IsCommonZeroPhi Ω 𝒜 a b → FourSignOrbit aHat bHat a b := Iff.rfl

@[simp, grind =] theorem isUnrestrictedUniqueCommonZeroPhi_iff
    {aHat : EuclideanSpace ℝ (Fin n₁)} {bHat : EuclideanSpace ℝ (Fin n₂)} :
    IsUnrestrictedUniqueCommonZeroPhi Ω 𝒜 aHat bHat ↔
      ∀ a b, IsCommonZeroPhi Ω 𝒜 a b → FourSignOrbit aHat bHat a b := Iff.rfl

/-- `(a, b)` is a common zero of `Φ` if and only if `biquadObj Ω 𝒜 a b = 0`. -/
theorem isCommonZeroPhi_iff_biquadObj_eq_zero {a : EuclideanSpace ℝ (Fin n₁)}
    {b : EuclideanSpace ℝ (Fin n₂)} : IsCommonZeroPhi Ω 𝒜 a b ↔ biquadObj Ω 𝒜 a b = 0 := by
  rw [biquadObj_eq_half_sum, mul_eq_zero]
  simp only [(by norm_num : (1 / 2 : ℝ) ≠ 0), false_or, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h k _ ↦ Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ by
      simp [h k p hp q hq], fun h k p hp q hq ↦ ?_⟩
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp (h k (Finset.mem_univ k)) p hp
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hk q hq)

end
end FourSignAndZeros

end Papers.arxiv_2504_00398
