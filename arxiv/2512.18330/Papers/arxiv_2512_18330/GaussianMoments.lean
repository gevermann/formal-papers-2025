module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_18330/README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.OddMoments

/-!
# Multivariate Gaussian Moments and Polynomial Integrability

Standard multivariate Gaussian second and fourth mixed-moment identities for block-structured
Euclidean spaces `EuclideanSpace ℝ (Fin n × Fin d)`, odd-symmetry vanishing under negation, and
polynomial-growth `MemLp` and integrability bounds for standard Gaussian laws and their products.

## Main declarations

* `Papers.arxiv_2512_18330.blockProj`: the orthogonal coordinate projector onto the `j`-th
  `Fin d`-block of `EuclideanSpace ℝ (Fin n × Fin d)`.
* `Papers.arxiv_2512_18330.blockNormSq`: the squared Euclidean norm of the `j`-th `Fin d`-block.
* `Papers.arxiv_2512_18330.integral_inner_mul_inner_stdGaussian`: second mixed moment of linear
  inner-product observables under `stdGaussian`.
* `Papers.arxiv_2512_18330.integral_inner_mul_inner_mul_blockNormSq`: fourth mixed moment weighted
  by `blockNormSq j u`.
* `Papers.arxiv_2512_18330.integral_inner_mul_inner_mul_blockNormSq_sub`: centered block-norm
  fourth mixed moment.
* `Papers.arxiv_2512_18330.integral_inner_sq_mul_blockNormSq_sub`: diagonal specialization of the
  centered block-norm fourth moment.
* `Papers.arxiv_2512_18330.integral_inner_smul_stdGaussian`,
  `Papers.arxiv_2512_18330.integral_inner_smul_blockProj`,
  `Papers.arxiv_2512_18330.integral_inner_smul_block`: vector-valued second moments of
  `⟪q, u⟫_ℝ • u` and its coordinate blocks.
* `Papers.arxiv_2512_18330.integral_eq_zero_of_odd_stdGaussian`,
  `Papers.arxiv_2512_18330.integral_prod_eq_zero_of_odd_fst_stdGaussian`,
  `Papers.arxiv_2512_18330.integral_prod_eq_zero_of_odd_snd_stdGaussian`: vanishing of odd
  integrands under `stdGaussian` and products of `stdGaussian`.
* `Papers.arxiv_2512_18330.memLp_norm_pow_stdGaussian`,
  `Papers.arxiv_2512_18330.memLp_of_norm_le_poly_stdGaussian`,
  `Papers.arxiv_2512_18330.memLp_of_norm_le_poly_stdGaussian_prod`: finite `Lᵖ` moments for
  polynomial-growth maps against `stdGaussian` and its binary products.
* `Papers.arxiv_2512_18330.exists_quad_eq_and_le_integral_norm_sq_affine_stdGaussian`,
  `Papers.arxiv_2512_18330.exists_quad_eq_and_le_integral_norm_sq_affine_stdGaussian_prod`: exact
  quadratic expansion and `C₁ * ‖x‖ ^ 2 + C₂` bound for the expected squared norm of a random
  affine map with polynomial Gaussian growth.

## Source correspondence

* Appendix (`\label{app:details}`, `\label{eq:key1}`–`\label{eq:key4}`): block-projector fourth and
  second Gaussian moment identities.
* Gradient-estimator analysis: odd-moment vanishing,
  polynomial `MemLp` integrability, and quadratic second-moment bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2512_18330

section BlockProj

variable {n d : ℕ}

/-- The orthogonal coordinate projection onto the `j`-th `Fin d`-block of
`EuclideanSpace ℝ (Fin n × Fin d)`, sending `u` to the vector supported on `{j} × Fin d` that
agrees with `u` on block `j`. -/
def blockProj (j : Fin n) :
    EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
  ∑ k : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) (j, k)).smulRight
    (EuclideanSpace.single (j, k) (1 : ℝ))

theorem blockProj_def (j : Fin n) :
    blockProj (n := n) (d := d) j =
      ∑ k : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) (j, k)).smulRight
        (EuclideanSpace.single (j, k) (1 : ℝ)) :=
  rfl

/-- Applying `blockProj j` restricts a vector to its `j`-th block and zeroes all other blocks. -/
theorem blockProj_eq_toLp (j : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d)) :
    blockProj j u = toLp 2 fun (i, k) ↦ if i = j then u (j, k) else 0 := by
  ext ⟨i, k⟩
  have hsum : blockProj j u (i, k) =
      ∑ k' : Fin d, ((EuclideanSpace.proj (𝕜 := ℝ) (j, k')).smulRight
        (EuclideanSpace.single (j, k') (1 : ℝ)) u) (i, k) := by
    rw [blockProj_def, sum_apply]
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) (i, k)) _ _
  change blockProj j u (i, k) = if i = j then u (j, k) else 0
  rw [hsum]
  simp only [ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, PiLp.smul_apply,
    PiLp.single_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [Ne.symm hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · simp [hij]

@[simp]
theorem blockProj_apply (j : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d))
    (p : Fin n × Fin d) :
    blockProj j u p = if p.1 = j then u (j, p.2) else 0 := by
  rcases p with ⟨i, k⟩
  rw [blockProj_eq_toLp]

theorem blockProj_apply_same (j : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d)) (k : Fin d) :
    blockProj j u (j, k) = u (j, k) := by
  simp

theorem blockProj_apply_ne {i j : Fin n} (hij : i ≠ j)
    (u : EuclideanSpace ℝ (Fin n × Fin d)) (k : Fin d) :
    blockProj j u (i, k) = 0 := by
  simp [hij]

/-- Inner product with `blockProj j u` on the left sums over the `j`-th coordinate block. -/
theorem inner_blockProj_left (j : Fin n) (u v : EuclideanSpace ℝ (Fin n × Fin d)) :
    ⟪blockProj j u, v⟫_ℝ = ∑ k : Fin d, u (j, k) * v (j, k) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [blockProj_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hij
    simp [hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Inner product with `blockProj j v` on the right sums over the `j`-th coordinate block. -/
theorem inner_blockProj_right (j : Fin n) (u v : EuclideanSpace ℝ (Fin n × Fin d)) :
    ⟪u, blockProj j v⟫_ℝ = ∑ k : Fin d, u (j, k) * v (j, k) := by
  rw [real_inner_comm, inner_blockProj_left]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The block projector `blockProj j` is self-adjoint with respect to the Euclidean inner
product. -/
theorem blockProj_selfAdjoint (j : Fin n) : IsSelfAdjoint (blockProj (n := n) (d := d) j) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [ContinuousLinearMap.coe_coe, inner_blockProj_left, inner_blockProj_right]

@[simp]
theorem blockProj_adjoint (j : Fin n) :
    (blockProj (n := n) (d := d) j).adjoint = blockProj j :=
  IsSelfAdjoint.adjoint_eq (blockProj_selfAdjoint j)

/-- Applying `blockProj j` twice is `blockProj j`. -/
@[simp]
theorem blockProj_idempotent (j : Fin n) :
    (blockProj (n := n) (d := d) j).comp (blockProj j) = blockProj j := by
  ext u ⟨i, k⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

@[simp]
theorem blockProj_blockProj (j : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d)) :
    blockProj j (blockProj j u) = blockProj j u :=
  DFunLike.congr_fun (blockProj_idempotent j) u

/-- The squared Euclidean norm of `blockProj j u` equals the sum of squares on block `j`. -/
theorem norm_sq_blockProj (j : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖blockProj j u‖ ^ 2 = ∑ k : Fin d, (u (j, k)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_blockProj_left]
  simp only [blockProj_apply_same, sq]

/-- Squared Euclidean norm of the `j`-th `Fin d`-block of `u : EuclideanSpace ℝ (Fin n × Fin d)`. -/
def blockNormSq (j : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d)) : ℝ :=
  ∑ k : Fin d, (u (j, k)) ^ 2

theorem blockNormSq_def (j : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d)) :
    blockNormSq j u = ∑ k : Fin d, (u (j, k)) ^ 2 :=
  rfl

/-- `blockNormSq j u` agrees with the squared norm `‖blockProj j u‖ ^ 2`. -/
theorem blockNormSq_eq_norm_sq_blockProj (j : Fin n)
    (u : EuclideanSpace ℝ (Fin n × Fin d)) :
    blockNormSq j u = ‖blockProj j u‖ ^ 2 :=
  (norm_sq_blockProj j u).symm

/-- `blockNormSq j u` is nonnegative. -/
theorem blockNormSq_nonneg (j : Fin n) (u : EuclideanSpace ℝ (Fin n × Fin d)) :
    0 ≤ blockNormSq j u := by
  rw [blockNormSq_eq_norm_sq_blockProj]
  positivity

end BlockProj

section GaussianMoments

private lemma covarianceBilinDual_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L₁ L₂ : StrongDual ℝ E) :
    covarianceBilinDual (stdGaussian E) L₁ L₂ =
      ⟪(InnerProductSpace.toDual ℝ E).symm L₁, (InnerProductSpace.toDual ℝ E).symm L₂⟫_ℝ := by
  let x₁ := (InnerProductSpace.toDual ℝ E).symm L₁
  let x₂ := (InnerProductSpace.toDual ℝ E).symm L₂
  have hL₁ : L₁ = InnerProductSpace.toDualMap ℝ E x₁ := by
    ext u
    exact (InnerProductSpace.toDual_symm_apply (x := u) (y := L₁)).symm
  have hL₂ : L₂ = InnerProductSpace.toDualMap ℝ E x₂ := by
    ext u
    exact (InnerProductSpace.toDual_symm_apply (x := u) (y := L₂)).symm
  calc
    covarianceBilinDual (stdGaussian E) L₁ L₂ =
        covarianceBilinDual (stdGaussian E)
          (InnerProductSpace.toDualMap ℝ E x₁) (InnerProductSpace.toDualMap ℝ E x₂) := by
      rw [← hL₁, ← hL₂]
    _ = covarianceBilin (stdGaussian E) x₁ x₂ := (covarianceBilin_eq_covarianceBilinDual x₁ x₂).symm
    _ = ⟪x₁, x₂⟫_ℝ := by rw [covarianceBilin_stdGaussian, innerSL_apply_apply]

private lemma toDual_symm_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : E) :
    (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ a) = a := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext u
  simp

private lemma toDual_symm_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (EuclideanSpace.proj i) =
      EuclideanSpace.single i (1 : ℝ) := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
  ext u
  simp [EuclideanSpace.inner_single_left]

/-- Second mixed moment of two linear inner-product observables under the standard Gaussian law on
`EuclideanSpace ℝ ι`. -/
theorem integral_inner_mul_inner_stdGaussian {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) :
    ∫ u, ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ ι)) = ⟪a, b⟫_ℝ := by
  have h := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ ι))
    IsGaussian.memLp_two_id a b
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  simpa using h.symm

/-- Fourth mixed moment of two linear observables weighted by a single squared coordinate under
`stdGaussian`. -/
private lemma integral_inner_mul_inner_mul_coord_sq {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) (p : ι) :
    ∫ u, ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * (u p) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ⟪a, b⟫_ℝ + 2 * (a p * b p) := by
  classical
  have h := IsGaussian.integral_mul_mul_mul_sub_dual (stdGaussian (EuclideanSpace ℝ ι))
    (innerSL ℝ a) (innerSL ℝ b) (EuclideanSpace.proj p) (EuclideanSpace.proj p)
  simp only [id_eq, integral_id_stdGaussian, sub_zero, innerSL_apply_apply,
    EuclideanSpace.coe_proj, covarianceBilinDual_stdGaussian, toDual_symm_innerSL,
    toDual_symm_proj, EuclideanSpace.inner_single_right,
    PiLp.single_apply, ↓reduceIte, conj_trivial, one_mul] at h
  have hcongr :
      (fun u : EuclideanSpace ℝ ι ↦ ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * (u p) ^ 2) =
        fun u ↦ ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * u p * u p := by
    ext u
    ring
  rw [hcongr, h]
  ring

private lemma integrable_inner_mul_inner_mul_coord_sq {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) (p : ι) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * (u p) ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let L : Fin 4 → StrongDual ℝ (EuclideanSpace ℝ ι) :=
    ![innerSL ℝ a, innerSL ℝ b, EuclideanSpace.proj p, EuclideanSpace.proj p]
  have hint := IsGaussian.integrable_prod_clm (stdGaussian (EuclideanSpace ℝ ι))
    (Finset.univ : Finset (Fin 4)) L (fun _ ↦ 0)
  refine hint.congr (ae_of_all _ fun u ↦ ?_)
  simp only [Fin.prod_univ_four, L, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, innerSL_apply_apply, EuclideanSpace.coe_proj, add_zero]
  ring

/-- Fourth mixed moment of two linear observables weighted by the squared norm of the `j`-th block
(`blockNormSq j u`). -/
theorem integral_inner_mul_inner_mul_blockNormSq {n d : ℕ}
    (a b : EuclideanSpace ℝ (Fin n × Fin d)) (j : Fin n) :
    ∫ u, ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * blockNormSq j u
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) =
      (d : ℝ) * ⟪a, b⟫_ℝ + 2 * ⟪a, blockProj j b⟫_ℝ := by
  have hfun :
      (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * blockNormSq j u) =
        fun u ↦ ∑ k : Fin d, ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * (u (j, k)) ^ 2 := by
    ext u
    rw [blockNormSq_def, Finset.mul_sum]
  rw [hfun, integral_finsetSum _ (fun k _ ↦ integrable_inner_mul_inner_mul_coord_sq a b (j, k))]
  simp_rw [integral_inner_mul_inner_mul_coord_sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← inner_blockProj_right]

private lemma integrable_inner_mul_inner_stdGaussian {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let L : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ ι) := ![innerSL ℝ a, innerSL ℝ b]
  have hint := IsGaussian.integrable_prod_clm (stdGaussian (EuclideanSpace ℝ ι))
    (Finset.univ : Finset (Fin 2)) L (fun _ ↦ 0)
  refine hint.congr (ae_of_all _ fun u ↦ ?_)
  simp [Fin.prod_univ_two, L]

/-- Centered fourth mixed moment: subtracting the block dimension `d` from `blockNormSq j u`
isolates `2 * ⟪a, blockProj j b⟫_ℝ`. -/
theorem integral_inner_mul_inner_mul_blockNormSq_sub {n d : ℕ}
    (a b : EuclideanSpace ℝ (Fin n × Fin d)) (j : Fin n) :
    ∫ u, ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * (blockNormSq j u - d)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) =
      2 * ⟪a, blockProj j b⟫_ℝ := by
  have hsub :
      (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦
        ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * (blockNormSq j u - d)) =
        fun u ↦ ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * blockNormSq j u -
          (d : ℝ) * (⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ) := by
    ext u
    ring
  have hint₁ : Integrable
      (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ * blockNormSq j u)
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) := by
    simpa only [blockNormSq_def, Finset.mul_sum] using
      integrable_finsetSum Finset.univ
        (fun k _ ↦ integrable_inner_mul_inner_mul_coord_sq a b (j, k))
  have hint₂ : Integrable
      (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ (d : ℝ) * (⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) :=
    (integrable_inner_mul_inner_stdGaussian a b).const_mul (d : ℝ)
  rw [hsub, integral_sub hint₁ hint₂, integral_inner_mul_inner_mul_blockNormSq,
    integral_const_mul, integral_inner_mul_inner_stdGaussian]
  ring

/-- Diagonal centered fourth moment: for `a = b`, the expectation equals
`2 * ‖blockProj j b‖ ^ 2`. -/
theorem integral_inner_sq_mul_blockNormSq_sub {n d : ℕ}
    (b : EuclideanSpace ℝ (Fin n × Fin d)) (j : Fin n) :
    ∫ u, ⟪b, u⟫_ℝ ^ 2 * (blockNormSq j u - d)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) =
      2 * ‖blockProj j b‖ ^ 2 := by
  have hsq :
      (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪b, u⟫_ℝ ^ 2 * (blockNormSq j u - d)) =
        fun u ↦ ⟪b, u⟫_ℝ * ⟪b, u⟫_ℝ * (blockNormSq j u - d) := by
    ext u
    ring
  rw [hsq, integral_inner_mul_inner_mul_blockNormSq_sub, norm_sq_blockProj, inner_blockProj_right]
  simp only [sq]

/-- Vector-valued second moment of `⟪q, u⟫_ℝ • u` under `stdGaussian`. -/
theorem integral_inner_smul_stdGaussian {ι : Type*} [Fintype ι] (q : EuclideanSpace ℝ ι) :
    ∫ u, ⟪q, u⟫_ℝ • u ∂(stdGaussian (EuclideanSpace ℝ ι)) = q := by
  have hcov := covarianceOperator_apply (μ := stdGaussian (EuclideanSpace ℝ ι))
    IsGaussian.memLp_two_id q
  rw [← hcov]
  apply ext_inner_right ℝ
  intro v
  rw [covarianceOperator_inner IsGaussian.memLp_two_id, integral_inner_mul_inner_stdGaussian]

private lemma integrable_inner_smul_stdGaussian {ι : Type*} [Fintype ι]
    (q : EuclideanSpace ℝ ι) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ ⟪q, u⟫_ℝ • u)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hid : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := IsGaussian.memLp_two_id
  have hq : MemLp (fun u : EuclideanSpace ℝ ι ↦ ⟪q, u⟫_ℝ) 2
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ ι)) (innerSL ℝ q) 2 ENNReal.ofNat_ne_top
  exact memLp_one_iff_integrable.mp (hq.smul hid)

/-- Block-projected vector-valued second moment: the expectation of `⟪q, u⟫_ℝ • blockProj i u`
under `stdGaussian` is `blockProj i q`. -/
theorem integral_inner_smul_blockProj {n d : ℕ}
    (q : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    ∫ u, ⟪q, u⟫_ℝ • blockProj i u ∂(stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) =
      blockProj i q := by
  have hcomm := (blockProj (n := n) (d := d) i).integral_comp_comm
    (integrable_inner_smul_stdGaussian q)
  simp only [map_smul] at hcomm
  rw [hcomm, integral_inner_smul_stdGaussian]

/-- Coordinate-block vector-valued second moment valued in `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_inner_smul_block {n d : ℕ}
    (q : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    ∫ u, ⟪q, u⟫_ℝ • (toLp 2 fun k : Fin d ↦ u (i, k))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))) =
      toLp 2 fun k : Fin d ↦ q (i, k) := by
  let S : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ k : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) (i, k)).smulRight
      (EuclideanSpace.single k (1 : ℝ))
  have hS : ∀ v : EuclideanSpace ℝ (Fin n × Fin d),
      S v = toLp 2 fun k : Fin d ↦ v (i, k) := by
    intro v
    ext k
    have hsum : S v k =
        ∑ k' : Fin d, ((EuclideanSpace.proj (𝕜 := ℝ) (i, k')).smulRight
          (EuclideanSpace.single k' (1 : ℝ)) v) k := by
      dsimp only [S]
      rw [sum_apply]
      exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) _ _
    change S v k = v (i, k)
    rw [hsum]
    simp only [ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [Ne.symm hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simp_rw [← hS]
  have hcomm := S.integral_comp_comm (integrable_inner_smul_stdGaussian q)
  simp only [map_smul] at hcomm
  rw [hcomm, integral_inner_smul_stdGaussian]

end GaussianMoments

section OddSymmetry

/-- An odd vector-valued function has expectation zero under `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integral_eq_zero_of_odd_stdGaussian {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ ι → F} (hf : ∀ u, f (-u) = -f u) :
    ∫ u, f u ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  have h := IsGaussian.integral_comp_sub_eq_zero_of_odd
    (stdGaussian (EuclideanSpace ℝ ι)) (f := f) hf
  simpa using h

/-- If `f : E₁ × E₂ → F` is odd in its first argument, its integral against the product measure
`(stdGaussian E₁).prod (stdGaussian E₂)` vanishes. -/
theorem integral_prod_eq_zero_of_odd_fst_stdGaussian
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} (hf : ∀ x y, f (-x, y) = -f (x, y)) :
    ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) = 0 := by
  have hneg₁ : MeasurePreserving (MeasurableEquiv.neg E₁) (stdGaussian E₁) (stdGaussian E₁) :=
    ⟨(MeasurableEquiv.neg E₁).measurable,
      IsGaussian.map_neg_eq_self (stdGaussian E₁) integral_id_stdGaussian⟩
  let e : E₁ × E₂ ≃ᵐ E₁ × E₂ := (MeasurableEquiv.neg E₁).prodCongr (MeasurableEquiv.refl E₂)
  have hmp : MeasurePreserving e
      ((stdGaussian E₁).prod (stdGaussian E₂))
      ((stdGaussian E₁).prod (stdGaussian E₂)) :=
    hneg₁.prod (MeasurePreserving.id (stdGaussian E₂))
  have heq : ∫ p, f (e p) ∂((stdGaussian E₁).prod (stdGaussian E₂)) =
      ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) := by
    calc
      ∫ p, f (e p) ∂((stdGaussian E₁).prod (stdGaussian E₂)) =
          ∫ p, f p ∂(((stdGaussian E₁).prod (stdGaussian E₂)).map e) :=
        (integral_map_equiv e f).symm
      _ = ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) := by rw [hmp.map_eq]
  have hfun : (fun p : E₁ × E₂ ↦ f (e p)) = fun p ↦ -f p := by
    ext ⟨x, y⟩
    exact hf x y
  rw [hfun, integral_neg] at heq
  rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at heq
  exact (smul_eq_zero.1 heq).resolve_left two_ne_zero

/-- If `f : E₁ × E₂ → F` is odd in its second argument, its integral against the product measure
`(stdGaussian E₁).prod (stdGaussian E₂)` vanishes. -/
theorem integral_prod_eq_zero_of_odd_snd_stdGaussian
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} (hf : ∀ x y, f (x, -y) = -f (x, y)) :
    ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) = 0 := by
  have hneg₂ : MeasurePreserving (MeasurableEquiv.neg E₂) (stdGaussian E₂) (stdGaussian E₂) :=
    ⟨(MeasurableEquiv.neg E₂).measurable,
      IsGaussian.map_neg_eq_self (stdGaussian E₂) integral_id_stdGaussian⟩
  let e : E₁ × E₂ ≃ᵐ E₁ × E₂ := (MeasurableEquiv.refl E₁).prodCongr (MeasurableEquiv.neg E₂)
  have hmp : MeasurePreserving e
      ((stdGaussian E₁).prod (stdGaussian E₂))
      ((stdGaussian E₁).prod (stdGaussian E₂)) :=
    (MeasurePreserving.id (stdGaussian E₁)).prod hneg₂
  have heq : ∫ p, f (e p) ∂((stdGaussian E₁).prod (stdGaussian E₂)) =
      ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) := by
    calc
      ∫ p, f (e p) ∂((stdGaussian E₁).prod (stdGaussian E₂)) =
          ∫ p, f p ∂(((stdGaussian E₁).prod (stdGaussian E₂)).map e) :=
        (integral_map_equiv e f).symm
      _ = ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) := by rw [hmp.map_eq]
  have hfun : (fun p : E₁ × E₂ ↦ f (e p)) = fun p ↦ -f p := by
    ext ⟨x, y⟩
    exact hf x y
  rw [hfun, integral_neg] at heq
  rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at heq
  exact (smul_eq_zero.1 heq).resolve_left two_ne_zero

end OddSymmetry

section PolynomialMemLp

/-- Every nonnegative integer power of the Euclidean norm belongs to `Lᵖ(stdGaussian)` for all
finite `p ≠ ⊤`. -/
theorem memLp_norm_pow_stdGaussian {ι : Type*} [Fintype ι] (k : ℕ)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ k) p (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero]
    exact memLp_const (1 : ℝ)
  · have hk_zero : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have hpk_top : p * (k : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hp hk_top
    have hid := IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ι)) (p * k) hpk_top
    have hrpow := (memLp_norm_rpow_iff (q := (k : ℝ≥0∞))
      (f := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
      aestronglyMeasurable_id hk_zero hk_top).mpr hid
    have hdiv : p * (k : ℝ≥0∞) / (k : ℝ≥0∞) = p :=
      ENNReal.mul_div_cancel_right hk_zero hk_top
    rw [hdiv, ENNReal.toReal_natCast] at hrpow
    simpa only [id_eq, Real.rpow_natCast] using hrpow

private lemma memLp_one_add_norm_pow_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun u : E ↦ (1 + ‖u‖) ^ k) p (stdGaussian E) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero]
    exact memLp_const (1 : ℝ)
  · have hk_zero : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have hpk_top : p * (k : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hp hk_top
    have hbase : MemLp (fun u : E ↦ 1 + ‖u‖) (p * k) (stdGaussian E) :=
      (memLp_const (1 : ℝ)).add ((IsGaussian.memLp_id (stdGaussian E) (p * k) hpk_top).norm)
    have hrpow := (memLp_norm_rpow_iff (q := (k : ℝ≥0∞))
      hbase.aestronglyMeasurable hk_zero hk_top).mpr hbase
    have hdiv : p * (k : ℝ≥0∞) / (k : ℝ≥0∞) = p :=
      ENNReal.mul_div_cancel_right hk_zero hk_top
    rw [hdiv, ENNReal.toReal_natCast] at hrpow
    refine hrpow.congr_norm (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    have hpos : 0 ≤ 1 + ‖u‖ := by positivity
    simp [Real.norm_eq_abs, abs_of_nonneg hpos, Real.rpow_natCast]

/-- Any a.e. strongly measurable map with polynomial norm growth `‖f u‖ ≤ C * (1 + ‖u‖) ^ k`
belongs to `Lᵖ(stdGaussian)` for all `p ≠ ⊤`. -/
theorem memLp_of_norm_le_poly_stdGaussian {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] {f : EuclideanSpace ℝ ι → F} {C : ℝ} {k : ℕ}
    (hf : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ ι)))
    (hbound : ∀ u, ‖f u‖ ≤ C * (1 + ‖u‖) ^ k) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp f p (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hdom : MemLp (fun u : EuclideanSpace ℝ ι ↦ |C| * (1 + ‖u‖) ^ k) p
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (memLp_one_add_norm_pow_stdGaussian k hp).const_mul |C|
  refine MemLp.mono hdom hf (ae_of_all _ fun u ↦ ?_)
  have hpos : 0 ≤ (1 + ‖u‖) ^ k := by positivity
  calc
    ‖f u‖ ≤ C * (1 + ‖u‖) ^ k := hbound u
    _ ≤ |C| * (1 + ‖u‖) ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    _ = ‖|C| * (1 + ‖u‖) ^ k‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg C) hpos)]

/-- Any a.e. strongly measurable map with polynomial norm growth `‖f u‖ ≤ C * (1 + ‖u‖) ^ k` is
Bochner integrable under `stdGaussian`. -/
theorem integrable_of_norm_le_poly_stdGaussian {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] {f : EuclideanSpace ℝ ι → F} {C : ℝ} {k : ℕ}
    (hf : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ ι)))
    (hbound : ∀ u, ‖f u‖ ≤ C * (1 + ‖u‖) ^ k) :
    Integrable f (stdGaussian (EuclideanSpace ℝ ι)) :=
  memLp_one_iff_integrable.mp (memLp_of_norm_le_poly_stdGaussian hf hbound ENNReal.one_ne_top)

/-- Any a.e. strongly measurable map on a product of Euclidean spaces with bi-polynomial norm
growth `‖f p‖ ≤ C * (1 + ‖p.1‖) ^ k₁ * (1 + ‖p.2‖) ^ k₂` belongs to `Lᵖ` of the product of
standard Gaussian laws for every `p ≠ ⊤`. -/
theorem memLp_of_norm_le_poly_stdGaussian_prod {ι₁ ι₂ F : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → F} {C : ℝ} {k₁ k₂ : ℕ}
    (hf : AEStronglyMeasurable f
      ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))))
    (hbound : ∀ p, ‖f p‖ ≤ C * (1 + ‖p.1‖) ^ k₁ * (1 + ‖p.2‖) ^ k₂)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp f p ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))) := by
  let μ₁ := stdGaussian (EuclideanSpace ℝ ι₁)
  let μ₂ := stdGaussian (EuclideanSpace ℝ ι₂)
  rcases eq_or_ne p 0 with rfl | hp₀
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hf
  · have h2p : 2 * p ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
    have h₁ : MemLp (fun q : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦ (1 + ‖q.1‖) ^ k₁)
        (2 * p) (μ₁.prod μ₂) :=
      (memLp_one_add_norm_pow_stdGaussian k₁ h2p).comp_fst μ₂
    have h₂ : MemLp (fun q : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦ (1 + ‖q.2‖) ^ k₂)
        (2 * p) (μ₁.prod μ₂) :=
      (memLp_one_add_norm_pow_stdGaussian k₂ h2p).comp_snd μ₁
    have htriple : ENNReal.HolderTriple (2 * p) (2 * p) p := by
      refine ⟨?_⟩
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    have hmul : MemLp
        (fun q : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
          (1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2‖) ^ k₂) p (μ₁.prod μ₂) :=
      MemLp.fun_mul h₁ h₂ (hpqr := htriple)
    have hdom : MemLp
        (fun q : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
          |C| * ((1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2‖) ^ k₂)) p (μ₁.prod μ₂) :=
      hmul.const_mul |C|
    refine MemLp.mono hdom hf (ae_of_all _ fun q ↦ ?_)
    have hpos : 0 ≤ (1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2‖) ^ k₂ := by positivity
    calc
      ‖f q‖ ≤ C * (1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2‖) ^ k₂ := hbound q
      _ = C * ((1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2‖) ^ k₂) := mul_assoc _ _ _
      _ ≤ |C| * ((1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2‖) ^ k₂) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpos
      _ = ‖|C| * ((1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2‖) ^ k₂)‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg C) hpos)]

/-- Integrability specialization of `memLp_of_norm_le_poly_stdGaussian_prod`. -/
theorem integrable_of_norm_le_poly_stdGaussian_prod {ι₁ ι₂ F : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → F} {C : ℝ} {k₁ k₂ : ℕ}
    (hf : AEStronglyMeasurable f
      ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))))
    (hbound : ∀ p, ‖f p‖ ≤ C * (1 + ‖p.1‖) ^ k₁ * (1 + ‖p.2‖) ^ k₂) :
    Integrable f ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))) :=
  memLp_one_iff_integrable.mp
    (memLp_of_norm_le_poly_stdGaussian_prod hf hbound ENNReal.one_ne_top)

end PolynomialMemLp

section QuadraticExpectation

private lemma memLp_of_norm_le_poly_stdGaussian_general
    {W G : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup G]
    {g : W → G} {C : ℝ} {k : ℕ}
    (hg : AEStronglyMeasurable g (stdGaussian W))
    (hbound : ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ k) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp g p (stdGaussian W) := by
  have hdom : MemLp (fun w : W ↦ |C| * (1 + ‖w‖) ^ k) p (stdGaussian W) :=
    (memLp_one_add_norm_pow_stdGaussian k hp).const_mul |C|
  refine MemLp.mono hdom hg (ae_of_all _ fun w ↦ ?_)
  have hpos : 0 ≤ (1 + ‖w‖) ^ k := by positivity
  calc
    ‖g w‖ ≤ C * (1 + ‖w‖) ^ k := hbound w
    _ ≤ |C| * (1 + ‖w‖) ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    _ = ‖|C| * (1 + ‖w‖) ^ k‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg C) hpos)]

private lemma integrable_real_inner_of_memLp_two {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g₁ g₂ : α → F} (h₁ : MemLp g₁ 2 μ) (h₂ : MemLp g₂ 2 μ) :
    Integrable (fun w ↦ ⟪g₁ w, g₂ w⟫_ℝ) μ := by
  have hprod : Integrable (fun w ↦ ‖g₁ w‖ * ‖g₂ w‖) μ :=
    memLp_one_iff_integrable.mp (MemLp.fun_mul h₁.norm h₂.norm)
  refine hprod.mono (h₁.aestronglyMeasurable.inner h₂.aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
  have hpos : 0 ≤ ‖g₁ w‖ * ‖g₂ w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖⟪g₁ w, g₂ w⟫_ℝ‖ = |⟪g₁ w, g₂ w⟫_ℝ| := Real.norm_eq_abs _
    _ ≤ ‖g₁ w‖ * ‖g₂ w‖ := abs_real_inner_le_norm _ _
    _ = ‖‖g₁ w‖ * ‖g₂ w‖‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hpos]

/-- General `L²` affine-expectation quadratic decomposition: for any measure `μ` under which
`w ↦ L w x`, `mL`, and `c` belong to `L²(μ)` with `0 ≤ mL w` and `‖L w‖ ≤ mL w`, the map
`x ↦ ∫ w, ‖L w x + c w‖ ^ 2 ∂μ` is a continuous quadratic function bounded above by
`C₁ * ‖x‖ ^ 2 + C₂`. -/
private lemma exists_quad_eq_and_le_integral_norm_sq_affine_of_memLp
    {E α F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E × α → F} {L : α → E →L[ℝ] F} {c : α → F} {mL : α → ℝ}
    (hf : ∀ x w, f (x, w) = L w x + c w)
    (hL_lp : ∀ x, MemLp (fun w ↦ L w x) 2 μ)
    (hc_lp : MemLp c 2 μ)
    (hmL_lp : MemLp mL 2 μ)
    (hmL_nonneg : ∀ w, 0 ≤ mL w)
    (hLb : ∀ w, ‖L w‖ ≤ mL w) :
    (∀ x, Integrable (fun w ↦ ‖f (x, w)‖ ^ 2) μ) ∧
      ∃ (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) (c₀ C₁ C₂ : ℝ),
        0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ x, ∫ w, ‖f (x, w)‖ ^ 2 ∂μ = B x x + ℓ x + c₀) ∧
        (∀ x, ∫ w, ‖f (x, w)‖ ^ 2 ∂μ ≤ C₁ * ‖x‖ ^ 2 + C₂) := by
  have hinner_int (x y : E) : Integrable (fun w ↦ ⟪L w x, L w y⟫_ℝ) μ :=
    integrable_real_inner_of_memLp_two (hL_lp x) (hL_lp y)
  have hcross_int (x : E) : Integrable (fun w ↦ 2 * ⟪L w x, c w⟫_ℝ) μ :=
    (integrable_real_inner_of_memLp_two (hL_lp x) hc_lp).const_mul 2
  have hc_sq_int : Integrable (fun w ↦ ‖c w‖ ^ 2) μ := hc_lp.norm.integrable_sq
  have hmL_sq_int : Integrable (fun w ↦ (mL w) ^ 2) μ := hmL_lp.integrable_sq
  have hmLc_int : Integrable (fun w ↦ 2 * (mL w * ‖c w‖)) μ :=
    (memLp_one_iff_integrable.mp (MemLp.fun_mul hmL_lp hc_lp.norm)).const_mul 2
  let M_L : ℝ := ∫ w, (mL w) ^ 2 ∂μ
  let M_Lc : ℝ := ∫ w, 2 * (mL w * ‖c w‖) ∂μ
  let c₀ : ℝ := ∫ w, ‖c w‖ ^ 2 ∂μ
  have hM_L_nonneg : 0 ≤ M_L := integral_nonneg fun _ ↦ sq_nonneg _
  have hc₀_nonneg : 0 ≤ c₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let B₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∫ w, ⟪L w x, L w y⟫_ℝ ∂μ
          map_add' := fun y₁ y₂ ↦ by
            simp_rw [map_add, inner_add_right]
            exact integral_add (hinner_int x y₁) (hinner_int x y₂)
          map_smul' := fun r y ↦ by
            simp_rw [map_smul, real_inner_smul_right, RingHom.id_apply, ← smul_eq_mul]
            exact integral_smul r _ }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp_rw [map_add, inner_add_left]
        exact integral_add (hinner_int x₁ y) (hinner_int x₂ y)
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        simp_rw [map_smul, real_inner_smul_left, ← smul_eq_mul]
        exact integral_smul r _ }
  have hB₀_bound : ∀ x y, ‖B₀ x y‖ ≤ M_L * ‖x‖ * ‖y‖ := by
    intro x y
    calc
      ‖B₀ x y‖ = ‖∫ w, ⟪L w x, L w y⟫_ℝ ∂μ‖ := rfl
      _ ≤ ∫ w, ‖⟪L w x, L w y⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, (mL w) ^ 2 * (‖x‖ * ‖y‖) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hmL_sq_int.mul_const (‖x‖ * ‖y‖)) (ae_of_all _ fun w ↦ ?_)
        dsimp only
        have hLw := hLb w
        have hmLw := hmL_nonneg w
        calc
          ‖⟪L w x, L w y⟫_ℝ‖ ≤ ‖L w x‖ * ‖L w y‖ := by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
          _ ≤ (‖L w‖ * ‖x‖) * (‖L w‖ * ‖y‖) :=
            mul_le_mul ((L w).le_opNorm x) ((L w).le_opNorm y) (norm_nonneg _) (by positivity)
          _ = ‖L w‖ ^ 2 * (‖x‖ * ‖y‖) := by ring
          _ ≤ (mL w) ^ 2 * (‖x‖ * ‖y‖) := by gcongr
      _ = M_L * ‖x‖ * ‖y‖ := by rw [integral_mul_const]; ring
  let B : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.mkContinuous₂ B₀ M_L hB₀_bound
  let ℓ₀ : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∫ w, 2 * ⟪L w x, c w⟫_ℝ ∂μ
      map_add' := fun x₁ x₂ ↦ by
        simp_rw [map_add, inner_add_left, mul_add]
        exact integral_add (hcross_int x₁) (hcross_int x₂)
      map_smul' := fun r x ↦ by
        simp_rw [map_smul, real_inner_smul_left, RingHom.id_apply]
        have hpull : (fun w ↦ 2 * (r * ⟪L w x, c w⟫_ℝ)) = fun w ↦ r • (2 * ⟪L w x, c w⟫_ℝ) := by
          ext w; simp [smul_eq_mul]; ring
        rw [hpull, integral_smul] }
  have hℓ₀_bound : ∀ x, ‖ℓ₀ x‖ ≤ M_Lc * ‖x‖ := by
    intro x
    calc
      ‖ℓ₀ x‖ = ‖∫ w, 2 * ⟪L w x, c w⟫_ℝ ∂μ‖ := rfl
      _ ≤ ∫ w, ‖2 * ⟪L w x, c w⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, 2 * (mL w * ‖c w‖) * ‖x‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hmLc_int.mul_const ‖x‖) (ae_of_all _ fun w ↦ ?_)
        dsimp only
        have hLw := hLb w
        have hmLw := hmL_nonneg w
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        calc
          2 * |⟪L w x, c w⟫_ℝ| ≤ 2 * (‖L w x‖ * ‖c w‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
          _ ≤ 2 * ((‖L w‖ * ‖x‖) * ‖c w‖) := by gcongr; exact (L w).le_opNorm x
          _ ≤ 2 * ((mL w * ‖x‖) * ‖c w‖) := by gcongr
          _ = 2 * (mL w * ‖c w‖) * ‖x‖ := by ring
      _ = M_Lc * ‖x‖ := integral_mul_const _ _
  let ℓ : E →L[ℝ] ℝ := ℓ₀.mkContinuous M_Lc hℓ₀_bound
  have hpt (x : E) : (fun w ↦ ‖f (x, w)‖ ^ 2) =
      fun w ↦ (⟪L w x, L w x⟫_ℝ + 2 * ⟪L w x, c w⟫_ℝ) + ‖c w‖ ^ 2 := by
    ext w
    rw [hf x w, norm_add_sq_real, real_inner_self_eq_norm_sq]
  have hf_int (x : E) : Integrable (fun w ↦ ‖f (x, w)‖ ^ 2) μ := by
    rw [hpt x]
    exact ((hinner_int x x).add (hcross_int x)).add hc_sq_int
  have hexpand (x : E) : ∫ w, ‖f (x, w)‖ ^ 2 ∂μ = B x x + ℓ x + c₀ := by
    rw [hpt x, integral_add (f := fun w ↦ ⟪L w x, L w x⟫_ℝ + 2 * ⟪L w x, c w⟫_ℝ)
      (g := fun w ↦ ‖c w‖ ^ 2) ((hinner_int x x).add (hcross_int x)) hc_sq_int,
      integral_add (f := fun w ↦ ⟪L w x, L w x⟫_ℝ) (g := fun w ↦ 2 * ⟪L w x, c w⟫_ℝ)
      (hinner_int x x) (hcross_int x)]
    rfl
  refine ⟨hf_int, B, ℓ, c₀, 2 * (M_L + 1), 2 * (c₀ + M_Lc ^ 2),
    by positivity, by positivity, hexpand, fun x ↦ ?_⟩
  have hBx : B x x ≤ M_L * ‖x‖ ^ 2 := by
    calc
      B x x = B₀ x x := B₀.mkContinuous₂_apply hB₀_bound x x
      _ ≤ ‖B₀ x x‖ := Real.le_norm_self _
      _ ≤ M_L * ‖x‖ * ‖x‖ := hB₀_bound x x
      _ = M_L * ‖x‖ ^ 2 := by ring
  have hℓx : ℓ x ≤ ‖x‖ ^ 2 + M_Lc ^ 2 := by
    have hb : ℓ x ≤ M_Lc * ‖x‖ := by
      calc
        ℓ x = ℓ₀ x := ℓ₀.mkContinuous_apply M_Lc hℓ₀_bound x
        _ ≤ ‖ℓ₀ x‖ := Real.le_norm_self _
        _ ≤ M_Lc * ‖x‖ := hℓ₀_bound x
    nlinarith [sq_nonneg (‖x‖ - M_Lc)]
  rw [hexpand x]
  nlinarith [sq_nonneg ‖x‖, hM_L_nonneg, hc₀_nonneg]

/-- If `f : E × W → F` is affine in `x : E` (`f (x, w) = L w x + c w`) and `L`, `c` have
polynomial norm growth against `stdGaussian W`, then for every `x : E` the map `w ↦ ‖f (x, w)‖ ^ 2`
is integrable and its expectation decomposes into a continuous quadratic form, a continuous linear
functional, and a nonnegative constant, and is bounded above by `C₁ * ‖x‖ ^ 2 + C₂`. -/
theorem exists_quad_eq_and_le_integral_norm_sq_affine_stdGaussian
    {E W F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E × W → F} {L : W → E →L[ℝ] F} {c : W → F}
    {CL Cc : ℝ} {kL kc : ℕ}
    (hf : ∀ x w, f (x, w) = L w x + c w)
    (hLm : ∀ x, AEStronglyMeasurable (fun w ↦ L w x) (stdGaussian W))
    (hcm : AEStronglyMeasurable c (stdGaussian W))
    (hLb : ∀ w, ‖L w‖ ≤ CL * (1 + ‖w‖) ^ kL)
    (hcb : ∀ w, ‖c w‖ ≤ Cc * (1 + ‖w‖) ^ kc) :
    (∀ x, Integrable (fun w ↦ ‖f (x, w)‖ ^ 2) (stdGaussian W)) ∧
      ∃ (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) (c₀ C₁ C₂ : ℝ),
        0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ x, ∫ w, ‖f (x, w)‖ ^ 2 ∂(stdGaussian W) = B x x + ℓ x + c₀) ∧
        (∀ x, ∫ w, ‖f (x, w)‖ ^ 2 ∂(stdGaussian W) ≤ C₁ * ‖x‖ ^ 2 + C₂) := by
  have hL_lp (x : E) : MemLp (fun w ↦ L w x) 2 (stdGaussian W) := by
    refine memLp_of_norm_le_poly_stdGaussian_general (C := |CL| * ‖x‖) (k := kL)
      (hLm x) (fun w ↦ ?_) ENNReal.ofNat_ne_top
    have hpos : 0 ≤ (1 + ‖w‖) ^ kL := by positivity
    calc
      ‖L w x‖ ≤ ‖L w‖ * ‖x‖ := (L w).le_opNorm x
      _ ≤ (CL * (1 + ‖w‖) ^ kL) * ‖x‖ := mul_le_mul_of_nonneg_right (hLb w) (norm_nonneg x)
      _ ≤ (|CL| * (1 + ‖w‖) ^ kL) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CL) hpos)
          (norm_nonneg x)
      _ = (|CL| * ‖x‖) * (1 + ‖w‖) ^ kL := by ring
  have hc_lp : MemLp c 2 (stdGaussian W) :=
    memLp_of_norm_le_poly_stdGaussian_general hcm hcb ENNReal.ofNat_ne_top
  have hmL_lp : MemLp (fun w : W ↦ |CL| * (1 + ‖w‖) ^ kL) 2 (stdGaussian W) :=
    (memLp_one_add_norm_pow_stdGaussian kL ENNReal.ofNat_ne_top).const_mul |CL|
  exact exists_quad_eq_and_le_integral_norm_sq_affine_of_memLp hf hL_lp hc_lp hmL_lp
    (fun w ↦ by positivity) fun w ↦
      (hLb w).trans (mul_le_mul_of_nonneg_right (le_abs_self CL) (by positivity))

/-- Specialization of `exists_quad_eq_and_le_integral_norm_sq_affine_stdGaussian` to
`W = EuclideanSpace ℝ ι`. -/
theorem exists_quad_eq_and_le_integral_norm_sq_affine_stdGaussian_euclidean
    {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E × EuclideanSpace ℝ ι → F} {L : EuclideanSpace ℝ ι → E →L[ℝ] F}
    {c : EuclideanSpace ℝ ι → F} {CL Cc : ℝ} {kL kc : ℕ}
    (hf : ∀ x w, f (x, w) = L w x + c w)
    (hLm : ∀ x, AEStronglyMeasurable (fun w ↦ L w x) (stdGaussian (EuclideanSpace ℝ ι)))
    (hcm : AEStronglyMeasurable c (stdGaussian (EuclideanSpace ℝ ι)))
    (hLb : ∀ w, ‖L w‖ ≤ CL * (1 + ‖w‖) ^ kL)
    (hcb : ∀ w, ‖c w‖ ≤ Cc * (1 + ‖w‖) ^ kc) :
    (∀ x, Integrable (fun w ↦ ‖f (x, w)‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι))) ∧
      ∃ (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) (c₀ C₁ C₂ : ℝ),
        0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ x, ∫ w, ‖f (x, w)‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) = B x x + ℓ x + c₀) ∧
        (∀ x, ∫ w, ‖f (x, w)‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) ≤ C₁ * ‖x‖ ^ 2 + C₂) :=
  exists_quad_eq_and_le_integral_norm_sq_affine_stdGaussian hf hLm hcm hLb hcb

/-- Bi-polynomial product-measure version of
`exists_quad_eq_and_le_integral_norm_sq_affine_stdGaussian`: if `f : E × (EuclideanSpace ℝ ι₁ ×
EuclideanSpace ℝ ι₂) → F` is affine in `x : E` (`f (x, p) = L p x + c p`) with bi-polynomial norm
bounds on `L` and `c` in `(p.1, p.2)`, then `p ↦ ‖f (x, p)‖ ^ 2` is integrable against
`(stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))` and its expectation
is a continuous quadratic function of `x` bounded above by `C₁ * ‖x‖ ^ 2 + C₂`. -/
theorem exists_quad_eq_and_le_integral_norm_sq_affine_stdGaussian_prod
    {E ι₁ ι₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E × (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) → F}
    {L : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → E →L[ℝ] F}
    {c : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → F}
    {CL Cc : ℝ} {kL₁ kL₂ kc₁ kc₂ : ℕ}
    (hf : ∀ x p, f (x, p) = L p x + c p)
    (hLm : ∀ x, AEStronglyMeasurable (fun p ↦ L p x)
      ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))))
    (hcm : AEStronglyMeasurable c
      ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))))
    (hLb : ∀ p, ‖L p‖ ≤ CL * (1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂)
    (hcb : ∀ p, ‖c p‖ ≤ Cc * (1 + ‖p.1‖) ^ kc₁ * (1 + ‖p.2‖) ^ kc₂) :
    (∀ x, Integrable (fun p ↦ ‖f (x, p)‖ ^ 2)
      ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂)))) ∧
      ∃ (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) (c₀ C₁ C₂ : ℝ),
        0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ x, ∫ p, ‖f (x, p)‖ ^ 2
          ∂((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))) =
            B x x + ℓ x + c₀) ∧
        (∀ x, ∫ p, ‖f (x, p)‖ ^ 2
          ∂((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))) ≤
            C₁ * ‖x‖ ^ 2 + C₂) := by
  have hL_lp (x : E) : MemLp (fun p ↦ L p x) 2
      ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))) := by
    refine memLp_of_norm_le_poly_stdGaussian_prod (C := |CL| * ‖x‖) (k₁ := kL₁) (k₂ := kL₂)
      (hLm x) (fun p ↦ ?_) ENNReal.ofNat_ne_top
    have hpos : 0 ≤ (1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂ := by positivity
    calc
      ‖L p x‖ ≤ ‖L p‖ * ‖x‖ := (L p).le_opNorm x
      _ ≤ (CL * (1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hLb p) (norm_nonneg x)
      _ = CL * ((1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂) * ‖x‖ := by ring
      _ ≤ |CL| * ((1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CL) hpos)
          (norm_nonneg x)
      _ = (|CL| * ‖x‖) * (1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂ := by ring
  have hc_lp : MemLp c 2
      ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))) :=
    memLp_of_norm_le_poly_stdGaussian_prod hcm hcb ENNReal.ofNat_ne_top
  let mL : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → ℝ :=
    fun p ↦ |CL| * (1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂
  have hmL_lp : MemLp mL 2
      ((stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))) := by
    refine memLp_of_norm_le_poly_stdGaussian_prod (C := |CL|) (k₁ := kL₁) (k₂ := kL₂)
      (by fun_prop) (fun p ↦ ?_) ENNReal.ofNat_ne_top
    have hpos : 0 ≤ |CL| * (1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  exact exists_quad_eq_and_le_integral_norm_sq_affine_of_memLp hf hL_lp hc_lp hmL_lp
    (fun p ↦ by positivity) fun p ↦ by
      have hpos : 0 ≤ (1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂ := by positivity
      calc
        ‖L p‖ ≤ CL * (1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂ := hLb p
        _ = CL * ((1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂) := mul_assoc _ _ _
        _ ≤ |CL| * ((1 + ‖p.1‖) ^ kL₁ * (1 + ‖p.2‖) ^ kL₂) :=
          mul_le_mul_of_nonneg_right (le_abs_self CL) hpos
        _ = mL p := (mul_assoc _ _ _).symm

end QuadraticExpectation

end Papers.arxiv_2512_18330
