module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15025.ExactReformulation

/-!
# Tractable Convex Reformulation for Scalar-Scaled Primitive Sets

Formalizes the scalar-scaling convex predictability reformulation of Section 3.3
(`\label{sec:convexandmilp}`, `\eqref{convex:predictability}`) and the synthetic `\ell_1`-diamond
recovery model of Appendix G.1 (`\eqref{synthe:model1}`) of *Inverse Optimization via Learning
Feasible Regions* (`arXiv:2505.15025v1`):

1. **Joint convexity (`\eqref{convex:predictability}`)**: convexity of the joint feasible region
   `convexPredTupleSet` and convexity of the empirical predictability objective on
   `convexPredTupleSet` in `(α, b_0, b_1, γ, ζ, λ)`.
2. **Exact equivalence with scalar-scaling ERM**: unconditional equivalence for `0 < α` via the
   rescaling `ζ_i = α z_i`, and exact optimal-value equality `convexPredOptVal =
   scalarErmPredOptVal` across `α ≥ 0` on nonempty compact polyhedral primitive sets, compact
   Slater-regular conic primitive sets, and unconditionally on the second-order-cone Euclidean
   unit ball.
3. **Intended-domain attainment and unboundedness counterexample**: zero-loss recovery at `α > 0`
   (with provable impossibility of `α = 0` degeneracy) on the compact `\ell_1` diamond
   `{z ∈ ℝ² | ‖z‖₁ ≤ 1}`, paired with an explicit unbounded polyhedral counterexample where
   nonzero recession vectors at `α = 0` cause `convexPredOptVal = 0 < 5 = scalarErmPredOptVal`.

## Main declarations

- `Papers.«arxiv-2505.15025».ConvexPredSampleFeasible`,
  `Papers.«arxiv-2505.15025».ConvexPredFeasible`,
  `Papers.«arxiv-2505.15025».ConvexPredTuple`,
  `Papers.«arxiv-2505.15025».convexPredTupleSet`,
  `Papers.«arxiv-2505.15025».convex_convexPredTupleSet`,
  `Papers.«arxiv-2505.15025».convexOn_convexPredObj`.
- `Papers.«arxiv-2505.15025».convexPredOptVal`,
  `Papers.«arxiv-2505.15025».scalarErmPredOptVal`,
  `Papers.«arxiv-2505.15025».convexPredSampleFeasible_iff_predReform_of_pos`,
  `Papers.«arxiv-2505.15025».convexPredOptVal_eq_scalarErmPredOptVal_polyhedral_compact`,
  `Papers.«arxiv-2505.15025».convexPredOptVal_eq_scalarErmPredOptVal_conic_compact`,
  `Papers.«arxiv-2505.15025».convexPredOptVal_eq_scalarErmPredOptVal_socUnitBall`.
- `Papers.«arxiv-2505.15025».convexPredOptVal_zero_of_exact_scaled_data`,
  `Papers.«arxiv-2505.15025».erratum_convex_predictability_unbounded_disproof`.

## Source correspondence

- `ICML_2025_CameraReady.tex`, Section 3.3 (`\label{sec:convexandmilp}`, lines 541--563),
  Proposition on tractable convex reformulation and equation `(11)`
  (`\label{convex:predictability}`): `ConvexPredSampleFeasible`, `ConvexPredFeasible`,
  `convex_convexPredTupleSet`, `convexOn_convexPredObj`,
  `convexPredOptVal_eq_scalarErmPredOptVal_polyhedral_compact`,
  `convexPredOptVal_eq_scalarErmPredOptVal_conic_compact`,
  `convexPredOptVal_eq_scalarErmPredOptVal_socUnitBall`.
- `ICML_2025_CameraReady.tex`, Appendix H.1 (`\label{sec:comp}`, `\eqref{synthe:model1}`,
  lines 1062--1076): `convexPredOptVal_zero_of_exact_scaled_data`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2505_15025

section ConvexReformulation

/-- Per-sample feasibility constraints of the convex predictability program for scalar scaling
`A_θ(s) = α I_n` (`p = n`). -/
def ConvexPredSampleFeasible {n l : ℕ} (H : Matrix (Fin l) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c x : EuclideanSpace ℝ (Fin n)) (α : ℝ) (b γ ζ : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin l)) : Prop :=
  0 ≤ α ∧ x + γ = ζ + b ∧ matMulCLM H ζ - α • h ∈ (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
    lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
    α • c - matMulCLM Hᵀ lam = 0 ∧ inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0

lemma convexPredSampleFeasible_def {n l : ℕ} (H : Matrix (Fin l) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c x : EuclideanSpace ℝ (Fin n)) (α : ℝ) (b γ ζ : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin l)) :
    ConvexPredSampleFeasible H h Kcone c x α b γ ζ lam =
      (0 ≤ α ∧ x + γ = ζ + b ∧ matMulCLM H ζ - α • h ∈ (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
        lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
        α • c - matMulCLM Hᵀ lam = 0 ∧ inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0) := rfl

@[simp, grind =] lemma convexPredSampleFeasible_iff {n l : ℕ} {H : Matrix (Fin l) (Fin n) ℝ}
    {h : EuclideanSpace ℝ (Fin l)} {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c x : EuclideanSpace ℝ (Fin n)} {α : ℝ} {b γ ζ : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin l)} :
    ConvexPredSampleFeasible H h Kcone c x α b γ ζ lam ↔
      0 ≤ α ∧ x + γ = ζ + b ∧ matMulCLM H ζ - α • h ∈ (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
        lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
        α • c - matMulCLM Hᵀ lam = 0 ∧ inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0 := .rfl

/-- Multi-sample feasibility of the scalar-scaling convex predictability program. -/
def ConvexPredFeasible {n l K N : ℕ} (H : Matrix (Fin l) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (α : ℝ) (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ ζ : Fin N → EuclideanSpace ℝ (Fin n)) (lam : Fin N → EuclideanSpace ℝ (Fin l)) : Prop :=
  0 ≤ α ∧ ∀ i : Fin N, ConvexPredSampleFeasible H h Kcone (c (sData i)) (xData i) α
    (affineVecParam b0 b1 (sData i)) (γ i) (ζ i) (lam i)

lemma convexPredFeasible_def {n l K N : ℕ} (H : Matrix (Fin l) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (α : ℝ) (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ ζ : Fin N → EuclideanSpace ℝ (Fin n)) (lam : Fin N → EuclideanSpace ℝ (Fin l)) :
    ConvexPredFeasible H h Kcone c xData sData α b0 b1 γ ζ lam =
      (0 ≤ α ∧ ∀ i : Fin N, ConvexPredSampleFeasible H h Kcone (c (sData i)) (xData i) α
        (affineVecParam b0 b1 (sData i)) (γ i) (ζ i) (lam i)) := rfl

@[simp, grind =] lemma convexPredFeasible_iff {n l K N : ℕ} {H : Matrix (Fin l) (Fin n) ℝ}
    {h : EuclideanSpace ℝ (Fin l)} {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n)}
    {xData : Fin N → EuclideanSpace ℝ (Fin n)} {sData : Fin N → EuclideanSpace ℝ (Fin K)}
    {α : ℝ} {b0 : EuclideanSpace ℝ (Fin n)} {b1 : Fin K → EuclideanSpace ℝ (Fin n)}
    {γ ζ : Fin N → EuclideanSpace ℝ (Fin n)} {lam : Fin N → EuclideanSpace ℝ (Fin l)} :
    ConvexPredFeasible H h Kcone c xData sData α b0 b1 γ ζ lam ↔
      0 ≤ α ∧ ∀ i : Fin N, ConvexPredSampleFeasible H h Kcone (c (sData i)) (xData i) α
        (affineVecParam b0 b1 (sData i)) (γ i) (ζ i) (lam i) := .rfl

/-- Tuple carrier `(α, b0, b1, γ, ζ, lam)` for joint convexity of the scalar-scaling convex
predictability program. -/
abbrev ConvexPredTuple (n l K N : ℕ) :=
  ℝ × EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) ×
    (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ×
    (Fin N → EuclideanSpace ℝ (Fin l))

/-- Joint feasible set of the scalar-scaling convex predictability program in
`(α, b0, b1, γ, ζ, lam)`. -/
def convexPredTupleSet {n l K N : ℕ} (H : Matrix (Fin l) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    Set (ConvexPredTuple n l K N) :=
  {t | ConvexPredFeasible H h Kcone c xData sData
    t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2}

/-- The joint feasible set `convexPredTupleSet` is convex. -/
theorem convex_convexPredTupleSet {n l K N : ℕ} (H : Matrix (Fin l) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    Convex ℝ (convexPredTupleSet H h Kcone c xData sData) := by
  rintro ⟨α₁, b0₁, b1₁, γ₁, ζ₁, lam₁⟩ ht₁ ⟨α₂, b0₂, b1₂, γ₂, ζ₂, lam₂⟩ ht₂ a b ha hb hab
  rcases ht₁ with ⟨hα₁, hs₁⟩; rcases ht₂ with ⟨hα₂, hs₂⟩
  refine ⟨add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂), fun i ↦ ?_⟩
  rcases hs₁ i with ⟨_, heq₁, hK₁, hlam₁, hstat₁, hineq₁⟩
  rcases hs₂ i with ⟨_, heq₂, hK₂, hlam₂, hstat₂, hineq₂⟩
  have haff : affineVecParam (a • b0₁ + b • b0₂) (a • b1₁ + b • b1₂) (sData i) =
      a • affineVecParam b0₁ b1₁ (sData i) + b • affineVecParam b0₂ b1₂ (sData i) := by
    ext j
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      affineVecParam_ofLp_apply, mul_add, Finset.mul_sum]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂), ?_, ?_, ?_, ?_, ?_⟩
  · change xData i + (a • γ₁ i + b • γ₂ i) = (a • ζ₁ i + b • ζ₂ i) +
      affineVecParam (a • b0₁ + b • b0₂) (a • b1₁ + b • b1₂) (sData i)
    rw [haff, ← one_smul ℝ (xData i), ← hab, add_smul]
    calc (a • xData i + b • xData i) + (a • γ₁ i + b • γ₂ i)
        = a • (xData i + γ₁ i) + b • (xData i + γ₂ i) := by simp only [smul_add]; abel
      _ = a • (ζ₁ i + affineVecParam b0₁ b1₁ (sData i)) +
          b • (ζ₂ i + affineVecParam b0₂ b1₂ (sData i)) := by rw [heq₁, heq₂]
      _ = (a • ζ₁ i + b • ζ₂ i) +
          (a • affineVecParam b0₁ b1₁ (sData i) + b • affineVecParam b0₂ b1₂ (sData i)) := by
          simp only [smul_add]; abel
  · change matMulCLM H (a • ζ₁ i + b • ζ₂ i) - (a * α₁ + b * α₂) • h ∈
      (Kcone : Set (EuclideanSpace ℝ (Fin l)))
    have hcomb : matMulCLM H (a • ζ₁ i + b • ζ₂ i) - (a * α₁ + b * α₂) • h =
        a • (matMulCLM H (ζ₁ i) - α₁ • h) + b • (matMulCLM H (ζ₂ i) - α₂ • h) := by
      rw [map_add, map_smul, map_smul, add_smul, mul_smul, mul_smul, smul_sub, smul_sub]; abel
    rw [hcomb]
    exact Kcone.convex hK₁ hK₂ ha hb hab
  · intro y hy
    change 0 ≤ inner ℝ y (a • lam₁ i + b • lam₂ i)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha (hlam₁ hy)) (mul_nonneg hb (hlam₂ hy))
  · change (a * α₁ + b * α₂) • c (sData i) - matMulCLM Hᵀ (a • lam₁ i + b • lam₂ i) = 0
    have hcomb : (a * α₁ + b * α₂) • c (sData i) - matMulCLM Hᵀ (a • lam₁ i + b • lam₂ i) =
        a • (α₁ • c (sData i) - matMulCLM Hᵀ (lam₁ i)) +
        b • (α₂ • c (sData i) - matMulCLM Hᵀ (lam₂ i)) := by
      rw [map_add, map_smul, map_smul, add_smul, mul_smul, mul_smul, smul_sub, smul_sub]; abel
    rw [hcomb, hstat₁, hstat₂, smul_zero, smul_zero, add_zero]
  · change inner ℝ (c (sData i)) (xData i + (a • γ₁ i + b • γ₂ i) -
        affineVecParam (a • b0₁ + b • b0₂) (a • b1₁ + b • b1₂) (sData i)) -
      inner ℝ (a • lam₁ i + b • lam₂ i) h ≤ 0
    rw [haff]
    have hxy : xData i + (a • γ₁ i + b • γ₂ i) -
        (a • affineVecParam b0₁ b1₁ (sData i) + b • affineVecParam b0₂ b1₂ (sData i)) =
        a • (xData i + γ₁ i - affineVecParam b0₁ b1₁ (sData i)) +
        b • (xData i + γ₂ i - affineVecParam b0₂ b1₂ (sData i)) := by
      calc xData i + (a • γ₁ i + b • γ₂ i) -
            (a • affineVecParam b0₁ b1₁ (sData i) + b • affineVecParam b0₂ b1₂ (sData i))
          = (a + b) • xData i + (a • γ₁ i + b • γ₂ i) -
            (a • affineVecParam b0₁ b1₁ (sData i) + b • affineVecParam b0₂ b1₂ (sData i)) := by
            rw [hab, one_smul]
        _ = _ := by rw [add_smul]; simp only [smul_add, smul_sub]; abel
    rw [hxy, inner_add_right, inner_smul_right, inner_smul_right, inner_add_left,
      inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    nlinarith [mul_comm a (inner ℝ (c (sData i))
        (xData i + γ₁ i - affineVecParam b0₁ b1₁ (sData i))),
      mul_comm b (inner ℝ (c (sData i)) (xData i + γ₂ i - affineVecParam b0₂ b1₂ (sData i)))]

/-- The empirical average norm objective `(1 / N) * ∑ i, ‖γ_i‖` is convex on
`convexPredTupleSet`. -/
theorem convexOn_convexPredObj {n l K N : ℕ} (H : Matrix (Fin l) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    ConvexOn ℝ (convexPredTupleSet H h Kcone c xData sData)
      (fun t : ConvexPredTuple n l K N ↦ ((N : ℝ)⁻¹ : ℝ) * ∑ i : Fin N, ‖t.2.2.2.1 i‖) := by
  refine ⟨convex_convexPredTupleSet H h Kcone c xData sData, fun t₁ _ t₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply]
  have hterm : ∀ i : Fin N, ‖a • t₁.2.2.2.1 i + b • t₂.2.2.2.1 i‖ ≤
      a * ‖t₁.2.2.2.1 i‖ + b * ‖t₂.2.2.2.1 i‖ := fun i ↦
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hsum : ∑ i : Fin N, ‖a • t₁.2.2.2.1 i + b • t₂.2.2.2.1 i‖ ≤
      a * ∑ i : Fin N, ‖t₁.2.2.2.1 i‖ + b * ∑ i : Fin N, ‖t₂.2.2.2.1 i‖ :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum])
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
  linarith

/-- Extended-real optimal value of the scalar-scaling convex predictability program. -/
noncomputable def convexPredOptVal {n l K N : ℕ} (H : Matrix (Fin l) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  sInf {v : EReal | ∃ (α : ℝ) (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n)) (γ ζ : Fin N → EuclideanSpace ℝ (Fin n))
    (lam : Fin N → EuclideanSpace ℝ (Fin l)),
      ConvexPredFeasible H h Kcone c xData sData α b0 b1 γ ζ lam ∧
      v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal)}

/-- Extended-real optimal value of scalar-scaling predictability empirical risk minimization with
`A_θ(s) = α • I_n` (`α ≥ 0`) and affine translation `b_θ(s) = b_0 + ∑ s_k b_{1,k}`. -/
noncomputable def scalarErmPredOptVal {n K N : ℕ}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin n))) (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  sInf {v : EReal | ∃ (α : ℝ) (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n)),
      0 ≤ α ∧ v = ermPredLoss (α • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 b0 b1 c Z xData sData}

private lemma matMulCLM_smul_one {n : ℕ} (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    matMulCLM (α • (1 : Matrix (Fin n) (Fin n) ℝ)) z = α • z := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private lemma affineMatrixParam_zero {n p K : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (s : EuclideanSpace ℝ (Fin K)) :
    affineMatrixParam A0 0 s = A0 := by
  ext i j; simp [affineMatrixParam_apply]

private lemma recession_eq_zero_of_isCompact {n l : ℕ} {H : Matrix (Fin l) (Fin n) ℝ}
    {h : EuclideanSpace ℝ (Fin l)} {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    (hZ : (conicPrimitiveSet H h Kcone).Nonempty)
    (hcomp : IsCompact (conicPrimitiveSet H h Kcone)) {ζ : EuclideanSpace ℝ (Fin n)}
    (hrec : matMulCLM H ζ ∈ (Kcone : Set (EuclideanSpace ℝ (Fin l)))) : ζ = 0 := by
  obtain ⟨z₀, hz₀⟩ := hZ
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z₀) (by simpa [mem_closedBall_zero_iff] using hR hz₀)
  by_contra hne
  have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hne
  let t : ℝ := (R + ‖z₀‖ + 1) / ‖ζ‖
  have ht_nn : 0 ≤ t := div_nonneg (by linarith [norm_nonneg z₀]) hpos.le
  have hmem : z₀ + t • ζ ∈ conicPrimitiveSet H h Kcone := by
    rw [mem_conicPrimitiveSet_iff, map_add, map_smul, add_sub_right_comm]
    exact Kcone.add_mem hz₀ (Kcone.smul_mem hrec ht_nn)
  have hbd : ‖z₀ + t • ζ‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
  have hnorm_t : ‖t • ζ‖ = R + ‖z₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_nn, div_mul_cancel₀ _ hpos.ne']
  have hrev : ‖t • ζ‖ - ‖z₀‖ ≤ ‖z₀ + t • ζ‖ := by
    have := norm_sub_le (z₀ + t • ζ) z₀
    rw [add_sub_cancel_left] at this; linarith [norm_nonneg z₀]
  linarith

/-- Pointwise equivalence between `ConvexPredSampleFeasible` and `PredReformFeasible` via
`ζ = α • z` whenever `0 < α`. -/
theorem convexPredSampleFeasible_iff_predReform_of_pos {n l : ℕ}
    {H : Matrix (Fin l) (Fin n) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c x : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    {b γ : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin l)} :
    (∃ ζ : EuclideanSpace ℝ (Fin n), ConvexPredSampleFeasible H h Kcone c x α b γ ζ lam) ↔
      ∃ z : EuclideanSpace ℝ (Fin n),
        PredReformFeasible H h Kcone c x (α • (1 : Matrix (Fin n) (Fin n) ℝ)) b γ z lam := by
  have hT : (α • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  constructor
  · rintro ⟨ζ, _, heq, hK, hlam, hstat, hineq⟩
    refine ⟨α⁻¹ • ζ, ?_, hlam, ?_, ?_, hineq⟩
    · rw [mem_conicPrimitiveSet_iff, map_smul]
      have hscaled : α⁻¹ • (matMulCLM H ζ - α • h) ∈ (Kcone : Set (EuclideanSpace ℝ (Fin l))) :=
        Kcone.smul_mem hK (inv_pos.mpr hα).le
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at hscaled
    · rw [heq, matMulCLM_smul_one, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    · rwa [hT, matMulCLM_smul_one]
  · rintro ⟨z, hz, hlam, heq, hstat, hineq⟩
    refine ⟨α • z, hα.le, ?_, ?_, hlam, ?_, hineq⟩
    · rw [heq, matMulCLM_smul_one]
    · rw [map_smul, ← smul_sub]
      exact Kcone.smul_mem (mem_conicPrimitiveSet_iff.mp hz) hα.le
    · rwa [hT, matMulCLM_smul_one] at hstat

private lemma convexPredSampleFeasible_iff_zero_of_compact {n l : ℕ}
    {H : Matrix (Fin l) (Fin n) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    (hZ : (conicPrimitiveSet H h Kcone).Nonempty)
    (hcomp : IsCompact (conicPrimitiveSet H h Kcone))
    {c x b γ : EuclideanSpace ℝ (Fin n)} :
    (∃ ζ lam, ConvexPredSampleFeasible H h Kcone c x 0 b γ ζ lam) ↔
      (conicConstraint (0 : Matrix (Fin n) (Fin n) ℝ) b
          (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0 ∧
        linearSubopt c (0 : Matrix (Fin n) (Fin n) ℝ) b
          (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0) := by
  have himg : (fun z ↦ matMulCLM (0 : Matrix (Fin n) (Fin n) ℝ) z + b) ''
      conicPrimitiveSet H h Kcone = {b} := by
    ext y; simp only [matMulCLM_zero, zero_apply, zero_add, Set.mem_image,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨z₀, hz₀⟩ := hZ; ⟨z₀, hz₀, h.symm⟩⟩
  have hc_iff : conicConstraint (0 : Matrix (Fin n) (Fin n) ℝ) b (conicPrimitiveSet H h Kcone)
      (x + γ) ≤ 0 ↔ x + γ = b := by
    rw [conicConstraint_def, himg, Metric.infDist_singleton, dist_le_zero]
  have hs_iff (hxb : x + γ = b) : linearSubopt c (0 : Matrix (Fin n) (Fin n) ℝ) b
      (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0 := by
    change linearSubopt c (0 : Matrix (Fin n) (Fin n) ℝ) b
      (conicPrimitiveSet H h Kcone) (x + γ) ≤ ((0 : ℝ) : EReal)
    rw [linearSubopt_le_iff_of_isClosed hZ (by rw [himg]; exact isClosed_singleton)]
    intro z _; rw [hxb, matMulCLM_zero, zero_apply, zero_add, sub_zero]
  constructor
  · rintro ⟨ζ, lam, _, heq, hK, _, _, _⟩
    rw [zero_smul, sub_zero] at hK
    have hζ0 : ζ = 0 := recession_eq_zero_of_isCompact hZ hcomp hK
    have hxb : x + γ = b := by rwa [hζ0, zero_add] at heq
    exact ⟨hc_iff.mpr hxb, hs_iff hxb⟩
  · rintro ⟨hc, _⟩
    have hxb : x + γ = b := hc_iff.mp hc
    refine ⟨0, 0, le_rfl, by rw [hxb, zero_add], ?_, ?_, ?_, ?_⟩
    · simp only [map_zero, zero_smul, sub_self]; exact Kcone.zero_mem
    · intro y _; simp
    · simp
    · simp [hxb]

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma avg_sInf_norm_eq_of_pointwise {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hN : 0 < N) (P : Fin N → E → Prop) :
    ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
        sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) =
      sInf {v : EReal | ∃ g : Fin N → E, (∀ i, P i (g i)) ∧
        v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖g i‖ : EReal)} := by
  let W : Set EReal := {v : EReal | ∃ g : Fin N → E, (∀ i, P i (g i)) ∧
    v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖g i‖ : EReal)}
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have h_le : ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
      sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) ≤ sInf W := by
    by_cases hW : W.Nonempty
    · refine le_sInf fun _ ⟨g, hg, hv⟩ ↦ ?_
      have hsum_le : ∑ i : Fin N, sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) ≤
          ∑ i : Fin N, (‖g i‖ : EReal) :=
        Finset.sum_le_sum fun i _ ↦ sInf_le ⟨g i, hg i, rfl⟩
      exact (mul_le_mul_of_nonneg_left hsum_le (EReal.coe_nonneg.mpr hinv_pos.le)).trans_eq hv.symm
    · rw [Set.not_nonempty_iff_eq_empty] at hW; rw [hW, sInf_empty]; exact le_top
  refine le_antisymm h_le ?_
  by_cases hW : W.Nonempty
  · obtain ⟨_, g, hg, _⟩ := hW
    have hS_nn : ∀ i, 0 ≤ sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) := fun i ↦
      le_sInf fun _ ⟨g', _, hv'⟩ ↦ hv' ▸ EReal.coe_nonneg.mpr (norm_nonneg g')
    have hS_lt : ∀ i, sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) < ⊤ := fun i ↦ by
      have hmem : (‖g i‖ : EReal) ∈ (fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'} :=
        ⟨g i, hg i, rfl⟩
      exact (sInf_le hmem).trans_lt (EReal.coe_lt_top _)
    have hS_ne_bot : ∀ i, sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) ≠ ⊥ := fun i hb ↦
      by have := hS_nn i; rw [hb] at this; exact absurd this (by decide)
    let r : Fin N → ℝ := fun i ↦
      (sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'})).toReal
    have hr_eq : ∀ i, sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) = (r i : EReal) :=
      fun i ↦ (EReal.coe_toReal (hS_lt i).ne (hS_ne_bot i)).symm
    have hsum_real : ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
        sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) =
        (((N : ℝ)⁻¹ * ∑ i : Fin N, r i : ℝ) : EReal) := by
      simp_rw [hr_eq]; rw [coe_sum_ereal]; rfl
    have hW_nn : 0 ≤ sInf W := le_sInf fun _ ⟨g', _, hw⟩ ↦ hw ▸
      EReal.mul_nonneg (EReal.coe_nonneg.mpr hinv_pos.le)
        (Finset.sum_nonneg fun i _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
    have hW_ne_bot : sInf W ≠ ⊥ := fun hb ↦ by rw [hb] at hW_nn; exact absurd hW_nn (by decide)
    have hW_lt : sInf W < ⊤ := (sInf_le (⟨g, hg, rfl⟩ : _ ∈ W)).trans_lt
      (by rw [coe_sum_ereal]; exact EReal.coe_lt_top _)
    let w₀ : ℝ := (sInf W).toReal
    have hw₀ : sInf W = (w₀ : EReal) := (EReal.coe_toReal hW_lt.ne hW_ne_bot).symm
    rw [hsum_real, hw₀, EReal.coe_le_coe_iff]
    by_contra hlt; push Not at hlt
    let ε : ℝ := (w₀ - (N : ℝ)⁻¹ * ∑ i : Fin N, r i) / 2
    have hε : 0 < ε := div_pos (by linarith) two_pos
    have hchoice : ∀ i : Fin N, ∃ g' : E, P i g' ∧ ‖g'‖ < r i + ε := fun i ↦ by
      have hlt_s := sInf_lt_iff.mp
        (by rw [hr_eq, EReal.coe_lt_coe_iff]; linarith :
          sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) < ((r i + ε : ℝ) : EReal))
      rcases hlt_s with ⟨_, ⟨g', hg', rfl⟩, hg_lt⟩
      exact ⟨g', hg', EReal.coe_lt_coe_iff.mp hg_lt⟩
    choose g' hg'P hg'_lt using hchoice
    have hmem : (((N : ℝ)⁻¹ * ∑ i : Fin N, ‖g' i‖ : ℝ) : EReal) ∈ W :=
      ⟨g', hg'P, by rw [coe_sum_ereal]; rfl⟩
    have hle_w := EReal.coe_le_coe_iff.mp (hw₀ ▸ sInf_le hmem)
    have hsum_bd : ∑ i : Fin N, ‖g' i‖ < (∑ i : Fin N, r i) + (N : ℝ) * ε := by
      have h := Finset.sum_lt_sum (fun i _ ↦ (hg'_lt i).le) ⟨⟨0, hN⟩, Finset.mem_univ _, hg'_lt _⟩
      simpa [Finset.sum_add_distrib, Finset.sum_const] using h
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmul_bd : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g' i‖ < (N : ℝ)⁻¹ * ∑ i : Fin N, r i + ε := by
      calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g' i‖
          < (N : ℝ)⁻¹ * ((∑ i : Fin N, r i) + (N : ℝ) * ε) :=
            mul_lt_mul_of_pos_left hsum_bd hinv_pos
        _ = (N : ℝ)⁻¹ * ∑ i : Fin N, r i + ε := by field_simp
    dsimp [ε] at hmul_bd
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hW
    have hzero : ∃ i : Fin N, {g : E | P i g} = ∅ := by
      by_contra hne; push Not at hne
      choose g hg using hne
      have hne_W : W.Nonempty := ⟨_, g, hg, rfl⟩
      rw [hW] at hne_W; exact hne_W.ne_empty rfl
    obtain ⟨i₀, hi₀⟩ := hzero
    have hsum_top : ∑ i : Fin N, sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₀_top : sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i₀ g}) = ⊤ := by
        rw [hi₀, Set.image_empty, sInf_empty]
      have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
          sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) :=
        Finset.sum_nonneg fun i _ ↦ le_sInf fun _ ⟨g', _, hv'⟩ ↦
          hv' ▸ EReal.coe_nonneg.mpr (norm_nonneg g')
      have hrest_ne_bot : ∑ i ∈ Finset.univ.erase i₀,
          sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) ≠ ⊥ := fun hb ↦ by
        rw [hb] at hrest_nn; exact absurd hrest_nn (by decide)
      rw [hi₀_top, EReal.top_add_of_ne_bot hrest_ne_bot]
    have hmul_top : ((N : ℝ)⁻¹ : EReal) * ⊤ = ⊤ := EReal.coe_mul_top_of_pos hinv_pos
    change sInf W ≤ ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
      sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g})
    rw [hsum_top, hmul_top]; exact le_top

private lemma scalarErm_eq_convexPred_of_pointwise {n l K N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin l) (Fin n) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (hpt : ∀ (α : ℝ), 0 ≤ α → ∀ (b cc x γ : EuclideanSpace ℝ (Fin n)),
      (conicConstraint (α • (1 : Matrix (Fin n) (Fin n) ℝ)) b
          (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0 ∧
        linearSubopt cc (α • (1 : Matrix (Fin n) (Fin n) ℝ)) b
          (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0) ↔
      ∃ ζ lam, ConvexPredSampleFeasible H h Kcone cc x α b γ ζ lam) :
    convexPredOptVal H h Kcone c xData sData =
      scalarErmPredOptVal c (conicPrimitiveSet H h Kcone) xData sData := by
  have hloss (α : ℝ) (hα : 0 ≤ α) (b0 : EuclideanSpace ℝ (Fin n))
      (b1 : Fin K → EuclideanSpace ℝ (Fin n)) :
      ermPredLoss (α • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 b0 b1
          (fun s ↦ c s) (conicPrimitiveSet H h Kcone) xData sData =
        sInf {v : EReal | ∃ (γ ζ : Fin N → EuclideanSpace ℝ (Fin n))
          (lam : Fin N → EuclideanSpace ℝ (Fin l)),
          (∀ i, ConvexPredSampleFeasible H h Kcone (c (sData i)) (xData i) α
            (affineVecParam b0 b1 (sData i)) (γ i) (ζ i) (lam i)) ∧
          v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal)} := by
    let P : Fin N → EuclideanSpace ℝ (Fin n) → Prop := fun i γ ↦
      conicConstraint (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (affineVecParam b0 b1 (sData i))
        (conicPrimitiveSet H h Kcone) (xData i + γ) ≤ 0 ∧
      linearSubopt (c (sData i)) (α • (1 : Matrix (Fin n) (Fin n) ℝ))
        (affineVecParam b0 b1 (sData i)) (conicPrimitiveSet H h Kcone) (xData i + γ) ≤ 0
    have hloss_eq : ermPredLoss (α • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 b0 b1
          (fun s ↦ c s) (conicPrimitiveSet H h Kcone) xData sData =
        ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
          sInf ((fun γ : EuclideanSpace ℝ (Fin n) ↦ (‖γ‖ : EReal)) '' {γ | P i γ}) := by
      simp only [ermPredLoss_def, affineMatrixParam_zero, conicPredLoss_def]; rfl
    rw [hloss_eq, avg_sInf_norm_eq_of_pointwise hN P]
    congr 1; ext v; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hP, hv⟩
      have hzl : ∀ i, ∃ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l),
          ConvexPredSampleFeasible H h Kcone (c (sData i)) (xData i) α
            (affineVecParam b0 b1 (sData i)) (γ i) p.1 p.2 := fun i ↦
        let ⟨ζ', lam', h'⟩ := (hpt α hα _ _ _ _).mp (hP i); ⟨(ζ', lam'), h'⟩
      choose zl hzl using hzl
      exact ⟨γ, fun i ↦ (zl i).1, fun i ↦ (zl i).2, hzl, hv⟩
    · rintro ⟨γ, ζ, lam, hfeas, hv⟩
      exact ⟨γ, fun i ↦ (hpt α hα _ _ _ _).mpr ⟨ζ i, lam i, hfeas i⟩, hv⟩
  rw [convexPredOptVal, scalarErmPredOptVal]
  refine le_antisymm
    (le_sInf fun v ⟨α, b0, b1, hα, hv⟩ ↦ by
      rw [hv, hloss α hα b0 b1]
      exact le_sInf fun w ⟨γ, ζ, lam, hfeas, hw⟩ ↦ sInf_le ⟨α, b0, b1, γ, ζ, lam, ⟨hα, hfeas⟩, hw⟩)
    (le_sInf fun v ⟨α, b0, b1, γ, ζ, lam, ⟨hα, hfeas⟩, hv⟩ ↦ ?_)
  have hmem : ermPredLoss (α • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 b0 b1 c
      (conicPrimitiveSet H h Kcone) xData sData ∈
      {v : EReal | ∃ (α' : ℝ) (b0' : EuclideanSpace ℝ (Fin n))
        (b1' : Fin K → EuclideanSpace ℝ (Fin n)), 0 ≤ α' ∧
        v = ermPredLoss (α' • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 b0' b1' c
          (conicPrimitiveSet H h Kcone) xData sData} := ⟨α, b0, b1, hα, rfl⟩
  exact (sInf_le hmem).trans (hv ▸ (hloss α hα b0 b1).trans_le (sInf_le ⟨γ, ζ, lam, hfeas, rfl⟩))

/-- Exact equivalence between `convexPredOptVal` and `scalarErmPredOptVal` when the polyhedral
primitive set `Z` is nonempty and compact. -/
theorem convexPredOptVal_eq_scalarErmPredOptVal_polyhedral_compact {n l K N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin l) (Fin n) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    (hZ : (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))).Nonempty)
    (hcomp : IsCompact (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    convexPredOptVal H h (ProperCone.nonnegOrthant (Fin l)) c xData sData =
      scalarErmPredOptVal c (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l)))
        xData sData := by
  refine scalarErm_eq_convexPred_of_pointwise hN c xData sData fun α hα b cc x γ ↦ ?_
  rcases hα.eq_or_lt with rfl | hpos
  · rw [zero_smul]; exact (convexPredSampleFeasible_iff_zero_of_compact hZ hcomp).symm
  · rw [conicConstraint_le_zero_iff_polyhedral hZ, predSubopt_reform_polyhedral hZ]
    constructor
    · rintro ⟨⟨z, hz, hxz⟩, ⟨lam, hlam, hsub, heq⟩⟩
      obtain ⟨ζ, hζ⟩ := (convexPredSampleFeasible_iff_predReform_of_pos hpos).mpr
        ⟨z, hz, hlam, hxz, heq, hsub⟩
      exact ⟨ζ, lam, hζ⟩
    · rintro ⟨ζ, lam, hζ⟩
      obtain ⟨z, hz, hlam, hxz, heq, hsub⟩ :=
        (convexPredSampleFeasible_iff_predReform_of_pos hpos).mp ⟨ζ, hζ⟩
      exact ⟨⟨z, hz, hxz⟩, ⟨lam, hlam, hsub, heq⟩⟩

/-- Exact equivalence between `convexPredOptVal` and `scalarErmPredOptVal` over a general proper
cone under compactness and primal Slater regularity. -/
theorem convexPredOptVal_eq_scalarErmPredOptVal_conic_compact {n l K N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin l) (Fin n) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    (hSlater : ∃ z₀ : EuclideanSpace ℝ (Fin n),
      matMulCLM H z₀ - h ∈ interior (Kcone : Set (EuclideanSpace ℝ (Fin l))))
    (hcomp : IsCompact (conicPrimitiveSet H h Kcone))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    convexPredOptVal H h Kcone c xData sData =
      scalarErmPredOptVal c (conicPrimitiveSet H h Kcone) xData sData := by
  obtain ⟨z₀, hz₀⟩ := hSlater
  have hZ : (conicPrimitiveSet H h Kcone).Nonempty :=
    ⟨z₀, mem_conicPrimitiveSet_iff.mpr (interior_subset hz₀)⟩
  refine scalarErm_eq_convexPred_of_pointwise hN c xData sData fun α hα b cc x γ ↦ ?_
  rcases hα.eq_or_lt with rfl | hpos
  · rw [zero_smul]; exact (convexPredSampleFeasible_iff_zero_of_compact hZ hcomp).symm
  · rw [conicConstraint_le_zero_iff hZ hcomp, predSubopt_reform_conic ⟨z₀, hz₀⟩ hcomp]
    constructor
    · rintro ⟨⟨z, hz, hxz⟩, ⟨lam, hlam, hsub, heq⟩⟩
      obtain ⟨ζ, hζ⟩ := (convexPredSampleFeasible_iff_predReform_of_pos hpos).mpr
        ⟨z, hz, hlam, hxz, heq, hsub⟩
      exact ⟨ζ, lam, hζ⟩
    · rintro ⟨ζ, lam, hζ⟩
      obtain ⟨z, hz, hlam, hxz, heq, hsub⟩ :=
        (convexPredSampleFeasible_iff_predReform_of_pos hpos).mp ⟨ζ, hζ⟩
      exact ⟨⟨z, hz, hxz⟩, ⟨lam, hlam, hsub, heq⟩⟩

/-- Unconditional exact equivalence between `convexPredOptVal` and `scalarErmPredOptVal` on the
second-order-cone Euclidean unit-ball primitive set `{z ∈ ℝ^n | ‖z‖₂ ≤ 1}`. -/
theorem convexPredOptVal_eq_scalarErmPredOptVal_socUnitBall {n K N : ℕ} (hN : 0 < N)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    convexPredOptVal (socUnitBallH n) (socUnitBallh n) (finSecondOrderCone n) c xData sData =
      scalarErmPredOptVal c
        (conicPrimitiveSet (socUnitBallH n) (socUnitBallh n) (finSecondOrderCone n))
        xData sData :=
  convexPredOptVal_eq_scalarErmPredOptVal_conic_compact hN (exists_slater_socUnitBall n)
    (isCompact_conicPrimitiveSet_socUnitBall n) c xData sData

/-- Intended-domain zero-loss attainment on the compact `\ell_1`-diamond primitive set
`{z ∈ ℝ² | ‖z‖₁ ≤ 1}`: for noiseless optimal solutions generated at scaling `α > 0` and center
`e = (1, 1)` under cost signals `(1, 0)`, `(2, 0)`, and `(-1, 0)`, both `convexPredOptVal` and
`scalarErmPredOptVal` equal `0`, attained at the true positive scale `α > 0` while provably
infeasible at `α = 0` with zero slack. -/
theorem convexPredOptVal_zero_of_exact_scaled_data {α : ℝ} (hα : 0 < α) :
    let H : Matrix (Fin 4) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1; -1, -1]
    let h : EuclideanSpace ℝ (Fin 4) := !₂[-1, -1, -1, -1]
    let Kcone := ProperCone.nonnegOrthant (Fin 4)
    let e : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let sData : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[2, 0], !₂[-1, 0]]
    let xData : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[1 - α, 1], !₂[1 - α, 1], !₂[1 + α, 1]]
    (conicPrimitiveSet H h Kcone).Nonempty ∧
    IsCompact (conicPrimitiveSet H h Kcone) ∧
    (∃ ζ lam, ConvexPredFeasible H h Kcone id xData sData α e 0 0 ζ lam) ∧
    (¬ ∃ b0 b1 ζ lam, ConvexPredFeasible H h Kcone id xData sData 0 b0 b1 0 ζ lam) ∧
    convexPredOptVal H h Kcone id xData sData = 0 ∧
    scalarErmPredOptVal id (conicPrimitiveSet H h Kcone) xData sData = 0 := by
  intro H h Kcone e sData xData
  have hZ : (conicPrimitiveSet H h Kcone).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_conicPrimitiveSet_iff, ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> norm_num [H, h]
  have hcomp : IsCompact (conicPrimitiveSet H h Kcone) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
      (isClosed_conicPrimitiveSet H h Kcone) fun z hz ↦ ?_
    rw [mem_conicPrimitiveSet_iff, ProperCone.mem_nonnegOrthant_iff] at hz
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
    simp only [WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply, Fin.sum_univ_two, H, h,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
    simp only [Matrix.cons_val] at h0 h1 h2 h3
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ j : Fin 2, ‖z.ofLp j‖ ^ 2)
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by
          rw [Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let ζ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-α, 0], !₂[-α, 0], !₂[α, 0]]
  let lam : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
    ![!₂[α / 2, α / 2, 0, 0], !₂[α, α, 0, 0], !₂[0, 0, α / 2, α / 2]]
  have hfeas : ConvexPredFeasible H h Kcone id xData sData α e 0 0 ζ lam := by
    refine ⟨hα.le, fun i ↦ ⟨hα.le, ?_, ?_, ?_, ?_, ?_⟩⟩
    · fin_cases i <;> ext j <;> fin_cases j <;> simp [xData, ζ, e, affineVecParam_ofLp_apply] <;>
        ring
    · change matMulCLM H (ζ i) - α • h ∈ ProperCone.nonnegOrthant (Fin 4)
      rw [ProperCone.mem_nonnegOrthant_iff]
      intro j; fin_cases i <;> fin_cases j <;> simp [H, h, ζ] <;> linarith
    · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 4)).innerDual_eq,
        ProperCone.mem_nonnegOrthant_iff]
      intro j; fin_cases i <;> fin_cases j <;> simp [lam] <;> linarith
    · fin_cases i <;> ext j <;> fin_cases j <;>
        simp [H, lam, sData] <;> ring
    · fin_cases i <;> simp [sData, xData, e, lam, h, affineVecParam_def, inner_eq_dotProduct,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]; linarith
  have hno_zero : ¬ ∃ b0 b1 ζ' lam',
      ConvexPredFeasible H h Kcone id xData sData 0 b0 b1 0 ζ' lam' := by
    rintro ⟨b0, b1, ζ', lam', _, hs⟩
    have hζ0 : ∀ i : Fin 3, ζ' i = 0 := fun i ↦ by
      have hK := (hs i).2.2.1
      rw [zero_smul, sub_zero] at hK
      exact recession_eq_zero_of_isCompact hZ hcomp hK
    have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (hs 0).2.1
    have heq1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (hs 1).2.1
    have heq2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (hs 2).2.1
    simp only [hζ0, zero_add, Pi.zero_apply, add_zero, xData, sData, affineVecParam_ofLp_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at heq0 heq1 heq2
    simp only [Matrix.cons_val] at heq0 heq1 heq2
    linarith
  have hconv0 : convexPredOptVal H h Kcone id xData sData = 0 := by
    refine le_antisymm ?_ (le_sInf ?_)
    · exact sInf_le ⟨α, e, 0, 0, ζ, lam, hfeas, by simp⟩
    · rintro _ ⟨_, _, _, γ, _, _, _, rfl⟩
      exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (by norm_num))
        (Finset.sum_nonneg fun _ _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
  have hscal0 : scalarErmPredOptVal id (conicPrimitiveSet H h Kcone) xData sData = 0 := by
    rw [← convexPredOptVal_eq_scalarErmPredOptVal_polyhedral_compact (by decide) hZ hcomp, hconv0]
  exact ⟨hZ, hcomp, ⟨ζ, lam, hfeas⟩, hno_zero, hconv0, hscal0⟩

/-- Unbounded primitive-set counterexample for the scalar-scaling convex predictability program:
on `n = 1, l = 1, K = 0, N = 2` with `Z = {z ∈ ℝ | 1 ≤ z}` (a nonempty polyhedral set satisfying
Slater's condition), `c(s) = -1`, and `xData = ![0, 10]`, `convexPredOptVal` equals `0` at `α = 0`
via nonzero recession vectors `ζ_1 = 0, ζ_2 = 10`, whereas `scalarErmPredOptVal` equals `5`. -/
theorem erratum_convex_predictability_unbounded_disproof :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let h : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let Kcone := ProperCone.nonnegOrthant (Fin 1)
    let c : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[-1]
    let xData : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[10]]
    let sData : Fin 2 → EuclideanSpace ℝ (Fin 0) := 0
    convexPredOptVal H h Kcone c xData sData = 0 ∧
      scalarErmPredOptVal c (conicPrimitiveSet H h Kcone) xData sData = (5 : EReal) := by
  intro H h Kcone c xData sData
  have hconv_nn : ∀ v ∈ {v : EReal | ∃ (α : ℝ) (b0 : EuclideanSpace ℝ (Fin 1))
      (b1 : Fin 0 → EuclideanSpace ℝ (Fin 1)) (γ ζ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (lam : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      ConvexPredFeasible H h Kcone c xData sData α b0 b1 γ ζ lam ∧
      v = ((2 : ℝ)⁻¹ : EReal) * ∑ i : Fin 2, (‖γ i‖ : EReal)}, (0 : EReal) ≤ v := by
    rintro _ ⟨_, _, _, γ, _, _, _, rfl⟩
    exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (by norm_num))
      (Finset.sum_nonneg fun i _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
  have hconv0 : convexPredOptVal H h Kcone c xData sData = 0 := by
    refine le_antisymm ?_ (le_sInf hconv_nn)
    let ζ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[10]]
    have hfeas : ConvexPredFeasible H h Kcone c xData sData 0 0 0 0 ζ 0 := by
      refine ⟨le_rfl, fun i ↦ ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
      · fin_cases i <;> ext j <;> simp [xData, ζ, affineVecParam_ofLp_apply]
      · simp only [Kcone]
        intro j; fin_cases i <;> fin_cases j <;> simp [H, ζ]
      · intro y _; simp
      · simp
      · fin_cases i <;> simp [c, xData, affineVecParam_def, inner_eq_dotProduct]
    have hmem : (0 : EReal) ∈ {v : EReal | ∃ (α : ℝ) (b0 : EuclideanSpace ℝ (Fin 1))
        (b1 : Fin 0 → EuclideanSpace ℝ (Fin 1)) (γ ζ : Fin 2 → EuclideanSpace ℝ (Fin 1))
        (lam : Fin 2 → EuclideanSpace ℝ (Fin 1)),
        ConvexPredFeasible H h Kcone c xData sData α b0 b1 γ ζ lam ∧
        v = ((2 : ℝ)⁻¹ : EReal) * ∑ i : Fin 2, (‖γ i‖ : EReal)} :=
      ⟨0, 0, 0, 0, ζ, 0, hfeas, by simp⟩
    exact sInf_le hmem
  have hZ_eq : conicPrimitiveSet H h Kcone = {z : EuclideanSpace ℝ (Fin 1) | 1 ≤ z.ofLp 0} := by
    ext z
    simp only [mem_conicPrimitiveSet_iff, Kcone, ProperCone.mem_nonnegOrthant_iff,
      Fin.forall_fin_one, WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply, Fin.sum_univ_one]
    simp [H, h, sub_nonneg]
  have hZ_ne : (conicPrimitiveSet H h Kcone).Nonempty := ⟨!₂[1], by rw [hZ_eq]; simp⟩
  have hpos_top {α : ℝ} (hα : 0 < α) (b : EuclideanSpace ℝ (Fin 1))
      (x : EuclideanSpace ℝ (Fin 1)) :
      linearSubopt (!₂[-1] : EuclideanSpace ℝ (Fin 1)) (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b
        (conicPrimitiveSet H h Kcone) x = ⊤ := by
    have hsInf_bot :
        sInf ((fun y : EuclideanSpace ℝ (Fin 1) ↦
          (inner ℝ (!₂[-1] : EuclideanSpace ℝ (Fin 1)) y : EReal)) ''
          {y | conicConstraint (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b
            (conicPrimitiveSet H h Kcone) y ≤ 0}) = ⊥ := by
      rw [sInf_eq_bot]; intro M hM
      cases M with
      | bot => exact absurd hM (lt_irrefl _)
      | top =>
        refine ⟨(inner ℝ (!₂[-1] : EuclideanSpace ℝ (Fin 1))
            (α • (!₂[1] : EuclideanSpace ℝ (Fin 1)) + b) : EReal),
          ⟨α • (!₂[1] : EuclideanSpace ℝ (Fin 1)) + b, ?_, rfl⟩, EReal.coe_lt_top _⟩
        have hmem : α • (!₂[1] : EuclideanSpace ℝ (Fin 1)) + b ∈
            (fun z ↦ matMulCLM (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z + b) ''
              conicPrimitiveSet H h Kcone :=
          ⟨!₂[1], by rw [hZ_eq]; change (1 : ℝ) ≤ 1; exact le_rfl,
            congrArg (· + b) (matMulCLM_smul_one α (!₂[1]))⟩
        change conicConstraint (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b
          (conicPrimitiveSet H h Kcone) (α • (!₂[1] : EuclideanSpace ℝ (Fin 1)) + b) ≤ 0
        rw [conicConstraint_def]; exact le_of_eq (Metric.infDist_zero_of_mem hmem)
      | coe r =>
        let t : ℝ := max 1 ((|r| + |b.ofLp 0| + 1) / α)
        let z : EuclideanSpace ℝ (Fin 1) := !₂[t]
        have hz : z ∈ conicPrimitiveSet H h Kcone := by
          rw [hZ_eq]; change (1 : ℝ) ≤ t; exact le_max_left _ _
        let y : EuclideanSpace ℝ (Fin 1) := matMulCLM (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z + b
        have hy_c : conicConstraint (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b
            (conicPrimitiveSet H h Kcone) y ≤ 0 := by
          rw [conicConstraint_def]; exact le_of_eq (Metric.infDist_zero_of_mem ⟨z, hz, rfl⟩)
        have hy_val : y.ofLp 0 = α * t + b.ofLp 0 := by
          have hz' : ((matMulCLM (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z).ofLp 0) = α * t := by
            rw [matMulCLM_smul_one]; simp [z]
          change (matMulCLM (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z).ofLp 0 + b.ofLp 0 =
            α * t + b.ofLp 0
          rw [hz']
        have hval : inner ℝ (!₂[-1] : EuclideanSpace ℝ (Fin 1)) y = -(α * t + b.ofLp 0) := by
          rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_one, hy_val]
          simp
        have ht_ge : (|r| + |b.ofLp 0| + 1) / α ≤ t := le_max_right _ _
        have hmul_ge : |r| + |b.ofLp 0| + 1 ≤ α * t := (div_le_iff₀' hα).mp ht_ge
        refine ⟨(inner ℝ (!₂[-1] : EuclideanSpace ℝ (Fin 1)) y : EReal), ⟨y, hy_c, rfl⟩, ?_⟩
        rw [EReal.coe_lt_coe_iff, hval]
        linarith [neg_le_abs r, le_abs_self r, neg_le_abs (b.ofLp 0), le_abs_self (b.ofLp 0)]
    rw [linearSubopt_def, hsInf_bot, EReal.coe_sub_bot]
  have herm_pos {α : ℝ} (hα : 0 < α) (b0 : EuclideanSpace ℝ (Fin 1))
      (b1 : Fin 0 → EuclideanSpace ℝ (Fin 1)) :
      ermPredLoss (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 b0 b1 c
        (conicPrimitiveSet H h Kcone) xData sData = ⊤ := by
    have hset : ∀ i γ, ¬ (conicConstraint (α • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (affineVecParam b0 b1 (sData i)) (conicPrimitiveSet H h Kcone) (xData i + γ) ≤ 0 ∧
        linearSubopt (c (sData i)) (α • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (affineVecParam b0 b1 (sData i)) (conicPrimitiveSet H h Kcone) (xData i + γ) ≤ 0) := by
      intro i γ ⟨_, hle⟩
      have htop : linearSubopt (c (sData i)) (α • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (affineVecParam b0 b1 (sData i)) (conicPrimitiveSet H h Kcone) (xData i + γ) = ⊤ := by
        simpa only [c, affineMatrixParam_zero] using hpos_top hα (affineVecParam b0 b1 (sData i))
          (xData i + γ)
      rw [htop] at hle; exact absurd hle (by decide)
    have hpred0 : conicPredLoss
        (affineMatrixParam (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (sData 0))
        (affineVecParam b0 b1 (sData 0)) (c (sData 0)) (conicPrimitiveSet H h Kcone) (xData 0) =
        ⊤ := by
      rw [conicPredLoss_def]
      have hemp : {γ : EuclideanSpace ℝ (Fin 1) | conicConstraint
          (affineMatrixParam (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (sData 0))
          (affineVecParam b0 b1 (sData 0)) (conicPrimitiveSet H h Kcone) (xData 0 + γ) ≤ 0 ∧
          linearSubopt (c (sData 0))
            (affineMatrixParam (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (sData 0))
            (affineVecParam b0 b1 (sData 0)) (conicPrimitiveSet H h Kcone) (xData 0 + γ) ≤ 0} =
          ∅ := by
        ext γ
        simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, affineMatrixParam_zero]
        exact hset 0 γ
      rw [hemp, Set.image_empty, sInf_empty]
    have hpred1_nn : 0 ≤ conicPredLoss
        (affineMatrixParam (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (sData 1))
        (affineVecParam b0 b1 (sData 1)) (c (sData 1)) (conicPrimitiveSet H h Kcone) (xData 1) :=
      le_sInf fun _ ⟨γ, _, hv⟩ ↦ hv ▸ EReal.coe_nonneg.mpr (norm_nonneg γ)
    rw [ermPredLoss_def, Fin.sum_univ_two, hpred0]
    have hinv_pos : (0 : EReal) < (((2 : ℕ) : ℝ) : EReal)⁻¹ := by
      rw [← EReal.coe_inv]; exact EReal.coe_pos.mpr (by norm_num)
    cases h1 : conicPredLoss
        (affineMatrixParam (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (sData 1))
        (affineVecParam b0 b1 (sData 1)) (c (sData 1)) (conicPrimitiveSet H h Kcone) (xData 1) with
    | bot => rw [h1] at hpred1_nn; exact absurd hpred1_nn (by decide)
    | top =>
      have htop2 : (⊤ : EReal) + ⊤ = ⊤ := rfl
      rw [htop2]; exact EReal.mul_top_of_pos hinv_pos
    | coe _ => rw [EReal.top_add_coe]; exact EReal.mul_top_of_pos hinv_pos
  have herm_zero (b0 : EuclideanSpace ℝ (Fin 1)) (b1 : Fin 0 → EuclideanSpace ℝ (Fin 1)) :
      ermPredLoss (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 b0 b1 c
        (conicPrimitiveSet H h Kcone) xData sData =
        (((|b0.ofLp 0| + |b0.ofLp 0 - 10|) / 2 : ℝ) : EReal) := by
    have hpt (x : EuclideanSpace ℝ (Fin 1)) :
        conicPredLoss (0 : Matrix (Fin 1) (Fin 1) ℝ) b0 (!₂[-1] : EuclideanSpace ℝ (Fin 1))
          (conicPrimitiveSet H h Kcone) x = (‖b0 - x‖ : EReal) := by
      have himg : (fun z ↦ matMulCLM (0 : Matrix (Fin 1) (Fin 1) ℝ) z + b0) ''
          conicPrimitiveSet H h Kcone = {b0} := by
        ext y; simp only [matMulCLM_zero, zero_apply, zero_add, Set.mem_image,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨z₀, hz₀⟩ := hZ_ne; ⟨z₀, hz₀, h.symm⟩⟩
      have hfeas_set : {γ : EuclideanSpace ℝ (Fin 1) |
          conicConstraint (0 : Matrix (Fin 1) (Fin 1) ℝ) b0 (conicPrimitiveSet H h Kcone)
            (x + γ) ≤ 0 ∧
          linearSubopt (!₂[-1] : EuclideanSpace ℝ (Fin 1)) 0 b0
            (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0} = {b0 - x} := by
        ext γ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        have hc : conicConstraint (0 : Matrix (Fin 1) (Fin 1) ℝ) b0
            (conicPrimitiveSet H h Kcone) (x + γ) ≤ 0 ↔ x + γ = b0 := by
          rw [conicConstraint_def, himg, Metric.infDist_singleton, dist_le_zero]
        constructor
        · rintro ⟨h1, _⟩; rw [eq_sub_iff_add_eq']; exact hc.mp h1
        · rintro rfl; refine ⟨hc.mpr (by abel), ?_⟩
          change linearSubopt (!₂[-1] : EuclideanSpace ℝ (Fin 1)) 0 b0
            (conicPrimitiveSet H h Kcone) (x + (b0 - x)) ≤ ((0 : ℝ) : EReal)
          rw [linearSubopt_le_iff_of_isClosed hZ_ne (by rw [himg]; exact isClosed_singleton)]
          intro _ _; rw [show x + (b0 - x) = b0 by abel, matMulCLM_zero,
            zero_apply, zero_add, sub_zero]
      rw [conicPredLoss_def, hfeas_set, Set.image_singleton, sInf_singleton]
    have hb0 : affineVecParam b0 b1 (sData 0) = b0 := by ext i; simp [affineVecParam_ofLp_apply]
    have hb1 : affineVecParam b0 b1 (sData 1) = b0 := by ext i; simp [affineVecParam_ofLp_apply]
    simp only [ermPredLoss_def, Fin.sum_univ_two, affineMatrixParam_zero, hb0, hb1, c]
    rw [hpt (xData 0), hpt (xData 1)]
    have hn0 : ‖b0 - xData 0‖ = |b0.ofLp 0| := by
      rw [EuclideanSpace.norm_eq]; simp [xData, Real.sqrt_sq_eq_abs]
    have hn1 : ‖b0 - xData 1‖ = |b0.ofLp 0 - 10| := by
      rw [EuclideanSpace.norm_eq]; simp [xData, Real.sqrt_sq_eq_abs]
    rw [hn0, hn1, ← EReal.coe_add, ← EReal.coe_inv, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    norm_num; ring
  refine ⟨hconv0, le_antisymm ?_ (le_sInf fun v ⟨α, b0, b1, hα, hv⟩ ↦ ?_)⟩
  · have hmem : (5 : EReal) ∈ {v : EReal | ∃ (α : ℝ) (b0 : EuclideanSpace ℝ (Fin 1))
        (b1 : Fin 0 → EuclideanSpace ℝ (Fin 1)), 0 ≤ α ∧
        v = ermPredLoss (α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 b0 b1 c
          (conicPrimitiveSet H h Kcone) xData sData} :=
      ⟨(0 : ℝ), 0, 0, le_rfl, by rw [zero_smul, herm_zero]; norm_num; rfl⟩
    exact sInf_le hmem
  · rcases hα.eq_or_lt with rfl | hpos
    · rw [hv, zero_smul, herm_zero]
      change ((5 : ℝ) : EReal) ≤ _
      rw [EReal.coe_le_coe_iff]
      have htri := abs_add_le (b0.ofLp 0) (10 - b0.ofLp 0)
      rw [show b0.ofLp 0 + (10 - b0.ofLp 0) = 10 by ring, abs_of_pos (by norm_num),
        abs_sub_comm] at htri
      linarith
    · rw [hv, herm_pos hpos b0 b1]; exact le_top

end ConvexReformulation

end Papers.arxiv_2505_15025
