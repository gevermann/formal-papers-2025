module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05819.BiasBound
public import Papers.arxiv_2504_05819.VarianceBound

/-!
# Pointwise Error Decomposition and Bias Bounds (Section 3, eqs. (3.1)–(3.2), (3.7)–(3.11))

This module decomposes the estimation error $\hat{g}(x) - g(x)$ of the local polynomial
estimator into the three bias components $\mathcal{B}_1, \mathcal{B}_2, \mathcal{B}_3$ and the
stochastic noise term $\mathcal{V}$ (eqs. (3.1)–(3.2)), and derives the pointwise squared-error
upper bounds for $\mathcal{B}_1^2$, $\mathcal{B}_2^2$, and $\mathcal{B}_3^2$ in terms of the
regularized inverse Gram entry $\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0$.

## Main declarations

* `Papers.arxiv_2504_05819.biasRegTerm`, `biasDimTerm`, `biasSmoothTerm`, `varianceTerm`:
  the four error terms $\mathcal{B}_1, \mathcal{B}_2, \mathcal{B}_3, \mathcal{V}$ in eq. (3.2).
* `Papers.arxiv_2504_05819.localPolyEstimator_sub_eq_decomp`: the algebraic identity
  $\hat{g}(x) - g(x) = \mathcal{B}_1 + \mathcal{B}_2 + \mathcal{B}_3 + \mathcal{V}$ (eq. (3.1)).
* `Papers.arxiv_2504_05819.biasRegTerm_sq_le`: pointwise squared bound on $\mathcal{B}_1^2$.
* `Papers.arxiv_2504_05819.biasSmoothTerm_sq_le`: pointwise squared bound on $\mathcal{B}_3^2$.
* `Papers.arxiv_2504_05819.biasDimTerm_sq_le`: pointwise squared bound on $\mathcal{B}_2^2$.
* `Papers.arxiv_2504_05819.upperBoundRate`: the target convergence rate functional of
  Theorem 3.1.

## Source correspondence

* Section 3 (`main.tex`, lines 160–174, 246–277): error decomposition and pointwise bounds.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset Matrix MatrixOrder

namespace Papers.arxiv_2504_05819

section ErrorDecomp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Tikhonov regularization bias term
$\mathcal{B}_1 = -\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathcal{S}
\mathbf{G}^{(\beta)}$ (eq. (3.2)). -/
def biasRegTerm (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (β : ℕ) : ℝ :=
  -dotProduct (zeroIndexVec J K hK)
    ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
      (tikhonovMatrix J K *ᵥ truncTaylorCoeffVec g x φ J K β))

/-- Definitional unfolding of `biasRegTerm`. -/
theorem biasRegTerm_def (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (β : ℕ) :
    biasRegTerm g x φ J K hK δ X β =
      -dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
          (tikhonovMatrix J K *ᵥ truncTaylorCoeffVec g x φ J K β)) := by
  rfl

/-- Finite-dimensional projection bias term
$\mathcal{B}_2 = \mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1}
\sum_{j=1}^n \mathbf{1}_{\mathcal{N}}(X_j) \xi_{j;\bullet}
\mathcal{R}_D^{(\beta, J)}(x, X_j)$ (eq. (3.2)). -/
def biasDimTerm (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (β : ℕ) : ℝ :=
  dotProduct (zeroIndexVec J K hK)
    ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
      fun k : multiIndexSet J K ↦
        ∑ j : Fin n, (localBall x δ).indicator
          (fun _ ↦ monomialVal x φ J (X j) k.1 * dimApproxRemainder g φ J β x (X j)) (X j))

/-- Definitional unfolding of `biasDimTerm`. -/
theorem biasDimTerm_def (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (β : ℕ) :
    biasDimTerm g x φ J K hK δ X β =
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
          fun k : multiIndexSet J K ↦
            ∑ j : Fin n, (localBall x δ).indicator
              (fun _ ↦ monomialVal x φ J (X j) k.1 *
                dimApproxRemainder g φ J β x (X j)) (X j)) := by
  rfl

/-- Taylor remainder bias term
$\mathcal{B}_3 = \mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1}
\sum_{j=1}^n \mathbf{1}_{\mathcal{N}}(X_j) \xi_{j;\bullet}
\mathcal{R}_S^{(\beta)}(x, X_j)$ (eq. (3.2)). -/
def biasSmoothTerm (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (β : ℕ) : ℝ :=
  dotProduct (zeroIndexVec J K hK)
    ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
      fun k : multiIndexSet J K ↦
        ∑ j : Fin n, (localBall x δ).indicator
          (fun _ ↦ monomialVal x φ J (X j) k.1 * smoothRemainder g β x (X j)) (X j))

/-- Definitional unfolding of `biasSmoothTerm`. -/
theorem biasSmoothTerm_def (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (β : ℕ) :
    biasSmoothTerm g x φ J K hK δ X β =
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
          fun k : multiIndexSet J K ↦
            ∑ j : Fin n, (localBall x δ).indicator
              (fun _ ↦ monomialVal x φ J (X j) k.1 * smoothRemainder g β x (X j)) (X j)) := by
  rfl

/-- Stochastic error term
$\mathcal{V} = \mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1}
\sum_{j=1}^n \mathbf{1}_{\mathcal{N}}(X_j) \xi_{j;\bullet} \varepsilon_j$ (eq. (3.2)). -/
def varianceTerm (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (ε : Fin n → ℝ) : ℝ :=
  dotProduct (zeroIndexVec J K hK)
    ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
      fun k : multiIndexSet J K ↦
        ∑ j : Fin n, (localBall x δ).indicator
          (fun _ ↦ monomialVal x φ J (X j) k.1 * ε j) (X j))

/-- Definitional unfolding of `varianceTerm`. -/
theorem varianceTerm_def (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (ε : Fin n → ℝ) :
    varianceTerm x φ J K hK δ X ε =
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
          fun k : multiIndexSet J K ↦
            ∑ j : Fin n, (localBall x δ).indicator
              (fun _ ↦ monomialVal x φ J (X j) k.1 * ε j) (X j)) := by
  rfl

/-- Rate functional appearing in Theorem 3.1. -/
def upperBoundRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K β n : ℕ) (δ c₁ σ M_β : ℝ) (X₁ : Ω → H) : ℝ :=
  Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1)) *
    ((σ ^ 2 + ∑ d ∈ Finset.range β,
        (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) /
      ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) +
     δ ^ (2 * β) * M_β ^ 2 / ((β.factorial : ℝ) ^ 2) +
     ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ)

/-- Definitional unfolding of `upperBoundRate`. -/
theorem upperBoundRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K β n : ℕ) (δ c₁ σ M_β : ℝ) (X₁ : Ω → H) :
    upperBoundRate P g x φ J K β n δ c₁ σ M_β X₁ =
      Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1)) *
        ((σ ^ 2 + ∑ d ∈ Finset.range β,
            (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) /
          ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) +
         δ ^ (2 * β) * M_β ^ 2 / ((β.factorial : ℝ) ^ 2) +
         ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) := by
  rfl

/-- Exact error decomposition $\hat{g}(x) - g(x) = \mathcal{B}_1 + \mathcal{B}_2 +
\mathcal{B}_3 + \mathcal{V}$ under the regression model $Y_j = g(X_j) + \varepsilon_j$
(Section 3, eqs. (3.1)–(3.2)). -/
theorem localPolyEstimator_sub_eq_decomp (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {β n : ℕ} (hβ : 1 ≤ β) (hβK : β ≤ K)
    (δ : ℝ) (X : Fin n → H) (Y ε : Fin n → ℝ)
    (hmodel : ∀ j : Fin n, Y j = g (X j) + ε j) :
    localPolyEstimator x φ J K hK δ X Y - g x =
      biasRegTerm g x φ J K hK δ X β +
      biasDimTerm g x φ J K hK δ X β +
      biasSmoothTerm g x φ J K hK δ X β +
      varianceTerm x φ J K hK δ X ε := by
  set M := designMatrix x φ J K δ X
  set S := tikhonovMatrix J K
  set A := (M + S)⁻¹
  set e0 := zeroIndexVec J K hK
  set G := truncTaylorCoeffVec g x φ J K β
  set rD : multiIndexSet J K → ℝ := fun k ↦
    ∑ j : Fin n, (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X j) k.1 * dimApproxRemainder g φ J β x (X j)) (X j)
  set rS : multiIndexSet J K → ℝ := fun k ↦
    ∑ j : Fin n, (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X j) k.1 * smoothRemainder g β x (X j)) (X j)
  set rε : multiIndexSet J K → ℝ := fun k ↦
    ∑ j : Fin n, (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X j) k.1 * ε j) (X j)
  have hY_eq : responseVec x φ J K δ X Y = (M *ᵥ G) + rD + rS + rε := by
    ext k
    simp only [responseVec_def, M, designMatrix_def, Matrix.mulVec, dotProduct, rD, rS, rε,
      Pi.add_apply]
    have hsum_G : (∑ k' : multiIndexSet J K,
        (∑ j : Fin n, (localBall x δ).indicator
          (fun _ ↦ monomialVal x φ J (X j) k.1 * monomialVal x φ J (X j) k'.1) (X j)) *
        G k') =
        ∑ j : Fin n, (localBall x δ).indicator
          (fun _ ↦ monomialVal x φ J (X j) k.1 *
            (∑ k' : multiIndexSet J K, monomialVal x φ J (X j) k'.1 * G k')) (X j) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : X j ∈ localBall x δ
      · simp only [hj, indicator_of_mem, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ by ring
      · simp [hj]
    rw [hsum_G, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : X j ∈ localBall x δ
    · simp only [hj, indicator_of_mem, hmodel j]
      have hg := apply_eq_sum_truncTaylorCoeffVec_add_remainders
        (g := g) (x := x) (J := J) φ hβK (X j)
      dsimp only [G]
      rw [hg]
      ring
    · simp [hj]
  have hunit : IsUnit (M + S) := isUnit_designMatrix_add_tikhonovMatrix x φ J K δ X
  have hAM_add_AS : A *ᵥ (M *ᵥ G) + A *ᵥ (S *ᵥ G) = G := by
    rw [← Matrix.mulVec_add, ← Matrix.add_mulVec, Matrix.mulVec_mulVec]
    change ((M + S)⁻¹ * (M + S)) *ᵥ G = G
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have he0_G : dotProduct e0 G = g x := by
    dsimp only [e0, G]
    rw [zeroIndexVec_def, dotProduct]
    rw [Finset.sum_eq_single ⟨0, zero_mem_multiIndexSet hK⟩]
    · simp [truncTaylorCoeffVec_zero g x φ hK hβ]
    · intro k _ hk0
      simp [hk0]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [localPolyEstimator_def]
  change dotProduct e0 (A *ᵥ responseVec x φ J K δ X Y) - g x =
    -dotProduct e0 (A *ᵥ (S *ᵥ G)) + dotProduct e0 (A *ᵥ rD) +
      dotProduct e0 (A *ᵥ rS) + dotProduct e0 (A *ᵥ rε)
  rw [hY_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
    dotProduct_add, dotProduct_add, dotProduct_add]
  have h1 : dotProduct e0 (A *ᵥ (M *ᵥ G)) + dotProduct e0 (A *ᵥ (S *ᵥ G)) = g x := by
    rw [← dotProduct_add, hAM_add_AS, he0_G]
  linarith

private theorem dotProduct_mulVec_sq_le_of_posSemidef {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (u w : ι → ℝ) :
    (dotProduct u (B *ᵥ w)) ^ 2 ≤
      dotProduct u (B *ᵥ u) * dotProduct w (B *ᵥ w) := by
  classical
  have hB_symm : B.IsSymm := hB.isHermitian.isSymm
  have hcross : dotProduct w (B *ᵥ u) = dotProduct u (B *ᵥ w) := by
    calc
      dotProduct w (B *ᵥ u) = dotProduct (Bᵀ *ᵥ w) u := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = dotProduct (B *ᵥ w) u := by rw [hB_symm.eq]
      _ = dotProduct u (B *ᵥ w) := dotProduct_comm _ _
  have hquad : ∀ t : ℝ, 0 ≤ dotProduct u (B *ᵥ u) + 2 * t * dotProduct u (B *ᵥ w) +
      t ^ 2 * dotProduct w (B *ᵥ w) := by
    intro t
    have h0 := hB.dotProduct_mulVec_nonneg (u + t • w)
    simp only [star_trivial] at h0
    have hexp : dotProduct (u + t • w) (B *ᵥ (u + t • w)) =
        dotProduct u (B *ᵥ u) + 2 * t * dotProduct u (B *ᵥ w) +
          t ^ 2 * dotProduct w (B *ᵥ w) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
      ring
    linarith
  have hw0 := hB.dotProduct_mulVec_nonneg w
  have hu0 := hB.dotProduct_mulVec_nonneg u
  simp only [star_trivial] at hw0 hu0
  rcases eq_or_lt_of_le hw0 with hw_eq | hw_pos
  · rw [← hw_eq, mul_zero]
    by_contra hne
    push Not at hne
    have hneg := hquad (-(dotProduct u (B *ᵥ u) + 1) / (2 * dotProduct u (B *ᵥ w)))
    rw [← hw_eq, mul_zero, add_zero] at hneg
    have hne1 : dotProduct u (B *ᵥ w) ≠ 0 := by
      intro h0
      rw [h0] at hne
      norm_num at hne
    have hsimp : dotProduct u (B *ᵥ u) +
        2 * (-(dotProduct u (B *ᵥ u) + 1) / (2 * dotProduct u (B *ᵥ w))) *
          dotProduct u (B *ᵥ w) = -1 := by
      field_simp [hne1]
      ring
    linarith
  · have hneg := hquad (-(dotProduct u (B *ᵥ w)) / dotProduct w (B *ᵥ w))
    have hsimp : (dotProduct u (B *ᵥ u) +
        2 * (-(dotProduct u (B *ᵥ w)) / dotProduct w (B *ᵥ w)) * dotProduct u (B *ᵥ w) +
        (-(dotProduct u (B *ᵥ w)) / dotProduct w (B *ᵥ w)) ^ 2 * dotProduct w (B *ᵥ w)) *
        dotProduct w (B *ᵥ w) =
        dotProduct u (B *ᵥ u) * dotProduct w (B *ᵥ w) - (dotProduct u (B *ᵥ w)) ^ 2 := by
      field_simp [hw_pos.ne']
      ring
    have hmul0 : 0 ≤ (dotProduct u (B *ᵥ u) +
        2 * (-(dotProduct u (B *ᵥ w)) / dotProduct w (B *ᵥ w)) * dotProduct u (B *ᵥ w) +
        (-(dotProduct u (B *ᵥ w)) / dotProduct w (B *ᵥ w)) ^ 2 * dotProduct w (B *ᵥ w)) *
        dotProduct w (B *ᵥ w) :=
      mul_nonneg hneg hw_pos.le
    linarith

/-- Pointwise bound on $\mathcal{B}_1^2$ (Section 3, eq. (3.9)). -/
theorem biasRegTerm_sq_le (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) {β : ℕ} (hβK : β ≤ K) :
    (biasRegTerm g x φ J K hK δ X β) ^ 2 ≤
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) *
      (∑ d ∈ Finset.range β,
        (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) := by
  set M := designMatrix x φ J K δ X
  set S := tikhonovMatrix J K
  set A := (M + S)⁻¹
  set e0 := zeroIndexVec J K hK
  set G := truncTaylorCoeffVec g x φ J K β
  have hMS_pd : (M + S).PosDef := designMatrix_add_tikhonovMatrix_posDef x φ J K δ X
  have hS_pd : S.PosDef := tikhonovMatrix_posDef J K
  have hCS := dotProduct_mulVec_sq_le_of_posSemidef hMS_pd.inv.posSemidef e0 (S *ᵥ G)
  have hinv_le : A ≤ S⁻¹ := by
    refine hS_pd.inv_le_inv ?_
    rw [Matrix.le_iff]
    simpa using designMatrix_posSemidef x φ J K δ X
  have hS_quad : dotProduct (S *ᵥ G) (A *ᵥ (S *ᵥ G)) ≤ dotProduct G (S *ᵥ G) := by
    have h1 : dotProduct (S *ᵥ G) (A *ᵥ (S *ᵥ G)) ≤ dotProduct (S *ᵥ G) (S⁻¹ *ᵥ (S *ᵥ G)) :=
      (Matrix.IsSymm.le_iff_dotProduct_mulVec hMS_pd.inv.isHermitian.isSymm
        hS_pd.inv.isHermitian.isSymm).mp hinv_le (S *ᵥ G)
    have h2 : S⁻¹ *ᵥ (S *ᵥ G) = G := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit),
        Matrix.one_mulVec]
    have hS_symm : S.IsSymm := hS_pd.isHermitian.isSymm
    have h3 : dotProduct (S *ᵥ G) G = dotProduct G (S *ᵥ G) := by
      calc
        dotProduct (S *ᵥ G) G = dotProduct (Sᵀ *ᵥ G) G := by rw [hS_symm.eq]
        _ = dotProduct G (S *ᵥ G) := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    rw [h2, h3] at h1
    exact h1
  have hB1_sq : (biasRegTerm g x φ J K hK δ X β) ^ 2 = (dotProduct e0 (A *ᵥ (S *ᵥ G))) ^ 2 := by
    rw [biasRegTerm_def]
    change (-dotProduct e0 (A *ᵥ (S *ᵥ G))) ^ 2 = _
    ring
  have he0_nonneg : 0 ≤ dotProduct e0 (A *ᵥ e0) := by
    have h0 := hMS_pd.inv.posSemidef.dotProduct_mulVec_nonneg e0
    simpa using h0
  rw [hB1_sq]
  calc
    (dotProduct e0 (A *ᵥ (S *ᵥ G))) ^ 2
      ≤ dotProduct e0 (A *ᵥ e0) * dotProduct (S *ᵥ G) (A *ᵥ (S *ᵥ G)) := hCS
    _ ≤ dotProduct e0 (A *ᵥ e0) * dotProduct G (S *ᵥ G) :=
      mul_le_mul_of_nonneg_left hS_quad he0_nonneg
    _ ≤ dotProduct e0 (A *ᵥ e0) *
          (∑ d ∈ Finset.range β,
            (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (truncTaylorCoeffVec_quadForm_tikhonov_le g x φ hβK) he0_nonneg

/-- Operator bound $\sum_{j=1}^n \mathbf{1}_{\mathcal{N}}(X_j)
(\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \xi_{j;\bullet})^2 \le
\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0$ (Section 3, eq. (3.3)). -/
theorem quadForm_designMatrix_inv_le (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) :
    (∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
      (dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
          fun k : multiIndexSet J K ↦ monomialVal x φ J (X j) k.1)) ^ 2) ≤
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) := by
  set M := designMatrix x φ J K δ X
  set S := tikhonovMatrix J K
  set A := (M + S)⁻¹
  set e0 := zeroIndexVec J K hK
  have hMS_pd : (M + S).PosDef := designMatrix_add_tikhonovMatrix_posDef x φ J K δ X
  have hA_symm : A.IsSymm := hMS_pd.inv.isHermitian.isSymm
  set v : multiIndexSet J K → ℝ := A *ᵥ e0
  have hv_dot : ∀ w : multiIndexSet J K → ℝ, dotProduct e0 (A *ᵥ w) = dotProduct v w := by
    intro w
    have h1 : Aᵀ *ᵥ e0 = v := by rw [hA_symm.eq]
    calc
      dotProduct e0 (A *ᵥ w) = dotProduct (Aᵀ *ᵥ e0) w := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = dotProduct v w := by rw [h1]
  have hsum_eq :
      (∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
        (dotProduct e0 (A *ᵥ fun k : multiIndexSet J K ↦ monomialVal x φ J (X j) k.1)) ^ 2) =
      dotProduct v (M *ᵥ v) := by
    simp_rw [hv_dot]
    simp only [M, designMatrix_def, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => enter [2, y]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (ι := Fin n) (M := ℝ) rfl fun j _ ↦ ?_
    by_cases hj : X j ∈ localBall x δ
    · simp only [hj, indicator_of_mem, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
    · simp [hj]
  rw [hsum_eq]
  have hS_psd : S.PosSemidef := (tikhonovMatrix_posDef J K).posSemidef
  have hle_MS : dotProduct v (M *ᵥ v) ≤ dotProduct v ((M + S) *ᵥ v) := by
    have h0 := hS_psd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.add_mulVec, dotProduct_add] at h0 ⊢
    linarith
  have hMS_v : (M + S) *ᵥ v = e0 := by
    dsimp only [v, A]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMS_pd.isUnit),
      Matrix.one_mulVec]
  rw [hMS_v] at hle_MS
  simpa [dotProduct_comm] using hle_MS

private theorem dotProduct_inv_weighted_sum_sq_le (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (r : Fin n → ℝ) :
    (dotProduct (zeroIndexVec J K hK)
      ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
        fun k : multiIndexSet J K ↦
          ∑ j : Fin n, (localBall x δ).indicator
            (fun _ ↦ monomialVal x φ J (X j) k.1 * r j) (X j))) ^ 2 ≤
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) *
      ∑ j : Fin n, ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) * r j) ^ 2 := by
  set M := designMatrix x φ J K δ X
  set S := tikhonovMatrix J K
  set A := (M + S)⁻¹
  set e0 := zeroIndexVec J K hK
  have hMS_pd : (M + S).PosDef := designMatrix_add_tikhonovMatrix_posDef x φ J K δ X
  have hA_symm : A.IsSymm := hMS_pd.inv.isHermitian.isSymm
  set v : multiIndexSet J K → ℝ := A *ᵥ e0
  have hv_dot : ∀ w : multiIndexSet J K → ℝ, dotProduct e0 (A *ᵥ w) = dotProduct v w := by
    intro w
    have h1 : Aᵀ *ᵥ e0 = v := by rw [hA_symm.eq]
    calc
      dotProduct e0 (A *ᵥ w) = dotProduct (Aᵀ *ᵥ e0) w := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = dotProduct v w := by rw [h1]
  have hdecomp :
      dotProduct e0 (A *ᵥ fun k : multiIndexSet J K ↦
        ∑ j : Fin n, (localBall x δ).indicator
          (fun _ ↦ monomialVal x φ J (X j) k.1 * r j) (X j)) =
      ∑ j : Fin n,
        ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
          dotProduct e0 (A *ᵥ fun k : multiIndexSet J K ↦ monomialVal x φ J (X j) k.1)) *
        ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) * r j) := by
    simp_rw [hv_dot]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext j
    by_cases hj : X j ∈ localBall x δ
    · simp only [hj, indicator_of_mem, one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [hj]
  rw [hdecomp]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
      dotProduct e0 (A *ᵥ fun k : multiIndexSet J K ↦ monomialVal x φ J (X j) k.1))
    (fun j ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) * r j)
  have h1_ind : ∀ j : Fin n,
      ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
        dotProduct e0 (A *ᵥ fun k : multiIndexSet J K ↦ monomialVal x φ J (X j) k.1)) ^ 2 =
      (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
        (dotProduct e0 (A *ᵥ fun k : multiIndexSet J K ↦ monomialVal x φ J (X j) k.1)) ^ 2 := by
    intro j; by_cases hj : X j ∈ localBall x δ <;> simp [hj]
  simp_rw [h1_ind] at hCS
  have h1_le := quadForm_designMatrix_inv_le x φ J K hK δ X
  have h2_nonneg : 0 ≤ ∑ j : Fin n, ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) * r j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact hCS.trans (mul_le_mul_of_nonneg_right h1_le h2_nonneg)

/-- Pointwise indicator-sum bound on $\mathcal{B}_3^2$ (Section 3, eq. (3.7)). -/
theorem biasSmoothTerm_sq_le_indicator (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (X : Fin n → H)
    {β : ℕ} (hg : ∀ z ∈ localBall x δ, ContDiffAt ℝ β g z)
    {M_β : ℝ} (hM_nonneg : 0 ≤ M_β)
    (hM_bound : ∀ y ∈ localBall x δ, ‖iteratedFDeriv ℝ β g y‖ ≤ M_β) :
    (biasSmoothTerm g x φ J K hK δ X β) ^ 2 ≤
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) *
      ((∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j)) *
        (δ ^ β / (β.factorial : ℝ) * M_β) ^ 2) := by
  have hCS := dotProduct_inv_weighted_sum_sq_le x φ J K hK δ X
    (fun j ↦ smoothRemainder g β x (X j))
  have h2_bound :
      (∑ j : Fin n,
        ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
          smoothRemainder g β x (X j)) ^ 2) ≤
      (∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j)) *
        (δ ^ β / (β.factorial : ℝ) * M_β) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : X j ∈ localBall x δ
    · simp only [hj, indicator_of_mem, one_mul]
      have hrem : |smoothRemainder g β x (X j)| ≤ δ ^ β / (β.factorial : ℝ) * M_β := by
        have h0 := abs_smoothRemainder_le_of_bound hδ.le hj hg hM_nonneg hM_bound
        calc
          |smoothRemainder g β x (X j)| ≤ ((β.factorial : ℝ)⁻¹) * M_β * δ ^ β := h0
          _ = δ ^ β / (β.factorial : ℝ) * M_β := by ring
      nlinarith [abs_nonneg (smoothRemainder g β x (X j)),
        sq_abs (smoothRemainder g β x (X j)),
        show 0 ≤ δ ^ β / (β.factorial : ℝ) * M_β by positivity]
    · simp [hj]
  rw [biasSmoothTerm_def]
  exact hCS.trans (mul_le_mul_of_nonneg_left h2_bound
    (by
      have h0 := (designMatrix_add_tikhonovMatrix_posDef x φ J K δ X).inv.posSemidef
      simpa using h0.dotProduct_mulVec_nonneg (zeroIndexVec J K hK)))

/-- Pointwise bound on $\mathcal{B}_3^2$ (Section 3, eq. (3.7)). -/
theorem biasSmoothTerm_sq_le (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (X : Fin n → H)
    {β : ℕ} (hg : ∀ z ∈ localBall x δ, ContDiffAt ℝ β g z)
    {M_β : ℝ} (hM_nonneg : 0 ≤ M_β)
    (hM_bound : ∀ y ∈ localBall x δ, ‖iteratedFDeriv ℝ β g y‖ ≤ M_β) :
    (biasSmoothTerm g x φ J K hK δ X β) ^ 2 ≤
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) *
      ((n : ℝ) * (δ ^ β / (β.factorial : ℝ) * M_β) ^ 2) := by
  have hind := biasSmoothTerm_sq_le_indicator g x φ J K hK hδ X hg hM_nonneg hM_bound
  have hsum_le : (∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j)) ≤ (n : ℝ) := by
    calc
      (∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j))
        ≤ ∑ _ : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : X j ∈ localBall x δ <;> simp [hj]
      _ = (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hq0_nonneg : 0 ≤ dotProduct (zeroIndexVec J K hK)
      ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) := by
    have h0 := (designMatrix_add_tikhonovMatrix_posDef x φ J K δ X).inv.posSemidef
    simpa using h0.dotProduct_mulVec_nonneg (zeroIndexVec J K hK)
  exact hind.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)) hq0_nonneg)

/-- Pointwise bound on $\mathcal{B}_2^2$ under condition (3.10) (Section 3, eq. (3.11)). -/
theorem biasDimTerm_sq_le (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} {δ : ℝ} (X : Fin n → H)
    {β : ℕ} (hg : ContDiffAt ℝ (β - 1 : ℕ) g x)
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (hB2cond : ∑ k ∈ Finset.Ico 1 β,
      δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖ ≤ c₃) :
    (biasDimTerm g x φ J K hK δ X β) ^ 2 ≤
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) *
      (c₃ ^ 2 * ∑ j : Fin n, (localBall x δ).indicator
        (fun _ ↦ ∑' m : ℕ, ⟪X j - x, φ (J + m)⟫_ℝ ^ 2) (X j)) := by
  have hCS := dotProduct_inv_weighted_sum_sq_le x φ J K hK δ X
    (fun j ↦ dimApproxRemainder g φ J β x (X j))
  have h2_bound :
      (∑ j : Fin n,
        ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
          dimApproxRemainder g φ J β x (X j)) ^ 2) ≤
      c₃ ^ 2 * ∑ j : Fin n, (localBall x δ).indicator
        (fun _ ↦ ∑' m : ℕ, ⟪X j - x, φ (J + m)⟫_ℝ ^ 2) (X j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : X j ∈ localBall x δ
    · simp only [hj, indicator_of_mem, one_mul]
      have hdim := abs_dimApproxRemainder_le (J := J) φ hg hj
      have htail_nonneg : 0 ≤ ∑' m : ℕ, ⟪X j - x, φ (J + m)⟫_ℝ ^ 2 :=
        tsum_nonneg fun _ ↦ sq_nonneg _
      have habs_le : |dimApproxRemainder g φ J β x (X j)| ≤
          c₃ * Real.sqrt (∑' m : ℕ, ⟪X j - x, φ (J + m)⟫_ℝ ^ 2) :=
        hdim.trans (mul_le_mul_of_nonneg_right hB2cond (Real.sqrt_nonneg _))
      have hc₃_sqrt : 0 ≤ c₃ * Real.sqrt (∑' m : ℕ, ⟪X j - x, φ (J + m)⟫_ℝ ^ 2) :=
        mul_nonneg hc₃ (Real.sqrt_nonneg _)
      have hsq1 : (dimApproxRemainder g φ J β x (X j)) ^ 2 ≤
          (c₃ * Real.sqrt (∑' m : ℕ, ⟪X j - x, φ (J + m)⟫_ℝ ^ 2)) ^ 2 := by
        nlinarith [abs_nonneg (dimApproxRemainder g φ J β x (X j)),
          sq_abs (dimApproxRemainder g φ J β x (X j))]
      rw [mul_pow, Real.sq_sqrt htail_nonneg] at hsq1
      exact hsq1
    · simp [hj]
  rw [biasDimTerm_def]
  exact hCS.trans (mul_le_mul_of_nonneg_left h2_bound
    (by
      have h0 := (designMatrix_add_tikhonovMatrix_posDef x φ J K δ X).inv.posSemidef
      simpa using h0.dotProduct_mulVec_nonneg (zeroIndexVec J K hK)))

end ErrorDecomp

end Papers.arxiv_2504_05819
