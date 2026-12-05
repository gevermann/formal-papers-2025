module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Sebastian Denzler,
   Frauke Liers, Sebastian Pokutta, Kartikey Sharma, "Scenario Reduction for Distributionally
   Robust Optimization", arXiv:2503.11484, https://arxiv.org/abs/2503.11484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11484.ScenarioReduction
public import Papers.arxiv_2503_11484.ScenarioPartitioning
public import Papers.arxiv_2503_11484.AmbiguityReduction
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Extension to Convex Quadratic Objectives, MISDP Clustering, and Spectral Bounds

Section 5 (*Extension to Convex Quadratic Objectives*) and the mathematical metrics and Markowitz
portfolio-optimization instantiation of Section 6 of Kevin-Martin Aigner, Sebastian Denzler,
Frauke Liers, Sebastian Pokutta, and Kartikey Sharma, *Scenario Reduction for Distributionally
Robust Optimization* (`arXiv:2503.11484`), formalized under standard Lean axioms.

## Main declarations and source correspondence

- `5_Extension.tex:10–58`: `quadObj`, `loewner_le_smul_iff_quadObj_le`,
  `quadDROWorstCase_le_mul_of_loewner_bounds`, `IsMatrixClusteringFeasible`,
  `isMatrixClusteringFeasible_iff_of_ge_bigM`,
  `isDiscreteDROApproximation_of_isMatrixClusteringFeasible`.
- `5_Extension.tex:60–84`: `IsMISDPFeasible`, `loewner_cluster_rescaling_iff`,
  `misdpBigM1`, `misdpBigM2`, `isMISDPFeasible_misdpBigM_iff`,
  `isDiscreteDROApproximation_of_isMISDPFeasible`.
- `5_Extension.tex:87–96`: `loewner_le_of_maxEigenvalue_le_minEigenvalue`,
  `eigClusterAlpha`, `eigClusterBeta`, `quadDROWorstCase_le_eigCluster_sup_mul_sup`,
  `quadDROWorstCase_le_eigCluster_sup_prod_rescaled`, `exists_unrescaled_eig_max_prod_lt_ratio`.
- `5_Extension.tex:97` & `6_Numerical_Experiments_preprint.tex:23–27, 160–172`: `quadLinearObj`,
  `quadLinearDROWorstCase_le_mul_of_bounds`, `approxFactor`, `scenReductionFactor`,
  `markowitzFeasibleSet`, `markowitzCovMatrix`, `isDiscreteDROApproximation_markowitz`.

## Formalization Notes

- `5_Extension.tex:88–93`: per-cluster bounds
  $Q_i \preceq \alpha_j \tilde Q_j$ and $\tilde Q_j \preceq \beta_j Q_i$ on unrescaled
  $\tilde Q_j$ yield $(\max_j \alpha_j)(\max_j \beta_j)$
  (`quadDROWorstCase_le_eigCluster_sup_mul_sup`), whereas $\max_j (\alpha_j \beta_j)$ holds after
  rescaling $\tilde Q'_j = \beta_j^{-1} \tilde Q_j$
  (`quadDROWorstCase_le_eigCluster_sup_prod_rescaled`) and can fail without rescaling
  (`exists_unrescaled_eig_max_prod_lt_ratio`).
-/

@[expose] public section

namespace Papers.arxiv_2503_11484

open Function Matrix ProbabilityTheory Set
open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Convex Quadratic Objective and Loewner Order Equivalence -/

section QuadraticObjective
variable {n : Type*} [Fintype n]

/-- Convex quadratic objective $f(x, Q) = x^\top Q x$ evaluated at `x : n → ℝ` and `Q`. -/
def quadObj (x : n → ℝ) (Q : Matrix n n ℝ) : ℝ := x ⬝ᵥ Q *ᵥ x
lemma quadObj_def (x : n → ℝ) (Q : Matrix n n ℝ) : quadObj x Q = x ⬝ᵥ Q *ᵥ x := rfl
@[simp, grind =]
lemma quadObj_apply (x : n → ℝ) (Q : Matrix n n ℝ) : quadObj x Q = x ⬝ᵥ Q *ᵥ x := rfl
private lemma quadObj_pos_of_posDef {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < quadObj x Q := by
  simpa only [quadObj_apply, star_trivial] using hQ.dotProduct_mulVec_pos hx

/-- Forward Loewner-to-quadratic scaling: `Q ≤ α • Qtilde → quadObj x Q ≤ α * quadObj x Qtilde`. -/
theorem quadObj_le_mul_of_loewner_le {Q Qtilde : Matrix n n ℝ} {α : ℝ}
    (hle : Q ≤ α • Qtilde) (x : n → ℝ) : quadObj x Q ≤ α * quadObj x Qtilde := by
  have hnn : 0 ≤ x ⬝ᵥ (α • Qtilde - Q) *ᵥ x := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at hnn

/-- Equivalence `Q ≤ α • Qtilde ↔ ∀ x, quadObj x Q ≤ α * quadObj x Qtilde` for symmetric
matrices. -/
theorem loewner_le_smul_iff_quadObj_le {Q Qtilde : Matrix n n ℝ}
    (hQ : Q.IsHermitian) (hQt : Qtilde.IsHermitian) (α : ℝ) :
    Q ≤ α • Qtilde ↔ ∀ x : n → ℝ, quadObj x Q ≤ α * quadObj x Qtilde := by
  refine ⟨quadObj_le_mul_of_loewner_le, fun hquad ↦ ?_⟩
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (α • Qtilde - Q).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm] at hQ hQt ⊢
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hQt.eq, hQ.eq]
  refine ⟨hHerm, fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, ← quadObj_apply, sub_nonneg]
  exact hquad x

/-- Unscaled Loewner characterization `A ≤ B ↔ ∀ x, quadObj x A ≤ quadObj x B` for symmetric `A`. -/
theorem loewner_le_iff_quadObj_le {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : n → ℝ, quadObj x A ≤ quadObj x B := by
  simpa only [one_smul, one_mul] using loewner_le_smul_iff_quadObj_le hA hB 1

end QuadraticObjective

/-! ### 2. Quadratic DRO Approximation and Matrix Clustering -/

/-- Discrete quadratic DRO `(α * β)`-approximation bound under cluster Loewner bounds
`Q i ≤ α • Qtilde j` and `Qtilde j ≤ β • Q i`. -/
theorem quadDROWorstCase_le_mul_of_loewner_bounds {n κ J : Type*} [Fintype n] [Fintype κ]
    [Fintype J] {P : Set (κ → ℝ)} (hP_ne : P.Nonempty) (hP_prob : ∀ p ∈ P, IsProbDist p)
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {Q : κ → Matrix n n ℝ} {Qtilde : J → Matrix n n ℝ} {xTilde xStar : n → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hupper : ∀ j, ∀ i ∈ part j, Q i ≤ α • Qtilde j)
    (hlower : ∀ j, ∀ i ∈ part j, Qtilde j ≤ β • Q i)
    (hopt : discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadObj x (Qtilde j)) xTilde ≤
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadObj x (Qtilde j)) xStar) :
    discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xTilde ≤
      (α * β) * discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xStar :=
  discreteDROWorstCase_le_mul_of_cluster_bounds hP_ne hP_prob hpart hα.le hβ.le
    (fun j i hi ↦ quadObj_le_mul_of_loewner_le (hupper j i hi) xTilde)
    (fun j i hi ↦ quadObj_le_mul_of_loewner_le (hlower j i hi) xStar) hopt

/-- Positive-definite scenario matrices `Q i` on nonempty `n, κ` imply `1 ≤ α * β`. -/
theorem one_le_mul_of_loewner_bounds {n κ J : Type*} [Finite n] [Nonempty n] [Nonempty κ]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef) {Qtilde : J → Matrix n n ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hupper : ∀ j, ∀ i ∈ part j, Q i ≤ α • Qtilde j)
    (hlower : ∀ j, ∀ i ∈ part j, Qtilde j ≤ β • Q i) : 1 ≤ α * β := by
  classical
  cases nonempty_fintype n; obtain ⟨v₀⟩ := ‹Nonempty n›; obtain ⟨i₀⟩ := ‹Nonempty κ›
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp ((isIndexedPartition_iff.mp hpart).1.symm ▸ Set.mem_univ i₀)
  let e : n → ℝ := Pi.single v₀ 1
  have he_ne : e ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 v₀; simp [e] at h1
  have hu := quadObj_le_mul_of_loewner_le (hupper j₀ i₀ hj₀) e
  have hl := mul_le_mul_of_nonneg_left (quadObj_le_mul_of_loewner_le (hlower j₀ i₀ hj₀) e) hα
  exact le_of_mul_le_mul_right (by linarith : 1 * quadObj e (Q i₀) ≤ (α * β) * quadObj e (Q i₀))
    (quadObj_pos_of_posDef (hQ i₀) he_ne)

/-- Every reduced quadratic DRO minimizer `xTilde ∈ X` is an `(α * β)`-approximation. -/
theorem isDiscreteDROApproximation_quadObj_of_loewner_bounds {n κ J : Type*} [Fintype n]
    [Nonempty n] [Fintype κ] [Fintype J] {X : Set (n → ℝ)} {P : Set (κ → ℝ)} (hP_ne : P.Nonempty)
    (hP_prob : ∀ p ∈ P, IsProbDist p) {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef) {Qtilde : J → Matrix n n ℝ} {xTilde : n → ℝ}
    (hxTilde : xTilde ∈ X) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j, ∀ i ∈ part j, Q i ≤ α • Qtilde j)
    (hlower : ∀ j, ∀ i ∈ part j, Qtilde j ≤ β • Q i)
    (hmin : ∀ x ∈ X, discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x' j ↦ quadObj x' (Qtilde j)) xTilde ≤
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x' j ↦ quadObj x' (Qtilde j)) x) :
    IsDiscreteDROApproximation X P (fun x i ↦ quadObj x (Q i)) (α * β) xTilde := by
  have _ : Nonempty κ := let ⟨p₀, hp₀⟩ := hP_ne; (hP_prob p₀ hp₀).nonempty
  have h1 := one_le_mul_of_loewner_bounds hpart hQ hα.le hupper hlower
  rw [isDiscreteDROApproximation_iff, discreteDROOptVal_def, ← div_le_iff₀' (mul_pos hα hβ)]
  refine ⟨hxTilde, h1, le_csInf ⟨_, xTilde, hxTilde, rfl⟩ fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ ?_⟩
  rw [div_le_iff₀' (mul_pos hα hβ)]
  exact quadDROWorstCase_le_mul_of_loewner_bounds hP_ne hP_prob hpart hα hβ hupper hlower
    (hmin x hx)

/-- Feasibility predicate for the bilinear matrix-clustering semidefinite program. -/
def IsMatrixClusteringFeasible {n κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq n]
    (Q : κ → Matrix n n ℝ) (M α β : ℝ) (Qtilde : J → Matrix n n ℝ) (z : κ → J → ℝ) : Prop :=
  0 ≤ α ∧ 0 ≤ β ∧ (∀ j, (Qtilde j).PosSemidef) ∧ IsBinaryClusterAssignment z ∧
    (∀ i j, Q i ≤ α • Qtilde j + (M * (1 - z i j)) • (1 : Matrix n n ℝ)) ∧
    (∀ i j, Qtilde j ≤ β • Q i + (M * (1 - z i j)) • (1 : Matrix n n ℝ))
@[simp, grind =]
lemma isMatrixClusteringFeasible_iff {n κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq n]
    {Q : κ → Matrix n n ℝ} {M α β : ℝ} {Qtilde : J → Matrix n n ℝ} {z : κ → J → ℝ} :
    IsMatrixClusteringFeasible Q M α β Qtilde z ↔
      0 ≤ α ∧ 0 ≤ β ∧ (∀ j, (Qtilde j).PosSemidef) ∧ IsBinaryClusterAssignment z ∧
        (∀ i j, Q i ≤ α • Qtilde j + (M * (1 - z i j)) • (1 : Matrix n n ℝ)) ∧
        (∀ i j, Qtilde j ≤ β • Q i + (M * (1 - z i j)) • (1 : Matrix n n ℝ)) := Iff.rfl

/-- Active-cluster Loewner bounds implied by `IsMatrixClusteringFeasible`. -/
theorem IsMatrixClusteringFeasible.loewner_bounds_on_assignedCluster {n κ J : Type*}
    [Fintype κ] [Fintype J] [DecidableEq n] {Q : κ → Matrix n n ℝ} {M α β : ℝ}
    {Qtilde : J → Matrix n n ℝ} {z : κ → J → ℝ}
    (hfeas : IsMatrixClusteringFeasible Q M α β Qtilde z) {j : J} {i : κ}
    (hi : i ∈ assignedCluster z j) : Q i ≤ α • Qtilde j ∧ Qtilde j ≤ β • Q i := by
  rw [mem_assignedCluster_iff] at hi
  have h1 := hfeas.2.2.2.2.1 i j; have h2 := hfeas.2.2.2.2.2 i j
  rw [hi, sub_self, mul_zero, zero_smul, add_zero] at h1 h2; exact ⟨h1, h2⟩

/-- Exactness of the scalar Loewner Big-M formulation `IsMatrixClusteringFeasible` whenever `Q i`
are positive semidefinite and `M • 1` upper-bounds both `Q i` and `Qtilde j` in Loewner order. -/
theorem isMatrixClusteringFeasible_iff_of_ge_bigM {n κ J : Type*}
    [Fintype κ] [Fintype J] [DecidableEq n]
    {Q : κ → Matrix n n ℝ} (hQ_psd : ∀ i, (Q i).PosSemidef)
    {M : ℝ} (hMQ : ∀ i, Q i ≤ M • (1 : Matrix n n ℝ))
    {Qtilde : J → Matrix n n ℝ} (hMQt : ∀ j, Qtilde j ≤ M • (1 : Matrix n n ℝ))
    {α β : ℝ} {z : κ → J → ℝ} :
    IsMatrixClusteringFeasible Q M α β Qtilde z ↔
      0 ≤ α ∧ 0 ≤ β ∧ (∀ j, (Qtilde j).PosSemidef) ∧ IsBinaryClusterAssignment z ∧
        ∀ i j, z i j = 1 → Q i ≤ α • Qtilde j ∧ Qtilde j ≤ β • Q i := by
  refine ⟨fun hfeas ↦ ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1,
    fun _ _ hzij ↦ hfeas.loewner_bounds_on_assignedCluster hzij⟩, ?_⟩
  rintro ⟨hα, hβ, hQt, hz, hexact⟩
  refine ⟨hα, hβ, hQt, hz, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> rcases hz.1 i j with hz0 | hz1
  · rw [hz0, sub_zero, mul_one]
    have hnn : (0 : Matrix n n ℝ) ≤ α • Qtilde j :=
      Matrix.le_iff.mpr (by simpa using (hQt j).smul hα)
    exact (hMQ i).trans (by simpa using add_le_add_right hnn (M • (1 : Matrix n n ℝ)))
  · rw [hz1, sub_self, mul_zero, zero_smul, add_zero]
    exact (hexact i j hz1).1
  · rw [hz0, sub_zero, mul_one]
    have hnn : (0 : Matrix n n ℝ) ≤ β • Q i := Matrix.le_iff.mpr (by simpa using (hQ_psd i).smul hβ)
    exact (hMQt j).trans (by simpa using add_le_add_right hnn (M • (1 : Matrix n n ℝ)))
  · rw [hz1, sub_self, mul_zero, zero_smul, add_zero]
    exact (hexact i j hz1).2

/-- For positive-definite scenarios `Q` on nonempty `n, κ`, any feasible `(α, β, Qtilde, z)`
satisfies `0 < α`, `0 < β`, and `1 ≤ α * β`. -/
theorem IsMatrixClusteringFeasible.alpha_pos_and_beta_pos {n κ J : Type*} [Finite n] [Nonempty n]
    [DecidableEq n] [Fintype κ] [Nonempty κ] [Fintype J] {Q : κ → Matrix n n ℝ}
    (hQ : ∀ i, (Q i).PosDef) {M α β : ℝ} {Qtilde : J → Matrix n n ℝ} {z : κ → J → ℝ}
    (hfeas : IsMatrixClusteringFeasible Q M α β Qtilde z) : 0 < α ∧ 0 < β ∧ 1 ≤ α * β := by
  have h1 := one_le_mul_of_loewner_bounds (isIndexedPartition_assignedCluster hfeas.2.2.2.1).1 hQ
    hfeas.1 (fun j i hi ↦ (hfeas.loewner_bounds_on_assignedCluster hi).1)
    (fun j i hi ↦ (hfeas.loewner_bounds_on_assignedCluster hi).2)
  have hpos : 0 < α * β := zero_lt_one.trans_le h1
  exact ⟨lt_of_le_of_ne hfeas.1 fun h0 ↦ by simp [← h0] at hpos,
    lt_of_le_of_ne hfeas.2.1 fun h0 ↦ by simp [← h0] at hpos, h1⟩

/-- Every feasible `(α, β, Qtilde, z)` of `IsMatrixClusteringFeasible` yields an
`(α * β)`-approximation (`IsDiscreteDROApproximation`) of the quadratic DRO problem. -/
theorem isDiscreteDROApproximation_of_isMatrixClusteringFeasible {n κ J : Type*} [Fintype n]
    [Nonempty n] [DecidableEq n] [Fintype κ] [Fintype J] {X : Set (n → ℝ)} {P : Set (κ → ℝ)}
    (hP_ne : P.Nonempty) (hP_prob : ∀ p ∈ P, IsProbDist p) {Q : κ → Matrix n n ℝ}
    (hQ : ∀ i, (Q i).PosDef) {M α β : ℝ} {Qtilde : J → Matrix n n ℝ} {z : κ → J → ℝ}
    (hfeas : IsMatrixClusteringFeasible Q M α β Qtilde z) {xTilde : n → ℝ} (hxTilde : xTilde ∈ X)
    (hmin : ∀ x ∈ X, discreteDROWorstCase (reducedDiscreteAmbiguitySet P (assignedCluster z))
        (fun x' j ↦ quadObj x' (Qtilde j)) xTilde ≤
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P (assignedCluster z))
        (fun x' j ↦ quadObj x' (Qtilde j)) x) :
    IsDiscreteDROApproximation X P (fun x i ↦ quadObj x (Q i)) (α * β) xTilde := by
  have _ : Nonempty κ := let ⟨p₀, hp₀⟩ := hP_ne; (hP_prob p₀ hp₀).nonempty
  obtain ⟨hα, hβ, _⟩ := hfeas.alpha_pos_and_beta_pos hQ
  exact isDiscreteDROApproximation_quadObj_of_loewner_bounds hP_ne hP_prob
    (isIndexedPartition_assignedCluster hfeas.2.2.2.1).1 hQ hxTilde hα hβ
    (fun j i hi ↦ (hfeas.loewner_bounds_on_assignedCluster hi).1)
    (fun j i hi ↦ (hfeas.loewner_bounds_on_assignedCluster hi).2) hmin

/-! ### 3. Linearized MISDP and Exactness of Eigenvalue Big-M Constants -/

/-- Feasibility predicate for the linearized mixed-integer semidefinite program. -/
def IsMISDPFeasible {n κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq n]
    (Q : κ → Matrix n n ℝ) (M₁ M₂ : κ → ℝ) (t : ℝ)
    (Qtilde : J → Matrix n n ℝ) (z : κ → J → ℝ) : Prop :=
  0 ≤ t ∧ (∀ j, (Qtilde j).PosSemidef) ∧ IsBinaryClusterAssignment z ∧
    (∀ i j, t • Q i ≤ Qtilde j + (M₁ i * (1 - z i j)) • (1 : Matrix n n ℝ)) ∧
    (∀ i j, Qtilde j ≤ Q i + (M₂ i * (1 - z i j)) • (1 : Matrix n n ℝ))
@[simp, grind =]
lemma isMISDPFeasible_iff {n κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq n]
    {Q : κ → Matrix n n ℝ} {M₁ M₂ : κ → ℝ} {t : ℝ} {Qtilde : J → Matrix n n ℝ} {z : κ → J → ℝ} :
    IsMISDPFeasible Q M₁ M₂ t Qtilde z ↔
      0 ≤ t ∧ (∀ j, (Qtilde j).PosSemidef) ∧ IsBinaryClusterAssignment z ∧
        (∀ i j, t • Q i ≤ Qtilde j + (M₁ i * (1 - z i j)) • (1 : Matrix n n ℝ)) ∧
        (∀ i j, Qtilde j ≤ Q i + (M₂ i * (1 - z i j)) • (1 : Matrix n n ℝ)) := Iff.rfl
private lemma loewner_smul_mono {n : Type*} {A B : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hAB : A ≤ B) : c • A ≤ c • B :=
  Matrix.le_iff.mpr (by rw [← smul_sub]; exact (Matrix.le_iff.mp hAB).smul hc)
private lemma smul_posSemidef_mono {n : Type*} {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {a b : ℝ} (hab : a ≤ b) : a • A ≤ b • A :=
  Matrix.le_iff.mpr (by rw [← sub_smul]; exact hA.smul (sub_nonneg.mpr hab))
private lemma active_of_isMISDPFeasible {n κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq n]
    {Q : κ → Matrix n n ℝ} {M₁ M₂ : κ → ℝ} {t : ℝ} {Qtilde : J → Matrix n n ℝ} {z : κ → J → ℝ}
    (hfeas : IsMISDPFeasible Q M₁ M₂ t Qtilde z) {i : κ} {j : J} (hzij : z i j = 1) :
    t • Q i ≤ Qtilde j ∧ Qtilde j ≤ Q i := by
  have h1 := hfeas.2.2.2.1 i j; have h2 := hfeas.2.2.2.2 i j
  rw [hzij, sub_self, mul_zero, zero_smul, add_zero] at h1 h2; exact ⟨h1, h2⟩

/-- Rescaling linearization equivalence (`β = 1`, `t = 1 / (α * β)`, `Qhat = (1 / β) • Qtilde`). -/
theorem loewner_cluster_rescaling_iff {n : Type*} {Q Qtilde : Matrix n n ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (Q ≤ α • Qtilde ∧ Qtilde ≤ β • Q) ↔
      ((1 / (α * β)) • Q ≤ (1 / β) • Qtilde ∧ (1 / β) • Qtilde ≤ Q) := by
  have hαβ : 0 < α * β := mul_pos hα hβ
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · have h1' := loewner_smul_mono (one_div_nonneg.mpr hαβ.le) h1
    rwa [smul_smul, show 1 / (α * β) * α = 1 / β by field_simp] at h1'
  · have h2' := loewner_smul_mono (one_div_nonneg.mpr hβ.le) h2
    rwa [smul_smul, one_div_mul_cancel hβ.ne', one_smul] at h2'
  · have h1' := loewner_smul_mono hαβ.le h1
    rwa [smul_smul, mul_one_div_cancel hαβ.ne', one_smul, smul_smul,
      show α * β * (1 / β) = α by field_simp] at h1'
  · have h2' := loewner_smul_mono hβ.le h2
    rwa [smul_smul, mul_one_div_cancel hβ.ne', one_smul] at h2'

section SpectralAndBigM
variable {n κ J : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Lower Loewner eigenvalue bound `hA.minEigenvalue • 1 ≤ A` for symmetric `A`. -/
theorem minEigenvalue_smul_one_le {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.minEigenvalue • (1 : Matrix n n ℝ) ≤ A := by
  have h1 : (hA.minEigenvalue • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  rw [loewner_le_iff_quadObj_le h1 hA]
  exact fun x ↦ by simpa [quadObj_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
    hA.minEigenvalue_mul_dotProduct_le x

/-- Upper Loewner eigenvalue bound `A ≤ hA.maxEigenvalue • 1` for symmetric `A`. -/
theorem le_maxEigenvalue_smul_one {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A ≤ hA.maxEigenvalue • (1 : Matrix n n ℝ) := by
  have h1 : (hA.maxEigenvalue • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  rw [loewner_le_iff_quadObj_le hA h1]
  exact fun x ↦ by simpa [quadObj_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
    hA.dotProduct_le_maxEigenvalue_mul x

/-- First spectral Big-M constant $M^{(1)}_i = \lambda^{\mathrm{max}}(Q_i)$. -/
noncomputable def misdpBigM1 {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef) (i : κ) : ℝ :=
  (hQ i).isHermitian.maxEigenvalue
@[simp, grind =]
lemma misdpBigM1_apply {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef) (i : κ) :
    misdpBigM1 hQ i = (hQ i).isHermitian.maxEigenvalue := rfl

/-- Second spectral Big-M constant
$M^{(2)}_i = \max_{i'} \lambda^{\mathrm{max}}(Q_{i'}) - \lambda^{\mathrm{min}}(Q_i)$. -/
noncomputable def misdpBigM2 [Fintype κ] [Nonempty κ]
    {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef) (i : κ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i' : κ ↦ (hQ i').isHermitian.maxEigenvalue) -
    (hQ i).isHermitian.minEigenvalue
@[simp, grind =]
lemma misdpBigM2_apply [Fintype κ] [Nonempty κ] {Q : κ → Matrix n n ℝ}
    (hQ : ∀ i, (Q i).PosDef) (i : κ) : misdpBigM2 hQ i =
      Finset.univ.sup' Finset.univ_nonempty (fun i' : κ ↦ (hQ i').isHermitian.maxEigenvalue) -
        (hQ i).isHermitian.minEigenvalue := rfl

/-- Exactness of the eigenvalue Big-M constants `misdpBigM1` and `misdpBigM2` in
`IsMISDPFeasible`. -/
theorem isMISDPFeasible_misdpBigM_iff [Fintype κ] [Nonempty κ] [Fintype J]
    {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef) {t : ℝ} (ht : 0 ≤ t)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosSemidef)
    {z : κ → J → ℝ} (hz : IsBinaryClusterAssignment z) :
    IsMISDPFeasible Q (misdpBigM1 hQ) (misdpBigM2 hQ) t Qtilde z ↔
      ∀ i j, z i j = 1 → t • Q i ≤ Qtilde j ∧ Qtilde j ≤ Q i := by
  refine ⟨fun hfeas _ _ hzij ↦ active_of_isMISDPFeasible hfeas hzij, fun hact ↦ ?_⟩
  have ht1 : t ≤ 1 := by
    rcases ht.eq_or_lt with rfl | htp; · exact zero_le_one
    have h1 := one_le_mul_of_loewner_bounds (β := 1) (isIndexedPartition_assignedCluster hz).1 hQ
      (one_div_nonneg.mpr htp.le)
      (fun j i hi ↦ by
        have h := loewner_smul_mono (one_div_nonneg.mpr htp.le) (hact i j hi).1
        rwa [smul_smul, one_div_mul_cancel htp.ne', one_smul] at h)
      (fun j i hi ↦ by simpa only [one_smul] using (hact i j hi).2)
    exact (one_le_div htp).mp (by simpa only [mul_one] using h1)
  let Lmax := Finset.univ.sup' Finset.univ_nonempty fun i' ↦ (hQ i').isHermitian.maxEigenvalue
  refine ⟨ht, hQt, hz, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rcases hz.1 i j with h0 | h1
    · rw [h0, sub_zero, mul_one, misdpBigM1_apply]
      have htQi : t • Q i ≤ Q i := by
        simpa only [one_smul] using smul_posSemidef_mono (hQ i).posSemidef ht1
      have hQt_nn : (0 : Matrix n n ℝ) ≤ Qtilde j := Matrix.le_iff.mpr (by simpa using hQt j)
      exact (htQi.trans (le_maxEigenvalue_smul_one (hQ i).isHermitian)).trans (by
        simpa using add_le_add_right hQt_nn ((hQ i).isHermitian.maxEigenvalue • (1 : Matrix n n ℝ)))
    · rw [h1, sub_self, mul_zero, zero_smul, add_zero]; exact (hact i j h1).1
  · rcases hz.1 i j with h0 | h1
    · rw [h0, sub_zero, mul_one, misdpBigM2_apply]
      obtain ⟨i₁, hi₁⟩ := (isIndexedPartition_assignedCluster hz).2 j
      have hmax : (hQ i₁).isHermitian.maxEigenvalue • (1 : Matrix n n ℝ) ≤ Lmax • 1 :=
        smul_posSemidef_mono Matrix.PosSemidef.one
          (Finset.le_sup' (fun i' : κ ↦ (hQ i').isHermitian.maxEigenvalue) (Finset.mem_univ i₁))
      have hadd := add_le_add_right (minEigenvalue_smul_one_le (hQ i).isHermitian)
        ((Lmax - (hQ i).isHermitian.minEigenvalue) • (1 : Matrix n n ℝ))
      rw [← add_smul, sub_add_cancel, add_comm _ (Q i)] at hadd
      exact ((hact i₁ j hi₁).2.trans (le_maxEigenvalue_smul_one (hQ i₁).isHermitian)).trans
        (hmax.trans hadd)
    · rw [h1, sub_self, mul_zero, zero_smul, add_zero]; exact (hact i j h1).2

/-- Every MISDP-feasible `(t, Qtilde, z)` with `t > 0` yields a `(1 / t)`-approximation. -/
theorem isDiscreteDROApproximation_of_isMISDPFeasible [Fintype κ] [Fintype J]
    {X : Set (n → ℝ)} {P : Set (κ → ℝ)} (hP_ne : P.Nonempty) (hP_prob : ∀ p ∈ P, IsProbDist p)
    {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef) {M₁ M₂ : κ → ℝ} {t : ℝ} (ht : 0 < t)
    {Qtilde : J → Matrix n n ℝ} {z : κ → J → ℝ} (hfeas : IsMISDPFeasible Q M₁ M₂ t Qtilde z)
    {xTilde : n → ℝ} (hxTilde : xTilde ∈ X)
    (hmin : ∀ x ∈ X, discreteDROWorstCase (reducedDiscreteAmbiguitySet P (assignedCluster z))
        (fun x' j ↦ quadObj x' (Qtilde j)) xTilde ≤
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P (assignedCluster z))
        (fun x' j ↦ quadObj x' (Qtilde j)) x) :
    IsDiscreteDROApproximation X P (fun x i ↦ quadObj x (Q i)) (1 / t) xTilde := by
  have hupper : ∀ j : J, ∀ i ∈ assignedCluster z j, Q i ≤ (1 / t) • Qtilde j := fun j i hi ↦ by
    have h1 := loewner_smul_mono (one_div_nonneg.mpr ht.le) (active_of_isMISDPFeasible hfeas hi).1
    rwa [smul_smul, one_div_mul_cancel ht.ne', one_smul] at h1
  simpa only [mul_one] using isDiscreteDROApproximation_quadObj_of_loewner_bounds hP_ne hP_prob
    (isIndexedPartition_assignedCluster hfeas.2.2.1).1 hQ hxTilde (one_div_pos.mpr ht) zero_lt_one
    hupper (fun j i hi ↦ by simpa only [one_smul] using (active_of_isMISDPFeasible hfeas hi).2) hmin

/-! ### 4. Spectral Heuristic Bounds, Repaired Guarantees, and `2 × 2` Counterexample -/

/-- Spectral sufficient criterion for Loewner dominance: `hA.maxEigenvalue ≤ hB.minEigenvalue`
implies `A ≤ B`. -/
theorem loewner_le_of_maxEigenvalue_le_minEigenvalue {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hle : hA.maxEigenvalue ≤ hB.minEigenvalue) : A ≤ B :=
  ((le_maxEigenvalue_smul_one hA).trans (smul_posSemidef_mono Matrix.PosSemidef.one hle)).trans
    (minEigenvalue_smul_one_le hB)

/-- Per-cluster upper spectral scaling factor $\alpha_j$. -/
noncomputable def eigClusterAlpha {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) (part : J → Set κ) (j : J) : ℝ :=
  sSup ((fun i ↦ (hQ i).isHermitian.maxEigenvalue / (hQt j).isHermitian.minEigenvalue) '' part j)
lemma eigClusterAlpha_def {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) (part : J → Set κ) (j : J) :
    eigClusterAlpha hQ hQt part j = sSup ((fun i ↦ (hQ i).isHermitian.maxEigenvalue /
      (hQt j).isHermitian.minEigenvalue) '' part j) := rfl

/-- Per-cluster lower spectral scaling factor $\beta_j$. -/
noncomputable def eigClusterBeta {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) (part : J → Set κ) (j : J) : ℝ :=
  sSup ((fun i ↦ (hQt j).isHermitian.maxEigenvalue / (hQ i).isHermitian.minEigenvalue) '' part j)
lemma eigClusterBeta_def {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) (part : J → Set κ) (j : J) :
    eigClusterBeta hQ hQt part j = sSup ((fun i ↦ (hQt j).isHermitian.maxEigenvalue /
      (hQ i).isHermitian.minEigenvalue) '' part j) := rfl
private lemma posDef_maxEigenvalue_pos {A : Matrix n n ℝ} (hA : A.PosDef) :
    0 < hA.isHermitian.maxEigenvalue :=
  hA.minEigenvalue_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue

/-- Strict positivity of `eigClusterAlpha` on any finite nonempty cluster `part j`. -/
theorem eigClusterAlpha_pos [Finite κ] {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) {part : J → Set κ} {j : J}
    (hne : (part j).Nonempty) : 0 < eigClusterAlpha hQ hQt part j :=
  let ⟨i₀, hi₀⟩ := hne
  (div_pos (posDef_maxEigenvalue_pos (hQ i₀)) (hQt j).minEigenvalue_pos).trans_le
    (le_csSup ((part j).toFinite.image _).bddAbove ⟨i₀, hi₀, rfl⟩)

/-- Strict positivity of `eigClusterBeta` on any finite nonempty cluster `part j`. -/
theorem eigClusterBeta_pos [Finite κ] {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) {part : J → Set κ} {j : J}
    (hne : (part j).Nonempty) : 0 < eigClusterBeta hQ hQt part j :=
  let ⟨i₀, hi₀⟩ := hne
  (div_pos (posDef_maxEigenvalue_pos (hQt j)) (hQ i₀).minEigenvalue_pos).trans_le
    (le_csSup ((part j).toFinite.image _).bddAbove ⟨i₀, hi₀, rfl⟩)

/-- Per-cluster Loewner upper bound `Q i ≤ eigClusterAlpha hQ hQt part j • Qtilde j`. -/
theorem loewner_le_eigClusterAlpha_smul [Finite κ] {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) {part : J → Set κ} {j : J} {i : κ}
    (hi : i ∈ part j) : Q i ≤ eigClusterAlpha hQ hQt part j • Qtilde j := by
  have hle : (hQ i).isHermitian.maxEigenvalue / (hQt j).isHermitian.minEigenvalue ≤
      eigClusterAlpha hQ hQt part j :=
    le_csSup ((part j).toFinite.image _).bddAbove ⟨i, hi, rfl⟩
  refine ((le_maxEigenvalue_smul_one (hQ i).isHermitian).trans
    (smul_posSemidef_mono Matrix.PosSemidef.one ((div_le_iff₀ (hQt j).minEigenvalue_pos).mp hle)))
    |>.trans ?_
  rw [← smul_smul]
  exact loewner_smul_mono (eigClusterAlpha_pos hQ hQt ⟨i, hi⟩).le
    (minEigenvalue_smul_one_le (hQt j).isHermitian)

/-- Per-cluster Loewner lower bound `Qtilde j ≤ eigClusterBeta hQ hQt part j • Q i`. -/
theorem loewner_le_eigClusterBeta_smul [Finite κ] {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) {part : J → Set κ} {j : J} {i : κ}
    (hi : i ∈ part j) : Qtilde j ≤ eigClusterBeta hQ hQt part j • Q i := by
  have hle : (hQt j).isHermitian.maxEigenvalue / (hQ i).isHermitian.minEigenvalue ≤
      eigClusterBeta hQ hQt part j :=
    le_csSup ((part j).toFinite.image _).bddAbove ⟨i, hi, rfl⟩
  refine ((le_maxEigenvalue_smul_one (hQt j).isHermitian).trans
    (smul_posSemidef_mono Matrix.PosSemidef.one ((div_le_iff₀ (hQ i).minEigenvalue_pos).mp hle)))
    |>.trans ?_
  rw [← smul_smul]
  exact loewner_smul_mono (eigClusterBeta_pos hQ hQt ⟨i, hi⟩).le
    (minEigenvalue_smul_one_le (hQ i).isHermitian)

/-- **Repaired spectral bound 1 (unrescaled representatives)**: unconditional product bound
`(sup'_j eigClusterAlpha j) * (sup'_j eigClusterBeta j)` for raw `Qtilde j`. -/
theorem quadDROWorstCase_le_eigCluster_sup_mul_sup [Fintype κ] [Fintype J] [Nonempty J]
    {P : Set (κ → ℝ)} (hP_ne : P.Nonempty) (hP_prob : ∀ p ∈ P, IsProbDist p)
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part) (hne : ∀ j : J, (part j).Nonempty)
    {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) {xTilde xStar : n → ℝ}
    (hopt : discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadObj x (Qtilde j)) xTilde ≤
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadObj x (Qtilde j)) xStar) :
    discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xTilde ≤
      (Finset.univ.sup' Finset.univ_nonempty (eigClusterAlpha hQ hQt part) *
        Finset.univ.sup' Finset.univ_nonempty (eigClusterBeta hQ hQt part)) *
        discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xStar := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hα := (eigClusterAlpha_pos hQ hQt (hne j₀)).trans_le
    (Finset.le_sup' (eigClusterAlpha hQ hQt part) (Finset.mem_univ j₀))
  have hβ := (eigClusterBeta_pos hQ hQt (hne j₀)).trans_le
    (Finset.le_sup' (eigClusterBeta hQ hQt part) (Finset.mem_univ j₀))
  exact quadDROWorstCase_le_mul_of_loewner_bounds hP_ne hP_prob hpart hα hβ
    (fun j i hi ↦ (loewner_le_eigClusterAlpha_smul hQ hQt hi).trans <|
      smul_posSemidef_mono (hQt j).posSemidef
        (Finset.le_sup' (eigClusterAlpha hQ hQt part) (Finset.mem_univ j)))
    (fun j i hi ↦ (loewner_le_eigClusterBeta_smul hQ hQt hi).trans <|
      smul_posSemidef_mono (hQ i).posSemidef
        (Finset.le_sup' (eigClusterBeta hQ hQt part) (Finset.mem_univ j))) hopt

/-- **Repaired spectral bound 2 (rescaled representatives)**: single-maximum bound
`sup'_j (eigClusterAlpha j * eigClusterBeta j)` on `(1 / eigClusterBeta j) • Qtilde j`. -/
theorem quadDROWorstCase_le_eigCluster_sup_prod_rescaled [Fintype κ] [Fintype J] [Nonempty J]
    {P : Set (κ → ℝ)} (hP_ne : P.Nonempty) (hP_prob : ∀ p ∈ P, IsProbDist p)
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part) (hne : ∀ j : J, (part j).Nonempty)
    {Q : κ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosDef)
    {Qtilde : J → Matrix n n ℝ} (hQt : ∀ j, (Qtilde j).PosDef) {xTilde xStar : n → ℝ}
    (hopt : discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadObj x ((1 / eigClusterBeta hQ hQt part j) • Qtilde j)) xTilde ≤
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadObj x ((1 / eigClusterBeta hQ hQt part j) • Qtilde j)) xStar) :
    discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xTilde ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ eigClusterAlpha hQ hQt part j * eigClusterBeta hQ hQt part j) *
        discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xStar := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let g := fun j ↦ eigClusterAlpha hQ hQt part j * eigClusterBeta hQ hQt part j
  have hpos : 0 < Finset.univ.sup' Finset.univ_nonempty g :=
    (mul_pos (eigClusterAlpha_pos hQ hQt (hne j₀)) (eigClusterBeta_pos hQ hQt (hne j₀))).trans_le
      (Finset.le_sup' g (Finset.mem_univ j₀))
  have hupper : ∀ j, ∀ i ∈ part j,
      Q i ≤ Finset.univ.sup' Finset.univ_nonempty g •
        ((1 / eigClusterBeta hQ hQt part j) • Qtilde j) := fun j i hi ↦ by
    have hβ := eigClusterBeta_pos hQ hQt (hne j)
    have h1 := loewner_le_eigClusterAlpha_smul hQ hQt hi
    rw [show eigClusterAlpha hQ hQt part j • Qtilde j =
        g j • ((1 / eigClusterBeta hQ hQt part j) • Qtilde j) by
      simp only [g, smul_smul]; congr 1; field_simp] at h1
    exact h1.trans <| smul_posSemidef_mono ((hQt j).posSemidef.smul (one_div_nonneg.mpr hβ.le))
      (Finset.le_sup' g (Finset.mem_univ j))
  have hlower : ∀ j, ∀ i ∈ part j,
      (1 / eigClusterBeta hQ hQt part j) • Qtilde j ≤ (1 : ℝ) • Q i := fun j i hi ↦ by
    have hβ := eigClusterBeta_pos hQ hQt (hne j)
    have h2 := loewner_smul_mono (one_div_nonneg.mpr hβ.le)
      (loewner_le_eigClusterBeta_smul hQ hQt hi)
    rwa [smul_smul, one_div_mul_cancel hβ.ne'] at h2
  simpa only [mul_one] using quadDROWorstCase_le_mul_of_loewner_bounds hP_ne hP_prob hpart hpos
    zero_lt_one hupper hlower hopt

end SpectralAndBigM

private lemma diag_fin_two_eigenvalues {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ hD : (Matrix.diagonal ![a, b]).PosDef,
      hD.isHermitian.minEigenvalue = min a b ∧ hD.isHermitian.maxEigenvalue = max a b := by
  have hD : (Matrix.diagonal ![a, b]).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simpa
  have hsymm : (Matrix.diagonal ![a, b]).IsSymm := Matrix.isSymm_diagonal ![a, b]
  have htr : (Matrix.diagonal ![a, b]).trace = a + b := by simp
  have hdisc : (Matrix.diagonal ![a, b]).trace ^ 2 - 4 * (Matrix.diagonal ![a, b]).det =
      (|a - b|) ^ 2 := by rw [htr, show (Matrix.diagonal ![a, b]).det = a * b by simp, sq_abs]; ring
  refine ⟨hD, ?_, ?_⟩
  · rw [show hD.isHermitian.minEigenvalue =
        (Matrix.isHermitian_iff_isSymm.mpr hsymm).minEigenvalue from rfl,
      Matrix.minEigenvalue_fin_two_of_isSymm hsymm, hdisc, Real.sqrt_sq (abs_nonneg _), htr,
      min_def]
    split_ifs with hle <;> [rw [abs_of_nonpos (sub_nonpos.mpr hle)];
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hle))]] <;> ring
  · rw [show hD.isHermitian.maxEigenvalue =
        (Matrix.isHermitian_iff_isSymm.mpr hsymm).maxEigenvalue from rfl,
      Matrix.maxEigenvalue_fin_two_of_isSymm hsymm, hdisc, Real.sqrt_sq (abs_nonneg _), htr,
      max_def]
    split_ifs with hle <;> [rw [abs_of_nonpos (sub_nonpos.mpr hle)];
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hle))]] <;> ring

/-- Explicit `2 × 2` counterexample showing that without per-cluster rescaling, the worst-case
ratio of an optimal solution of the reduced quadratic DRO problem can strictly exceed
`max_j (α_j β_j)`: `xTilde = ![1, 0]` uniquely minimizes the reduced problem (`20/11 < 81/22`),
`max_j (α_j β_j) = 4`, yet `41/11 > 4 * (81/100)` (`4100/891 > 4`). -/
theorem exists_unrescaled_eig_max_prod_lt_ratio :
    let part : Fin 2 → Set (Fin 2) := ![({0} : Set (Fin 2)), ({1} : Set (Fin 2))]
    let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, Matrix.diagonal ![4, 1]]
    let Qtilde : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Matrix.diagonal ![10, 40], 1]
    let p₀ : Fin 2 → ℝ := ![1 / 11, 10 / 11]; let P : Set (Fin 2 → ℝ) := {p₀}
    let xTilde : Fin 2 → ℝ := ![1, 0]; let xAlt : Fin 2 → ℝ := ![0, 9 / 10]
    let X : Set (Fin 2 → ℝ) := {xTilde, xAlt}
    ∃ (hQ : ∀ i, (Q i).PosDef) (hQt : ∀ j, (Qtilde j).PosDef),
      IsIndexedPartition Set.univ part ∧ (∀ j, (part j).Nonempty) ∧ IsProbDist p₀ ∧ xTilde ∈ X ∧
      eigClusterAlpha hQ hQt part 0 = 1 / 10 ∧ eigClusterBeta hQ hQt part 0 = 40 ∧
      eigClusterAlpha hQ hQt part 1 = 4 ∧ eigClusterBeta hQ hQt part 1 = 1 ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ eigClusterAlpha hQ hQt part j * eigClusterBeta hQ hQt part j) = 4 ∧
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadObj x (Qtilde j)) xTilde = 20 / 11 ∧
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadObj x (Qtilde j)) xAlt = 81 / 22 ∧
      (∀ x ∈ X, x ≠ xTilde →
        discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
          (fun x' j ↦ quadObj x' (Qtilde j)) xTilde <
        discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
          (fun x' j ↦ quadObj x' (Qtilde j)) x) ∧
      discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xTilde = 41 / 11 ∧
      discreteDROOptVal X P (fun x i ↦ quadObj x (Q i)) = 81 / 100 ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ eigClusterAlpha hQ hQt part j * eigClusterBeta hQ hQt part j) *
        discreteDROOptVal X P (fun x i ↦ quadObj x (Q i)) <
        discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xTilde := by
  intro part Q Qtilde p₀ P xTilde xAlt X
  obtain ⟨hD10, hmin10, hmax10⟩ := diag_fin_two_eigenvalues (a := 10) (b := 40)
    (by norm_num) (by norm_num)
  obtain ⟨hD41, hmin41, hmax41⟩ := diag_fin_two_eigenvalues (a := 4) (b := 1)
    (by norm_num) (by norm_num)
  norm_num at hmin10 hmax10 hmin41 hmax41
  have hQ : ∀ i, (Q i).PosDef := fun i ↦ by fin_cases i; exacts [Matrix.PosDef.one, hD41]
  have hQt : ∀ j, (Qtilde j).PosDef := fun j ↦ by fin_cases j; exacts [hD10, Matrix.PosDef.one]
  have hpart : IsIndexedPartition Set.univ part := isIndexedPartition_iff.mpr
    ⟨by ext i; fin_cases i <;> simp [part], fun j₁ j₂ hjne ↦ Set.disjoint_left.mpr fun i h₁ h₂ ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;>
        first | exact hjne rfl | (fin_cases i <;> simp [part] at h₁ h₂)⟩
  have hne : ∀ j, (part j).Nonempty := fun j ↦ by
    fin_cases j <;> [exact ⟨0, by simp [part]⟩; exact ⟨1, by simp [part]⟩]
  have hp₀ : IsProbDist p₀ := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], by norm_num [Fin.sum_univ_two, p₀]⟩
  have hα0 : eigClusterAlpha hQ hQt part 0 = 1 / 10 := by
    rw [eigClusterAlpha_def, show part 0 = {0} from rfl, Set.image_singleton, csSup_singleton,
      show (hQ 0).isHermitian.maxEigenvalue = 1 from Matrix.IsHermitian.maxEigenvalue_one,
      show (hQt 0).isHermitian.minEigenvalue = 10 from hmin10]
  have hβ0 : eigClusterBeta hQ hQt part 0 = 40 := by
    rw [eigClusterBeta_def, show part 0 = {0} from rfl, Set.image_singleton, csSup_singleton,
      show (hQt 0).isHermitian.maxEigenvalue = 40 from hmax10,
      show (hQ 0).isHermitian.minEigenvalue = 1 from Matrix.IsHermitian.minEigenvalue_one, div_one]
  have hα1 : eigClusterAlpha hQ hQt part 1 = 4 := by
    rw [eigClusterAlpha_def, show part 1 = {1} from rfl, Set.image_singleton, csSup_singleton,
      show (hQ 1).isHermitian.maxEigenvalue = 4 from hmax41,
      show (hQt 1).isHermitian.minEigenvalue = 1 from Matrix.IsHermitian.minEigenvalue_one, div_one]
  have hβ1 : eigClusterBeta hQ hQt part 1 = 1 := by
    rw [eigClusterBeta_def, show part 1 = {1} from rfl, Set.image_singleton, csSup_singleton,
      show (hQt 1).isHermitian.maxEigenvalue = 1 from Matrix.IsHermitian.maxEigenvalue_one,
      show (hQ 1).isHermitian.minEigenvalue = 1 from hmin41, div_one]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ eigClusterAlpha hQ hQt part j * eigClusterBeta hQ hQt part j) = 4 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> [rw [hα0, hβ0]; rw [hα1, hβ1]] <;>
        norm_num
    · have hle := Finset.le_sup'
        (fun j ↦ eigClusterAlpha hQ hQt part j * eigClusterBeta hQ hQt part j)
        (Finset.mem_univ (1 : Fin 2))
      rw [hα1, hβ1] at hle; linarith
  have hPtilde : reducedDiscreteAmbiguitySet P part = {p₀} := by
    have hagg : aggDiscreteProb part p₀ = p₀ := by
      ext j; fin_cases j <;> simp [aggDiscreteProb_apply, part, p₀]
    rw [reducedDiscreteAmbiguitySet_def]; simp [P, hagg]
  have hev : ∀ (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      discreteDROWorstCase {p₀} (fun x' k ↦ quadObj x' (M k)) x =
        ∑ k, p₀ k * quadObj x (M k) := fun M x ↦ by
    rw [discreteDROWorstCase_singleton, discreteExpectedCost_def]
  have hredTilde : discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
      (fun x j ↦ quadObj x (Qtilde j)) xTilde = 20 / 11 := by
    rw [hPtilde, hev]
    norm_num [Fin.sum_univ_two, p₀, xTilde, Qtilde, quadObj_apply, Matrix.mulVec, dotProduct]
  have hredAlt : discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
      (fun x j ↦ quadObj x (Qtilde j)) xAlt = 81 / 22 := by
    rw [hPtilde, hev]
    norm_num [Fin.sum_univ_two, p₀, xAlt, Qtilde, quadObj_apply, Matrix.mulVec, dotProduct]
  have horigTilde : discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xTilde = 41 / 11 := by
    rw [hev]; norm_num [Fin.sum_univ_two, p₀, xTilde, Q, quadObj_apply, Matrix.mulVec, dotProduct]
  have horigAlt : discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) xAlt = 81 / 100 := by
    rw [hev]; norm_num [Fin.sum_univ_two, p₀, xAlt, Q, quadObj_apply, Matrix.mulVec, dotProduct]
  have hoptVal : discreteDROOptVal X P (fun x i ↦ quadObj x (Q i)) = 81 / 100 := by
    rw [discreteDROOptVal_def]
    have himg : discreteDROWorstCase P (fun x i ↦ quadObj x (Q i)) '' X = {41 / 11, 81 / 100} := by
      ext v; simp only [X, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩; exacts [Or.inl horigTilde, Or.inr horigAlt],
        by rintro (rfl | rfl); exacts [⟨xTilde, Or.inl rfl, horigTilde⟩,
          ⟨xAlt, Or.inr rfl, horigAlt⟩]⟩
    rw [himg, csInf_pair]; norm_num
  refine ⟨hQ, hQt, hpart, hne, hp₀, Set.mem_insert xTilde _, hα0, hβ0, hα1, hβ1, hsup,
    hredTilde, hredAlt, ?_, horigTilde, hoptVal, ?_⟩
  · rintro x (rfl | rfl) hne_x
    exacts [False.elim (hne_x rfl), by rw [hredTilde, hredAlt]; norm_num]
  · rw [hsup, hoptVal, horigTilde]; norm_num

/-! ### 5. Combined Quadratic-Plus-Linear DRO, Evaluation Metrics, and Markowitz Portfolio DRO -/

/-- Combined convex quadratic-plus-linear objective $f(x, Q, s) = x^\top Q x + s^\top x$. -/
def quadLinearObj {n : Type*} [Fintype n] (x : n → ℝ) (Q : Matrix n n ℝ) (s : n → ℝ) : ℝ :=
  quadObj x Q + s ⬝ᵥ x
@[simp, grind =]
lemma quadLinearObj_apply {n : Type*} [Fintype n] (x : n → ℝ) (Q : Matrix n n ℝ) (s : n → ℝ) :
    quadLinearObj x Q s = quadObj x Q + s ⬝ᵥ x := rfl

/-- Pointwise scaling bound for `quadLinearObj` on `0 ≤ x` under `Q₁ ≤ c • Q₂` and `s₁ ≤ c • s₂`. -/
theorem quadLinearObj_le_mul_of_bounds {n : Type*} [Fintype n] {x : n → ℝ} (hx : 0 ≤ x)
    {Q₁ Q₂ : Matrix n n ℝ} {s₁ s₂ : n → ℝ} {c : ℝ} (hQ : Q₁ ≤ c • Q₂) (hs : s₁ ≤ c • s₂) :
    quadLinearObj x Q₁ s₁ ≤ c * quadLinearObj x Q₂ s₂ := by
  have h1 := quadObj_le_mul_of_loewner_le hQ x
  have h2 : s₁ ⬝ᵥ x ≤ c * (s₂ ⬝ᵥ x) :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hs i) (hx i)).trans_eq
      ((smul_dotProduct c s₂ x).trans (smul_eq_mul _ _))
  rw [quadLinearObj_apply, quadLinearObj_apply, mul_add]; linarith

/-- Discrete `(α * β)`-approximation bound for $x^\top Q_i x + s_i^\top x$ over
`X ⊆ {x | 0 ≤ x}`. -/
theorem quadLinearDROWorstCase_le_mul_of_bounds {n κ J : Type*} [Fintype n] [Fintype κ] [Fintype J]
    {X : Set (n → ℝ)} (hX_nonneg : X ⊆ {x : n → ℝ | 0 ≤ x}) {P : Set (κ → ℝ)} (hP_ne : P.Nonempty)
    (hP_prob : ∀ p ∈ P, IsProbDist p) {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {Q : κ → Matrix n n ℝ} {Qtilde : J → Matrix n n ℝ} {s : κ → n → ℝ} {sTilde : J → n → ℝ}
    {xTilde xStar : n → ℝ} (hxTilde : xTilde ∈ X) (hxStar : xStar ∈ X) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hQ_upper : ∀ j, ∀ i ∈ part j, Q i ≤ α • Qtilde j)
    (hQ_lower : ∀ j, ∀ i ∈ part j, Qtilde j ≤ β • Q i)
    (hs_upper : ∀ j, ∀ i ∈ part j, s i ≤ α • sTilde j)
    (hs_lower : ∀ j, ∀ i ∈ part j, sTilde j ≤ β • s i)
    (hopt : discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadLinearObj x (Qtilde j) (sTilde j)) xTilde ≤
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P part)
        (fun x j ↦ quadLinearObj x (Qtilde j) (sTilde j)) xStar) :
    discreteDROWorstCase P (fun x i ↦ quadLinearObj x (Q i) (s i)) xTilde ≤
      (α * β) * discreteDROWorstCase P (fun x i ↦ quadLinearObj x (Q i) (s i)) xStar :=
  discreteDROWorstCase_le_mul_of_cluster_bounds hP_ne hP_prob hpart hα.le hβ.le
    (fun j i hi ↦ quadLinearObj_le_mul_of_bounds (hX_nonneg hxTilde)
      (hQ_upper j i hi) (hs_upper j i hi))
    (fun j i hi ↦ quadLinearObj_le_mul_of_bounds (hX_nonneg hxStar)
      (hQ_lower j i hi) (hs_lower j i hi)) hopt

/-- Realized approximation factor `discreteDROWorstCase P f xTilde / discreteDROOptVal X P f`. -/
noncomputable def approxFactor {α κ : Type*} [Fintype κ]
    (X : Set α) (P : Set (κ → ℝ)) (f : α → κ → ℝ) (xTilde : α) : ℝ :=
  discreteDROWorstCase P f xTilde / discreteDROOptVal X P f
@[simp, grind =]
lemma approxFactor_apply {α κ : Type*} [Fintype κ]
    (X : Set α) (P : Set (κ → ℝ)) (f : α → κ → ℝ) (xTilde : α) :
    approxFactor X P f xTilde = discreteDROWorstCase P f xTilde / discreteDROOptVal X P f := rfl

/-- Two-sided bounds `1 ≤ approxFactor X P f xTilde ≤ c` when `discreteDROOptVal X P f > 0`. -/
theorem approxFactor_mem_Icc_of_isDiscreteDROApproximation {α κ : Type*} [Fintype κ]
    {X : Set α} {P : Set (κ → ℝ)} {f : α → κ → ℝ} (hbdd : BddBelow (discreteDROWorstCase P f '' X))
    (hpos : 0 < discreteDROOptVal X P f) {c : ℝ} {xTilde : α}
    (happrox : IsDiscreteDROApproximation X P f c xTilde) :
    1 ≤ approxFactor X P f xTilde ∧ approxFactor X P f xTilde ≤ c := by
  rw [isDiscreteDROApproximation_iff] at happrox; rw [approxFactor_apply]
  have hge : discreteDROOptVal X P f ≤ discreteDROWorstCase P f xTilde := by
    rw [discreteDROOptVal_def]; exact csInf_le hbdd ⟨xTilde, happrox.1, rfl⟩
  exact ⟨(one_le_div hpos).mpr hge, (div_le_iff₀ hpos).mpr happrox.2.2⟩

/-- Scenario reduction factor $\mathrm{SRF} = |\mathcal{S}| / |\tilde{\mathcal{S}}|$. -/
noncomputable def scenReductionFactor (κ J : Type*) [Fintype κ] [Fintype J] : ℝ :=
  (Fintype.card κ : ℝ) / (Fintype.card J : ℝ)
lemma scenReductionFactor_def (κ J : Type*) [Fintype κ] [Fintype J] :
    scenReductionFactor κ J = (Fintype.card κ : ℝ) / (Fintype.card J : ℝ) := rfl

/-- Across any partition of `Set.univ` into nonempty clusters on `[Nonempty J]`,
`1 ≤ scenReductionFactor κ J`. -/
theorem one_le_scenReductionFactor_of_partition {κ J : Type*} [Fintype κ] [Fintype J] [Nonempty J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    (hne : ∀ j : J, (part j).Nonempty) : 1 ≤ scenReductionFactor κ J := by
  classical
  let rep : J → κ := fun j ↦ (hne j).some
  have hmem : ∀ j, rep j ∈ part j := fun j ↦ (hne j).some_mem
  have hinj : Function.Injective rep := fun j₁ j₂ heq ↦ by
    by_contra hjne
    exact Set.disjoint_left.mp ((isIndexedPartition_iff.mp hpart).2 hjne)
      (hmem j₁) (heq.symm ▸ hmem j₂)
  rw [scenReductionFactor_def, one_le_div (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Fintype.card_le_of_injective rep hinj

/-- Markowitz portfolio feasible set over risk-free `none` (`μ₀`) and risky `some i`
(`μ : n → ℝ`). -/
def markowitzFeasibleSet {n : Type*} [Fintype n] (μ₀ : ℝ) (μ : n → ℝ) (R : ℝ) :
    Set (Option n → ℝ) :=
  {ω | 0 ≤ ω ∧ ∑ k : Option n, ω k = 1 ∧ R ≤ μ₀ * ω none + μ ⬝ᵥ (fun i ↦ ω (some i))}
lemma markowitzFeasibleSet_def {n : Type*} [Fintype n] (μ₀ : ℝ) (μ : n → ℝ) (R : ℝ) :
    markowitzFeasibleSet μ₀ μ R =
      {ω | 0 ≤ ω ∧ ∑ k : Option n, ω k = 1 ∧ R ≤ μ₀ * ω none + μ ⬝ᵥ (fun i ↦ ω (some i))} := rfl
@[simp, grind =]
lemma mem_markowitzFeasibleSet_iff {n : Type*} [Fintype n]
    {μ₀ : ℝ} {μ : n → ℝ} {R : ℝ} {ω : Option n → ℝ} :
    ω ∈ markowitzFeasibleSet μ₀ μ R ↔
      0 ≤ ω ∧ ∑ k : Option n, ω k = 1 ∧ R ≤ μ₀ * ω none + μ ⬝ᵥ (fun i ↦ ω (some i)) := Iff.rfl

/-- Every feasible Markowitz portfolio is coordinatewise nonnegative (`ω ≥ 0`). -/
theorem markowitzFeasibleSet_subset_nonneg {n : Type*} [Fintype n] (μ₀ : ℝ) (μ : n → ℝ) (R : ℝ) :
    markowitzFeasibleSet μ₀ μ R ⊆ {ω : Option n → ℝ | 0 ≤ ω} := fun _ hω ↦ hω.1

/-- Nonemptiness of `markowitzFeasibleSet μ₀ μ R` whenever `R ≤ μ₀` or `∃ i, R ≤ μ i`. -/
theorem markowitzFeasibleSet_nonempty {n : Type*} [Fintype n]
    (μ₀ : ℝ) (μ : n → ℝ) (R : ℝ) (hR : R ≤ μ₀ ∨ ∃ i : n, R ≤ μ i) :
    (markowitzFeasibleSet μ₀ μ R).Nonempty := by
  classical
  rcases hR with h0 | ⟨i₀, hi₀⟩
  · refine ⟨Pi.single none 1, mem_markowitzFeasibleSet_iff.mpr ⟨fun k ↦ ?_, by simp, ?_⟩⟩
    · rcases k with _ | i <;> simp
    · rw [show (fun i : n ↦ (Pi.single none (1 : ℝ) : Option n → ℝ) (some i)) = 0 by ext; simp,
        dotProduct_zero, add_zero, Pi.single_eq_same, mul_one]; exact h0
  · refine ⟨Pi.single (some i₀) 1, mem_markowitzFeasibleSet_iff.mpr ⟨?_, by simp, ?_⟩⟩
    · rintro (_ | i); exacts [by simp, by by_cases h : i = i₀ <;> simp [h]]
    · rw [show (Pi.single (some i₀) (1 : ℝ) : Option n → ℝ) none = 0 by simp, mul_zero, zero_add,
        show (fun i : n ↦ (Pi.single (some i₀) (1 : ℝ) : Option n → ℝ) (some i)) = Pi.single i₀ 1
          by ext; simp [Pi.single_apply], dotProduct_single_one]; exact hi₀

/-- Block-diagonal covariance embedding on `Option n` placing `0` on `none` and `S` on `some i`. -/
def markowitzCovMatrix {n : Type*} (S : Matrix n n ℝ) : Matrix (Option n) (Option n) ℝ :=
  Matrix.of fun k₁ k₂ ↦ match k₁, k₂ with | some i, some j => S i j | _, _ => 0
lemma markowitzCovMatrix_def {n : Type*} (S : Matrix n n ℝ) :
    markowitzCovMatrix S =
      Matrix.of fun k₁ k₂ ↦ match k₁, k₂ with | some i, some j => S i j | _, _ => 0 := rfl

/-- Evaluating `quadObj ω (markowitzCovMatrix S)` recovers risky-asset portfolio variance. -/
theorem quadObj_markowitzCovMatrix {n : Type*} [Fintype n]
    (ω : Option n → ℝ) (S : Matrix n n ℝ) :
    quadObj ω (markowitzCovMatrix S) = quadObj (fun i ↦ ω (some i)) S := by
  simp [quadObj_apply, markowitzCovMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option]
private lemma markowitzCovMatrix_le_smul {n : Type*} [Finite n]
    {S₁ S₂ : Matrix n n ℝ} {c : ℝ} (hle : S₁ ≤ c • S₂) :
    markowitzCovMatrix S₁ ≤ c • markowitzCovMatrix S₂ := by
  cases nonempty_fintype n; have hpsd := Matrix.le_iff.mp hle
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ω ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    have hsymm := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
    ext (⟨⟩ | i) (⟨⟩ | j) <;> simp only [markowitzCovMatrix, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero, sub_self]
    exact congrFun (congrFun hsymm.eq i) j
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, ← quadObj_apply, quadObj_markowitzCovMatrix, sub_nonneg]
    exact quadObj_le_mul_of_loewner_le hle (fun i ↦ ω (some i))

/-- Direct instantiation of the quadratic DRO `(α * β)`-approximation guarantee on Markowitz
portfolio optimization over `markowitzFeasibleSet μ₀ μ R` with box ambiguity reduction. -/
theorem isDiscreteDROApproximation_markowitz {n κ J : Type*} [Fintype n] [Nonempty n] [Fintype κ]
    [Fintype J] {μ₀ R : ℝ} {μ : n → ℝ} {l u : κ → ℝ} (hl0 : 0 ≤ l) (hlu : l ≤ u)
    (hne_box : (boxAmbiguitySet l u).Nonempty) {part : J → Set κ}
    (hpart : IsIndexedPartition Set.univ part) {S : κ → Matrix n n ℝ} (hS : ∀ i, (S i).PosDef)
    {Stilde : J → Matrix n n ℝ} {ωTilde : Option n → ℝ} (hω : ωTilde ∈ markowitzFeasibleSet μ₀ μ R)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hupper : ∀ j, ∀ i ∈ part j, S i ≤ α • Stilde j)
    (hlower : ∀ j, ∀ i ∈ part j, Stilde j ≤ β • S i)
    (hmin : ∀ ω ∈ markowitzFeasibleSet μ₀ μ R,
      discreteDROWorstCase (boxAmbiguitySet (clusterMatrix part *ᵥ l) (clusterMatrix part *ᵥ u))
        (fun ω' j ↦ quadObj ω' (markowitzCovMatrix (Stilde j))) ωTilde ≤
      discreteDROWorstCase (boxAmbiguitySet (clusterMatrix part *ᵥ l) (clusterMatrix part *ᵥ u))
        (fun ω' j ↦ quadObj ω' (markowitzCovMatrix (Stilde j))) ω) :
    IsDiscreteDROApproximation (markowitzFeasibleSet μ₀ μ R) (boxAmbiguitySet l u)
      (fun ω i ↦ quadObj ω (markowitzCovMatrix (S i))) (α * β) ωTilde := by
  have _ : Nonempty κ := let ⟨p₀, hp₀⟩ := hne_box; (mem_boxAmbiguitySet_iff.mp hp₀).1.nonempty
  have h1 := one_le_mul_of_loewner_bounds hpart hS hα.le hupper hlower
  have hbox_eq := reducedDiscreteAmbiguitySet_boxAmbiguitySet hpart hl0 hlu
  rw [isDiscreteDROApproximation_iff, discreteDROOptVal_def, ← div_le_iff₀' (mul_pos hα hβ)]
  refine ⟨hω, h1, le_csInf ⟨_, ωTilde, hω, rfl⟩ fun _ ⟨ω, hω', hEq⟩ ↦ hEq ▸ ?_⟩
  rw [div_le_iff₀' (mul_pos hα hβ)]
  refine quadDROWorstCase_le_mul_of_loewner_bounds hne_box
    (fun p hp ↦ (mem_boxAmbiguitySet_iff.mp hp).1) hpart hα hβ
    (fun j i hi ↦ markowitzCovMatrix_le_smul (hupper j i hi))
    (fun j i hi ↦ markowitzCovMatrix_le_smul (hlower j i hi)) ?_
  rw [hbox_eq]; exact hmin ω hω'

end Papers.arxiv_2503_11484
