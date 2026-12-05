module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_18330/README.md. -/

public import Papers.arxiv_2512_18330.GapFunction

/-!
# Concrete Non-Monotone Witness and Numerical Example Analysis

This module serves two roles for `arXiv:2512.18330v1`:

1. **Joint intended-domain non-vacuity**: `Papers.arxiv_2512_18330.nonmonotoneGame` constructs a
   concrete 2-player, 2-dimensional quadratic GNE game with distinct individual coupling
   constraints (`A 0 ≠ A 1`), standing symmetry and diagonal positive semidefiniteness
   (`IsStandingGame`), an explicit KKT/GNE solution (`HasGNE`), positive PL modulus (`0 < muF`),
   and a pair of jointly feasible actions violating pseudo-gradient monotonicity
   (`∑ i, ⟪∇_{x^i} J_i(x) - ∇_{x^i} J_i(y), x^i - y^i⟫ < 0`).
2. **Formal verification and errata analysis of the printed numerical example**:
   `Papers.arxiv_2512_18330.section4Game` encodes the 2-player numerical game from the numerical
   example section of `arXiv:2512.18330v1` (`Q₁`, `r₁`, `A₁`, `b₁`, `Q₂`, `r₂`, `A₂`, `b₂`). We
   prove that it satisfies `IsStandingGame` and `0 < muF`, refute the printed claim that
   `(1, 2, 3, 4)` is a GNE, compute and verify the unique KKT/GNE solution
   `(44/39, 73/39, 112/39, 161/39)` with dual multipliers `(-50/39, 25/39, -40/39)`, and prove that
   its pseudo-gradient is in fact `4`-strongly monotone rather than non-monotone.

## Main declarations

- `Papers.arxiv_2512_18330.pair22`, `Papers.arxiv_2512_18330.mat22`,
  `Papers.arxiv_2512_18330.mkAction22`, `Papers.arxiv_2512_18330.mkDual21`.
- `Papers.arxiv_2512_18330.nonmonotoneGame`, `Papers.arxiv_2512_18330.nonmonotoneWitness`,
  `Papers.arxiv_2512_18330.isStandingGame_nonmonotoneGame`,
  `Papers.arxiv_2512_18330.hasGNE_nonmonotoneGame`,
  `Papers.arxiv_2512_18330.stackedMatrix_ne_zero_nonmonotoneGame`,
  `Papers.arxiv_2512_18330.muF_pos_nonmonotoneGame`,
  `Papers.arxiv_2512_18330.not_monotone_pseudogradient_nonmonotoneGame`.
- `Papers.arxiv_2512_18330.section4Game`, `Papers.arxiv_2512_18330.paperClaimVec`,
  `Papers.arxiv_2512_18330.trueSolVec`, `Papers.arxiv_2512_18330.trueDualVec`,
  `Papers.arxiv_2512_18330.isStandingGame_section4Game`,
  `Papers.arxiv_2512_18330.not_isGNE_paperClaim_section4Game`,
  `Papers.arxiv_2512_18330.isGNE_trueSol_section4Game`,
  `Papers.arxiv_2512_18330.eq_trueSol_of_isGNE_section4Game`,
  `Papers.arxiv_2512_18330.stronglyMonotone_pseudogradient_section4Game`.

## Source correspondence

Anchored to `main.tex` (compiled section `"A numerical example"`):

- Standing assumptions and KKT/PL framework (`\label{assum:standing}`, `\eqref{eq:PL}`,
  `\eqref{eq:mu}`): jointly inhabited on a genuine
  non-monotone game with individual coupling constraints by
  `Papers.arxiv_2512_18330.nonmonotoneGame`.
- Printed numerical example (`Q₁`, `r₁`, `k₁`, `A₁`, `b₁`, `Q₂`, `r₂`, `k₂`, `A₂`, `b₂`):
  `Papers.arxiv_2512_18330.section4Game`,
  `Papers.arxiv_2512_18330.isStandingGame_section4Game`,
  `Papers.arxiv_2512_18330.not_isGNE_paperClaim_section4Game`,
  `Papers.arxiv_2512_18330.isGNE_trueSol_section4Game`,
  `Papers.arxiv_2512_18330.eq_trueSol_of_isGNE_section4Game`,
  `Papers.arxiv_2512_18330.stronglyMonotone_pseudogradient_section4Game`.

## Formalization Notes

In `arXiv:2512.18330v1`, the numerical example (`section4Game`) exhibits two statement
discrepancies: (1) `(1, 2, 3, 4)` does not satisfy the KKT conditions for any dual multiplier
(the third stationarity component equals `5/2 + λ₂₁` while the fourth equals `λ₂₁`) and
therefore is not a GNE, the unique GNE being `(44/39, 73/39, 112/39, 161/39)` with dual
multipliers `(-50/39, 25/39, -40/39)`; (2) the pseudo-gradient of `section4Game` is `4`-strongly
monotone everywhere on `ℝ⁴`, rather than non-monotone.
-/

@[expose] public section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2512_18330

/-! ### Part 1: Concrete Block Matrix and Vector Constructors -/

/-- Index a four-entry tuple `(a₀, a₁, a₂, a₃)` by `Fin 2 × Fin 2`. -/
def pair22 {α : Type*} (a₀ a₁ a₂ a₃ : α) (p : Fin 2 × Fin 2) : α :=
  if p.1 = 0 then (if p.2 = 0 then a₀ else a₁)
  else (if p.2 = 0 then a₂ else a₃)

@[simp] theorem pair22_00 {α : Type*} (a₀ a₁ a₂ a₃ : α) :
    pair22 a₀ a₁ a₂ a₃ (0, 0) = a₀ := by simp [pair22]
@[simp] theorem pair22_01 {α : Type*} (a₀ a₁ a₂ a₃ : α) :
    pair22 a₀ a₁ a₂ a₃ (0, 1) = a₁ := by simp [pair22]
@[simp] theorem pair22_10 {α : Type*} (a₀ a₁ a₂ a₃ : α) :
    pair22 a₀ a₁ a₂ a₃ (1, 0) = a₂ := by simp [pair22]
@[simp] theorem pair22_11 {α : Type*} (a₀ a₁ a₂ a₃ : α) :
    pair22 a₀ a₁ a₂ a₃ (1, 1) = a₃ := by simp [pair22]

/-- Construct a `(2 × 2) × (2 × 2)` real matrix from four four-entry rows. -/
def mat22 (r₀ r₁ r₂ r₃ : Fin 2 × Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of (pair22 r₀ r₁ r₂ r₃)

@[simp] theorem mat22_apply (r₀ r₁ r₂ r₃ : Fin 2 × Fin 2 → ℝ) (i j : Fin 2 × Fin 2) :
    mat22 r₀ r₁ r₂ r₃ i j = pair22 r₀ r₁ r₂ r₃ i j := rfl

private theorem matrix_of_apply {α β : Type*} (f : α → β → ℝ) (i : α) (j : β) :
    (Matrix.of f) i j = f i j := rfl

/-- Construct an action profile in `ActionSpace 2 2` from four real coordinates. -/
noncomputable def mkAction22 (x₀ x₁ x₂ x₃ : ℝ) : ActionSpace 2 2 :=
  WithLp.toLp 2 (pair22 x₀ x₁ x₂ x₃)

@[simp] theorem mkAction22_apply (x₀ x₁ x₂ x₃ : ℝ) (p : Fin 2 × Fin 2) :
    mkAction22 x₀ x₁ x₂ x₃ p = pair22 x₀ x₁ x₂ x₃ p := rfl

/-- Construct a `DualSpace ![2, 1]` vector from three real multipliers `(λ₁₁, λ₁₂, λ₂₁)`. -/
noncomputable def mkDual21 (a₀ a₁ b₀ : ℝ) : DualSpace ![2, 1] :=
  WithLp.toLp 2 fun q ↦
    if q.1 = 0 then (if q.2.1 = 0 then a₀ else a₁) else b₀

@[simp] theorem mkDual21_apply (a₀ a₁ b₀ : ℝ) (q : Σ i : Fin 2, Fin (![2, 1] i)) :
    mkDual21 a₀ a₁ b₀ q =
      if q.1 = 0 then (if q.2.1 = 0 then a₀ else a₁) else b₀ := rfl

private theorem H_apply_of_isSymm {n d : ℕ} {m : Fin n → ℕ} (Γ : QuadraticGNEGame n d m)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) (a : Fin d) (p : Fin n × Fin d) :
    Γ.H i a p = Γ.Q i (i, a) p := by
  rw [Γ.H_apply, show Γ.Q i p (i, a) = Γ.Q i (i, a) p from congr_fun (congr_fun hQ (i, a)) p]
  ring

private theorem posSemidef_fin2_of_quad_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm)
    (hquad : ∀ x₀ x₁ : ℝ, 0 ≤ x₀ * (M 0 0 * x₀ + M 0 1 * x₁) +
      x₁ * (M 1 0 * x₀ + M 1 1 * x₁)) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun v ↦ ?_⟩
  simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hquad (v 0) (v 1)

private theorem toEuclideanLin_fin22_apply {α : Type*}
    (M : Matrix α (Fin 2 × Fin 2) ℝ) (x : ActionSpace 2 2) (r : α) :
    M.toEuclideanLin x r =
      M r (0, 0) * x (0, 0) + M r (0, 1) * x (0, 1) +
        (M r (1, 0) * x (1, 0) + M r (1, 1) * x (1, 1)) := by
  simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem gradLagrangianBlock_apply_fin1 {m : Fin 2 → ℕ}
    (Γ : QuadraticGNEGame 2 2 m) (i : Fin 2) (hm : m i = 1) (x : ActionSpace 2 2)
    (lam : DualSpace m) (a : Fin 2) :
    Γ.gradLagrangianBlock i x (dualBlock lam i) a =
      Γ.H i a (0, 0) * x (0, 0) + Γ.H i a (0, 1) * x (0, 1) +
        (Γ.H i a (1, 0) * x (1, 0) + Γ.H i a (1, 1) * x (1, 1)) +
        Γ.r i (i, a) + Γ.A i ⟨0, by omega⟩ (i, a) * lam ⟨i, ⟨0, by omega⟩⟩ := by
  rw [Γ.gradLagrangianBlock_def, Γ.gradCostBlock_def]
  change ((Γ.H i).toEuclideanLin x a + Γ.r i (i, a)) +
    ((Γ.blockA i)ᵀ.toEuclideanLin (dualBlock lam i)) a = _
  rw [toEuclideanLin_fin22_apply]
  have hsum : ((Γ.blockA i)ᵀ.toEuclideanLin (dualBlock lam i)) a =
      Γ.A i ⟨0, by omega⟩ (i, a) * lam ⟨i, ⟨0, by omega⟩⟩ := by
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, QuadraticGNEGame.blockA_apply, dualBlock_apply]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro j _ hj
      exfalso; apply hj; ext; omega
    · intro hmem; exfalso; exact hmem (Finset.mem_univ _)
  rw [hsum]

private theorem gradLagrangianBlock_apply_fin2 {m : Fin 2 → ℕ}
    (Γ : QuadraticGNEGame 2 2 m) (i : Fin 2) (hm : m i = 2) (x : ActionSpace 2 2)
    (lam : DualSpace m) (a : Fin 2) :
    Γ.gradLagrangianBlock i x (dualBlock lam i) a =
      Γ.H i a (0, 0) * x (0, 0) + Γ.H i a (0, 1) * x (0, 1) +
        (Γ.H i a (1, 0) * x (1, 0) + Γ.H i a (1, 1) * x (1, 1)) +
        Γ.r i (i, a) +
        (Γ.A i ⟨0, by omega⟩ (i, a) * lam ⟨i, ⟨0, by omega⟩⟩ +
         Γ.A i ⟨1, by omega⟩ (i, a) * lam ⟨i, ⟨1, by omega⟩⟩) := by
  rw [Γ.gradLagrangianBlock_def, Γ.gradCostBlock_def]
  change ((Γ.H i).toEuclideanLin x a + Γ.r i (i, a)) +
    ((Γ.blockA i)ᵀ.toEuclideanLin (dualBlock lam i)) a = _
  rw [toEuclideanLin_fin22_apply]
  have hsum : ((Γ.blockA i)ᵀ.toEuclideanLin (dualBlock lam i)) a =
      Γ.A i ⟨0, by omega⟩ (i, a) * lam ⟨i, ⟨0, by omega⟩⟩ +
       Γ.A i ⟨1, by omega⟩ (i, a) * lam ⟨i, ⟨1, by omega⟩⟩ := by
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, QuadraticGNEGame.blockA_apply, dualBlock_apply]
    let e : Fin (m i) ≃ Fin 2 := (Fin.castOrderIso hm).toEquiv
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    have he0 : e.symm 0 = ⟨0, by omega⟩ := Fin.ext rfl
    have he1 : e.symm 1 = ⟨1, by omega⟩ := Fin.ext rfl
    rw [he0, he1]
  rw [hsum]

private theorem constraintResidual_apply_fin22 {m : Fin 2 → ℕ}
    (Γ : QuadraticGNEGame 2 2 m) (i : Fin 2) (x : ActionSpace 2 2) (l : Fin (m i)) :
    Γ.constraintResidual i x l =
      Γ.A i l (0, 0) * x (0, 0) + Γ.A i l (0, 1) * x (0, 1) +
        (Γ.A i l (1, 0) * x (1, 0) + Γ.A i l (1, 1) * x (1, 1)) - Γ.b i l := by
  rw [Γ.constraintResidual_def]
  change (Γ.A i).toEuclideanLin x l - Γ.b i l = _
  rw [toEuclideanLin_fin22_apply]

private theorem inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem norm_sq_fin22 (v : ActionSpace 2 2) :
    ‖v‖ ^ 2 = v (0, 0) ^ 2 + v (0, 1) ^ 2 + (v (1, 0) ^ 2 + v (1, 1) ^ 2) := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]

/-! ### Part 2: Genuine Non-Monotone Game with Individual Coupling Constraints -/

/-- A 2-player, 2-dimensional quadratic GNE game with distinct individual coupling constraints
(`x₀₀ + x₀₁ + x₁₀ - x₁₁ = 0` and `x₀₀ + x₀₁ - x₁₀ + x₁₁ = 0`), symmetric `Q_i`, PSD diagonal
blocks `I_2`, KKT/GNE point `0`, and genuinely non-monotone pseudo-gradient even on the joint
feasible subspace. -/
noncomputable def nonmonotoneGame : QuadraticGNEGame 2 2 ![1, 1] where
  Q := fun i ↦
    if i = 0 then
      mat22
        (pair22 1 0 (-4) 0)
        (pair22 0 1 4 0)
        (pair22 (-4) 4 0 0)
        (pair22 0 0 0 0)
    else
      mat22
        (pair22 0 0 (-4) 0)
        (pair22 0 0 4 0)
        (pair22 (-4) 4 1 0)
        (pair22 0 0 0 1)
  r := fun _ ↦ 0
  k := fun _ ↦ 0
  A := fun i _ c ↦
    if i = 0 then pair22 1 1 1 (-1) c else pair22 1 1 (-1) 1 c
  b := fun _ ↦ 0

/-- Jointly feasible action vector `(1, -1, 1, 1)` demonstrating non-monotonicity of
`nonmonotoneGame`. -/
noncomputable def nonmonotoneWitness : ActionSpace 2 2 := mkAction22 1 (-1) 1 1

/-- The two players in `nonmonotoneGame` have distinct coupling constraint matrices `A 0 ≠ A 1`. -/
theorem constraintMatrices_ne_nonmonotoneGame :
    (nonmonotoneGame.A 0 : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) ≠ nonmonotoneGame.A 1 := by
  intro h
  have hent := congr_fun (congr_fun h (0 : Fin 1)) (1, 0)
  simp [nonmonotoneGame, pair22] at hent
  norm_num at hent

/-- Both players' constraints in `nonmonotoneGame` genuinely depend on the opponent's action. -/
theorem constraintCoupling_nonmonotoneGame :
    nonmonotoneGame.A 0 (0 : Fin 1) (1, 0) ≠ 0 ∧ nonmonotoneGame.A 1 (0 : Fin 1) (0, 0) ≠ 0 := by
  simp [nonmonotoneGame, pair22]

private theorem isSymm_nonmonotoneGame (i : Fin 2) : (nonmonotoneGame.Q i).IsSymm := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [nonmonotoneGame, pair22]

/-- `nonmonotoneGame` satisfies the standing symmetry and blockwise convexity assumption. -/
theorem isStandingGame_nonmonotoneGame : nonmonotoneGame.IsStandingGame := by
  rw [nonmonotoneGame.isStandingGame_iff_posSemidef isSymm_nonmonotoneGame]
  intro i
  refine posSemidef_fin2_of_quad_nonneg (nonmonotoneGame.isSymm_diagBlock_of_isSymm
    (isSymm_nonmonotoneGame i)) fun x₀ x₁ ↦ ?_
  fin_cases i <;> simp [nonmonotoneGame, QuadraticGNEGame.diagBlock_apply, pair22] <;>
    nlinarith [sq_nonneg x₀, sq_nonneg x₁]

/-- `(0, 0)` is a KKT pair for `nonmonotoneGame`. -/
theorem isKKT_zero_nonmonotoneGame : nonmonotoneGame.IsKKT 0 0 := by
  rw [nonmonotoneGame.isKKT_def]
  intro i
  constructor
  · ext a
    have hm : (![1, 1] : Fin 2 → ℕ) i = 1 := by fin_cases i <;> rfl
    change nonmonotoneGame.gradLagrangianBlock i 0 (dualBlock 0 i) a = 0
    rw [gradLagrangianBlock_apply_fin1 nonmonotoneGame i hm]
    simp [nonmonotoneGame]
  · ext l
    change nonmonotoneGame.constraintResidual i 0 l = 0
    rw [constraintResidual_apply_fin22]
    simp [nonmonotoneGame]

/-- `0` is a generalized Nash equilibrium of `nonmonotoneGame`. -/
theorem isGNE_zero_nonmonotoneGame : nonmonotoneGame.IsGNE 0 :=
  (nonmonotoneGame.isGNE_iff_exists_isKKT isStandingGame_nonmonotoneGame 0).mpr
    ⟨0, isKKT_zero_nonmonotoneGame⟩

/-- `nonmonotoneGame` possesses a generalized Nash equilibrium. -/
theorem hasGNE_nonmonotoneGame : nonmonotoneGame.HasGNE :=
  ⟨0, isGNE_zero_nonmonotoneGame⟩

/-- The stacked matrix `G` of `nonmonotoneGame` is nonzero. -/
theorem stackedMatrix_ne_zero_nonmonotoneGame : nonmonotoneGame.stackedMatrix ≠ 0 := by
  intro h
  have h00 : nonmonotoneGame.stackedMatrix (Sum.inl (0, 0)) (Sum.inl (0, 0)) = 0 := by
    rw [h]; rfl
  rw [nonmonotoneGame.stackedMatrix_def, matrix_of_apply] at h00
  simp [nonmonotoneGame, pair22] at h00

/-- The PL modulus `μ_F` of `nonmonotoneGame` is strictly positive. -/
theorem muF_pos_nonmonotoneGame : 0 < nonmonotoneGame.muF :=
  nonmonotoneGame.muF_pos_of_stackedMatrix_ne_zero stackedMatrix_ne_zero_nonmonotoneGame

/-- Both `0` and `nonmonotoneWitness` are jointly feasible in `nonmonotoneGame`. -/
theorem isFeasible_zero_and_witness_nonmonotoneGame :
    nonmonotoneGame.IsFeasible 0 ∧ nonmonotoneGame.IsFeasible nonmonotoneWitness := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · ext l
    change nonmonotoneGame.constraintResidual i 0 l = 0
    rw [constraintResidual_apply_fin22]
    simp [nonmonotoneGame]
  · ext l
    change nonmonotoneGame.constraintResidual i nonmonotoneWitness l = 0
    rw [constraintResidual_apply_fin22]
    fin_cases i <;> simp [nonmonotoneGame, nonmonotoneWitness, pair22]

/-- Along the two jointly feasible points `nonmonotoneWitness` and `0`, the pseudo-gradient
monotonicity inner product is strictly negative (`-4 < 0`). -/
theorem pseudogradient_inner_nonmonotoneWitness_lt_zero :
    ∑ i : Fin 2,
      ⟪nonmonotoneGame.gradCostBlock i nonmonotoneWitness - nonmonotoneGame.gradCostBlock i 0,
        playerBlock nonmonotoneWitness i - playerBlock (0 : ActionSpace 2 2) i⟫_ℝ < 0 := by
  have hsub (i : Fin 2) :
      nonmonotoneGame.gradCostBlock i nonmonotoneWitness - nonmonotoneGame.gradCostBlock i 0 =
        (nonmonotoneGame.H i).toEuclideanLin nonmonotoneWitness := by
    rw [nonmonotoneGame.gradCostBlock_def, nonmonotoneGame.gradCostBlock_def, map_zero, zero_add]
    abel
  rw [Fin.sum_univ_two, hsub 0, hsub 1, playerBlock_zero, sub_zero, playerBlock_zero, sub_zero,
    inner_fin2, inner_fin2, toEuclideanLin_fin22_apply, toEuclideanLin_fin22_apply,
    toEuclideanLin_fin22_apply, toEuclideanLin_fin22_apply]
  simp [nonmonotoneGame, nonmonotoneWitness, pair22]
  norm_num

/-- The pseudo-gradient mapping of `nonmonotoneGame` is genuinely non-monotone. -/
theorem not_monotone_pseudogradient_nonmonotoneGame :
    ¬ ∀ x y : ActionSpace 2 2,
      0 ≤ ∑ i : Fin 2,
        ⟪nonmonotoneGame.gradCostBlock i x - nonmonotoneGame.gradCostBlock i y,
          playerBlock x i - playerBlock y i⟫_ℝ := by
  intro hmono
  linarith [hmono nonmonotoneWitness 0, pseudogradient_inner_nonmonotoneWitness_lt_zero]

/-! ### Part 3: Formal Verification and Errata Analysis of the Printed Numerical Example -/

/-- The 2-player, 2-dimensional quadratic GNE game from the numerical example of
`arXiv:2512.18330v1`. -/
noncomputable def section4Game : QuadraticGNEGame 2 2 ![2, 1] where
  Q := fun i ↦
    if i = 0 then
      mat22
        (pair22 7 1 1 0)
        (pair22 1 7 0 1)
        (pair22 1 0 7 1)
        (pair22 0 1 1 7)
    else
      mat22
        (pair22 7 0 (-(7 / 2)) 1)
        (pair22 0 7 1 0)
        (pair22 (-(7 / 2)) 1 7 0)
        (pair22 1 0 0 7)
  r := fun i ↦
    if i = 0 then mkAction22 (-12) (-19) (-26) (-33)
    else mkAction22 (-8) (-17) (-17) (-29)
  k := fun _ ↦ 0
  A := fun i l c ↦
    if i = 0 then
      (if l.1 = 0 then pair22 1 0 1 0 c else pair22 1 1 0 0 c)
    else
      pair22 1 1 1 1 c
  b := fun i ↦ WithLp.toLp 2 fun l ↦
    if i = 0 then (if l.1 = 0 then 4 else 3) else 10

/-- The candidate vector `(1, 2, 3, 4)` printed as a GNE in `arXiv:2512.18330v1`. -/
noncomputable def paperClaimVec : ActionSpace 2 2 := mkAction22 1 2 3 4

/-- The true unique GNE `(44/39, 73/39, 112/39, 161/39)` of `section4Game`. -/
noncomputable def trueSolVec : ActionSpace 2 2 :=
  mkAction22 (44 / 39) (73 / 39) (112 / 39) (161 / 39)

/-- The true unique dual multiplier `(-50/39, 25/39, -40/39)` of `section4Game`. -/
noncomputable def trueDualVec : DualSpace ![2, 1] :=
  mkDual21 (-(50 / 39)) (25 / 39) (-(40 / 39))

private theorem isSymm_section4Game (i : Fin 2) : (section4Game.Q i).IsSymm := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [section4Game, pair22]

/-- `section4Game` satisfies the standing symmetry and blockwise convexity assumption. -/
theorem isStandingGame_section4Game : section4Game.IsStandingGame := by
  rw [section4Game.isStandingGame_iff_posSemidef isSymm_section4Game]
  intro i
  refine posSemidef_fin2_of_quad_nonneg (section4Game.isSymm_diagBlock_of_isSymm
    (isSymm_section4Game i)) fun x₀ x₁ ↦ ?_
  fin_cases i <;> simp [section4Game, QuadraticGNEGame.diagBlock_apply, pair22]
  · nlinarith [sq_nonneg (x₀ + x₁), sq_nonneg x₀, sq_nonneg x₁]
  · nlinarith [sq_nonneg x₀, sq_nonneg x₁]

/-- The printed vector `(1, 2, 3, 4)` satisfies both players' linear equality constraints in
`section4Game`. -/
theorem isFeasible_paperClaim_section4Game : section4Game.IsFeasible paperClaimVec := by
  intro i
  ext l
  change section4Game.constraintResidual i paperClaimVec l = 0
  rw [constraintResidual_apply_fin22]
  fin_cases i
  · change Fin 2 at l
    fin_cases l <;>
    · simp [section4Game, paperClaimVec, pair22]
      norm_num
  · change Fin 1 at l
    fin_cases l
    simp [section4Game, paperClaimVec, pair22]
    norm_num

/-- No dual multiplier makes `(1, 2, 3, 4)` a KKT point of `section4Game`: the third stationarity
component is `5/2 + λ₂₁` while the fourth is `λ₂₁`. -/
theorem not_isKKT_paperClaim_section4Game (lam : DualSpace ![2, 1]) :
    ¬ section4Game.IsKKT paperClaimVec lam := by
  intro hKKT
  have h1 := (section4Game.isKKT_def paperClaimVec lam).mp hKKT 1
  have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1.1
  have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h1.1
  change section4Game.gradLagrangianBlock 1 paperClaimVec (dualBlock lam 1) 0 = 0 at hc0
  change section4Game.gradLagrangianBlock 1 paperClaimVec (dualBlock lam 1) 1 = 0 at hc1
  rw [gradLagrangianBlock_apply_fin1 section4Game 1 rfl] at hc0 hc1
  rw [H_apply_of_isSymm section4Game (isSymm_section4Game 1)] at hc0 hc1
  simp [section4Game, paperClaimVec, pair22] at hc0 hc1
  linarith

/-- `(1, 2, 3, 4)` is not a generalized Nash equilibrium of `section4Game`. -/
theorem not_isGNE_paperClaim_section4Game : ¬ section4Game.IsGNE paperClaimVec := by
  rw [section4Game.isGNE_iff_exists_isKKT isStandingGame_section4Game]
  rintro ⟨lam, hKKT⟩
  exact not_isKKT_paperClaim_section4Game lam hKKT

/-- `(44/39, 73/39, 112/39, 161/39)` together with `(-50/39, 25/39, -40/39)` satisfies the KKT
conditions of `section4Game`. -/
theorem isKKT_trueSol_section4Game : section4Game.IsKKT trueSolVec trueDualVec := by
  rw [section4Game.isKKT_def]
  intro i
  fin_cases i
  · constructor
    · ext a
      change section4Game.gradLagrangianBlock 0 trueSolVec (dualBlock trueDualVec 0) a = 0
      rw [gradLagrangianBlock_apply_fin2 section4Game 0 rfl,
        H_apply_of_isSymm section4Game (isSymm_section4Game 0)]
      change Fin 2 at a
      fin_cases a <;>
      · simp [section4Game, trueSolVec, trueDualVec, pair22]
        norm_num
    · ext l
      change section4Game.constraintResidual 0 trueSolVec l = 0
      rw [constraintResidual_apply_fin22]
      change Fin 2 at l
      fin_cases l <;>
      · simp [section4Game, trueSolVec, pair22]
        norm_num
  · constructor
    · ext a
      change section4Game.gradLagrangianBlock 1 trueSolVec (dualBlock trueDualVec 1) a = 0
      rw [gradLagrangianBlock_apply_fin1 section4Game 1 rfl,
        H_apply_of_isSymm section4Game (isSymm_section4Game 1)]
      change Fin 2 at a
      fin_cases a <;>
      · simp [section4Game, trueSolVec, trueDualVec, pair22]
        norm_num
    · ext l
      change section4Game.constraintResidual 1 trueSolVec l = 0
      rw [constraintResidual_apply_fin22]
      change Fin 1 at l
      fin_cases l
      simp [section4Game, trueSolVec, pair22]
      norm_num

/-- `(44/39, 73/39, 112/39, 161/39)` is a generalized Nash equilibrium of `section4Game`. -/
theorem isGNE_trueSol_section4Game : section4Game.IsGNE trueSolVec :=
  (section4Game.isGNE_iff_exists_isKKT isStandingGame_section4Game trueSolVec).mpr
    ⟨trueDualVec, isKKT_trueSol_section4Game⟩

/-- `section4Game` possesses a generalized Nash equilibrium. -/
theorem hasGNE_section4Game : section4Game.HasGNE :=
  ⟨trueSolVec, isGNE_trueSol_section4Game⟩

/-- `(trueSolVec, trueDualVec)` is the unique KKT pair of `section4Game`. -/
theorem eq_trueSol_of_isKKT_section4Game (x : ActionSpace 2 2) (lam : DualSpace ![2, 1])
    (hKKT : section4Game.IsKKT x lam) : x = trueSolVec ∧ lam = trueDualVec := by
  have hk := (section4Game.isKKT_def x lam).mp hKKT
  have hs00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hk 0).1
  have hs01 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hk 0).1
  have hs10 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hk 1).1
  have hs11 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hk 1).1
  have hc00 := congr_arg (fun v : EuclideanSpace ℝ (Fin (![2, 1] 0)) ↦ v ⟨0, by decide⟩) (hk 0).2
  have hc01 := congr_arg (fun v : EuclideanSpace ℝ (Fin (![2, 1] 0)) ↦ v ⟨1, by decide⟩) (hk 0).2
  have hc10 := congr_arg (fun v : EuclideanSpace ℝ (Fin (![2, 1] 1)) ↦ v ⟨0, by decide⟩) (hk 1).2
  change section4Game.gradLagrangianBlock 0 x (dualBlock lam 0) 0 = 0 at hs00
  change section4Game.gradLagrangianBlock 0 x (dualBlock lam 0) 1 = 0 at hs01
  change section4Game.gradLagrangianBlock 1 x (dualBlock lam 1) 0 = 0 at hs10
  change section4Game.gradLagrangianBlock 1 x (dualBlock lam 1) 1 = 0 at hs11
  change section4Game.constraintResidual 0 x ⟨0, by decide⟩ = 0 at hc00
  change section4Game.constraintResidual 0 x ⟨1, by decide⟩ = 0 at hc01
  change section4Game.constraintResidual 1 x ⟨0, by decide⟩ = 0 at hc10
  rw [gradLagrangianBlock_apply_fin2 section4Game 0 rfl,
    H_apply_of_isSymm section4Game (isSymm_section4Game 0)] at hs00 hs01
  rw [gradLagrangianBlock_apply_fin1 section4Game 1 rfl,
    H_apply_of_isSymm section4Game (isSymm_section4Game 1)] at hs10 hs11
  rw [constraintResidual_apply_fin22] at hc00 hc01 hc10
  simp [section4Game, pair22] at hs00 hs01 hs10 hs11 hc00 hc01 hc10
  constructor
  · ext ⟨i, a⟩
    fin_cases i <;> fin_cases a <;> simp [trueSolVec, pair22] <;> linarith
  · ext ⟨i, l⟩
    fin_cases i
    · change Fin 2 at l
      fin_cases l <;> simp [trueDualVec] <;> linarith
    · change Fin 1 at l
      fin_cases l
      simp [trueDualVec]
      linarith

/-- `trueSolVec` is the unique generalized Nash equilibrium of `section4Game`. -/
theorem eq_trueSol_of_isGNE_section4Game (x : ActionSpace 2 2) (hGNE : section4Game.IsGNE x) :
    x = trueSolVec := by
  obtain ⟨lam, hKKT⟩ := (section4Game.isGNE_iff_exists_isKKT isStandingGame_section4Game x).mp hGNE
  exact (eq_trueSol_of_isKKT_section4Game x lam hKKT).1

/-- The stacked matrix `G` of `section4Game` is nonzero. -/
theorem stackedMatrix_ne_zero_section4Game : section4Game.stackedMatrix ≠ 0 := by
  intro h
  have h00 : section4Game.stackedMatrix (Sum.inl (0, 0)) (Sum.inl (0, 0)) = 0 := by
    rw [h]; rfl
  rw [section4Game.stackedMatrix_def, matrix_of_apply] at h00
  simp [section4Game, pair22] at h00

/-- The PL modulus `μ_F` of `section4Game` is strictly positive. -/
theorem muF_pos_section4Game : 0 < section4Game.muF :=
  section4Game.muF_pos_of_stackedMatrix_ne_zero stackedMatrix_ne_zero_section4Game

/-- The pseudo-gradient mapping of `section4Game` is `4`-strongly monotone everywhere on `ℝ⁴`,
contradicting the printed claim in `arXiv:2512.18330v1` that `section4Game` is non-monotone. -/
theorem stronglyMonotone_pseudogradient_section4Game (x y : ActionSpace 2 2) :
    4 * ‖x - y‖ ^ 2 ≤
      ∑ i : Fin 2,
        ⟪section4Game.gradCostBlock i x - section4Game.gradCostBlock i y,
          playerBlock x i - playerBlock y i⟫_ℝ := by
  set v := x - y
  have hsub (i : Fin 2) :
      section4Game.gradCostBlock i x - section4Game.gradCostBlock i y =
        (section4Game.H i).toEuclideanLin v := by
    rw [section4Game.gradCostBlock_def, section4Game.gradCostBlock_def]
    simp only [v, map_sub]
    abel
  rw [Fin.sum_univ_two, hsub 0, hsub 1, ← playerBlock_sub, ← playerBlock_sub,
    inner_fin2, inner_fin2, norm_sq_fin22]
  simp only [playerBlock_apply]
  change _ ≤ _ * v (0, 0) + _ * v (0, 1) + (_ * v (1, 0) + _ * v (1, 1))
  rw [toEuclideanLin_fin22_apply, toEuclideanLin_fin22_apply,
    toEuclideanLin_fin22_apply, toEuclideanLin_fin22_apply]
  simp only [H_apply_of_isSymm section4Game (isSymm_section4Game 0),
    H_apply_of_isSymm section4Game (isSymm_section4Game 1)]
  simp [section4Game, pair22]
  nlinarith [sq_nonneg (v (0, 0) + v (0, 1)), sq_nonneg (v (0, 0) - v (1, 0)),
    sq_nonneg (v (0, 0) + v (1, 1)), sq_nonneg (v (0, 1) + v (1, 0)),
    sq_nonneg (v (0, 1) + v (1, 1)), sq_nonneg (v (0, 0)), sq_nonneg (v (0, 1)),
    sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1))]

end Papers.arxiv_2512_18330
