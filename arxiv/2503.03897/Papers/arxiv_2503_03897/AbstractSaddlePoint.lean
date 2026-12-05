module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Parilli, Sergi Martinez, Carlos
   Mastalli, "Endpoint-Explicit Differential Dynamic Programming via Exact Resolution",
   arXiv:2503.03897 (v1), https://arxiv.org/abs/2503.03897. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Quadratic Programs with Endpoint Constraints and Exact Saddle-Point Resolution

Formalizes the abstract equality-constrained quadratic program, KKT saddle-point system,
Schur-complement resolution, and multiplier-space nullspace/range-space resolution for
rank-deficient constraints from Section II of Parilli, Martinez, and Mastalli
(`arXiv:2503.03897v1`).

## Main declarations

- `Papers.arxiv_2503_03897.qpObjective`: quadratic objective `(1 / 2) * wᵀ A w - wᵀ a`.
- `Papers.arxiv_2503_03897.IsEqualityQPKKT`: KKT stationarity and equality feasibility
  conditions.
- `Papers.arxiv_2503_03897.isEqualityQPKKT_iff_saddlePoint`: equivalence with the block
  saddle-point linear system.
- `Papers.arxiv_2503_03897.schurResolution_isEqualityQPKKT`: exact Schur-complement resolution
  when `A` and `B * A⁻¹ * Bᵀ` are invertible.
- `Papers.arxiv_2503_03897.bNull_eq_zero_of_schurComplement1_mul_eq_zero`: vanishing of `Z̄ᵀ * B`
  for any nullspace basis `Z̄` of `B * A⁻¹ * Bᵀ` when `A` is positive definite.
- `Papers.arxiv_2503_03897.rangeSpaceResolution_isEqualityQPKKT`: exact multiplier-space
  range-space resolution for rank-deficient endpoint constraints.

## Source correspondence

- `main.tex` (`sec:abstract-solution`,
  `eq:terminal-constrained-oc-abstraction`, `eq:lagrangian-abstraction`,
  `eq:kkt-conditions-abstraction`, `eq:saddle-point-system`).
- `main.tex` (`sec:abstract_schur_complement`,
  `eq:abstract_solution`, `eq:saddle_multipliers`, `eq:saddle_decision_var`).
- `main.tex` (`sec:abstract_nullspace`,
  `eq:decision_var_nullspace_parametrization`, `eq:reduced-saddle-point-system`,
  `eq:saddle_decision_var_in_rangespace`).
-/

namespace Papers.arxiv_2503_03897

open Matrix

@[expose] public section

section Definitions

variable {ι κ ζ η : Type*} [Fintype ι] [Fintype κ]

/-- Quadratic objective `(1 / 2) * wᵀ A w - wᵀ a` for an equality-constrained QP. -/
noncomputable def qpObjective (A : Matrix ι ι ℝ) (a w : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)) - w ⬝ᵥ a

theorem qpObjective_def (A : Matrix ι ι ℝ) (a w : ι → ℝ) :
    qpObjective A a w = (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)) - w ⬝ᵥ a :=
  rfl

/-- Lagrangian `ℒ(w, y) = (1 / 2) * wᵀ A w - wᵀ a + yᵀ (B w - b)` for equality-constrained QP. -/
noncomputable def qpLagrangian (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (w : ι → ℝ) (y : κ → ℝ) : ℝ :=
  qpObjective A a w + y ⬝ᵥ (B *ᵥ w - b)

theorem qpLagrangian_def (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (w : ι → ℝ) (y : κ → ℝ) :
    qpLagrangian A B a b w y = qpObjective A a w + y ⬝ᵥ (B *ᵥ w - b) :=
  rfl

/-- First-order KKT optimality conditions `A w - a + Bᵀ y = 0` and `B w - b = 0` for the
equality-constrained quadratic program. -/
def IsEqualityQPKKT (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (w : ι → ℝ) (y : κ → ℝ) : Prop :=
  A *ᵥ w - a + Bᵀ *ᵥ y = 0 ∧ B *ᵥ w - b = 0

theorem isEqualityQPKKT_def (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (w : ι → ℝ) (y : κ → ℝ) :
    IsEqualityQPKKT A B a b w y = (A *ᵥ w - a + Bᵀ *ᵥ y = 0 ∧ B *ᵥ w - b = 0) :=
  rfl

@[simp]
theorem isEqualityQPKKT_iff {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} {a : ι → ℝ} {b : κ → ℝ}
    {w : ι → ℝ} {y : κ → ℝ} :
    IsEqualityQPKKT A B a b w y ↔ A *ᵥ w - a + Bᵀ *ᵥ y = 0 ∧ B *ᵥ w - b = 0 :=
  Iff.rfl

/-- Symmetric saddle-point matrix `[[A, Bᵀ], [B, 0]]` of the equality-constrained QP. -/
def qpSaddleMatrix (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks A Bᵀ B 0

omit [Fintype ι] [Fintype κ] in
theorem qpSaddleMatrix_def (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    qpSaddleMatrix A B = fromBlocks A Bᵀ B 0 :=
  rfl

/-- Endpoint-independent primal vector `ŵ = A⁻¹ a`. -/
noncomputable def endpointIndepVec [DecidableEq ι] (A : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  A⁻¹ *ᵥ a

theorem endpointIndepVec_def [DecidableEq ι] (A : Matrix ι ι ℝ) (a : ι → ℝ) :
    endpointIndepVec A a = A⁻¹ *ᵥ a :=
  rfl

/-- Endpoint-dependent primal sensitivity matrix `W̌ = A⁻¹ Bᵀ`. -/
noncomputable def endpointDepMat [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    Matrix ι κ ℝ :=
  A⁻¹ * Bᵀ

omit [Fintype κ] in
theorem endpointDepMat_def [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    endpointDepMat A B = A⁻¹ * Bᵀ :=
  rfl

/-- Lagrange multiplier computed via Schur-complement resolution
`y = -(B A⁻¹ Bᵀ)⁻¹ (b - B A⁻¹ a)`. -/
noncomputable def schurMultiplier [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (a : ι → ℝ) (b : κ → ℝ) : κ → ℝ :=
  -((schurComplement1 A B)⁻¹ *ᵥ (b - B *ᵥ endpointIndepVec A a))

theorem schurMultiplier_def [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    schurMultiplier A B a b = -((schurComplement1 A B)⁻¹ *ᵥ (b - B *ᵥ endpointIndepVec A a)) :=
  rfl

/-- Combined primal decision vector `w = ŵ - W̌ y`. -/
noncomputable def combinedPrimalVec [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (a : ι → ℝ) (y : κ → ℝ) : ι → ℝ :=
  endpointIndepVec A a - endpointDepMat A B *ᵥ y

theorem combinedPrimalVec_def [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (a : ι → ℝ) (y : κ → ℝ) :
    combinedPrimalVec A B a y = endpointIndepVec A a - endpointDepMat A B *ᵥ y :=
  rfl

/-- Nullspace-projected constraint Jacobian `B_z̄ = Z̄ᵀ B`. -/
def projConstraintMat (Zbar : Matrix κ ζ ℝ) (B : Matrix κ ι ℝ) : Matrix ζ ι ℝ :=
  Zbarᵀ * B

omit [Fintype ι] in
theorem projConstraintMat_def (Zbar : Matrix κ ζ ℝ) (B : Matrix κ ι ℝ) :
    projConstraintMat Zbar B = Zbarᵀ * B :=
  rfl

/-- Projected constraint bias vector `b_z̄ = Z̄ᵀ b`. -/
def projConstraintVec (Zbar : Matrix κ ζ ℝ) (b : κ → ℝ) : ζ → ℝ :=
  Zbarᵀ *ᵥ b

theorem projConstraintVec_def (Zbar : Matrix κ ζ ℝ) (b : κ → ℝ) :
    projConstraintVec Zbar b = Zbarᵀ *ᵥ b :=
  rfl

/-- Reduced range-space multiplier coordinates
`y_ȳ = -(B_ȳ A⁻¹ B_ȳᵀ)⁻¹ (b_ȳ - B_ȳ ŵ)`. -/
noncomputable def reducedRangeMultiplier [Fintype η] [DecidableEq ι] [DecidableEq η]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (Ybar : Matrix κ η ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    η → ℝ :=
  -((schurComplement1 A (projConstraintMat Ybar B))⁻¹ *ᵥ
    (projConstraintVec Ybar b - projConstraintMat Ybar B *ᵥ endpointIndepVec A a))

theorem reducedRangeMultiplier_def [Fintype η] [DecidableEq ι] [DecidableEq η]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (Ybar : Matrix κ η ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    reducedRangeMultiplier A B Ybar a b =
      -((schurComplement1 A (projConstraintMat Ybar B))⁻¹ *ᵥ
        (projConstraintVec Ybar b - projConstraintMat Ybar B *ᵥ endpointIndepVec A a)) :=
  rfl

/-- Full Lagrange multiplier reconstructed from the range-space basis `y = Ȳ y_ȳ`. -/
noncomputable def rangeSpaceMultiplier [Fintype η] [DecidableEq ι] [DecidableEq η]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (Ybar : Matrix κ η ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    κ → ℝ :=
  Ybar *ᵥ reducedRangeMultiplier A B Ybar a b

theorem rangeSpaceMultiplier_def [Fintype η] [DecidableEq ι] [DecidableEq η]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (Ybar : Matrix κ η ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    rangeSpaceMultiplier A B Ybar a b = Ybar *ᵥ reducedRangeMultiplier A B Ybar a b :=
  rfl

end Definitions

end

public section

private lemma mul_inv_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  rcases hM with ⟨u, rfl⟩
  simp

private lemma inv_mul_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  rcases hM with ⟨u, rfl⟩
  simp

private lemma isUnit_transpose_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : IsUnit Mᵀ := by
  rcases hM with ⟨u, rfl⟩
  exact ⟨⟨u.1ᵀ, u.2ᵀ, by rw [← transpose_mul, u.inv_val, transpose_one],
    by rw [← transpose_mul, u.val_inv, transpose_one]⟩, rfl⟩

section SaddlePointEquivalence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The KKT conditions `A w - a + Bᵀ y = 0` and `B w - b = 0` are equivalent to the symmetric
block saddle-point linear system `[[A, Bᵀ], [B, 0]] [w; y] = [a; b]`. -/
theorem isEqualityQPKKT_iff_saddlePoint (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (w : ι → ℝ) (y : κ → ℝ) :
    IsEqualityQPKKT A B a b w y ↔
      qpSaddleMatrix A B *ᵥ Sum.elim w y = Sum.elim a b := by
  rw [isEqualityQPKKT_iff, qpSaddleMatrix_def, fromBlocks_mulVec]
  have hcomp_l : (w ⊕ᵥ y) ∘ Sum.inl = w := funext fun _ ↦ rfl
  have hcomp_r : (w ⊕ᵥ y) ∘ Sum.inr = y := funext fun _ ↦ rfl
  rw [hcomp_l, hcomp_r]
  simp only [zero_mulVec, add_zero, sub_eq_zero]
  constructor
  · rintro ⟨h₁, h₂⟩
    ext idx
    cases idx with
    | inl i =>
      have hi := congr_fun h₁ i
      simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
      linarith
    | inr j =>
      simpa using congr_fun h₂ j
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · have hi := congr_fun h (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply] at hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      linarith
    · have hj := congr_fun h (Sum.inr j)
      simpa using hj

/-- Any KKT point `(w, y)` of the equality-constrained quadratic program uniquely minimizes
`qpObjective A a` over `{x | B x = b}` whenever `A` is positive definite. -/
theorem qpObjective_lt_of_isEqualityQPKKT_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {B : Matrix κ ι ℝ} {a : ι → ℝ} {b : κ → ℝ} {w x : ι → ℝ} {y : κ → ℝ}
    (hkkt : IsEqualityQPKKT A B a b w y) (hx : B *ᵥ x = b) (hne : x ≠ w) :
    qpObjective A a w < qpObjective A a x := by
  rcases hkkt with ⟨hstat, hfeas⟩
  have hw : B *ᵥ w = b := sub_eq_zero.mp hfeas
  have hdiff_feas : B *ᵥ (x - w) = 0 := by
    rw [mulVec_sub, hx, hw, sub_self]
  have hstat' : A *ᵥ w - a = -(Bᵀ *ᵥ y) := eq_neg_of_add_eq_zero_left hstat
  have horth : (x - w) ⬝ᵥ (A *ᵥ w - a) = 0 := by
    rw [hstat', dotProduct_neg, dotProduct_mulVec, vecMul_transpose, hdiff_feas,
      zero_dotProduct, neg_zero]
  have hAT : Aᵀ = A := by simpa using hA.1.eq
  have hquad :
      qpObjective A a x - qpObjective A a w =
        (x - w) ⬝ᵥ (A *ᵥ w - a) + (1 / 2 : ℝ) * ((x - w) ⬝ᵥ (A *ᵥ (x - w))) := by
    simp only [qpObjective_def]
    have hsym : w ⬝ᵥ (A *ᵥ (x - w)) = (x - w) ⬝ᵥ (A *ᵥ w) := by
      rw [dotProduct_comm w, dotProduct_mulVec, ← vecMul_transpose, hAT]
    have hexp : x ⬝ᵥ (A *ᵥ x) - w ⬝ᵥ (A *ᵥ w) =
        2 * ((x - w) ⬝ᵥ (A *ᵥ w)) + (x - w) ⬝ᵥ (A *ᵥ (x - w)) := by
      have hx_eq : x = w + (x - w) := (add_sub_cancel w x).symm
      conv_lhs => rw [hx_eq]
      simp only [mulVec_add, add_dotProduct, dotProduct_add, hsym]
      ring
    have hlin : (x - w) ⬝ᵥ a = x ⬝ᵥ a - w ⬝ᵥ a := sub_dotProduct x w a
    have hdot_sub : (x - w) ⬝ᵥ (A *ᵥ w - a) = (x - w) ⬝ᵥ (A *ᵥ w) - (x - w) ⬝ᵥ a :=
      dotProduct_sub (x - w) (A *ᵥ w) a
    linarith
  rw [horth, zero_add] at hquad
  have hpos : 0 < (x - w) ⬝ᵥ (A *ᵥ (x - w)) := by
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 (sub_ne_zero.mpr hne)
  linarith

end SaddlePointEquivalence

section SchurResolution

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exact Schur-complement resolution: when `A` and `S = B A⁻¹ Bᵀ` are invertible,
`y = -S⁻¹ (b - B ŵ)` and `w = ŵ - W̌ y` satisfy the KKT conditions `IsEqualityQPKKT A B a b`. -/
theorem schurResolution_isEqualityQPKKT {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    (hA : IsUnit A) (hS : IsUnit (schurComplement1 A B)) (a : ι → ℝ) (b : κ → ℝ) :
    IsEqualityQPKKT A B a b
      (combinedPrimalVec A B a (schurMultiplier A B a b))
      (schurMultiplier A B a b) := by
  have hAAinv : A * A⁻¹ = 1 := mul_inv_of_isUnit hA
  have hSSinv : schurComplement1 A B * (schurComplement1 A B)⁻¹ = 1 := mul_inv_of_isUnit hS
  rw [isEqualityQPKKT_iff, combinedPrimalVec_def, endpointIndepVec_def, endpointDepMat_def]
  constructor
  · rw [mulVec_sub, mulVec_mulVec, hAAinv, one_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
      hAAinv, Matrix.one_mul]
    simp [sub_eq_add_neg, add_left_comm, add_comm]
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← schurComplement1_def,
      schurMultiplier_def, endpointIndepVec_def, mulVec_neg, mulVec_mulVec, hSSinv, one_mulVec,
      ← mulVec_mulVec]
    abel

/-- Corollary for positive definite `A` and full-row-rank `B`: the Schur complement
`B A⁻¹ Bᵀ` is automatically positive definite and hence invertible, so Schur-complement
resolution yields the exact KKT solution. -/
theorem schurResolution_isEqualityQPKKT_of_posDef {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (a : ι → ℝ) (b : κ → ℝ) :
    IsEqualityQPKKT A B a b
      (combinedPrimalVec A B a (schurMultiplier A B a b))
      (schurMultiplier A B a b) := by
  have hS : IsUnit (schurComplement1 A B) := by
    rw [schurComplement1_def]
    exact (hB.posDef_mul_inv_mul_transpose hA).isUnit
  exact schurResolution_isEqualityQPKKT hA.isUnit hS a b

/-- Uniqueness of the saddle-point solution when `A` and `B A⁻¹ Bᵀ` are invertible. -/
theorem schurResolution_unique {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    (hA : IsUnit A) (hS : IsUnit (schurComplement1 A B)) {a : ι → ℝ} {b : κ → ℝ}
    {w : ι → ℝ} {y : κ → ℝ} (hkkt : IsEqualityQPKKT A B a b w y) :
    w = combinedPrimalVec A B a (schurMultiplier A B a b) ∧ y = schurMultiplier A B a b := by
  have hAinvA : A⁻¹ * A = 1 := inv_mul_of_isUnit hA
  have hSinvS : (schurComplement1 A B)⁻¹ * schurComplement1 A B = 1 := inv_mul_of_isUnit hS
  rcases hkkt with ⟨h₁, h₂⟩
  have hw : w = combinedPrimalVec A B a y := by
    have h1' : A *ᵥ w = a - Bᵀ *ᵥ y := by
      have := congr_arg (· + a - Bᵀ *ᵥ y) h₁
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    calc
      w = (A⁻¹ * A) *ᵥ w := by rw [hAinvA, one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = A⁻¹ *ᵥ (a - Bᵀ *ᵥ y) := by rw [h1']
      _ = combinedPrimalVec A B a y := by
        rw [mulVec_sub, combinedPrimalVec_def, endpointIndepVec_def, endpointDepMat_def,
          mulVec_mulVec]
  have hy : y = schurMultiplier A B a b := by
    have h2' : B *ᵥ w = b := sub_eq_zero.mp h₂
    rw [hw, combinedPrimalVec_def, endpointDepMat_def, mulVec_sub, mulVec_mulVec,
      ← Matrix.mul_assoc, ← schurComplement1_def] at h2'
    have hSy : schurComplement1 A B *ᵥ y = -(b - B *ᵥ endpointIndepVec A a) := by
      ext j
      have hj := congr_fun h2' j
      simp only [Pi.sub_apply, Pi.neg_apply] at hj ⊢
      linarith
    calc
      y = ((schurComplement1 A B)⁻¹ * schurComplement1 A B) *ᵥ y := by rw [hSinvS, one_mulVec]
      _ = (schurComplement1 A B)⁻¹ *ᵥ (schurComplement1 A B *ᵥ y) := (mulVec_mulVec _ _ _).symm
      _ = schurMultiplier A B a b := by
        rw [hSy, mulVec_neg, schurMultiplier_def]
  exact ⟨hw.trans (congr_arg _ hy), hy⟩

end SchurResolution

section NullspaceResolution

variable {ι κ ζ η : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Key structural identity of Section II-B: when `A` is positive definite and `Z̄` spans the
nullspace of the Schur complement `S = B A⁻¹ Bᵀ` (so `S * Z̄ = 0`), the nullspace-projected
Jacobian `B_z̄ = Z̄ᵀ * B` vanishes identically (`B_z̄ = 0`). -/
theorem bNull_eq_zero_of_schurComplement1_mul_eq_zero {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    {Zbar : Matrix κ ζ ℝ} (hA : A.PosDef) (hZ : schurComplement1 A B * Zbar = 0) :
    projConstraintMat Zbar B = 0 := by
  have hAinv : A⁻¹.PosDef := hA.inv
  have hquad : projConstraintMat Zbar B * A⁻¹ * (projConstraintMat Zbar B)ᵀ = 0 := by
    calc
      projConstraintMat Zbar B * A⁻¹ * (projConstraintMat Zbar B)ᵀ
          = Zbarᵀ * (B * A⁻¹ * Bᵀ) * Zbar := by
            simp only [projConstraintMat_def, transpose_mul, transpose_transpose,
              Matrix.mul_assoc]
      _ = Zbarᵀ * (schurComplement1 A B * Zbar) := by
            rw [← schurComplement1_def, Matrix.mul_assoc]
      _ = 0 := by rw [hZ, Matrix.mul_zero]
  ext j i
  have hdiag : (projConstraintMat Zbar B * A⁻¹ * (projConstraintMat Zbar B)ᵀ) j j = 0 :=
    congr_fun (congr_fun hquad j) j
  have hquad_vec :
      (fun col ↦ projConstraintMat Zbar B j col) ⬝ᵥ
        (A⁻¹ *ᵥ fun col ↦ projConstraintMat Zbar B j col) = 0 := by
    rw [← hdiag]
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  by_contra hne
  have hv_ne : (fun col ↦ projConstraintMat Zbar B j col) ≠ 0 := by
    intro hv0
    exact hne (congr_fun hv0 i)
  have hpos : 0 < (fun col ↦ projConstraintMat Zbar B j col) ⬝ᵥ
      (A⁻¹ *ᵥ fun col ↦ projConstraintMat Zbar B j col) := by
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hAinv).2 hv_ne
  exact (ne_of_gt hpos) hquad_vec

/-- Under `A.PosDef` and `S * Z̄ = 0`, the reduced saddle-point system
`[[B_z̄ A⁻¹ B_z̄ᵀ, B_z̄ A⁻¹ B_ȳᵀ], [B_ȳ A⁻¹ B_z̄ᵀ, B_ȳ A⁻¹ B_ȳᵀ]] [y_z̄; y_ȳ]` collapses to
`[0; B_ȳ A⁻¹ B_ȳᵀ y_ȳ]`. -/
theorem reducedSaddleSystem_mulVec_eq [Fintype ζ] [Fintype η]
    {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    {Zbar : Matrix κ ζ ℝ} (Ybar : Matrix κ η ℝ)
    (hA : A.PosDef) (hZ : schurComplement1 A B * Zbar = 0)
    (yZ : ζ → ℝ) (yY : η → ℝ) :
    fromBlocks
        (projConstraintMat Zbar B * A⁻¹ * (projConstraintMat Zbar B)ᵀ)
        (projConstraintMat Zbar B * A⁻¹ * (projConstraintMat Ybar B)ᵀ)
        (projConstraintMat Ybar B * A⁻¹ * (projConstraintMat Zbar B)ᵀ)
        (schurComplement1 A (projConstraintMat Ybar B)) *ᵥ
      Sum.elim yZ yY =
    Sum.elim (0 : ζ → ℝ) (schurComplement1 A (projConstraintMat Ybar B) *ᵥ yY) := by
  have hBz : projConstraintMat Zbar B = 0 :=
    bNull_eq_zero_of_schurComplement1_mul_eq_zero hA hZ
  rw [fromBlocks_mulVec, hBz]
  simp only [Matrix.zero_mul, transpose_zero, Matrix.mul_zero, zero_mulVec, add_zero, zero_add]
  ext idx
  cases idx <;> simp

/-- Exact multiplier-space nullspace/range-space resolution: when `A` is positive definite,
`[Z̄ | Ȳ]` spans `ℝ^κ`, `Z̄` lies in the nullspace of `S = B A⁻¹ Bᵀ`, `S_ȳ = B_ȳ A⁻¹ B_ȳᵀ` is
invertible, and the constraint is consistent (`Z̄ᵀ b = 0`), then `y = Ȳ y_ȳ` and `w = ŵ - W̌ y`
solve `IsEqualityQPKKT A B a b` even when `B` and `S` are rank-deficient. -/
theorem rangeSpaceResolution_isEqualityQPKKT [Fintype ζ] [Fintype η] [DecidableEq η]
    {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    {Zbar : Matrix κ ζ ℝ} {Ybar : Matrix κ η ℝ}
    (hA : A.PosDef)
    (hspan : (fromCols Zbar Ybar).HasFullRowRank)
    (hZ : schurComplement1 A B * Zbar = 0)
    (hSY : IsUnit (schurComplement1 A (projConstraintMat Ybar B)))
    {a : ι → ℝ} {b : κ → ℝ} (hbZ : projConstraintVec Zbar b = 0) :
    IsEqualityQPKKT A B a b
      (combinedPrimalVec A B a (rangeSpaceMultiplier A B Ybar a b))
      (rangeSpaceMultiplier A B Ybar a b) := by
  have hAAinv : A * A⁻¹ = 1 := mul_inv_of_isUnit hA.isUnit
  have hSYinv :
      schurComplement1 A (projConstraintMat Ybar B) *
        (schurComplement1 A (projConstraintMat Ybar B))⁻¹ = 1 :=
    mul_inv_of_isUnit hSY
  have hBz : projConstraintMat Zbar B = 0 :=
    bNull_eq_zero_of_schurComplement1_mul_eq_zero hA hZ
  rw [isEqualityQPKKT_iff]
  refine ⟨?_, ?_⟩
  · rw [combinedPrimalVec_def, endpointIndepVec_def, endpointDepMat_def, mulVec_sub,
      mulVec_mulVec, hAAinv, one_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hAAinv,
      Matrix.one_mul]
    simp [sub_eq_add_neg, add_left_comm, add_comm]
  · set w := combinedPrimalVec A B a (rangeSpaceMultiplier A B Ybar a b)
    set r : κ → ℝ := B *ᵥ w - b
    suffices hr : (fromCols Zbar Ybar)ᵀ *ᵥ r = 0 from
      hspan.transpose_mulVec_injective (hr.trans (mulVec_zero _).symm)
    ext idx
    cases idx with
    | inl j =>
      have hrow : ((fromCols Zbar Ybar)ᵀ *ᵥ r) (Sum.inl j) = (Zbarᵀ *ᵥ r) j := by
        simp [mulVec, dotProduct, fromCols]
      rw [hrow, Pi.zero_apply]
      have hz_eq : Zbarᵀ *ᵥ r = 0 := by
        dsimp [r]
        rw [mulVec_sub, mulVec_mulVec, ← projConstraintMat_def, hBz, zero_mulVec,
          ← projConstraintVec_def, hbZ, sub_self]
      exact congr_fun hz_eq j
    | inr l =>
      have hrow : ((fromCols Zbar Ybar)ᵀ *ᵥ r) (Sum.inr l) = (Ybarᵀ *ᵥ r) l := by
        simp [mulVec, dotProduct, fromCols]
      rw [hrow, Pi.zero_apply]
      have hy_eq : Ybarᵀ *ᵥ r = 0 := by
        dsimp [r, w]
        have hmat_eq :
            projConstraintMat Ybar B * A⁻¹ * Bᵀ * Ybar =
              schurComplement1 A (projConstraintMat Ybar B) := by
          simp only [projConstraintMat_def, schurComplement1_def, transpose_mul,
            transpose_transpose, Matrix.mul_assoc]
        rw [mulVec_sub, mulVec_mulVec, ← projConstraintMat_def, combinedPrimalVec_def,
          endpointDepMat_def, rangeSpaceMultiplier_def, mulVec_sub, mulVec_mulVec,
          mulVec_mulVec, ← Matrix.mul_assoc, hmat_eq, reducedRangeMultiplier_def,
          mulVec_neg, mulVec_mulVec, hSYinv, one_mulVec, ← projConstraintVec_def]
        abel
      exact congr_fun hy_eq l

/-- When the range-space basis `Ybar : Matrix κ κ ℝ` is itself invertible (so `S` is already
nonsingular and `Zbar` is empty), range-space resolution coincides identically with
Schur-complement resolution. -/
theorem rangeSpaceMultiplier_eq_schurMultiplier_of_isUnit [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    {Ybar : Matrix κ κ ℝ} (hS : IsUnit (schurComplement1 A B)) (hY : IsUnit Ybar)
    (a : ι → ℝ) (b : κ → ℝ) :
    rangeSpaceMultiplier A B Ybar a b = schurMultiplier A B a b := by
  have hYT : IsUnit Ybarᵀ := isUnit_transpose_of_isUnit hY
  have hSY_eq :
      schurComplement1 A (projConstraintMat Ybar B) = Ybarᵀ * schurComplement1 A B * Ybar := by
    simp only [schurComplement1_def, projConstraintMat_def, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  have hYYinv : Ybar * Ybar⁻¹ = 1 := mul_inv_of_isUnit hY
  have hYTYTinv : Ybarᵀ * (Ybarᵀ)⁻¹ = 1 := mul_inv_of_isUnit hYT
  have hSSinv : schurComplement1 A B * (schurComplement1 A B)⁻¹ = 1 := mul_inv_of_isUnit hS
  have hSYinv_eq :
      (schurComplement1 A (projConstraintMat Ybar B))⁻¹ =
        Ybar⁻¹ * (schurComplement1 A B)⁻¹ * (Ybarᵀ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hSY_eq]
    calc
      (Ybarᵀ * schurComplement1 A B * Ybar) * (Ybar⁻¹ * (schurComplement1 A B)⁻¹ * (Ybarᵀ)⁻¹)
          = Ybarᵀ * (schurComplement1 A B * ((Ybar * Ybar⁻¹) * (schurComplement1 A B)⁻¹)) *
              (Ybarᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Ybarᵀ * (schurComplement1 A B * (schurComplement1 A B)⁻¹) * (Ybarᵀ)⁻¹ := by
            rw [hYYinv, Matrix.one_mul]
      _ = Ybarᵀ * (Ybarᵀ)⁻¹ := by rw [hSSinv, Matrix.mul_one]
      _ = 1 := hYTYTinv
  have hdiff_eq :
      projConstraintVec Ybar b - projConstraintMat Ybar B *ᵥ endpointIndepVec A a =
        Ybarᵀ *ᵥ (b - B *ᵥ endpointIndepVec A a) := by
    rw [projConstraintVec_def, projConstraintMat_def, mulVec_sub, mulVec_mulVec]
  rw [rangeSpaceMultiplier_def, reducedRangeMultiplier_def, schurMultiplier_def, hSYinv_eq,
    hdiff_eq, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hYYinv, Matrix.one_mul, Matrix.mul_assoc _ (Ybarᵀ)⁻¹ Ybarᵀ,
    inv_mul_of_isUnit hYT, Matrix.mul_one]

/-- Non-degenerate intended-domain witness verifying joint satisfiability of the rank-deficient
nullspace/range-space saddle-point resolution hypotheses on `ℝ³` with a rank-1 constraint
matrix `B : Matrix (Fin 2) (Fin 3) ℝ`. -/
theorem exists_rankDeficient_rangeSpaceResolution_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ)
      (Zbar Ybar : Matrix (Fin 2) (Fin 1) ℝ) (a : Fin 3 → ℝ) (b : Fin 2 → ℝ),
      A.PosDef ∧
      ¬ B.HasFullRowRank ∧
      (fromCols Zbar Ybar).HasFullRowRank ∧
      schurComplement1 A B * Zbar = 0 ∧
      IsUnit (schurComplement1 A (projConstraintMat Ybar B)) ∧
      projConstraintVec Zbar b = 0 ∧
      IsEqualityQPKKT A B a b
        (combinedPrimalVec A B a (rangeSpaceMultiplier A B Ybar a b))
        (rangeSpaceMultiplier A B Ybar a b) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let B : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Zbar : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let Ybar : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let a : Fin 3 → ℝ := ![2, 3, -1]
  let b : Fin 2 → ℝ := ![4, 0]
  have hA : A.PosDef := Matrix.PosDef.one
  have hB_not_full : ¬ B.HasFullRowRank := by
    intro hfull
    rcases hfull.surjective_mulVec ![0, 1] with ⟨x, hx⟩
    have h1 := congr_fun hx 1
    simp [B, mulVec, dotProduct] at h1
  have hspan : (fromCols Zbar Ybar).HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro v
    refine ⟨Sum.elim (fun _ ↦ v 1) (fun _ ↦ v 0), ?_⟩
    ext i
    fin_cases i <;> simp [fromCols, Zbar, Ybar, mulVec, dotProduct]
  have hZ : schurComplement1 A B * Zbar = 0 := by
    ext i j
    rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _, hj⟩ <;>
      simp [A, B, Zbar, schurComplement1_def, Matrix.mul_apply]
  have hSY : IsUnit (schurComplement1 A (projConstraintMat Ybar B)) := by
    have h1 : schurComplement1 A (projConstraintMat Ybar B) = 1 := by
      ext i j
      rcases i with ⟨_ | _, hi⟩ <;> rcases j with ⟨_ | _, hj⟩
      · simp [A, B, Ybar, schurComplement1_def, projConstraintMat_def, Matrix.mul_apply]
      · omega
      · omega
      · omega
    rw [h1]
    exact isUnit_one
  have hbZ : projConstraintVec Zbar b = 0 := by
    ext i
    fin_cases i
    simp [projConstraintVec_def, Zbar, b, mulVec, dotProduct]
  exact ⟨A, B, Zbar, Ybar, a, b, hA, hB_not_full, hspan, hZ, hSY, hbZ,
    rangeSpaceResolution_isEqualityQPKKT hA hspan hZ hSY hbZ⟩

end NullspaceResolution

end

end Papers.arxiv_2503_03897
