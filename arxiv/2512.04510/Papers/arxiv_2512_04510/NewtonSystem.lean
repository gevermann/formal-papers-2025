module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Zeguan
   Wu, Pouya Sampourmahani, Jun-Kai You, Tamás Terlaky, "Optimal Scaling Quantum Interior Point
   Method for Linear Optimization", arXiv:2512.04510, https://arxiv.org/abs/2512.04510, DOI:
   https://doi.org/10.1109/QCE65121.2025.00044.. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2512_04510.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saddle-Point Newton System and Dual Proximity Measure (`arXiv:2512.04510`, Section 2)

Analyzes the dual logarithmic-barrier Newton system (Eq. `eq: AS`, `main.tex:519-535`) and the
dual proximity measure `δ(s, μ)` (`main.tex:543, 608-627`).

In particular:
- `StandardLP.newtonMatrix_not_posDef` and `StandardLP.newtonMatrix_indefinite_neg_witness`
  disprove the remark at `main.tex:532-535` claiming `M = [[S², Aᵀ], [A, 0]]` is symmetric
  positive definite (it is symmetric indefinite whenever `m ≥ 1`).
- `StandardLP.newtonMatrix_isUnit` and `StandardLP.newtonSystem_unique_solution` prove that `M`
  is nevertheless nonsingular with a unique Schur-complement solution whenever `s > 0` and `A`
  has full row rank.
- `StandardLP.dualProximity_le_primal_residual` establishes the variational identity
  `δ(s, μ) = min_{A x = b} ‖(1/μ) S x - e‖₂` attained by `primalOfDualStep`.
-/

public section

namespace Papers.arxiv_2512_04510

open Matrix Finset

namespace StandardLP

variable {m n : ℕ}

private theorem dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The saddle-point Newton matrix `M = [[S², Aᵀ], [A, 0]]` is symmetric (`main.tex:532-535`). -/
theorem newtonMatrix_isSymm (lp : StandardLP m n) (s : Fin n → ℝ) :
    (lp.newtonMatrix s).IsSymm := by
  rw [newtonMatrix_eq, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.transpose_zero]

/-- On any vector `(0, y)` supported in the dual block, `(0, y)ᵀ M (0, y) = 0`. -/
theorem newtonMatrix_quadForm_inr_zero (lp : StandardLP m n) (s : Fin n → ℝ) (y : Fin m → ℝ) :
    Sum.elim (0 : Fin n → ℝ) y ⬝ᵥ (lp.newtonMatrix s *ᵥ Sum.elim (0 : Fin n → ℝ) y) = 0 := by
  rw [newtonMatrix_eq, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, Matrix.zero_mulVec,
    zero_add, add_zero, dotProduct_sumElim, zero_dotProduct, dotProduct_zero]

/-- **Refutation of the SPD remark at `main.tex:532-535`**: whenever `m ≥ 1`, the saddle-point
matrix `M = [[S², Aᵀ], [A, 0]]` is NOT positive definite (`¬ M.PosDef`), because any nonzero
vector `(0, y)` satisfies `(0, y)ᵀ M (0, y) = 0`. -/
theorem newtonMatrix_not_posDef (lp : StandardLP m n) (s : Fin n → ℝ) (hm : 0 < m) :
    ¬ (lp.newtonMatrix s).PosDef := by
  intro hpd
  let y : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
  let v : Fin n ⊕ Fin m → ℝ := Sum.elim 0 y
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (Sum.inr ⟨0, hm⟩)
    simp [v, y] at h1
  have hpos : 0 < star v ⬝ᵥ (lp.newtonMatrix s *ᵥ v) := hpd.dotProduct_mulVec_pos hv0
  have hzero : star v ⬝ᵥ (lp.newtonMatrix s *ᵥ v) = 0 := by
    simpa [v] using lp.newtonMatrix_quadForm_inr_zero s y
  linarith

/-- The normal-equations matrix `A S⁻² Aᵀ` is symmetric. -/
theorem normalMatrix_isSymm (lp : StandardLP m n) (s : Fin n → ℝ) :
    (lp.normalMatrix s).IsSymm := by
  rw [normalMatrix_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Quadratic form identity for `A S⁻² Aᵀ`:
`yᵀ (A S⁻² Aᵀ) y = ∑ j, ((s j)⁻¹ * (Aᵀ *ᵥ y) j) ^ 2`. -/
theorem normalMatrix_quadForm_eq (lp : StandardLP m n) (s : Fin n → ℝ) (y : Fin m → ℝ) :
    y ⬝ᵥ (lp.normalMatrix s *ᵥ y) = ∑ j : Fin n, ((s j)⁻¹ * (lp.Aᵀ *ᵥ y) j) ^ 2 := by
  rw [normalMatrix_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc y ⬝ᵥ (lp.A *ᵥ (Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) *ᵥ (lp.Aᵀ *ᵥ y)))
      = (y ᵥ* lp.A) ⬝ᵥ (Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) *ᵥ (lp.Aᵀ *ᵥ y)) := by
        rw [Matrix.dotProduct_mulVec]
    _ = (lp.Aᵀ *ᵥ y) ⬝ᵥ (Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) *ᵥ (lp.Aᵀ *ᵥ y)) := by
        rw [Matrix.mulVec_transpose]
    _ = ∑ j : Fin n, ((s j)⁻¹ * (lp.Aᵀ *ᵥ y) j) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- When `s > 0` and `A` has full row rank, `A S⁻² Aᵀ` is symmetric positive definite. -/
theorem normalMatrix_posDef (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) :
    (lp.normalMatrix s).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨lp.normalMatrix_isSymm s, fun y hy ↦ ?_⟩
  have hrank' := (lp.hasFullRowRank_iff).mp hrank
  have hAty : lp.Aᵀ *ᵥ y ≠ 0 := fun h0 ↦ hy (hrank' (by simpa [Matrix.mulVec_zero] using h0))
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hAty
  have hterm_pos : 0 < ((s j₀)⁻¹ * (lp.Aᵀ *ᵥ y) j₀) ^ 2 := by
    have hs0 : (s j₀)⁻¹ ≠ 0 := inv_ne_zero (hs j₀).ne'
    exact sq_pos_of_ne_zero (mul_ne_zero hs0 hj₀)
  have hsum_ge : ((s j₀)⁻¹ * (lp.Aᵀ *ᵥ y) j₀) ^ 2 ≤
      ∑ j : Fin n, ((s j)⁻¹ * (lp.Aᵀ *ᵥ y) j) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ((s j)⁻¹ * (lp.Aᵀ *ᵥ y) j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  have hquad := lp.normalMatrix_quadForm_eq s y
  have hstar : star y = y := rfl
  rw [hstar, hquad]
  linarith

/-- Indefiniteness witness for `M = [[S², Aᵀ], [A, 0]]`: for any nonzero `y`, the vector
`w = (-S⁻² Aᵀ y, y)` yields a strictly negative quadratic form `wᵀ M w = -yᵀ (A S⁻² Aᵀ) y < 0`. -/
theorem newtonMatrix_indefinite_neg_witness (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) {y : Fin m → ℝ} (hy : y ≠ 0) :
    let w : Fin n ⊕ Fin m → ℝ :=
      Sum.elim (fun j ↦ -(((s j) ^ 2)⁻¹ * (lp.Aᵀ *ᵥ y) j)) y
    w ⬝ᵥ (lp.newtonMatrix s *ᵥ w) < 0 := by
  intro w
  set u : Fin n → ℝ := fun j ↦ -(((s j) ^ 2)⁻¹ * (lp.Aᵀ *ᵥ y) j)
  have hblock1 : Matrix.diagonal (fun j ↦ (s j) ^ 2) *ᵥ u + lp.Aᵀ *ᵥ y = 0 := by
    funext j
    have hsj : s j ≠ 0 := (hs j).ne'
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal, u]
    field_simp [hsj]
    ring
  have hblock2 : lp.A *ᵥ u = -(lp.normalMatrix s *ᵥ y) := by
    rw [normalMatrix_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hu : u = -(Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) *ᵥ (lp.Aᵀ *ᵥ y)) := by
      funext j
      simp only [u, Pi.neg_apply, Matrix.mulVec_diagonal]
    rw [hu, Matrix.mulVec_neg]
  have hquad : w ⬝ᵥ (lp.newtonMatrix s *ᵥ w) = -(y ⬝ᵥ (lp.normalMatrix s *ᵥ y)) := by
    change Sum.elim u y ⬝ᵥ (lp.newtonMatrix s *ᵥ Sum.elim u y) = _
    rw [newtonMatrix_eq, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
      dotProduct_sumElim, hblock1, dotProduct_zero, zero_add, hblock2, dotProduct_neg]
  have hpd := lp.normalMatrix_posDef hs hrank
  have hpos : 0 < y ⬝ᵥ (lp.normalMatrix s *ᵥ y) := by
    simpa using hpd.dotProduct_mulVec_pos hy
  linarith

/-- `A S⁻² Aᵀ` has nonzero determinant when `s > 0` and `A` has full row rank. -/
theorem normalMatrix_det_ne_zero (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) :
    (lp.normalMatrix s).det ≠ 0 :=
  (lp.normalMatrix_posDef hs hrank).det_pos.ne'

/-- `A S⁻² Aᵀ` is a unit matrix when `s > 0` and `A` has full row rank. -/
theorem normalMatrix_isUnit (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) :
    IsUnit (lp.normalMatrix s) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (lp.normalMatrix_det_ne_zero hs hrank))

/-- `(A S⁻² Aᵀ) * (A S⁻² Aᵀ)⁻¹ = 1` when `s > 0` and `A` has full row rank. -/
theorem normalMatrix_mul_inv (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) :
    lp.normalMatrix s * (lp.normalMatrix s)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (lp.normalMatrix_det_ne_zero hs hrank))

/-- `(A S⁻² Aᵀ)⁻¹ * (A S⁻² Aᵀ) = 1` when `s > 0` and `A` has full row rank. -/
theorem normalMatrix_inv_mul (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) :
    (lp.normalMatrix s)⁻¹ * lp.normalMatrix s = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (lp.normalMatrix_det_ne_zero hs hrank))

/-- The saddle-point matrix `M = [[S², Aᵀ], [A, 0]]` has injective `mulVec` (hence is
nonsingular) whenever `s > 0` and `A` has full row rank (`main.tex:532-535`). -/
theorem newtonMatrix_mulVec_injective (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) :
    Function.Injective (lp.newtonMatrix s).mulVec := by
  intro z₁ z₂ h12
  have hsub : lp.newtonMatrix s *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.mulVec_sub, h12, sub_self]
  set u : Fin n → ℝ := fun j ↦ (z₁ - z₂) (Sum.inl j)
  set v : Fin m → ℝ := fun i ↦ (z₁ - z₂) (Sum.inr i)
  have hz : z₁ - z₂ = Sum.elim u v := by
    funext x; cases x <;> rfl
  rw [hz, newtonMatrix_eq, Matrix.fromBlocks_mulVec] at hsub
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero] at hsub
  have h1 : Matrix.diagonal (fun j ↦ (s j) ^ 2) *ᵥ u + lp.Aᵀ *ᵥ v = 0 := by
    funext j; simpa using congrFun hsub (Sum.inl j)
  have h2 : lp.A *ᵥ u = 0 := by
    funext i; simpa using congrFun hsub (Sum.inr i)
  have hu_eq : u = -(Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) *ᵥ (lp.Aᵀ *ᵥ v)) := by
    funext j
    have hj : (s j) ^ 2 * u j + (lp.Aᵀ *ᵥ v) j = 0 := by
      simpa [Matrix.mulVec_diagonal] using congrFun h1 j
    have hsj : s j ≠ 0 := (hs j).ne'
    simp only [Pi.neg_apply, Matrix.mulVec_diagonal]
    have hu_val : u j = -((lp.Aᵀ *ᵥ v) j / (s j) ^ 2) := by
      rw [eq_neg_iff_add_eq_zero]
      field_simp [hsj]
      linarith
    rw [hu_val]
    ring
  have hnorm_v : lp.normalMatrix s *ᵥ v = 0 := by
    rw [normalMatrix_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hneg : lp.A *ᵥ (-(Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) *ᵥ (lp.Aᵀ *ᵥ v))) = 0 := by
      rw [← hu_eq]; exact h2
    rw [Matrix.mulVec_neg, neg_eq_zero] at hneg
    exact hneg
  have hv0 : v = 0 := by
    have hmul := congrArg ((lp.normalMatrix s)⁻¹ *ᵥ ·) hnorm_v
    rw [Matrix.mulVec_mulVec, lp.normalMatrix_inv_mul hs hrank, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  have hu0 : u = 0 := by rw [hu_eq, hv0, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero]
  have hdiff0 : z₁ - z₂ = 0 := by rw [hz, hu0, hv0]; funext x; cases x <;> rfl
  exact sub_eq_zero.mp hdiff0

/-- `M = [[S², Aᵀ], [A, 0]]` is nonsingular (`IsUnit`) whenever `s > 0` and `A` has full row
rank. -/
theorem newtonMatrix_isUnit (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) :
    IsUnit (lp.newtonMatrix s) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hz0 (lp.newtonMatrix_mulVec_injective hs hrank (by simpa [Matrix.mulVec_zero] using hz))

private theorem newtonMatrix_mulVec_schur (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) (rhs : Fin m → ℝ) :
    let dy : Fin m → ℝ := (lp.normalMatrix s)⁻¹ *ᵥ rhs
    let dsHat : Fin n → ℝ := fun j ↦ -(((s j) ^ 2)⁻¹ * (lp.Aᵀ *ᵥ dy) j)
    lp.newtonMatrix s *ᵥ Sum.elim dsHat dy = Sum.elim (0 : Fin n → ℝ) (-rhs) := by
  intro dy dsHat
  rw [newtonMatrix_eq, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
  funext x
  cases x with
  | inl j =>
    have hsj : s j ≠ 0 := (hs j).ne'
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec_diagonal, dsHat, Pi.zero_apply]
    field_simp [hsj]
    ring
  | inr i =>
    simp only [Sum.elim_inr, Pi.neg_apply]
    have hdsHat : dsHat = -(Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) *ᵥ (lp.Aᵀ *ᵥ dy)) := by
      funext j
      simp only [dsHat, Pi.neg_apply, Matrix.mulVec_diagonal]
    have hcalc : lp.A *ᵥ dsHat = -rhs := by
      rw [hdsHat, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← normalMatrix_eq]
      dsimp only [dy]
      rw [Matrix.mulVec_mulVec, lp.normalMatrix_mul_inv hs hrank, Matrix.one_mulVec]
    exact congrFun hcalc i

/-- Unique solution of the saddle-point Newton system `M *ᵥ z = (0, -rhs)` (Eq. `eq: AS`,
`main.tex:519-535`, with the sign matching `main.tex:608-609`). -/
theorem newtonSystem_unique_solution (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) (rhs : Fin m → ℝ) :
    ∃! z : Fin n ⊕ Fin m → ℝ, lp.newtonMatrix s *ᵥ z = Sum.elim (0 : Fin n → ℝ) (-rhs) := by
  let dy : Fin m → ℝ := (lp.normalMatrix s)⁻¹ *ᵥ rhs
  let dsHat : Fin n → ℝ := fun j ↦ -(((s j) ^ 2)⁻¹ * (lp.Aᵀ *ᵥ dy) j)
  refine ⟨Sum.elim dsHat dy, lp.newtonMatrix_mulVec_schur hs hrank rhs, fun z hz ↦ ?_⟩
  exact lp.newtonMatrix_mulVec_injective hs hrank
    (hz.trans (lp.newtonMatrix_mulVec_schur hs hrank rhs).symm)

/-- The exact dual Newton direction `(S⁻² Δs, Δy)` solves `M *ᵥ z = (0, -dualNewtonGrad s μ)`. -/
theorem exactDualNewton_solves_newtonMatrix (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) (μ : ℝ) :
    lp.newtonMatrix s *ᵥ
        Sum.elim (fun j ↦ ((s j) ^ 2)⁻¹ * lp.exactDualNewtonS s μ j) (lp.exactDualNewtonY s μ) =
      Sum.elim (0 : Fin n → ℝ) (-lp.dualNewtonGrad s μ) := by
  have h := lp.newtonMatrix_mulVec_schur hs hrank (lp.dualNewtonGrad s μ)
  have heq : Sum.elim (fun j ↦ ((s j) ^ 2)⁻¹ * lp.exactDualNewtonS s μ j)
      (lp.exactDualNewtonY s μ) =
      Sum.elim (fun j ↦ -(((s j) ^ 2)⁻¹ * (lp.Aᵀ *ᵥ ((lp.normalMatrix s)⁻¹ *ᵥ
        lp.dualNewtonGrad s μ)) j)) ((lp.normalMatrix s)⁻¹ *ᵥ lp.dualNewtonGrad s μ) := by
    funext x
    cases x with
    | inl j => simp [exactDualNewtonS_eq, exactDualNewtonY_eq]
    | inr i => simp [exactDualNewtonY_eq]
  rw [heq]
  exact h

/-- Canonical primal iterate `x(s, μ) = μ S⁻¹ (e - S⁻¹ Δs)` induced by the dual log-barrier
Newton step (`main.tex:562, 649-654`). -/
noncomputable def primalOfDualStep (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  fun j ↦ μ * (s j)⁻¹ * (1 - lp.scaledDualNewtonS s μ j)

theorem primalOfDualStep_apply (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) (j : Fin n) :
    lp.primalOfDualStep s μ j = μ * (s j)⁻¹ * (1 - lp.scaledDualNewtonS s μ j) := by rfl

/-- Primal equality feasibility of `x(s, μ)`: `A *ᵥ x(s, μ) = b` whenever `s > 0`, `μ > 0`,
and `A` has full row rank. -/
theorem primalOfDualStep_mulVec (lp : StandardLP m n) {s : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j) (hμ : 0 < μ) (hrank : lp.HasFullRowRank) :
    lp.A *ᵥ lp.primalOfDualStep s μ = lp.b := by
  have hsplit : lp.primalOfDualStep s μ =
      μ • (fun j ↦ (s j)⁻¹) - μ • (fun j ↦ ((s j) ^ 2)⁻¹ * lp.exactDualNewtonS s μ j) := by
    funext j
    simp only [primalOfDualStep_apply, scaledDualNewtonS_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hterm : lp.A *ᵥ (fun j ↦ ((s j) ^ 2)⁻¹ * lp.exactDualNewtonS s μ j) =
      -lp.dualNewtonGrad s μ := by
    have hsol := lp.exactDualNewton_solves_newtonMatrix hs hrank μ
    funext i
    have hi := congrFun hsol (Sum.inr i)
    rw [newtonMatrix_eq, Matrix.fromBlocks_mulVec] at hi
    simpa [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec] using hi
  rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hterm, smul_neg,
    sub_neg_eq_add, dualNewtonGrad_eq, smul_smul]
  have hμne : μ ≠ 0 := hμ.ne'
  have hmul : μ * (1 / μ) = 1 := by field_simp [hμne]
  rw [hmul, one_smul]
  funext i
  simp

/-- Scaled complementarity residual of `x(s, μ)` equals `-S⁻¹ Δs`. -/
theorem primalOfDualStep_scaled_residual (lp : StandardLP m n) {s : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j) (hμ : 0 < μ) :
    (fun j ↦ (1 / μ) * s j * lp.primalOfDualStep s μ j - 1) = -lp.scaledDualNewtonS s μ := by
  funext j
  have hsj : s j ≠ 0 := (hs j).ne'
  have hμne : μ ≠ 0 := hμ.ne'
  simp only [primalOfDualStep_apply, Pi.neg_apply]
  field_simp [hsj, hμne]
  ring

/-- Variational characterization of the dual proximity measure: for EVERY `x` satisfying
`A *ᵥ x = b`, `δ(s, μ) ≤ ‖(1/μ) S x - e‖₂`, with equality at `x = primalOfDualStep s μ`. -/
theorem dualProximity_le_primal_residual (lp : StandardLP m n) {s : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j) (hμ : 0 < μ) (hrank : lp.HasFullRowRank)
    {x : Fin n → ℝ} (hAx : lp.A *ᵥ x = lp.b) :
    lp.dualProximity s μ ≤ euclidNorm (fun j ↦ (1 / μ) * s j * x j - 1) := by
  set u : Fin n → ℝ := fun j ↦ (1 / μ) * s j * x j - 1
  set v : Fin n → ℝ := -lp.scaledDualNewtonS s μ
  have hv_norm : euclidNorm v = lp.dualProximity s μ := by
    rw [dualProximity_eq, euclidNorm_neg]
  have horth : (u - v) ⬝ᵥ v = 0 := by
    have hdiff : u - v = fun j ↦ (1 / μ) * s j * (x j - lp.primalOfDualStep s μ j) := by
      funext j
      have hres := congrFun (lp.primalOfDualStep_scaled_residual hs hμ) j
      simp only [Pi.sub_apply, u, v] at hres ⊢
      linarith
    have hv_eq : v = fun j ↦ (s j)⁻¹ * (lp.Aᵀ *ᵥ lp.exactDualNewtonY s μ) j := by
      funext j
      simp [v, scaledDualNewtonS_apply, exactDualNewtonS_eq]
    have hdot_eq : (u - v) ⬝ᵥ v =
        (1 / μ) * ((x - lp.primalOfDualStep s μ) ⬝ᵥ (lp.Aᵀ *ᵥ lp.exactDualNewtonY s μ)) := by
      rw [hdiff, hv_eq, dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsj : s j ≠ 0 := (hs j).ne'
      simp only [Pi.sub_apply]
      field_simp [hsj]
    rw [hdot_eq]
    have hAdiff : lp.A *ᵥ (x - lp.primalOfDualStep s μ) = 0 := by
      rw [Matrix.mulVec_sub, hAx, lp.primalOfDualStep_mulVec hs hμ hrank, sub_self]
    have htrans : (x - lp.primalOfDualStep s μ) ⬝ᵥ (lp.Aᵀ *ᵥ lp.exactDualNewtonY s μ) =
        (lp.A *ᵥ (x - lp.primalOfDualStep s μ)) ⬝ᵥ lp.exactDualNewtonY s μ := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [htrans, hAdiff, zero_dotProduct, mul_zero]
  have hpyth : euclidNorm u ^ 2 = euclidNorm v ^ 2 + euclidNorm (u - v) ^ 2 := by
    rw [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq]
    have hsum : ∑ j : Fin n, (u j) ^ 2 =
        ∑ j : Fin n, (v j) ^ 2 + ∑ j : Fin n, (u j - v j) ^ 2 +
          2 * ∑ j : Fin n, (u j - v j) * v j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have horth' : ∑ j : Fin n, (u j - v j) * v j = 0 := horth
    simpa [Pi.sub_apply, horth'] using hsum
  have hsq_le : lp.dualProximity s μ ^ 2 ≤ euclidNorm u ^ 2 := by
    rw [← hv_norm, hpyth]
    linarith [sq_nonneg (euclidNorm (u - v))]
  nlinarith [lp.dualProximity_nonneg s μ, euclidNorm_nonneg u]

/-- Strict primal positivity of `x(s, μ)` whenever `δ(s, μ) < 1`. -/
theorem primalOfDualStep_pos (lp : StandardLP m n) {s : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j) (hμ : 0 < μ) (hδ : lp.dualProximity s μ < 1) :
    ∀ j, 0 < lp.primalOfDualStep s μ j := by
  intro j
  rw [primalOfDualStep_apply]
  have h1 : lp.scaledDualNewtonS s μ j < 1 := by
    have habs : |lp.scaledDualNewtonS s μ j| ≤ lp.dualProximity s μ := by
      rw [dualProximity_eq]
      exact abs_apply_le_euclidNorm _ j
    linarith [le_abs_self (lp.scaledDualNewtonS s μ j)]
  exact mul_pos (mul_pos hμ (inv_pos.mpr (hs j))) (by linarith)

/-- Duality gap of `(x(s, μ), s)`: `x(s, μ) ⬝ᵥ s ≤ μ * (n + √n * δ(s, μ))`. -/
theorem primalOfDualStep_dualityGap_le (lp : StandardLP m n) {s : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j) (hμ : 0 < μ) :
    lp.primalOfDualStep s μ ⬝ᵥ s ≤ μ * ((n : ℝ) + √(n : ℝ) * lp.dualProximity s μ) := by
  have hgap : lp.primalOfDualStep s μ ⬝ᵥ s =
      μ * ((n : ℝ) - (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ lp.scaledDualNewtonS s μ) := by
    have hcard : (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
    rw [dotProduct, dotProduct, hcard, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsj : s j ≠ 0 := (hs j).ne'
    rw [primalOfDualStep_apply]
    field_simp [hsj]
  have hones_norm : euclidNorm (fun _ : Fin n ↦ (1 : ℝ)) = √(n : ℝ) := by
    rw [euclidNorm_eq_sqrt]
    simp
  have hcs : |((fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ lp.scaledDualNewtonS s μ)| ≤
      √(n : ℝ) * lp.dualProximity s μ := by
    rw [← hones_norm, dualProximity_eq]
    exact abs_dotProduct_le_euclidNorm_mul _ _
  have hneg : -((fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ lp.scaledDualNewtonS s μ) ≤
      √(n : ℝ) * lp.dualProximity s μ :=
    (neg_le_abs _).trans hcs
  rw [hgap]
  exact mul_le_mul_of_nonneg_left (by linarith) hμ.le

end StandardLP

end Papers.arxiv_2512_04510
