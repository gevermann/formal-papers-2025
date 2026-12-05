module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2506_03526.Foundations

/-!
# Regularized RPIA One-Step Curve and Surface Updates

This module formalizes the one-step block updates, unregularized specializations, blending-basis
update identities, and algebraic residual transitions from Sections 2–4 of Cen, Zhang, and Zhong,
*A randomized progressive iterative regularization method for data fitting problems*
(`arXiv:2506.03526`):

1. **Curve RPIA one-step updates**: `regRpiaCurveStep`, `regRpiaCurveStep_zero_lam` (recovering
   Section 2.1 unregularized RPIA), `regRpiaCurveStep_collocation_apply`,
   `fittingCurve_regRpiaCurveStep_eq_add`, and `aug_mulVec_regRpiaCurveStep_sub`.
2. **Surface RPIA one-step updates**: `regRpiaSurfaceStep`, `regRpiaSurfaceStep_zero_lam`
   (recovering Section 2.2 unregularized RPIA), `regRpiaSurfaceStep_collocation_apply`,
   `fittingSurface_regRpiaSurfaceStep_eq_add`, and `aug_mul_regRpiaSurfaceStep_sub`.
3. **Intended-domain witness**: `exists_nontrivial_rpia_witness`.

## Main declarations

- `Papers.arxiv_2506_03526.regRpiaCurveStep`,
  `Papers.arxiv_2506_03526.regRpiaCurveStep_zero_lam`,
  `Papers.arxiv_2506_03526.aug_mulVec_regRpiaCurveStep_sub`.
- `Papers.arxiv_2506_03526.regRpiaSurfaceStep`,
  `Papers.arxiv_2506_03526.regRpiaSurfaceStep_zero_lam`,
  `Papers.arxiv_2506_03526.aug_mul_regRpiaSurfaceStep_sub`.
- `Papers.arxiv_2506_03526.exists_nontrivial_rpia_witness`.

## Source correspondence

- `2025_data_fitting_01.tex`, Section 2 (lines 61–120), Section 3 (eqs. `(3.4)`–`(3.5)`,
  `(3.9)`–`(3.10)`), and Section 4 (eqs. `(316)`, `(374)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03526

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Regularized RPIA curve step updates -/

section CurveSteps

/-- One-step regularized RPIA curve update on block `idx`:
`p' = p + ‖A_hat_{:, U_idx}‖_F⁻² • colBlockProj (U_idx) *ᵥ (A_hatᵀ *ᵥ (q_hat - A_hat *ᵥ p))`. -/
noncomputable def regRpiaCurveStep {m ι α : Type*} [Fintype m] [Fintype α] [DecidableEq α]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (idx : ι) (p : α → ℝ) : α → ℝ :=
  let r := qhat - Ahat *ᵥ p
  let w := ‖colBlockSubmatrix Ahat (U idx)‖ ^ 2
  p + (if w = 0 then 0 else w⁻¹) • (colBlockProj (U idx) *ᵥ (Ahatᵀ *ᵥ r))

/-- Definitional formula for `regRpiaCurveStep`. -/
theorem regRpiaCurveStep_def {m ι α : Type*} [Fintype m] [Fintype α] [DecidableEq α]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (idx : ι) (p : α → ℝ) :
    regRpiaCurveStep Ahat qhat U idx p =
      p + (if ‖colBlockSubmatrix Ahat (U idx)‖ ^ 2 = 0 then 0
           else (‖colBlockSubmatrix Ahat (U idx)‖ ^ 2)⁻¹) •
          (colBlockProj (U idx) *ᵥ (Ahatᵀ *ᵥ (qhat - Ahat *ᵥ p))) := by rfl

/-- Entrywise formula for `regRpiaCurveStep`: coordinates outside `U idx` remain unchanged, while
coordinates in `U idx` receive the normalized block residual adjustment. -/
theorem regRpiaCurveStep_apply {m ι α : Type*} [Fintype m] [Fintype α] [DecidableEq α]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (idx : ι) (p : α → ℝ) (a : α) :
    regRpiaCurveStep Ahat qhat U idx p a =
      if a ∈ U idx then
        p a + (if ‖colBlockSubmatrix Ahat (U idx)‖ ^ 2 = 0 then 0
               else (‖colBlockSubmatrix Ahat (U idx)‖ ^ 2)⁻¹) *
              (∑ r : m, Ahat r a * (qhat r - (Ahat *ᵥ p) r))
      else p a := by
  rw [regRpiaCurveStep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, colBlockProj_def,
    Matrix.mulVec_diagonal]
  by_cases ha : a ∈ U idx
  · simp only [ha, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.sub_apply]
  · simp [ha]

/-- At zero regularization (`lam = 0`), `regRpiaCurveStep` on `augCurveMatrix A 0 Γ` and
`augCurveVec q` equals the unregularized RPIA curve update on `(A, q)`. -/
theorem regRpiaCurveStep_zero_lam {m k ι α : Type*} [Fintype m] [Fintype k] [Fintype α]
    [DecidableEq α] (A : Matrix m α ℝ) (Γ : Matrix k α ℝ) (q : m → ℝ) (U : ι → Finset α)
    (idx : ι) (p : α → ℝ) :
    regRpiaCurveStep (augCurveMatrix A 0 Γ) (augCurveVec (k := k) q) U idx p =
      regRpiaCurveStep A q U idx p := by
  ext a
  rw [regRpiaCurveStep_apply, regRpiaCurveStep_apply]
  have hnorm : ‖colBlockSubmatrix (augCurveMatrix A 0 Γ) (U idx)‖ ^ 2 =
      ‖colBlockSubmatrix A (U idx)‖ ^ 2 := by
    rw [frobenius_norm_sq_colBlockSubmatrix, frobenius_norm_sq_colBlockSubmatrix]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fintype.sum_sum_type]
  have hsum : ∑ r : m ⊕ k, augCurveMatrix A 0 Γ r a *
        (augCurveVec (k := k) q r - (augCurveMatrix A 0 Γ *ᵥ p) r) =
      ∑ r : m, A r a * (q r - (A *ᵥ p) r) := by
    rw [Fintype.sum_sum_type]
    have htop : ∑ r : m, augCurveMatrix A 0 Γ (Sum.inl r) a *
        (augCurveVec (k := k) q (Sum.inl r) - (augCurveMatrix A 0 Γ *ᵥ p) (Sum.inl r)) =
        ∑ r : m, A r a * (q r - (A *ᵥ p) r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Matrix.mulVec, dotProduct]
    have hbot : ∑ r : k, augCurveMatrix A 0 Γ (Sum.inr r) a *
        (augCurveVec (k := k) q (Sum.inr r) - (augCurveMatrix A 0 Γ *ᵥ p) (Sum.inr r)) = 0 := by
      simp
    rw [htop, hbot, add_zero]
  rw [hnorm, hsum]

/-- Unregularized RPIA curve update expressed directly via `fittingCurve` and basis evaluations
`μ i (x h)` at data nodes `x : κ → ℝ`. -/
theorem regRpiaCurveStep_collocation_apply {κ ι α : Type*} {d : ℕ}
    [Fintype κ] [Fintype α] [DecidableEq α]
    (μ : α → ℝ → ℝ) (x : κ → ℝ) (q : κ → Fin d → ℝ) (U : ι → Finset α) (idx : ι)
    (p : α → Fin d → ℝ) (a : α) (c : Fin d) :
    regRpiaCurveStep (collocationMatrix μ x) (fun h ↦ q h c) U idx (fun i ↦ p i c) a =
      if a ∈ U idx then
        p a c +
          (if ∑ i ∈ U idx, ∑ h : κ, (μ i (x h)) ^ 2 = 0 then 0
           else (∑ i ∈ U idx, ∑ h : κ, (μ i (x h)) ^ 2)⁻¹) *
          ∑ h : κ, μ a (x h) * (q h c - fittingCurve μ p (x h) c)
      else p a c := by
  rw [regRpiaCurveStep_apply, frobenius_norm_sq_colBlockSubmatrix]
  simp only [collocationMatrix_apply, fittingCurve_eq_collocation_mulVec]

/-- Blending-curve update identity: updating control points via `regRpiaCurveStep` adds the
block basis linear combination over `a ∈ U idx`. -/
theorem fittingCurve_regRpiaCurveStep_eq_add {m ι α : Type*} {d : ℕ}
    [Fintype m] [Fintype α] [DecidableEq α]
    (basis : α → ℝ → ℝ) (Ahat : Matrix m α ℝ) (qhat : Fin d → m → ℝ)
    (U : ι → Finset α) (idx : ι) (p : α → Fin d → ℝ) (x : ℝ) (c : Fin d) :
    let w := ‖colBlockSubmatrix Ahat (U idx)‖ ^ 2
    let adj : α → ℝ := fun a ↦
      (if w = 0 then 0 else w⁻¹) * ∑ r : m, Ahat r a * (qhat c r - (Ahat *ᵥ fun i ↦ p i c) r)
    fittingCurve basis (fun a c' ↦ regRpiaCurveStep Ahat (qhat c') U idx (fun i ↦ p i c') a)
        x c =
      fittingCurve basis p x c + ∑ a ∈ U idx, basis a x * adj a := by
  intro w adj
  simp only [fittingCurve_apply, regRpiaCurveStep_apply]
  change (∑ a : α, basis a x * (if a ∈ U idx then p a c + adj a else p a c)) =
    (∑ a : α, basis a x * p a c) + ∑ a ∈ U idx, basis a x * adj a
  have hsplit : ∀ a : α, basis a x *
        (if a ∈ U idx then p a c + adj a else p a c) =
      basis a x * p a c + if a ∈ U idx then basis a x * adj a else 0 := by
    intro a
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

/-- Key algebraic recurrence for curve iterates: if `pStar` solves the normal equations
`Ahatᵀ *ᵥ (Ahat *ᵥ pStar) = Ahatᵀ *ᵥ qhat`, then
`Ahat *ᵥ (regRpiaCurveStep Ahat qhat U idx p - pStar)` equals
`(1 - w⁻¹ • (M * Mᵀ)) *ᵥ (Ahat *ᵥ (p - pStar))`. -/
theorem aug_mulVec_regRpiaCurveStep_sub {m ι α : Type*} [Fintype m] [DecidableEq m] [Fintype α]
    [DecidableEq α] (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (idx : ι)
    (p pStar : α → ℝ) (hpStar : Ahatᵀ *ᵥ (Ahat *ᵥ pStar) = Ahatᵀ *ᵥ qhat) :
    let w := ‖colBlockSubmatrix Ahat (U idx)‖ ^ 2
    let z := Ahat *ᵥ (p - pStar)
    let M := colBlockSubmatrix Ahat (U idx)
    Ahat *ᵥ (regRpiaCurveStep Ahat qhat U idx p - pStar) =
      (1 - (if w = 0 then 0 else w⁻¹) • (M * Mᵀ)) *ᵥ z := by
  intro w z M
  have hres : Ahatᵀ *ᵥ (qhat - Ahat *ᵥ p) = -(Ahatᵀ *ᵥ z) := by
    calc Ahatᵀ *ᵥ (qhat - Ahat *ᵥ p)
        = Ahatᵀ *ᵥ qhat - Ahatᵀ *ᵥ (Ahat *ᵥ p) := Matrix.mulVec_sub _ _ _
      _ = Ahatᵀ *ᵥ (Ahat *ᵥ pStar) - Ahatᵀ *ᵥ (Ahat *ᵥ p) := by rw [hpStar]
      _ = -(Ahatᵀ *ᵥ (Ahat *ᵥ p - Ahat *ᵥ pStar)) := by
            rw [Matrix.mulVec_sub]; abel
      _ = -(Ahatᵀ *ᵥ z) := by rw [← Matrix.mulVec_sub]
  have hstep : regRpiaCurveStep Ahat qhat U idx p - pStar =
      (p - pStar) -
        (if w = 0 then 0 else w⁻¹) • (colBlockProj (U idx) *ᵥ (Ahatᵀ *ᵥ z)) := by
    rw [regRpiaCurveStep_def]
    dsimp only [w]
    rw [hres, Matrix.mulVec_neg, smul_neg]
    abel
  rw [hstep, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
    colBlockSubmatrix_mul_transpose, Matrix.smul_mulVec]
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, z]

end CurveSteps

/-! ### 2. Regularized RPIA surface step updates -/

section SurfaceSteps

/-- One-step regularized RPIA surface update on block pair `(idx₁, idx₂)`. -/
noncomputable def regRpiaSurfaceStep {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (idx₁ : ι₁) (idx₂ : ι₂)
    (P : Matrix α₁ α₂ ℝ) : Matrix α₁ α₂ ℝ :=
  let R := Qhat - Ahat * P * Bhatᵀ
  let wA := ‖colBlockSubmatrix Ahat (U idx₁)‖ ^ 2
  let wB := ‖colBlockSubmatrix Bhat (V idx₂)‖ ^ 2
  let c := if wA * wB = 0 then 0 else (wA * wB)⁻¹
  P + c • (colBlockProj (U idx₁) * (Ahatᵀ * R * Bhat) * colBlockProj (V idx₂))

/-- Definitional formula for `regRpiaSurfaceStep`. -/
theorem regRpiaSurfaceStep_def {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (idx₁ : ι₁) (idx₂ : ι₂)
    (P : Matrix α₁ α₂ ℝ) :
    regRpiaSurfaceStep Ahat Bhat Qhat U V idx₁ idx₂ P =
      P + (if ‖colBlockSubmatrix Ahat (U idx₁)‖ ^ 2 * ‖colBlockSubmatrix Bhat (V idx₂)‖ ^ 2 = 0
           then 0
           else (‖colBlockSubmatrix Ahat (U idx₁)‖ ^ 2 *
                 ‖colBlockSubmatrix Bhat (V idx₂)‖ ^ 2)⁻¹) •
          (colBlockProj (U idx₁) * (Ahatᵀ * (Qhat - Ahat * P * Bhatᵀ) * Bhat) *
            colBlockProj (V idx₂)) := by rfl

/-- Entrywise update formula for `regRpiaSurfaceStep`: entries outside `U idx₁ ×ˢ V idx₂` stay
fixed, while entries in `U idx₁ ×ˢ V idx₂` update by the scaled normal residual. -/
theorem regRpiaSurfaceStep_apply {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (idx₁ : ι₁) (idx₂ : ι₂)
    (P : Matrix α₁ α₂ ℝ) (i : α₁) (j : α₂) :
    regRpiaSurfaceStep Ahat Bhat Qhat U V idx₁ idx₂ P i j =
      if i ∈ U idx₁ ∧ j ∈ V idx₂ then
        P i j +
          (if ‖colBlockSubmatrix Ahat (U idx₁)‖ ^ 2 * ‖colBlockSubmatrix Bhat (V idx₂)‖ ^ 2 = 0
           then 0
           else (‖colBlockSubmatrix Ahat (U idx₁)‖ ^ 2 *
                 ‖colBlockSubmatrix Bhat (V idx₂)‖ ^ 2)⁻¹) *
            (Ahatᵀ * (Qhat - Ahat * P * Bhatᵀ) * Bhat) i j
      else P i j := by
  simp only [regRpiaSurfaceStep_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    colBlockProj_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  split_ifs <;> simp_all

/-- At zero regularization (`lam = 0`), `regRpiaSurfaceStep` on the augmented surface matrices
recovers the unregularized RPIA surface update on `(A, B, Q)`. -/
theorem regRpiaSurfaceStep_zero_lam {m p k₁ k₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m] [Fintype p]
    [Fintype k₁] [Fintype k₂] [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (A : Matrix m α₁ ℝ) (B : Matrix p α₂ ℝ) (Lu : Matrix k₁ α₁ ℝ) (Lv : Matrix k₂ α₂ ℝ)
    (Q : Matrix m p ℝ) (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (idx₁ : ι₁) (idx₂ : ι₂)
    (P : Matrix α₁ α₂ ℝ) :
    regRpiaSurfaceStep (augSurfaceLeft A 0 Lu) (augSurfaceRight B 0 Lv)
        (augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q) U V idx₁ idx₂ P =
      regRpiaSurfaceStep A B Q U V idx₁ idx₂ P := by
  ext i j
  rw [regRpiaSurfaceStep_apply, regRpiaSurfaceStep_apply]
  have hnormA : ‖colBlockSubmatrix (augSurfaceLeft A 0 Lu) (U idx₁)‖ ^ 2 =
      ‖colBlockSubmatrix A (U idx₁)‖ ^ 2 := by
    rw [frobenius_norm_sq_colBlockSubmatrix, frobenius_norm_sq_colBlockSubmatrix]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Fintype.sum_sum_type]
  have hnormB : ‖colBlockSubmatrix (augSurfaceRight B 0 Lv) (V idx₂)‖ ^ 2 =
      ‖colBlockSubmatrix B (V idx₂)‖ ^ 2 := by
    rw [frobenius_norm_sq_colBlockSubmatrix, frobenius_norm_sq_colBlockSubmatrix]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Fintype.sum_sum_type]
  have hmid :
      ((augSurfaceLeft A 0 Lu)ᵀ *
        (augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q -
          augSurfaceLeft A 0 Lu * P * (augSurfaceRight B 0 Lv)ᵀ) *
        augSurfaceRight B 0 Lv) = Aᵀ * (Q - A * P * Bᵀ) * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    have hq : (augSurfaceLeft A 0 Lu)ᵀ * augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q *
        augSurfaceRight B 0 Lv = Aᵀ * Q * B :=
      transpose_augSurfaceLeft_mul_target_mul_augSurfaceRight A B 0 Lu Lv Q
    have hA : (augSurfaceLeft A 0 Lu)ᵀ * augSurfaceLeft A 0 Lu = Aᵀ * A := by
      rw [augSurfaceLeft_def]
      simpa using transpose_augCurveMatrix_mul_self A le_rfl Lu
    have hB : (augSurfaceRight B 0 Lv)ᵀ * augSurfaceRight B 0 Lv = Bᵀ * B := by
      rw [augSurfaceRight_def]
      simpa using transpose_augCurveMatrix_mul_self B le_rfl Lv
    have hL : (augSurfaceLeft A 0 Lu)ᵀ * (augSurfaceLeft A 0 Lu * P * (augSurfaceRight B 0 Lv)ᵀ) *
          augSurfaceRight B 0 Lv =
        ((augSurfaceLeft A 0 Lu)ᵀ * augSurfaceLeft A 0 Lu) * P *
          ((augSurfaceRight B 0 Lv)ᵀ * augSurfaceRight B 0 Lv) := by
      simp only [Matrix.mul_assoc]
    have hR : Aᵀ * (A * P * Bᵀ) * B = (Aᵀ * A) * P * (Bᵀ * B) := by
      simp only [Matrix.mul_assoc]
    calc (augSurfaceLeft A 0 Lu)ᵀ * augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q *
          augSurfaceRight B 0 Lv -
          (augSurfaceLeft A 0 Lu)ᵀ * (augSurfaceLeft A 0 Lu * P * (augSurfaceRight B 0 Lv)ᵀ) *
          augSurfaceRight B 0 Lv
        = Aᵀ * Q * B - (Aᵀ * A) * P * (Bᵀ * B) := by rw [hq, hL, hA, hB]
      _ = Aᵀ * Q * B - Aᵀ * (A * P * Bᵀ) * B := by rw [hR]
  rw [hnormA, hnormB, hmid]

/-- Unregularized RPIA surface update expressed directly via `fittingSurface` and basis
evaluations `μ i (x h)`, `ν j (y l)` at grid nodes `(x, y)`. -/
theorem regRpiaSurfaceStep_collocation_apply {κ₁ κ₂ ι₁ ι₂ α₁ α₂ : Type*} {d : ℕ}
    [Fintype κ₁] [Fintype κ₂] [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (μ : α₁ → ℝ → ℝ) (ν : α₂ → ℝ → ℝ) (x : κ₁ → ℝ) (y : κ₂ → ℝ)
    (Q : κ₁ → κ₂ → Fin d → ℝ) (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂)
    (idx₁ : ι₁) (idx₂ : ι₂) (P : α₁ → α₂ → Fin d → ℝ) (a : α₁) (b : α₂) (c : Fin d) :
    regRpiaSurfaceStep (collocationMatrix μ x) (collocationMatrix ν y)
        (Matrix.of fun h l ↦ Q h l c) U V idx₁ idx₂ (Matrix.of fun i j ↦ P i j c) a b =
      if a ∈ U idx₁ ∧ b ∈ V idx₂ then
        P a b c +
          (if (∑ i ∈ U idx₁, ∑ h : κ₁, (μ i (x h)) ^ 2) *
                (∑ j ∈ V idx₂, ∑ l : κ₂, (ν j (y l)) ^ 2) = 0
           then 0
           else ((∑ i ∈ U idx₁, ∑ h : κ₁, (μ i (x h)) ^ 2) *
                 (∑ j ∈ V idx₂, ∑ l : κ₂, (ν j (y l)) ^ 2))⁻¹) *
            ∑ h : κ₁, ∑ l : κ₂,
              μ a (x h) * ν b (y l) * (Q h l c - fittingSurface μ ν P (x h) (y l) c)
      else P a b c := by
  rw [regRpiaSurfaceStep_apply, frobenius_norm_sq_colBlockSubmatrix,
    frobenius_norm_sq_colBlockSubmatrix]
  simp only [collocationMatrix_apply, Matrix.of_apply]
  by_cases hab : a ∈ U idx₁ ∧ b ∈ V idx₂
  · simp only [hab]
    congr 3
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
      collocationMatrix_apply, fittingSurface_eq_collocation_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · simp [hab]

/-- Blending-surface update identity: updating control points via `regRpiaSurfaceStep` adds the
block tensor-product basis linear combination over `U idx₁ ×ˢ V idx₂`. -/
theorem fittingSurface_regRpiaSurfaceStep_eq_add {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} {d : ℕ}
    [Fintype m₁] [Fintype m₂] [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (basis₁ : α₁ → ℝ → ℝ) (basis₂ : α₂ → ℝ → ℝ)
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Fin d → Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (idx₁ : ι₁) (idx₂ : ι₂)
    (P : α₁ → α₂ → Fin d → ℝ) (x y : ℝ) (c : Fin d) :
    let wA := ‖colBlockSubmatrix Ahat (U idx₁)‖ ^ 2
    let wB := ‖colBlockSubmatrix Bhat (V idx₂)‖ ^ 2
    let coef := if wA * wB = 0 then 0 else (wA * wB)⁻¹
    let Δ : α₁ → α₂ → ℝ := fun a b ↦
      coef * (Ahatᵀ * (Qhat c - Ahat * (Matrix.of fun i j ↦ P i j c) * Bhatᵀ) * Bhat) a b
    fittingSurface basis₁ basis₂
        (fun a b c' ↦ regRpiaSurfaceStep Ahat Bhat (Qhat c') U V idx₁ idx₂
          (Matrix.of fun i j ↦ P i j c') a b) x y c =
      fittingSurface basis₁ basis₂ P x y c +
        ∑ a ∈ U idx₁, ∑ b ∈ V idx₂, (basis₁ a x * basis₂ b y) * Δ a b := by
  intro wA wB coef Δ
  simp only [fittingSurface_apply, regRpiaSurfaceStep_apply, Matrix.of_apply]
  change (∑ a : α₁, ∑ b : α₂, basis₁ a x * basis₂ b y *
      (if a ∈ U idx₁ ∧ b ∈ V idx₂ then P a b c + Δ a b else P a b c)) =
    (∑ a : α₁, ∑ b : α₂, basis₁ a x * basis₂ b y * P a b c) +
      ∑ a ∈ U idx₁, ∑ b ∈ V idx₂, (basis₁ a x * basis₂ b y) * Δ a b
  have hrow : ∀ a : α₁,
      (∑ b : α₂, basis₁ a x * basis₂ b y *
        (if a ∈ U idx₁ ∧ b ∈ V idx₂ then P a b c + Δ a b else P a b c)) =
      (∑ b : α₂, basis₁ a x * basis₂ b y * P a b c) +
        if a ∈ U idx₁ then ∑ b ∈ V idx₂, (basis₁ a x * basis₂ b y) * Δ a b else 0 := by
    intro a
    by_cases ha : a ∈ U idx₁
    · have hterm : ∀ b : α₂,
          basis₁ a x * basis₂ b y *
            (if a ∈ U idx₁ ∧ b ∈ V idx₂ then P a b c + Δ a b else P a b c) =
          basis₁ a x * basis₂ b y * P a b c +
            if b ∈ V idx₂ then basis₁ a x * basis₂ b y * Δ a b else 0 := by
        intro b
        by_cases hb : b ∈ V idx₂ <;> simp [ha, hb]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      simp [ha]
    · simp [ha]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

/-- Residual transition identity for surface iterates: if `PStar` solves the normal equations
`(Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat`, then
`Z' = Z - c • (M_U * M_Uᵀ * Z * N_V * N_Vᵀ)` for `Z = Ahat * (P - PStar) * Bhatᵀ`. -/
theorem aug_mul_regRpiaSurfaceStep_sub {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (idx₁ : ι₁) (idx₂ : ι₂)
    (P PStar : Matrix α₁ α₂ ℝ)
    (hPStar : (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat) :
    let wA := ‖colBlockSubmatrix Ahat (U idx₁)‖ ^ 2
    let wB := ‖colBlockSubmatrix Bhat (V idx₂)‖ ^ 2
    let c := if wA * wB = 0 then 0 else (wA * wB)⁻¹
    let Z := Ahat * (P - PStar) * Bhatᵀ
    let MU := colBlockSubmatrix Ahat (U idx₁)
    let NV := colBlockSubmatrix Bhat (V idx₂)
    Ahat * (regRpiaSurfaceStep Ahat Bhat Qhat U V idx₁ idx₂ P - PStar) * Bhatᵀ =
      Z - c • (MU * MUᵀ * Z * (NV * NVᵀ)) := by
  intro wA wB c Z MU NV
  have hres : Ahatᵀ * (Qhat - Ahat * P * Bhatᵀ) * Bhat = -(Ahatᵀ * Z * Bhat) := by
    have hZ : Ahatᵀ * Z * Bhat =
        (Ahatᵀ * Ahat) * P * (Bhatᵀ * Bhat) - (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) := by
      dsimp only [Z]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    calc Ahatᵀ * (Qhat - Ahat * P * Bhatᵀ) * Bhat
        = Ahatᵀ * Qhat * Bhat - (Ahatᵀ * Ahat) * P * (Bhatᵀ * Bhat) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = -(Ahatᵀ * Z * Bhat) := by rw [hZ, hPStar]; abel
  have hstep : regRpiaSurfaceStep Ahat Bhat Qhat U V idx₁ idx₂ P - PStar =
      (P - PStar) - c • (colBlockProj (U idx₁) * (Ahatᵀ * Z * Bhat) * colBlockProj (V idx₂)) := by
    rw [regRpiaSurfaceStep_def]
    dsimp only [c, wA, wB]
    rw [hres]
    ext a b
    simp [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [hstep, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  have hU : Ahat * colBlockProj (U idx₁) * Ahatᵀ = MU * MUᵀ :=
    (colBlockSubmatrix_mul_transpose Ahat (U idx₁)).symm
  have hV : Bhat * colBlockProj (V idx₂) * Bhatᵀ = NV * NVᵀ :=
    (colBlockSubmatrix_mul_transpose Bhat (V idx₂)).symm
  calc Ahat * (colBlockProj (U idx₁) * (Ahatᵀ * Z * Bhat) * colBlockProj (V idx₂)) * Bhatᵀ
      = (Ahat * colBlockProj (U idx₁) * Ahatᵀ) * Z * (Bhat * colBlockProj (V idx₂) * Bhatᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = MU * MUᵀ * Z * (NV * NVᵀ) := by
          rw [hU, hV]

end SurfaceSteps

/-! ### 3. Intended-domain nontrivial witness -/

section Witness

/-- Concrete nontrivial witness (`m = 3` data points, `n = 2` control points, nontrivial
two-block partition, positive damping `lam = 1`, `Γ = 1`): verifies joint consistency of full
column rank, `BlockPartition`, and `rpiaBlockPMF` positivity. -/
theorem exists_nontrivial_rpia_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
      (P : BlockPartition (Fin 2) (Fin 2)) (hne : augCurveMatrix A 1 Γ ≠ 0),
      Function.Injective (augCurveMatrix A 1 Γ).mulVec ∧
        (∀ i : Fin 2, 0 < (rpiaBlockPMF (augCurveMatrix A 1 Γ) P hne i).toReal) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : BlockPartition (Fin 2) (Fin 2) :=
    { block := fun i ↦ if i = 0 then {0} else {1}
      pairwiseDisjoint := by
        intro i _ j _ hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simp [Function.onFun]
        · simp [Function.onFun]
        · exact (hij rfl).elim
      cover := fun a ↦ by
        fin_cases a
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩ }
  have hne : augCurveMatrix A 1 Γ ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 (Sum.inl 0)) 0
    simp only [augCurveMatrix_inl, Matrix.zero_apply, A, Matrix.of_apply,
      Matrix.cons_val_zero] at h00
    exact one_ne_zero h00
  refine ⟨A, Γ, P, hne, fun x y hxy ↦ ?_, fun i ↦ ?_⟩
  · have h0 := congr_fun hxy (Sum.inl 0)
    have h1 := congr_fun hxy (Sum.inl 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, augCurveMatrix_inl, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      zero_add] at h0 h1
    ext k
    fin_cases k
    · exact h0
    · exact h1
  · rw [rpiaBlockPMF_apply]
    refine div_pos ((frobenius_norm_sq_pos_iff _).mpr ?_) ((frobenius_norm_sq_pos_iff _).mpr hne)
    fin_cases i <;> intro h0
    · have h00 := congr_fun (congr_fun h0 (Sum.inl 0)) ⟨0, by simp [P]⟩
      simp only [colBlockSubmatrix_apply, augCurveMatrix_inl, Matrix.zero_apply, A,
        Matrix.of_apply, Matrix.cons_val_zero] at h00
      exact one_ne_zero h00
    · have h11 := congr_fun (congr_fun h0 (Sum.inl 1)) ⟨1, by simp [P]⟩
      simp only [colBlockSubmatrix_apply, augCurveMatrix_inl, Matrix.zero_apply, A,
        Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h11
      exact one_ne_zero h11

end Witness

end Papers.arxiv_2506_03526
