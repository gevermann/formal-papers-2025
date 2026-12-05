module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Buerger, Mark Cannon, "Safe
   adaptive NMPC using ellipsoidal tubes", arXiv:2501.14670, https://arxiv.org/abs/2501.14670.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2501_14670.LinearizationDynamics
public import Papers.arxiv_2501_14670.QuadraticEllipsoids

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Ellipsoidal Tube Membership LMI and Stage-Cost Upper Bounds

This module formalizes Sections IV and V of Johannes Buerger and Mark Cannon,
*Safe adaptive NMPC using ellipsoidal tubes* (`arXiv:2501.14670`):
1. The disturbance-weighted matrix `Ψ^{(r)} = (V⁻¹ - w^{(r)} w^{(r)⊤} σ⁻²)⁻¹`, its closed-form
   Sherman–Morrison action, positive definiteness under `w^{(r)⊤} V w^{(r)} < σ²`, the
   ellipsoidal disturbance-absorption inequality, and the contraction rate `λ_k`.
2. The `3 × 3` block LMI `(17)` (`tubeBlockLMI`) and its Schur-complement equivalence, Lemma 1
   (`lemma1_beta_mode1_dynamics`), and one-step polytopic tube invariance (`tube_membership_step`).
3. The second-order cone stage-cost upper bound (`stageCostUpperBound`) and quadratic stage-cost
   bound (`stageCost_le_stageCostUpperBound`).

All theorems in this file are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_14670

open scoped BigOperators Matrix

/-! ### 1. Disturbance-Weighted Matrix and Contraction Rate -/

/-- Disturbance-weighted matrix `Ψ^{(r)} = (V⁻¹ - w wᵀ σ⁻²)⁻¹`. -/
@[expose] noncomputable def disturbanceMetric {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (w : n → ℝ) (σ : ℝ) : Matrix n n ℝ :=
  (V⁻¹ - (σ ^ 2)⁻¹ • Matrix.vecMulVec w w)⁻¹

/-- Definitional unfolding of `disturbanceMetric`. -/
theorem disturbanceMetric_def {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (w : n → ℝ) (σ : ℝ) :
    disturbanceMetric V w σ = (V⁻¹ - (σ ^ 2)⁻¹ • Matrix.vecMulVec w w)⁻¹ :=
  rfl

/-- Contraction rate `λ_k = max_{j, r} ‖(Φ + C^{(j)}) V⁻¹ᐟ²‖_{Ψ^{(r)}}²`. -/
@[expose] noncomputable def tubeContractionRate {n ν1 νw : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν1] [Nonempty ν1] [Fintype νw] [Nonempty νw]
    (V : Matrix n n ℝ) (Φ : Matrix n n ℝ) (C : ν1 → Matrix n n ℝ)
    (wVerts : νw → n → ℝ) (σ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : ν1 × νw ↦
    quadOpNormSq V (disturbanceMetric V (wVerts p.2) σ) (Φ + C p.1)

/-- Definitional unfolding of `tubeContractionRate`. -/
theorem tubeContractionRate_def {n ν1 νw : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν1] [Nonempty ν1] [Fintype νw] [Nonempty νw]
    (V : Matrix n n ℝ) (Φ : Matrix n n ℝ) (C : ν1 → Matrix n n ℝ)
    (wVerts : νw → n → ℝ) (σ : ℝ) :
    tubeContractionRate V Φ C wVerts σ =
      Finset.univ.sup' Finset.univ_nonempty fun p : ν1 × νw ↦
        quadOpNormSq V (disturbanceMetric V (wVerts p.2) σ) (Φ + C p.1) :=
  rfl

private theorem inv_mulVec_mulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) (x : n → ℝ) :
    V⁻¹ *ᵥ (V *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV.det_pos.ne'.isUnit, Matrix.one_mulVec]

private theorem vecMulVec_mulVec_eq {n : Type*} [Fintype n] (w v : n → ℝ) :
    Matrix.vecMulVec w w *ᵥ v = (w ⬝ᵥ v) • w := by
  ext i
  simp only [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem shermanMorrison_forward {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) {w : n → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hw : quadNormSq V w < σ ^ 2) (u : n → ℝ) :
    (V⁻¹ - (σ ^ 2)⁻¹ • Matrix.vecMulVec w w) *ᵥ
      (V *ᵥ u + ((w ⬝ᵥ (V *ᵥ u)) / (σ ^ 2 - quadNormSq V w)) • (V *ᵥ w)) = u := by
  set d : ℝ := σ ^ 2 - quadNormSq V w
  have hd : 0 < d := sub_pos.mpr hw
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  set c : ℝ := (w ⬝ᵥ (V *ᵥ u)) / d
  set v : n → ℝ := V *ᵥ u + c • (V *ᵥ w)
  have hVinv_v : V⁻¹ *ᵥ v = u + c • w := by
    simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, inv_mulVec_mulVec_self hV]
  have hwv : w ⬝ᵥ v = w ⬝ᵥ (V *ᵥ u) + c * quadNormSq V w := by
    simp only [v, dotProduct_add, dotProduct_smul, smul_eq_mul, quadNormSq_def]
  have hcoeff : (σ ^ 2)⁻¹ * (w ⬝ᵥ v) = c := by
    rw [hwv]
    have hcw : quadNormSq V w = σ ^ 2 - d := by simp [d]
    rw [hcw]
    dsimp only [c]
    field_simp [hσ2, hd.ne']
    ring
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hVinv_v, vecMulVec_mulVec_eq,
    smul_smul, hcoeff, add_sub_cancel_right]

/-- Closed-form Sherman–Morrison action of the disturbance-weighted matrix:
`Ψ u = V u + ((wᵀ V u) / (σ² - wᵀ V w)) V w`. -/
theorem disturbanceMetric_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) {w : n → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hw : quadNormSq V w < σ ^ 2) (u : n → ℝ) :
    disturbanceMetric V w σ *ᵥ u =
      V *ᵥ u + ((w ⬝ᵥ (V *ᵥ u)) / (σ ^ 2 - quadNormSq V w)) • (V *ᵥ w) := by
  set A : Matrix n n ℝ := V⁻¹ - (σ ^ 2)⁻¹ • Matrix.vecMulVec w w
  have hsurj : Function.Surjective A.mulVecLin := fun y ↦
    ⟨V *ᵥ y + ((w ⬝ᵥ (V *ᵥ y)) / (σ ^ 2 - quadNormSq V w)) • (V *ᵥ w),
      shermanMorrison_forward hV hσ hw y⟩
  have hinj : Function.Injective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mpr hsurj
  let e : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩
  let B : Matrix n n ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hBA : B * A = 1 := by
    ext i j
    have h1 : B *ᵥ (A *ᵥ Pi.single j 1) = Pi.single j 1 := by
      simp only [B, LinearMap.toMatrix'_mulVec]
      exact e.symm_apply_apply (Pi.single j 1)
    have h2 : (B * A) *ᵥ Pi.single j 1 = Pi.single j 1 := by rwa [Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using
      congr_fun h2 i
  have hA_det : IsUnit A.det := by
    have hdet : B.det * A.det = 1 := by
      simpa [Matrix.det_mul] using congr_arg Matrix.det hBA
    exact isUnit_iff_exists_inv'.mpr ⟨B.det, hdet⟩
  conv_lhs =>
    rw [disturbanceMetric_def, ← shermanMorrison_forward hV hσ hw u]
  change A⁻¹ *ᵥ (A *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mulVec]

/-- Quadratic form identity for the disturbance-weighted matrix:
`uᵀ Ψ u = uᵀ V u + (wᵀ V u)² / (σ² - wᵀ V w)`. -/
theorem quadNormSq_disturbanceMetric_eq {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) {w : n → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hw : quadNormSq V w < σ ^ 2) (u : n → ℝ) :
    quadNormSq (disturbanceMetric V w σ) u =
      quadNormSq V u + (w ⬝ᵥ (V *ᵥ u)) ^ 2 / (σ ^ 2 - quadNormSq V w) := by
  have hsymm : u ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ (V *ᵥ u) := by
    simpa using hV.isHermitian.star_dotProduct_mulVec_comm u w
  rw [quadNormSq_def, disturbanceMetric_inv_mulVec hV hσ hw u, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hsymm]
  simp only [quadNormSq_def]
  ring

/-- The disturbance-weighted matrix `Ψ` is positive definite whenever `V ≻ 0` and
`wᵀ V w < σ²`. -/
theorem disturbanceMetric_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) {w : n → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hw : quadNormSq V w < σ ^ 2) :
    (disturbanceMetric V w σ).PosDef := by
  have hvec_herm : (Matrix.vecMulVec w w).IsHermitian := by
    ext i j
    simp [Matrix.vecMulVec, mul_comm]
  have hA_herm : (V⁻¹ - (σ ^ 2)⁻¹ • Matrix.vecMulVec w w).IsHermitian :=
    hV.inv.isHermitian.sub (hvec_herm.smul (star_trivial ((σ ^ 2)⁻¹)))
  have hΨ_herm : (disturbanceMetric V w σ).IsHermitian := by
    rw [disturbanceMetric_def]
    exact hA_herm.inv
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hΨ_herm fun x hx ↦ ?_
  change 0 < quadNormSq (disturbanceMetric V w σ) x
  rw [quadNormSq_disturbanceMetric_eq hV hσ hw x]
  have hxV : 0 < quadNormSq V x := by
    simpa [quadNormSq_def] using hV.dotProduct_mulVec_pos hx
  have hterm : 0 ≤ (w ⬝ᵥ (V *ᵥ x)) ^ 2 / (σ ^ 2 - quadNormSq V w) :=
    div_nonneg (sq_nonneg _) (sub_pos.mpr hw).le
  linarith

/-- Ellipsoidal disturbance-absorption bound: if `uᵀ Ψ u ≤ λ eᵀ V e`, then
`(u + w)ᵀ V (u + w) ≤ λ eᵀ V e + σ²`. -/
theorem quadNormSq_add_le_of_disturbanceMetric {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) {w : n → ℝ} {σ lam : ℝ}
    (hσ : 0 < σ) (hw : quadNormSq V w < σ ^ 2) (_hlam : 0 ≤ lam)
    (M : Matrix n n ℝ) (e : n → ℝ)
    (hM : quadNormSq (disturbanceMetric V w σ) (M *ᵥ e) ≤ lam * quadNormSq V e) :
    quadNormSq V (M *ᵥ e + w) ≤ lam * quadNormSq V e + σ ^ 2 := by
  set u : n → ℝ := M *ᵥ e
  set d : ℝ := σ ^ 2 - quadNormSq V w
  have hd : 0 < d := sub_pos.mpr hw
  have hsymm : u ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ (V *ᵥ u) := by
    simpa using hV.isHermitian.star_dotProduct_mulVec_comm u w
  have hexpand :
      quadNormSq V (u + w) =
        quadNormSq V u + 2 * (w ⬝ᵥ (V *ᵥ u)) + quadNormSq V w := by
    simp only [quadNormSq_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsymm]
    ring
  have hdiff :
      (quadNormSq (disturbanceMetric V w σ) u + σ ^ 2) - quadNormSq V (u + w) =
        (w ⬝ᵥ (V *ᵥ u) - d) ^ 2 / d := by
    rw [quadNormSq_disturbanceMetric_eq hV hσ hw u, hexpand]
    have hσeq : σ ^ 2 = quadNormSq V w + d := by simp [d]
    rw [hσeq]
    field_simp [hd.ne']
    ring
  have hnonneg : 0 ≤ (w ⬝ᵥ (V *ᵥ u) - d) ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
  linarith

/-- Componentwise upper bound for `tubeContractionRate`. -/
theorem le_tubeContractionRate {n ν1 νw : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν1] [Nonempty ν1] [Fintype νw] [Nonempty νw]
    (V : Matrix n n ℝ) (Φ : Matrix n n ℝ) (C : ν1 → Matrix n n ℝ)
    (wVerts : νw → n → ℝ) (σ : ℝ) (j : ν1) (r : νw) :
    quadOpNormSq V (disturbanceMetric V (wVerts r) σ) (Φ + C j) ≤
      tubeContractionRate V Φ C wVerts σ :=
  Finset.le_sup' (fun p : ν1 × νw ↦
    quadOpNormSq V (disturbanceMetric V (wVerts p.2) σ) (Φ + C p.1)) (Finset.mem_univ (j, r))

/-- Nonnegativity of `tubeContractionRate` when `V ≻ 0` and `w^{(r)⊤} V w^{(r)} < σ²`
for all `r`. -/
theorem tubeContractionRate_nonneg {n ν1 νw : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν1] [Nonempty ν1] [Fintype νw] [Nonempty νw]
    {V : Matrix n n ℝ} (hV : V.PosDef) (Φ : Matrix n n ℝ) (C : ν1 → Matrix n n ℝ)
    {wVerts : νw → n → ℝ} {σ : ℝ} (hσ : 0 < σ) (hw : ∀ r, quadNormSq V (wVerts r) < σ ^ 2) :
    0 ≤ tubeContractionRate V Φ C wVerts σ := by
  obtain ⟨j₀⟩ := ‹Nonempty ν1›
  obtain ⟨r₀⟩ := ‹Nonempty νw›
  have hΨ := (disturbanceMetric_posDef hV hσ (hw r₀)).posSemidef
  exact (quadOpNormSq_nonneg hV hΨ (Φ + C j₀)).trans
    (le_tubeContractionRate V Φ C wVerts σ j₀ r₀)

/-! ### 2. Block LMI `(17)`, Lemma 1, and Polytopic Tube Membership -/

/-- Block `3 × 3` LMI matrix `(17)` characterizing the contraction rate `λ`:
`[[λ V, 0, (Φ + C_j)ᵀ], [0, σ², w_rᵀ], [Φ + C_j, w_r, V⁻¹]]`. -/
@[expose] noncomputable def tubeBlockLMI {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (Φ Cj : Matrix n n ℝ) (wr : n → ℝ) (σ lam : ℝ) :
    Matrix ((n ⊕ Unit) ⊕ n) ((n ⊕ Unit) ⊕ n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (lam • V) 0 0 (Matrix.of fun _ _ ↦ σ ^ 2))
    (Matrix.fromRows (Φ + Cj)ᵀ (Matrix.replicateRow Unit wr))
    (Matrix.fromCols (Φ + Cj) (Matrix.replicateCol Unit wr))
    V⁻¹

/-- Definitional unfolding of `tubeBlockLMI`. -/
theorem tubeBlockLMI_def {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (Φ Cj : Matrix n n ℝ) (wr : n → ℝ) (σ lam : ℝ) :
    tubeBlockLMI V Φ Cj wr σ lam =
      Matrix.fromBlocks
        (Matrix.fromBlocks (lam • V) 0 0 (Matrix.of fun _ _ ↦ σ ^ 2))
        (Matrix.fromRows (Φ + Cj)ᵀ (Matrix.replicateRow Unit wr))
        (Matrix.fromCols (Φ + Cj) (Matrix.replicateCol Unit wr))
        V⁻¹ :=
  rfl

private theorem transpose_mul_herm_mul_isSymm {m n : Type*} [Fintype m]
    {V : Matrix m m ℝ} (hV : V.IsHermitian) (M : Matrix m n ℝ) :
    (Mᵀ * V * M).IsSymm := by
  have hVT : Vᵀ = V := by simpa using hV.eq
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hVT, Matrix.mul_assoc]

private theorem tubeBlockLMI_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) (Φ Cj : Matrix n n ℝ) (wr : n → ℝ) (σ lam : ℝ) :
    (tubeBlockLMI V Φ Cj wr σ lam).IsSymm := by
  have hVsymm : ∀ i j, V j i = V i j := fun i j ↦ by
    simpa using congr_fun (congr_fun hV.isHermitian.eq i) j
  have hVinv_symm : ∀ i j, V⁻¹ j i = V⁻¹ i j := fun i j ↦ by
    simpa using congr_fun (congr_fun hV.inv.isHermitian.eq i) j
  ext ((i | ⟨⟩) | i) ((j | ⟨⟩) | j) <;>
    simp [tubeBlockLMI, hVsymm, hVinv_symm, Matrix.fromCols, Matrix.fromRows,
      Matrix.replicateCol, Matrix.replicateRow, Sum.elim]

private theorem tubeBlockLMI_schur_eq {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) (Φ Cj : Matrix n n ℝ) (wr : n → ℝ) (σ lam : ℝ) :
    let M := Φ + Cj
    let u := Mᵀ *ᵥ (V *ᵥ wr)
    let A := Matrix.fromBlocks (lam • V) 0 0 (Matrix.of fun (_ _ : Unit) ↦ σ ^ 2)
    let B := Matrix.fromRows Mᵀ (Matrix.replicateRow Unit wr)
    A - B * (V⁻¹)⁻¹ * Bᵀ =
      Matrix.fromBlocks
        (lam • V - Mᵀ * V * M)
        (-Matrix.replicateCol Unit u)
        (-Matrix.replicateRow Unit u)
        (Matrix.of fun (_ _ : Unit) ↦ σ ^ 2 - quadNormSq V wr) := by
  intro M u A B
  have hVinv : (V⁻¹)⁻¹ = V := Matrix.nonsing_inv_nonsing_inv V hV.det_pos.ne'.isUnit
  have hVsymm : ∀ i j, V j i = V i j := fun i j ↦ by
    simpa using congr_fun (congr_fun hV.isHermitian.eq i) j
  rw [hVinv]
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp [A, B, M, Matrix.mul_apply]
  · simp [A, B, u, M, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.replicateRow, Matrix.replicateCol, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.transpose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.neg_apply, Matrix.replicateRow_apply, Matrix.mulVec, dotProduct,
      Matrix.zero_apply, zero_sub, neg_inj, A, B, u, M, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hVsymm b a]
    ring
  · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply, Matrix.fromRows_apply_inr, Matrix.of_apply,
      Matrix.replicateRow_apply, quadNormSq_def, Matrix.mulVec, dotProduct, A, B,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Schur-complement equivalence for the `3 × 3` block LMI `(17)`:
`tubeBlockLMI V Φ Cj wr σ lam ⪰ 0` iff `0 ≤ λ` and
`((Φ + C_j) e)ᵀ Ψ^{(r)} ((Φ + C_j) e) ≤ λ eᵀ V e` for all `e`. -/
theorem tubeBlockLMI_posSemidef_iff {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) (Φ Cj : Matrix n n ℝ) (wr : n → ℝ) {σ lam : ℝ}
    (hσ : 0 < σ) (hw : quadNormSq V wr < σ ^ 2) :
    (tubeBlockLMI V Φ Cj wr σ lam).PosSemidef ↔
      0 ≤ lam ∧ ∀ e : n → ℝ,
        quadNormSq (disturbanceMetric V wr σ) ((Φ + Cj) *ᵥ e) ≤ lam * quadNormSq V e := by
  have hVsymm : ∀ i j, V j i = V i j := fun i j ↦ by
    simpa using congr_fun (congr_fun hV.isHermitian.eq i) j
  set M := Φ + Cj
  set d := σ ^ 2 - quadNormSq V wr
  have hd : 0 < d := sub_pos.mpr hw
  set u : n → ℝ := Mᵀ *ᵥ (V *ᵥ wr)
  set S₁ : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
    Matrix.fromBlocks
      (lam • V - Mᵀ * V * M)
      (-Matrix.replicateCol Unit u)
      (-Matrix.replicateRow Unit u)
      (Matrix.of fun (_ _ : Unit) ↦ d)
  have hschur1 :
      (tubeBlockLMI V Φ Cj wr σ lam).PosSemidef ↔ S₁.PosSemidef := by
    rw [tubeBlockLMI_def]
    have hBT :
        (Matrix.fromRows Mᵀ (Matrix.replicateRow Unit wr))ᵀ =
          Matrix.fromCols M (Matrix.replicateCol Unit wr) := by
      ext i (j | ⟨⟩) <;> simp [Matrix.fromCols, Matrix.fromRows, Matrix.replicateCol,
        Matrix.replicateRow, Sum.elim]
    have hsymm := tubeBlockLMI_isSymm hV Φ Cj wr σ lam
    rw [tubeBlockLMI_def, ← hBT] at hsymm
    rw [← hBT, posSemidef_fromBlocks_iff_schur₂₂ _ _ hV.inv hsymm]
    rw [tubeBlockLMI_schur_eq hV Φ Cj wr σ lam]
  set D₂ : Matrix Unit Unit ℝ := Matrix.of fun (_ _ : Unit) ↦ d
  have hD₂ : D₂.PosDef := by
    have hD₂_herm : D₂.IsHermitian := by ext ⟨⟩ ⟨⟩; rfl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hD₂_herm fun x hx ↦ ?_
    have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun ⟨⟩ ↦ h)
    have hxsq : 0 < x () * x () := mul_self_pos.mpr hx0
    have hval : x ⬝ᵥ D₂ *ᵥ x = (x () * x ()) * d := by
      simp [D₂, dotProduct, Matrix.mulVec, mul_assoc, mul_comm]
    simpa [hval] using mul_pos hxsq hd
  set S₂ : Matrix n n ℝ := lam • V - Mᵀ * V * M - d⁻¹ • Matrix.vecMulVec u u
  have hschur2 : S₁.PosSemidef ↔ S₂.PosSemidef := by
    have hMVM_symm : (Mᵀ * V * M).IsSymm := transpose_mul_herm_mul_isSymm hV.isHermitian M
    have hS₁_symm : S₁.IsSymm := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · have hMVM_ij : (Mᵀ * V * M) j i = (Mᵀ * V * M) i j :=
          congr_fun (congr_fun hMVM_symm.eq i) j
        simp [S₁, hVsymm, hMVM_ij]
      · simp [S₁, Matrix.replicateCol, Matrix.replicateRow]
      · simp [S₁, Matrix.replicateCol, Matrix.replicateRow]
      · rfl
    have hR_eq : (-Matrix.replicateCol Unit u)ᵀ = -Matrix.replicateRow Unit u := by
      ext ⟨⟩ j; simp [Matrix.replicateCol, Matrix.replicateRow]
    have hS₁_eq :
        S₁ = Matrix.fromBlocks (lam • V - Mᵀ * V * M) (-Matrix.replicateCol Unit u)
          (-Matrix.replicateCol Unit u)ᵀ D₂ := by
      rw [hR_eq]
    rw [hS₁_eq] at hS₁_symm ⊢
    rw [posSemidef_fromBlocks_iff_schur₂₂ _ _ hD₂ hS₁_symm]
    have hD₂_inv : D₂⁻¹ = Matrix.of fun (_ _ : Unit) ↦ d⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨⟩ ⟨⟩
      simp [D₂, Matrix.mul_apply, mul_inv_cancel₀ hd.ne']
    have hS₂_eq :
        (lam • V - Mᵀ * V * M) -
          (-Matrix.replicateCol Unit u) * D₂⁻¹ * (-Matrix.replicateCol Unit u)ᵀ = S₂ := by
      rw [hD₂_inv, hR_eq]
      ext i j
      simp [S₂, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow, Matrix.vecMulVec,
        mul_assoc, mul_left_comm, mul_comm]
    rw [hS₂_eq]
  have hS₂_herm : S₂.IsHermitian := by
    have hvec_herm : (Matrix.vecMulVec u u).IsHermitian := by
      ext i j; simp [Matrix.vecMulVec, mul_comm]
    have hMVM_herm : (Mᵀ * V * M).IsHermitian := by
      simpa [Matrix.IsHermitian] using (transpose_mul_herm_mul_isSymm hV.isHermitian M).eq
    exact ((hV.isHermitian.smul (star_trivial lam)).sub hMVM_herm).sub
      (hvec_herm.smul (star_trivial d⁻¹))
  have hS₂_quad : ∀ e : n → ℝ,
      e ⬝ᵥ S₂ *ᵥ e =
        lam * quadNormSq V e - quadNormSq (disturbanceMetric V wr σ) (M *ᵥ e) := by
    intro e
    rw [quadNormSq_disturbanceMetric_eq hV hσ hw (M *ᵥ e)]
    have hu_dot : u ⬝ᵥ e = wr ⬝ᵥ (V *ᵥ (M *ᵥ e)) := by
      have h1 : u ⬝ᵥ e = (V *ᵥ wr) ⬝ᵥ (M *ᵥ e) := by
        dsimp only [u]
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      have h2 : (V *ᵥ wr) ⬝ᵥ (M *ᵥ e) = wr ⬝ᵥ (V *ᵥ (M *ᵥ e)) := by
        rw [dotProduct_comm]
        simpa using hV.isHermitian.star_dotProduct_mulVec_comm (M *ᵥ e) wr
      exact h1.trans h2
    have hMVM : e ⬝ᵥ (Mᵀ * V * M) *ᵥ e = quadNormSq V (M *ᵥ e) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
        dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
        quadNormSq_def]
    have hdot_symm : e ⬝ᵥ u = u ⬝ᵥ e := dotProduct_comm e u
    simp only [S₂, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hMVM, vecMulVec_mulVec_eq, hdot_symm, hu_dot, quadNormSq_def, d]
    ring
  have hS₂_iff :
      S₂.PosSemidef ↔ ∀ e : n → ℝ,
        quadNormSq (disturbanceMetric V wr σ) (M *ᵥ e) ≤ lam * quadNormSq V e := by
    constructor
    · intro hS₂ e
      have h0 : 0 ≤ e ⬝ᵥ S₂ *ᵥ e := by simpa using hS₂.dotProduct_mulVec_nonneg e
      rw [hS₂_quad e] at h0
      linarith
    · intro hforall
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS₂_herm fun e ↦ ?_
      change 0 ≤ e ⬝ᵥ S₂ *ᵥ e
      rw [hS₂_quad e]
      linarith [hforall e]
  rw [hschur1, hschur2, hS₂_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  set e₀ : n → ℝ := fun _ ↦ 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨i⟩ := ‹Nonempty n›
    simpa [e₀] using congr_fun h0 i
  have hVe₀ : 0 < quadNormSq V e₀ := by
    simpa [quadNormSq_def] using hV.dotProduct_mulVec_pos he₀
  have hΨ := (disturbanceMetric_posDef hV hσ hw).posSemidef
  have h0 : 0 ≤ lam * quadNormSq V e₀ :=
    (quadNormSq_nonneg hΨ (M *ᵥ e₀)).trans (h e₀)
  exact nonneg_of_mul_nonneg_left h0 hVe₀

/-- Lemma 1 (`lem:beta_mode1_dynamics`): sufficient scalar inequality on `β_{k+1}` guaranteeing
the vertex-wise tube membership bound `(15)`. -/
theorem lemma1_beta_mode1_dynamics {n nu ν1 νθ νw : Type*} [Fintype n] [DecidableEq n]
    [Fintype nu] [Fintype ν1] [Nonempty ν1] [Fintype νw] [Nonempty νw]
    {V : Matrix n n ℝ} (hV : V.PosDef) (Φ : Matrix n n ℝ)
    (C : ν1 → Matrix n n ℝ) (D : ν1 → Matrix n nu ℝ)
    (zk : n → ℝ) (vk : nu → ℝ) (δ0Vert : νθ → n → ℝ)
    {wVerts : νw → n → ℝ} {σ : ℝ} (hσ : 0 < σ) (hw : ∀ r, quadNormSq V (wVerts r) < σ ^ 2)
    {βk βk1 : ℝ} (_hβk : 0 ≤ βk) {e : n → ℝ} (he : e ∈ scaledEllipsoid V (βk ^ 2))
    (j : ν1) (q : νθ) (r : νw)
    (hβk1 : Real.sqrt (tubeContractionRate V Φ C wVerts σ * βk ^ 2 + σ ^ 2) +
      quadNorm V (C j *ᵥ zk + D j *ᵥ vk + δ0Vert q) ≤ βk1) :
    quadNorm V (C j *ᵥ zk + D j *ᵥ vk + δ0Vert q) +
      quadNorm V ((Φ + C j) *ᵥ e + wVerts r) ≤ βk1 := by
  set lam := tubeContractionRate V Φ C wVerts σ
  have hlam : 0 ≤ lam := tubeContractionRate_nonneg hV Φ C hσ hw
  have hΨ := (disturbanceMetric_posDef hV hσ (hw r)).posSemidef
  have hop : quadNormSq (disturbanceMetric V (wVerts r) σ) ((Φ + C j) *ᵥ e) ≤
      lam * quadNormSq V e := by
    calc
      quadNormSq (disturbanceMetric V (wVerts r) σ) ((Φ + C j) *ᵥ e)
          ≤ quadOpNormSq V (disturbanceMetric V (wVerts r) σ) (Φ + C j) * quadNormSq V e :=
        quadNormSq_mulVec_le_quadOpNormSq hV hΨ (Φ + C j) e
      _ ≤ lam * quadNormSq V e :=
        mul_le_mul_of_nonneg_right (le_tubeContractionRate V Φ C wVerts σ j r)
          (quadNormSq_nonneg hV.posSemidef e)
  have habs : quadNormSq V ((Φ + C j) *ᵥ e + wVerts r) ≤ lam * βk ^ 2 + σ ^ 2 := by
    have h1 := quadNormSq_add_le_of_disturbanceMetric hV hσ (hw r) hlam (Φ + C j) e hop
    have h2 : lam * quadNormSq V e ≤ lam * βk ^ 2 :=
      mul_le_mul_of_nonneg_left he hlam
    linarith
  have hsqrt : quadNorm V ((Φ + C j) *ᵥ e + wVerts r) ≤ Real.sqrt (lam * βk ^ 2 + σ ^ 2) :=
    Real.sqrt_le_sqrt habs
  linarith

private theorem sum_triple_smul {α β γ E : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid E] [Module ℝ E]
    (a : α → ℝ) (b : β → ℝ) (c : γ → ℝ) (f : α → β → γ → E) :
    (∑ p : α × β × γ, (a p.1 * b p.2.1 * c p.2.2) • f p.1 p.2.1 p.2.2) =
      ∑ i, a i • ∑ j, b j • ∑ k, c k • f i j k := by
  simp only [Fintype.sum_prod_type, mul_smul, Finset.smul_sum]

/-- Polytopic one-step tube invariance (`eq:tube_mem_cond`): if the vertex condition `(15)` holds
for all `j`, `q`, `r` and all `e ∈ ℰ(V, β_k²)`, then `Φ e + w + δ⁰ + δ¹ ∈ ℰ(V, β_{k+1}²)` for all
convex combinations `w ∈ co{w^{(r)}}`, `δ⁰ ∈ co{δ^{0(q)}}`, and
`δ¹ = ∑ j, α_j (C^{(j)}(z_k + e) + D^{(j)} v_k)`. -/
theorem tube_membership_step {n nu ν1 νθ νw : Type*} [Fintype n] [Fintype nu] [Fintype ν1]
    {V : Matrix n n ℝ} (hV : V.PosDef) (Φ : Matrix n n ℝ)
    (C : ν1 → Matrix n n ℝ) (D : ν1 → Matrix n nu ℝ)
    (zk : n → ℝ) (vk : nu → ℝ) (δ0Vert : νθ → n → ℝ) (wVerts : νw → n → ℝ)
    {βk βk1 : ℝ} (hβk1 : 0 ≤ βk1)
    (hvert : ∀ (j : ν1) (q : νθ) (r : νw) (e : n → ℝ), e ∈ scaledEllipsoid V (βk ^ 2) →
      quadNorm V (C j *ᵥ zk + D j *ᵥ vk + δ0Vert q) +
        quadNorm V ((Φ + C j) *ᵥ e + wVerts r) ≤ βk1)
    {e w δ0 δ1 : n → ℝ} (he : e ∈ scaledEllipsoid V (βk ^ 2))
    (hw : w ∈ convexHull ℝ (Set.range wVerts))
    (hδ0 : δ0 ∈ convexHull ℝ (Set.range δ0Vert))
    (α : ν1 → ℝ) (hα0 : ∀ j, 0 ≤ α j) (hα1 : ∑ j, α j = 1)
    (hδ1 : δ1 = ∑ j, α j • (C j *ᵥ (zk + e) + D j *ᵥ vk)) :
    Φ *ᵥ e + w + δ0 + δ1 ∈ scaledEllipsoid V (βk1 ^ 2) := by
  classical
  rw [mem_scaledEllipsoid_sq_iff hV.posSemidef hβk1]
  rw [mem_convexHull_iff_exists_fintype] at hw hδ0
  obtain ⟨ιw, _, cw, zw, hcw0, hcw1, hzw_mem, hweq⟩ := hw
  obtain ⟨ιθ, _, cθ, zθ, hcθ0, hcθ1, hzθ_mem, hδ0eq⟩ := hδ0
  let iw : ιw → νw := fun a ↦ (hzw_mem a).choose
  have hiw : ∀ a, wVerts (iw a) = zw a := fun a ↦ (hzw_mem a).choose_spec
  let iθ : ιθ → νθ := fun b ↦ (hzθ_mem b).choose
  have hiθ : ∀ b, δ0Vert (iθ b) = zθ b := fun b ↦ (hzθ_mem b).choose_spec
  let g : ν1 → n → ℝ := fun j ↦ C j *ᵥ (zk + e) + D j *ᵥ vk
  let v : ν1 → νθ → νw → n → ℝ := fun j q r ↦
    (C j *ᵥ zk + D j *ᵥ vk + δ0Vert q) + ((Φ + C j) *ᵥ e + wVerts r)
  have hv_norm : ∀ j q r, quadNorm V (v j q r) ≤ βk1 := fun j q r ↦
    (quadNorm_add_le hV.posSemidef _ _).trans (hvert j q r e he)
  have hv_expand : ∀ j q r,
      v j q r = Φ *ᵥ e + wVerts r + δ0Vert q + g j := by
    intro j q r
    simp only [v, g, Matrix.add_mulVec, Matrix.mulVec_add]
    abel
  let S : Set (n → ℝ) := {x | quadNorm V x ≤ βk1}
  have hS_conv : Convex ℝ S := by
    simpa [S] using (quadNorm_convex hV.posSemidef).convex_le βk1
  have hsum_mem :
      (∑ p : ν1 × ιw × ιθ, (α p.1 * cw p.2.1 * cθ p.2.2) • v p.1 (iθ p.2.2) (iw p.2.1)) ∈ S := by
    refine hS_conv.sum_mem ?_ ?_ ?_
    · rintro ⟨j, a, b⟩ _
      exact mul_nonneg (mul_nonneg (hα0 j) (hcw0 a)) (hcθ0 b)
    · have hsum_one :
          (∑ p : ν1 × ιw × ιθ, (α p.1 * cw p.2.1 * cθ p.2.2) • (1 : ℝ)) = 1 := by
        rw [sum_triple_smul α cw cθ (fun _ _ _ ↦ (1 : ℝ))]
        simp only [smul_eq_mul, hcθ1, mul_one, hcw1, hα1]
      simpa only [smul_eq_mul, mul_one] using hsum_one
    · rintro ⟨j, a, b⟩ _
      exact hv_norm j (iθ b) (iw a)
  have hsum_eq :
      (∑ p : ν1 × ιw × ιθ, (α p.1 * cw p.2.1 * cθ p.2.2) • v p.1 (iθ p.2.2) (iw p.2.1)) =
        Φ *ᵥ e + w + δ0 + δ1 := by
    rw [sum_triple_smul α cw cθ (fun j a b ↦ v j (iθ b) (iw a))]
    simp only [hv_expand, smul_add, Finset.sum_add_distrib]
    have h1 :
        (∑ j : ν1, α j • ∑ a : ιw, cw a • ∑ _b : ιθ, cθ _b • (Φ *ᵥ e)) = Φ *ᵥ e := by
      simp only [← Finset.sum_smul, hcθ1, one_smul, hcw1, hα1]
    have h2 :
        (∑ j : ν1, α j • ∑ a : ιw, cw a • ∑ _b : ιθ, cθ _b • wVerts (iw a)) = w := by
      simp only [← Finset.sum_smul, hcθ1, one_smul, hiw, hweq, hα1]
    have h3 :
        (∑ j : ν1, α j • ∑ a : ιw, cw a • ∑ b : ιθ, cθ b • δ0Vert (iθ b)) = δ0 := by
      simp only [hiθ, hδ0eq, ← Finset.sum_smul, hcw1, one_smul, hα1]
    have h4 :
        (∑ j : ν1, α j • ∑ a : ιw, cw a • ∑ _b : ιθ, cθ _b • g j) = δ1 := by
      simp only [← Finset.sum_smul, hcθ1, one_smul, hcw1, hδ1, g]
    rw [h1, h2, h3, h4]
  rwa [hsum_eq] at hsum_mem

/-! ### 3. Section V Stage-Cost Upper Bound -/

/-- Stage-cost upper bound `l_k` in `(20)`:
`l_k = (‖x⁰ + z‖_Q² + ‖K(x⁰ + z) + v⁰ + v‖_R²)^{1/2} + β ‖V⁻¹ᐟ²‖_{Q + Kᵀ R K}`. -/
@[expose] noncomputable def stageCostUpperBound {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (z : nx → ℝ) (v : nu → ℝ) (β : ℝ) : ℝ :=
  Real.sqrt (quadNormSq Q (x0 + z) + quadNormSq R (K *ᵥ (x0 + z) + v0 + v)) +
    β * Real.sqrt (invQuadNormSq V (Q + Kᵀ * R * K))

/-- Definitional unfolding of `stageCostUpperBound`. -/
theorem stageCostUpperBound_def {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (z : nx → ℝ) (v : nu → ℝ) (β : ℝ) :
    stageCostUpperBound V Q R K x0 v0 z v β =
      Real.sqrt (quadNormSq Q (x0 + z) + quadNormSq R (K *ᵥ (x0 + z) + v0 + v)) +
        β * Real.sqrt (invQuadNormSq V (Q + Kᵀ * R * K)) :=
  rfl

private theorem dotProduct_mulVec_le_quadNorm_local {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (x y : n → ℝ) :
    x ⬝ᵥ Q *ᵥ y ≤ quadNorm Q x * quadNorm Q y := by
  have h1 := quadNorm_add_le hQ x y
  have h2 : (quadNorm Q (x + y)) ^ 2 ≤ (quadNorm Q x + quadNorm Q y) ^ 2 :=
    pow_le_pow_left₀ (quadNorm_nonneg Q _) h1 2
  rw [quadNorm_sq hQ] at h2
  have hyx : y ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ y := by
    simpa using hQ.isHermitian.star_dotProduct_mulVec_comm y x
  have hexp :
      quadNormSq Q (x + y) = quadNormSq Q x + 2 * (x ⬝ᵥ Q *ᵥ y) + quadNormSq Q y := by
    simp only [quadNormSq_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hyx]
    ring
  rw [hexp, ← quadNorm_sq hQ x, ← quadNorm_sq hQ y] at h2
  linarith

/-- Stage-cost upper bound (`eq:opt_cost_lk`): for `e ∈ ℰ(V, β²)` and
`l ≥ stageCostUpperBound V Q R K x0 v0 z v β`, the realized stage cost satisfies
`‖x⁰ + z + e‖_Q² + ‖K(x⁰ + z + e) + v⁰ + v‖_R² ≤ l²`. -/
theorem stageCost_le_stageCostUpperBound {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    {V Q : Matrix nx nx ℝ} (hV : V.PosDef) (hQ : Q.PosSemidef)
    {R : Matrix nu nu ℝ} (hR : R.PosSemidef) (K : Matrix nu nx ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (z : nx → ℝ) (v : nu → ℝ)
    {β l : ℝ} (hβ : 0 ≤ β) {e : nx → ℝ} (he : e ∈ scaledEllipsoid V (β ^ 2))
    (hl : stageCostUpperBound V Q R K x0 v0 z v β ≤ l) :
    quadNormSq Q (x0 + z + e) + quadNormSq R (K *ᵥ (x0 + z + e) + v0 + v) ≤ l ^ 2 := by
  set P : Matrix nx nx ℝ := Q + Kᵀ * R * K
  have hKRK : (Kᵀ * R * K).PosSemidef := by
    simpa using hR.conjTranspose_mul_mul_same K
  have hP : P.PosSemidef := hQ.add hKRK
  have hP_quad : ∀ y : nx → ℝ, quadNormSq P y = quadNormSq Q y + quadNormSq R (K *ᵥ y) := by
    intro y
    have hK : y ⬝ᵥ (Kᵀ * R * K) *ᵥ y = quadNormSq R (K *ᵥ y) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
        dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
        quadNormSq_def]
    simp only [P, quadNormSq_def, Matrix.add_mulVec, dotProduct_add, hK]
  set s : nx → ℝ := x0 + z
  set u : nu → ℝ := v0 + v
  have hKu : K *ᵥ (x0 + z + e) + v0 + v = (K *ᵥ s + u) + K *ᵥ e := by
    simp only [s, u, Matrix.mulVec_add]
    abel
  have hQs : s ⬝ᵥ Q *ᵥ e = e ⬝ᵥ Q *ᵥ s := by
    simpa using hQ.isHermitian.star_dotProduct_mulVec_comm s e
  have hRu : (K *ᵥ s + u) ⬝ᵥ R *ᵥ (K *ᵥ e) = (K *ᵥ e) ⬝ᵥ R *ᵥ (K *ᵥ s + u) := by
    simpa using hR.isHermitian.star_dotProduct_mulVec_comm (K *ᵥ s + u) (K *ᵥ e)
  have hexp_Q :
      quadNormSq Q (s + e) = quadNormSq Q s + 2 * (s ⬝ᵥ Q *ᵥ e) + quadNormSq Q e := by
    simp only [quadNormSq_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hQs]
    ring
  have hexp_R :
      quadNormSq R ((K *ᵥ s + u) + K *ᵥ e) =
        quadNormSq R (K *ᵥ s + u) + 2 * ((K *ᵥ s + u) ⬝ᵥ R *ᵥ (K *ᵥ e)) +
          quadNormSq R (K *ᵥ e) := by
    simp only [quadNormSq_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hRu]
    ring
  set a : ℝ := Real.sqrt (quadNormSq Q s + quadNormSq R (K *ᵥ s + u))
  have ha_sq : a ^ 2 = quadNormSq Q s + quadNormSq R (K *ᵥ s + u) :=
    Real.sq_sqrt (add_nonneg (quadNormSq_nonneg hQ s) (quadNormSq_nonneg hR _))
  have hcs1 : s ⬝ᵥ Q *ᵥ e ≤ quadNorm Q s * quadNorm Q e :=
    dotProduct_mulVec_le_quadNorm_local hQ s e
  have hcs2 : (K *ᵥ s + u) ⬝ᵥ R *ᵥ (K *ᵥ e) ≤ quadNorm R (K *ᵥ s + u) * quadNorm R (K *ᵥ e) :=
    dotProduct_mulVec_le_quadNorm_local hR (K *ᵥ s + u) (K *ᵥ e)
  have hcs2d :
      quadNorm Q s * quadNorm Q e + quadNorm R (K *ᵥ s + u) * quadNorm R (K *ᵥ e) ≤
        a * quadNorm P e := by
    have hsq_lhs :
        (quadNorm Q s * quadNorm Q e + quadNorm R (K *ᵥ s + u) * quadNorm R (K *ᵥ e)) ^ 2 ≤
          (a * quadNorm P e) ^ 2 := by
      rw [mul_pow, ha_sq, quadNorm_sq hP e, hP_quad e, ← quadNorm_sq hQ s,
        ← quadNorm_sq hR (K *ᵥ s + u), ← quadNorm_sq hQ e, ← quadNorm_sq hR (K *ᵥ e)]
      nlinarith [sq_nonneg (quadNorm Q s * quadNorm R (K *ᵥ e) -
        quadNorm R (K *ᵥ s + u) * quadNorm Q e)]
    have hnonneg_lhs :
        0 ≤ quadNorm Q s * quadNorm Q e + quadNorm R (K *ᵥ s + u) * quadNorm R (K *ᵥ e) :=
      add_nonneg (mul_nonneg (quadNorm_nonneg Q s) (quadNorm_nonneg Q e))
        (mul_nonneg (quadNorm_nonneg R _) (quadNorm_nonneg R _))
    have hnonneg_rhs : 0 ≤ a * quadNorm P e :=
      mul_nonneg (Real.sqrt_nonneg _) (quadNorm_nonneg P e)
    nlinarith
  have hPe_bound : quadNorm P e ≤ β * Real.sqrt (invQuadNormSq V P) := by
    have h1 : quadNormSq P e ≤ invQuadNormSq V P * quadNormSq V e := by
      simpa [invQuadNormSq_def] using quadNormSq_mulVec_le_quadOpNormSq hV hP 1 e
    have h2 : invQuadNormSq V P * quadNormSq V e ≤ invQuadNormSq V P * β ^ 2 :=
      mul_le_mul_of_nonneg_left he (quadOpNormSq_nonneg hV hP 1)
    calc
      quadNorm P e = Real.sqrt (quadNormSq P e) := rfl
      _ ≤ Real.sqrt (invQuadNormSq V P * β ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
      _ = Real.sqrt (invQuadNormSq V P) * Real.sqrt (β ^ 2) :=
        Real.sqrt_mul (quadOpNormSq_nonneg hV hP 1) _
      _ = β * Real.sqrt (invQuadNormSq V P) := by
        rw [Real.sqrt_sq hβ, mul_comm]
  have hcost_le :
      quadNormSq Q (x0 + z + e) + quadNormSq R (K *ᵥ (x0 + z + e) + v0 + v) ≤
        (a + quadNorm P e) ^ 2 := by
    change quadNormSq Q (s + e) + quadNormSq R (K *ᵥ (x0 + z + e) + v0 + v) ≤ _
    rw [hKu, hexp_Q, hexp_R]
    have hsum_terms :
        quadNormSq Q s + 2 * (s ⬝ᵥ Q *ᵥ e) + quadNormSq Q e +
          (quadNormSq R (K *ᵥ s + u) + 2 * ((K *ᵥ s + u) ⬝ᵥ R *ᵥ (K *ᵥ e)) +
            quadNormSq R (K *ᵥ e)) =
          a ^ 2 + 2 * (s ⬝ᵥ Q *ᵥ e + (K *ᵥ s + u) ⬝ᵥ R *ᵥ (K *ᵥ e)) + (quadNorm P e) ^ 2 := by
      rw [ha_sq, quadNorm_sq hP e, hP_quad e]
      ring
    rw [hsum_terms]
    nlinarith
  have htot : a + quadNorm P e ≤ l := by
    have hub :
        stageCostUpperBound V Q R K x0 v0 z v β = a + β * Real.sqrt (invQuadNormSq V P) := by
      rw [stageCostUpperBound_def]
      dsimp only [a, P, s, u]
      rw [add_assoc]
    linarith
  have hnonneg : 0 ≤ a + quadNorm P e :=
    add_nonneg (Real.sqrt_nonneg _) (quadNorm_nonneg P e)
  exact hcost_le.trans (pow_le_pow_left₀ hnonneg htot 2)

end Papers.arxiv_2501_14670

end
