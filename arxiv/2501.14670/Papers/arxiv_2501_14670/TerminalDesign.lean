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

public import Papers.arxiv_2501_14670.QuadraticEllipsoids
public import Papers.arxiv_2501_14670.LinearizationDynamics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Terminal Controller Design, Terminal Constraint Set, and Terminal Cost

Formalization of Section VI (and Remark 3 LMI disturbance scaling) of Johannes Buerger and
Mark Cannon, *Safe adaptive NMPC using ellipsoidal tubes* (`arXiv:2501.14670`), covering the
`5 × 5` block LMI (`terminalCostLMI`), Lemma 2 (`lemma2_cost_bound`), disturbance scaling,
contraction rate (`terminalContractionRate`), parameter and LDI diameters (`paramL1Diam`,
`ldiQuadDiam`), Lemma 3 (`lemma3_term_tube`), terminal set (`inTerminalSet`), Lemma 4
(`lemma4_termset_invariant`), Remark 2 finiteness (`remark2_finite_horizon_exists`), and
repaired Lemma 5 (`lemma5_term_cost_repaired`). Proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_14670

open scoped BigOperators Matrix Pointwise

private theorem convexHull_le_of_convexOn_univ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {s : Set E} {C : ℝ}
    (hs : s ⊆ {x | g x ≤ C}) {x : E} (hx : x ∈ convexHull ℝ s) : g x ≤ C :=
  convexHull_min hs (by simpa using hg.convex_le C) hx

private theorem convexOn_univ_comp_affine {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {g : F → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (L : E →ₗ[ℝ] F) (b : F) : ConvexOn ℝ Set.univ (fun x ↦ g (L x + b)) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a c ha hc hac ↦ ?_⟩
  have hb : a • b + c • b = b := by rw [← add_smul, hac, one_smul]
  have heq : L (a • x₁ + c • x₂) + b = a • (L x₁ + b) + c • (L x₂ + b) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    calc a • L x₁ + c • L x₂ + b = a • L x₁ + c • L x₂ + (a • b + c • b) := by rw [hb]
      _ = a • L x₁ + a • b + (c • L x₂ + c • b) := by abel
  dsimp only; rw [heq]; exact hg.2 (Set.mem_univ _) (Set.mem_univ _) ha hc hac

/-! ### 1. Terminal Cost LMI, Lemma 2, and Disturbance Scaling -/

/-- The `5 × 5` block LMI for terminal Lyapunov matrix `S = V⁻¹`, gain `Y = K S`, and `τ = σ²`. -/
@[expose] def terminalCostLMI {nx nu : Type*} [Fintype nx] [Fintype nu]
    (S : Matrix nx nx ℝ) (Y : Matrix nu nx ℝ) (τ : ℝ)
    (Ahat : Matrix nx nx ℝ) (Bhat : Matrix nx nu ℝ) (w : nx → ℝ)
    (Qinv : Matrix nx nx ℝ) (Rinv : Matrix nu nu ℝ) :
    Matrix ((nx ⊕ Unit) ⊕ (nx ⊕ (nx ⊕ nu))) ((nx ⊕ Unit) ⊕ (nx ⊕ (nx ⊕ nu))) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks S 0 0 (Matrix.of fun _ _ ↦ τ))
    (Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit w)
      (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ))ᵀ
    (Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit w)
      (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ))
    (Matrix.fromBlocks S 0 0 (Matrix.fromBlocks Qinv 0 0 Rinv))

/-- Definitional unfolding of `terminalCostLMI`. -/
theorem terminalCostLMI_def {nx nu : Type*} [Fintype nx] [Fintype nu]
    (S : Matrix nx nx ℝ) (Y : Matrix nu nx ℝ) (τ : ℝ)
    (Ahat : Matrix nx nx ℝ) (Bhat : Matrix nx nu ℝ) (w : nx → ℝ)
    (Qinv : Matrix nx nx ℝ) (Rinv : Matrix nu nu ℝ) :
    terminalCostLMI S Y τ Ahat Bhat w Qinv Rinv =
      Matrix.fromBlocks (Matrix.fromBlocks S 0 0 (Matrix.of fun _ _ ↦ τ))
        (Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit w)
          (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ))ᵀ
        (Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit w)
          (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ))
        (Matrix.fromBlocks S 0 0 (Matrix.fromBlocks Qinv 0 0 Rinv)) := rfl

private theorem posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hB.isHermitian) fun z hz ↦ ?_
  rw [← Sum.elim_comp_inl_inr z] at hz ⊢; set x := z ∘ Sum.inl; set y := z ∘ Sum.inr
  have hval : Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A 0 0 B) *ᵥ Sum.elim x y =
      x ⬝ᵥ A *ᵥ x + y ⬝ᵥ B *ᵥ y := by simp [Matrix.fromBlocks_mulVec]
  simp only [star_trivial] at hval ⊢; rw [hval]
  rcases ne_or_eq x 0 with hx | hx
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx)
      (hB.posSemidef.dotProduct_mulVec_nonneg y)
  · refine add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg x)
      (hB.dotProduct_mulVec_pos fun hy0 ↦ hz ?_)
    rw [hx]; ext (i | j); · rfl
    · exact congrFun hy0 j

private theorem fromBlocks_diag_inv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (hA : A * A⁻¹ = 1) (hB : B * B⁻¹ = 1) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.fromBlocks_multiply]; simp [hA, hB, Matrix.fromBlocks_one])

/-- Vertex-level terminal cost decrease bound (Lemma 2 at a single LDI and disturbance vertex). -/
theorem lemma2_cost_bound_vertex {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] {S : Matrix nx nx ℝ} {Y : Matrix nu nx ℝ} {τ σ : ℝ}
    {Ahat : Matrix nx nx ℝ} {Bhat : Matrix nx nu ℝ} {w : nx → ℝ}
    {Q V : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {K : Matrix nu nx ℝ}
    (hS : S.PosDef) (hQ : Q.PosDef) (hR : R.PosDef)
    (hV : V = S⁻¹) (hK : K = Y * S⁻¹) (hτ : τ = σ ^ 2)
    (hLMI : (terminalCostLMI S Y τ Ahat Bhat w Q⁻¹ R⁻¹).PosSemidef) (x : nx → ℝ) :
    quadNormSq V x - quadNormSq V ((Ahat + Bhat * K) *ᵥ x + w) ≥
      quadNormSq Q x + quadNormSq R (K *ᵥ x) - σ ^ 2 := by
  let A_blk : Matrix (nx ⊕ Unit) (nx ⊕ Unit) ℝ := Matrix.fromBlocks S 0 0 (Matrix.of fun _ _ ↦ τ)
  let B_off : Matrix (nx ⊕ (nx ⊕ nu)) (nx ⊕ Unit) ℝ :=
    Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit w)
      (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ)
  let D_blk : Matrix (nx ⊕ (nx ⊕ nu)) (nx ⊕ (nx ⊕ nu)) ℝ :=
    Matrix.fromBlocks S 0 0 (Matrix.fromBlocks Q⁻¹ 0 0 R⁻¹)
  have hD : D_blk.PosDef := posDef_fromBlocks_diag hS (posDef_fromBlocks_diag hQ.inv hR.inv)
  have hA_symm : A_blk.IsSymm :=
    Matrix.IsHermitian.fromBlocks hS.isHermitian (by simp) (by ext; rfl)
  have hsymm : (Matrix.fromBlocks A_blk B_offᵀ (B_offᵀ)ᵀ D_blk).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
      hA_symm, ← Matrix.conjTranspose_eq_transpose_of_trivial D_blk, hD.isHermitian]
  have hschur : (A_blk - B_offᵀ * D_blk⁻¹ * (B_offᵀ)ᵀ).PosSemidef :=
    (posSemidef_fromBlocks_iff_schur₂₂ A_blk B_offᵀ hD hsymm).mp
      (by simpa [terminalCostLMI_def, A_blk, B_off, D_blk] using hLMI)
  set z : (nx ⊕ Unit) → ℝ := Sum.elim (V *ᵥ x) (fun _ ↦ 1)
  have hnonneg := hschur.dotProduct_mulVec_nonneg z; simp only [star_trivial] at hnonneg
  have hSVx : S *ᵥ (V *ᵥ x) = x := by
    rw [hV, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hYVx : Y *ᵥ (V *ᵥ x) = K *ᵥ x := by rw [hV, hK, Matrix.mulVec_mulVec]
  have hA_quad : z ⬝ᵥ A_blk *ᵥ z = quadNormSq V x + σ ^ 2 := by
    dsimp only [z, A_blk]; rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
      dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hSVx, hτ]; simp [quadNormSq_def, dotProduct, Matrix.mulVec, mul_comm]
  have hBz : B_off *ᵥ z = Sum.elim ((Ahat + Bhat * K) *ᵥ x + w) (Sum.elim x (K *ᵥ x)) := by
    have hcol : Matrix.replicateCol Unit w *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = w := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply]
    have htop : (Ahat * S + Bhat * Y) *ᵥ (V *ᵥ x) = (Ahat + Bhat * K) *ᵥ x := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hSVx, hYVx, ← Matrix.mulVec_mulVec]
    have hbot : Matrix.of (Sum.elim S Y) *ᵥ (V *ᵥ x) = Sum.elim x (K *ᵥ x) := by
      ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · exact congrFun hSVx i
      · exact congrFun hYVx j
    dsimp only [z, B_off]; rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, htop, hcol, hbot, Matrix.zero_mulVec, add_zero]
  have hDinv : D_blk⁻¹ = Matrix.fromBlocks V 0 0 (Matrix.fromBlocks Q 0 0 R) := by
    have hSinv := Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit
    have hQinv := Matrix.mul_nonsing_inv Q⁻¹ hQ.inv.det_pos.ne'.isUnit
    have hRinv := Matrix.mul_nonsing_inv R⁻¹ hR.inv.det_pos.ne'.isUnit
    have hQR_inv := fromBlocks_diag_inv Q⁻¹ R⁻¹ hQinv hRinv
    have hQR_mul : Matrix.fromBlocks Q⁻¹ 0 0 R⁻¹ * (Matrix.fromBlocks Q⁻¹ 0 0 R⁻¹)⁻¹ = 1 := by
      rw [hQR_inv, Matrix.fromBlocks_multiply]; simp [hQinv, hRinv, Matrix.fromBlocks_one]
    rw [fromBlocks_diag_inv _ _ hSinv hQR_mul, hQR_inv,
      Matrix.nonsing_inv_nonsing_inv Q hQ.det_pos.ne'.isUnit,
      Matrix.nonsing_inv_nonsing_inv R hR.det_pos.ne'.isUnit, ← hV]
  have hschur_quad : z ⬝ᵥ (B_offᵀ * D_blk⁻¹ * (B_offᵀ)ᵀ) *ᵥ z =
      quadNormSq V ((Ahat + Bhat * K) *ᵥ x + w) + quadNormSq Q x + quadNormSq R (K *ᵥ x) := by
    rw [Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBz, hDinv]
    simp [Matrix.fromBlocks_mulVec, quadNormSq_def, add_assoc]
  rw [Matrix.sub_mulVec, dotProduct_sub, hA_quad, hschur_quad] at hnonneg; linarith

/-- Lemma 2 (`lem:cost_bound`): terminal quadratic Lyapunov decrease bound across the LDI and
disturbance convex hulls. -/
theorem lemma2_cost_bound {nx nu np νhat νw : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] {S : Matrix nx nx ℝ} {Y : Matrix nu nx ℝ} {τ σ : ℝ}
    {Ahat : νhat → Matrix nx nx ℝ} {Bhat : νhat → Matrix nx nu ℝ} {wVerts : νw → nx → ℝ}
    {Q V : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {K : Matrix nu nx ℝ}
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (hS : S.PosDef) (hQ : Q.PosDef) (hR : R.PosDef)
    (hV : V = S⁻¹) (hK : K = Y * S⁻¹) (hτ : τ = σ ^ 2)
    (hLMI : ∀ j : νhat, ∀ r : νw,
      (terminalCostLMI S Y τ (Ahat j) (Bhat j) (wVerts r) Q⁻¹ R⁻¹).PosSemidef)
    {x w : nx → ℝ} {θ : np → ℝ}
    (hf : f x (K *ᵥ x) θ ∈ convexHull ℝ (Set.range fun j ↦ (Ahat j + Bhat j * K) *ᵥ x))
    (hw : w ∈ convexHull ℝ (Set.range wVerts)) :
    quadNormSq V x - quadNormSq V (f x (K *ᵥ x) θ + w) ≥
      quadNormSq Q x + quadNormSq R (K *ᵥ x) - σ ^ 2 := by
  have hV_psd : V.PosSemidef := hV ▸ hS.inv.posSemidef
  set C : ℝ := quadNormSq V x - quadNormSq Q x - quadNormSq R (K *ᵥ x) + σ ^ 2
  have hC : C = quadNormSq V x - quadNormSq Q x - quadNormSq R (K *ᵥ x) + σ ^ 2 := rfl
  have h_vert : ∀ j : νhat, quadNormSq V ((Ahat j + Bhat j * K) *ᵥ x + w) ≤ C := fun j ↦ by
    have hb := convexHull_le_of_convexOn_univ (C := C)
      (convexOn_univ_comp_affine (quadNormSq_convex hV_psd)
        LinearMap.id ((Ahat j + Bhat j * K) *ᵥ x))
      (by rintro _ ⟨r, rfl⟩
          have hv := lemma2_cost_bound_vertex hS hQ hR hV hK hτ (hLMI j r) x
          simp only [Set.mem_ofPred_eq, LinearMap.id_apply]; rw [add_comm]; linarith) hw
    simp only [LinearMap.id_apply] at hb; rw [add_comm] at hb; exact hb
  have hbound := convexHull_le_of_convexOn_univ (C := C)
    (convexOn_univ_comp_affine (quadNormSq_convex hV_psd) LinearMap.id w)
    (by rintro _ ⟨j, rfl⟩; simp only [Set.mem_ofPred_eq, LinearMap.id_apply]; exact h_vert j) hf
  simp only [LinearMap.id_apply] at hbound; linarith

/-- Remark 3 LMI disturbance scaling: scaling `w ↦ κ • w` and `τ ↦ κ² * τ` preserves positive
semidefiniteness of `terminalCostLMI` via block-diagonal congruence. -/
theorem terminalCostLMI_scale_disturbance {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] {S : Matrix nx nx ℝ} {Y : Matrix nu nx ℝ} {τ κ : ℝ}
    {Ahat : Matrix nx nx ℝ} {Bhat : Matrix nx nu ℝ} {w : nx → ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (_hκ : 0 < κ)
    (hLMI : (terminalCostLMI S Y τ Ahat Bhat w Q⁻¹ R⁻¹).PosSemidef) :
    (terminalCostLMI S Y (κ ^ 2 * τ) Ahat Bhat (κ • w) Q⁻¹ R⁻¹).PosSemidef := by
  let P₁ : Matrix (nx ⊕ Unit) (nx ⊕ Unit) ℝ := Matrix.fromBlocks 1 0 0 (Matrix.of fun _ _ ↦ κ)
  let P : Matrix ((nx ⊕ Unit) ⊕ (nx ⊕ (nx ⊕ nu))) ((nx ⊕ Unit) ⊕ (nx ⊕ (nx ⊕ nu))) ℝ :=
    Matrix.fromBlocks P₁ 0 0 1
  have hP₁_symm : P₁.IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one (by simp) (by ext; rfl)
  have hP_symm : P.IsHermitian :=
    Matrix.IsHermitian.fromBlocks hP₁_symm (by simp) Matrix.isHermitian_one
  have hP₁_mul_A : P₁ * Matrix.fromBlocks S 0 0 (Matrix.of fun _ _ ↦ τ) * P₁ =
      Matrix.fromBlocks S 0 0 (Matrix.of fun _ _ ↦ κ ^ 2 * τ) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | _) (j | _) <;> simp [Matrix.mul_apply, sq]; ring
  have hB_mul_P₁ :
      Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit w)
        (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ) * P₁ =
      Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit (κ • w))
        (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1; ext i _; simp [Matrix.mul_apply, Matrix.replicateCol_apply, mul_comm]
  have hP_cong : P * terminalCostLMI S Y τ Ahat Bhat w Q⁻¹ R⁻¹ * P =
      terminalCostLMI S Y (κ ^ 2 * τ) Ahat Bhat (κ • w) Q⁻¹ R⁻¹ := by
    simp only [terminalCostLMI_def, P]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hP₁_mul_A]
    congr 1
    calc
      P₁ * (Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit w)
          (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ))ᵀ =
        (Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit w)
          (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ) * P₁ᵀ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (Matrix.fromBlocks (Ahat * S + Bhat * Y) (Matrix.replicateCol Unit (κ • w))
          (Matrix.of (Sum.elim S Y)) (0 : Matrix (nx ⊕ nu) Unit ℝ))ᵀ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial P₁, hP₁_symm.eq, hB_mul_P₁]
  rw [← hP_cong]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hP_symm.eq, hLMI.isHermitian.eq, Matrix.mul_assoc]
  · simp only [star_trivial]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial P, hP_symm.eq]
    exact hLMI.dotProduct_mulVec_nonneg (P *ᵥ u)

/-! ### 2. Terminal Contraction Rate, Parameter Diameter, and LDI Diameter -/

/-- Augmented closed-loop stage cost weight `Q̂ = Q + Kᵀ R K`. -/
@[expose] def augStateCost {nx nu : Type*} [Fintype nu]
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ) : Matrix nx nx ℝ :=
  Q + Kᵀ * R * K

/-- Definitional unfolding of `augStateCost`. -/
theorem augStateCost_def {nx nu : Type*} [Fintype nu]
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ) :
    augStateCost Q R K = Q + Kᵀ * R * K := rfl

/-- Quadratic form expansion for `augStateCost Q R K`. -/
theorem quadNormSq_augStateCost {nx nu : Type*} [Fintype nx] [Fintype nu]
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ) (x : nx → ℝ) :
    quadNormSq (augStateCost Q R K) x = quadNormSq Q x + quadNormSq R (K *ᵥ x) := by
  simp only [augStateCost_def, quadNormSq_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Positive definiteness of `augStateCost Q R K` for `Q.PosDef` and `R.PosSemidef`. -/
theorem augStateCost_posDef {nx nu : Type*} [Finite nx] [Fintype nu]
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef)
    (K : Matrix nu nx ℝ) : (augStateCost Q R K).PosDef := by
  have := Fintype.ofFinite nx
  have hKRK_herm : (Kᵀ * R * K).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hR.isHermitian.eq, Matrix.mul_assoc]; simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hQ.isHermitian.add hKRK_herm) fun x hx ↦ ?_
  have hval := quadNormSq_augStateCost Q R K x
  rw [quadNormSq_def] at hval; simp only [star_trivial]; rw [hval]
  exact add_pos_of_pos_of_nonneg (hQ.dotProduct_mulVec_pos hx) (quadNormSq_nonneg hR (K *ᵥ x))

/-- Terminal contraction rate `λ̂ = 1 - σ_min(V⁻¹ᐟ² Q̂ V⁻¹ᐟ²) = ‖V⁻¹ᐟ²‖²_{V - Q̂}`. -/
@[expose] noncomputable def terminalContractionRate {nx : Type*} [Fintype nx] [DecidableEq nx]
    (V Qhat : Matrix nx nx ℝ) : ℝ := quadOpNormSq V (V - Qhat) 1

/-- Definitional unfolding of `terminalContractionRate`. -/
theorem terminalContractionRate_def {nx : Type*} [Fintype nx] [DecidableEq nx]
    (V Qhat : Matrix nx nx ℝ) :
    terminalContractionRate V Qhat = quadOpNormSq V (V - Qhat) 1 := rfl

/-- Nonnegativity of `terminalContractionRate V Qhat` when `Q̂ ⪯ V`. -/
theorem terminalContractionRate_nonneg {nx : Type*} [Fintype nx] [DecidableEq nx]
    {V Qhat : Matrix nx nx ℝ} (hV : V.PosDef) (hVQ : (V - Qhat).PosSemidef) :
    0 ≤ terminalContractionRate V Qhat := quadOpNormSq_nonneg hV hVQ 1

/-- Contraction inequality `‖y‖_V² - ‖y‖_{Q̂}² ≤ λ̂ ‖y‖_V²`. -/
theorem quadNormSq_sub_le_terminalContractionRate {nx : Type*} [Fintype nx] [DecidableEq nx]
    {V Qhat : Matrix nx nx ℝ} (hV : V.PosDef) (hVQ : (V - Qhat).PosSemidef) (y : nx → ℝ) :
    quadNormSq V y - quadNormSq Qhat y ≤ terminalContractionRate V Qhat * quadNormSq V y := by
  have hsub : quadNormSq (V - Qhat) (1 *ᵥ y) = quadNormSq V y - quadNormSq Qhat y := by
    simp [quadNormSq_def, Matrix.sub_mulVec, dotProduct_sub]
  rw [← hsub, terminalContractionRate_def]; exact quadNormSq_mulVec_le_quadOpNormSq hV hVQ 1 y

private theorem continuous_quadNormSq_local {n : Type*} [Fintype n] (V : Matrix n n ℝ) :
    Continuous (quadNormSq V) := by
  have h : quadNormSq V = fun x : n → ℝ ↦ ∑ i, x i * ∑ j, V i j * x j := by
    ext x; simp [quadNormSq_def, dotProduct, Matrix.mulVec]
  rw [h]; fun_prop

/-- Strict upper bound `λ̂ < 1` when `V` and `Q̂` are positive definite with `Q̂ ⪯ V`. -/
theorem terminalContractionRate_lt_one {nx : Type*} [Fintype nx] [DecidableEq nx]
    {V Qhat : Matrix nx nx ℝ} (hV : V.PosDef) (hQhat : Qhat.PosDef)
    (hVQ : (V - Qhat).PosSemidef) : terminalContractionRate V Qhat < 1 := by
  rcases isEmpty_or_nonempty nx with hempty | hne
  · rw [terminalContractionRate_def, quadOpNormSq_def]
    have hemp : {c : ℝ | ∃ y : nx → ℝ, y ≠ 0 ∧
        c = quadNormSq (V - Qhat) (1 *ᵥ y) / quadNormSq V y} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun y hy ↦ (hy (Subsingleton.elim y 0)).elim
    rw [hemp, Real.sSup_empty]; exact zero_lt_one
  · have hsne : (Metric.sphere (0 : nx → ℝ) 1).Nonempty := by
      refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
      rw [mem_sphere_zero_iff_norm]; obtain ⟨i₀⟩ := hne
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
        (by simpa using norm_le_pi_norm (fun _ : nx ↦ (1 : ℝ)) i₀)
    let g : (nx → ℝ) → ℝ := fun u ↦ quadNormSq (V - Qhat) u / quadNormSq V u
    have hg_cont : ContinuousOn g (Metric.sphere (0 : nx → ℝ) 1) :=
      ContinuousOn.div (continuous_quadNormSq_local (V - Qhat)).continuousOn
        (continuous_quadNormSq_local V).continuousOn
        fun u hu ↦ (hV.dotProduct_mulVec_pos fun h0 ↦ by simp [h0] at hu).ne'
    obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_sphere (0 : nx → ℝ) 1).exists_isMaxOn hsne hg_cont
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀
    have hVu₀ : 0 < quadNormSq V u₀ := hV.dotProduct_mulVec_pos hu₀_ne
    have hQu₀ : 0 < quadNormSq Qhat u₀ := hQhat.dotProduct_mulVec_pos hu₀_ne
    have hgu₀_lt_one : g u₀ < 1 := by
      dsimp [g]; rw [div_lt_one hVu₀]
      have hsub : quadNormSq (V - Qhat) u₀ = quadNormSq V u₀ - quadNormSq Qhat u₀ := by
        simp [quadNormSq_def, Matrix.sub_mulVec, dotProduct_sub]
      linarith
    have hle_gu₀ : terminalContractionRate V Qhat ≤ g u₀ := by
      rw [terminalContractionRate_def, quadOpNormSq_def]
      refine Real.sSup_le ?_ (div_nonneg (quadNormSq_nonneg hVQ u₀) hVu₀.le)
      rintro c ⟨y, hy, rfl⟩; have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set u : nx → ℝ := ‖y‖⁻¹ • y
      have hu_sphere : u ∈ Metric.sphere (0 : nx → ℝ) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hr_pos.ne']
      have hc_eq : quadNormSq (V - Qhat) (1 *ᵥ y) / quadNormSq V y = g u := by
        have hVy := (hV.dotProduct_mulVec_pos hy).ne'
        simp only [g, u, Matrix.one_mulVec, quadNormSq_smul]; field_simp [hr_pos.ne', hVy]
      rw [hc_eq]; exact hmax hu_sphere
    exact hle_gu₀.trans_lt hgu₀_lt_one

/-- `ℓ₁` parameter set diameter `d_Θ = sup_{θ⁰, θ¹ ∈ Θ₀} ‖θ⁰ - θ¹‖₁`. -/
@[expose] noncomputable def paramL1Diam {np : Type*} [Fintype np] (Θ0 : Set (np → ℝ)) : ℝ :=
  sSup {d : ℝ | ∃ θ0 ∈ Θ0, ∃ θ1 ∈ Θ0, d = ∑ i, |θ0 i - θ1 i|}

/-- Definitional unfolding of `paramL1Diam`. -/
theorem paramL1Diam_def {np : Type*} [Fintype np] (Θ0 : Set (np → ℝ)) :
    paramL1Diam Θ0 = sSup {d : ℝ | ∃ θ0 ∈ Θ0, ∃ θ1 ∈ Θ0, d = ∑ i, |θ0 i - θ1 i|} := rfl

/-- Parameter difference `ℓ₁`-norm bound by `paramL1Diam Θ0`. -/
theorem l1_dist_le_paramL1Diam {np : Type*} [Fintype np] {Θ0 : Set (np → ℝ)}
    (hbdd : BddAbove {d : ℝ | ∃ θ0 ∈ Θ0, ∃ θ1 ∈ Θ0, d = ∑ i, |θ0 i - θ1 i|})
    {θ0 θ1 : np → ℝ} (h0 : θ0 ∈ Θ0) (h1 : θ1 ∈ Θ0) :
    ∑ i, |θ0 i - θ1 i| ≤ paramL1Diam Θ0 := le_csSup hbdd ⟨θ0, h0, θ1, h1, rfl⟩

/-- Induced `V`-quadratic diameter `d_{Φ̂} = max_{j,k} ‖Φ̂^(j) - Φ̂^(k)‖_V` of an LDI family. -/
@[expose] noncomputable def ldiQuadDiam {nx νhat : Type*} [Fintype nx] [Fintype νhat]
    [Nonempty νhat] (V : Matrix nx nx ℝ) (PhiHat : νhat → Matrix nx nx ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : νhat × νhat ↦
    Real.sqrt (quadOpNormSq V V (PhiHat p.1 - PhiHat p.2))

/-- Definitional unfolding of `ldiQuadDiam`. -/
theorem ldiQuadDiam_def {nx νhat : Type*} [Fintype nx] [Fintype νhat] [Nonempty νhat]
    (V : Matrix nx nx ℝ) (PhiHat : νhat → Matrix nx nx ℝ) :
    ldiQuadDiam V PhiHat = Finset.univ.sup' Finset.univ_nonempty fun p : νhat × νhat ↦
      Real.sqrt (quadOpNormSq V V (PhiHat p.1 - PhiHat p.2)) := rfl

/-- Vertex-level LDI diameter bound `‖(Φ̂^(j) - Φ̂^(k)) z‖_V ≤ d_{Φ̂} ‖z‖_V`. -/
theorem quadNorm_sub_mulVec_le_ldiQuadDiam {nx νhat : Type*} [Fintype nx] [Fintype νhat]
    [Nonempty νhat] {V : Matrix nx nx ℝ} (hV : V.PosDef)
    (PhiHat : νhat → Matrix nx nx ℝ) (j k : νhat) (z : nx → ℝ) :
    quadNorm V ((PhiHat j - PhiHat k) *ᵥ z) ≤ ldiQuadDiam V PhiHat * quadNorm V z := by
  have hsq := quadNormSq_mulVec_le_quadOpNormSq hV hV.posSemidef (PhiHat j - PhiHat k) z
  have hsqrt : quadNorm V ((PhiHat j - PhiHat k) *ᵥ z) ≤
      Real.sqrt (quadOpNormSq V V (PhiHat j - PhiHat k)) * quadNorm V z := by
    rw [quadNorm_def, quadNorm_def, ← Real.sqrt_mul (quadOpNormSq_nonneg hV hV.posSemidef _)]
    exact Real.sqrt_le_sqrt hsq
  have hsup := Finset.le_sup' (f := fun p : νhat × νhat ↦
    Real.sqrt (quadOpNormSq V V (PhiHat p.1 - PhiHat p.2))) (Finset.mem_univ (j, k))
  exact hsqrt.trans (mul_le_mul_of_nonneg_right hsup (quadNorm_nonneg V z))

/-- Convex-hull LDI diameter bound `‖(Φ̄ - Φ_k) z‖_V ≤ d_{Φ̂} ‖z‖_V` for `Φ̄, Φ_k ∈ co{Φ̂^(j)}`. -/
theorem quadNorm_convexHull_sub_mulVec_le_ldiQuadDiam {nx νhat : Type*} [Fintype nx]
    [Fintype νhat] [Nonempty νhat] {V : Matrix nx nx ℝ} (hV : V.PosDef)
    {PhiHat : νhat → Matrix nx nx ℝ} {PhiBar Phi_k : Matrix nx nx ℝ}
    (hPhiBar : PhiBar ∈ convexHull ℝ (Set.range PhiHat))
    (hPhik : Phi_k ∈ convexHull ℝ (Set.range PhiHat)) (z : nx → ℝ) :
    quadNorm V ((PhiBar - Phi_k) *ᵥ z) ≤ ldiQuadDiam V PhiHat * quadNorm V z := by
  set B : ℝ := ldiQuadDiam V PhiHat * quadNorm V z
  let mulZ : Matrix nx nx ℝ →ₗ[ℝ] (nx → ℝ) :=
    { toFun := fun M ↦ M *ᵥ z, map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ z,
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M z }
  have h_left : ∀ k : νhat, quadNorm V ((PhiBar - PhiHat k) *ᵥ z) ≤ B := fun k ↦ by
    have hb := convexHull_le_of_convexOn_univ (C := B)
      (convexOn_univ_comp_affine (quadNorm_convex hV.posSemidef) mulZ (-(PhiHat k *ᵥ z)))
      (by rintro _ ⟨j, rfl⟩; have h1 := quadNorm_sub_mulVec_le_ldiQuadDiam hV PhiHat j k z
          simp only [Set.mem_ofPred_eq, mulZ, LinearMap.coe_mk, AddHom.coe_mk]
          rwa [← sub_eq_add_neg, ← Matrix.sub_mulVec]) hPhiBar
    simp only [mulZ, LinearMap.coe_mk, AddHom.coe_mk] at hb
    rwa [← sub_eq_add_neg, ← Matrix.sub_mulVec] at hb
  have hb := convexHull_le_of_convexOn_univ (C := B)
    (convexOn_univ_comp_affine (quadNorm_convex hV.posSemidef) (-mulZ) (PhiBar *ᵥ z))
    (by rintro _ ⟨k, rfl⟩
        simp only [Set.mem_ofPred_eq, mulZ, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [add_comm, ← sub_eq_add_neg, ← Matrix.sub_mulVec]; exact h_left k) hPhik
  simp only [mulZ, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk] at hb
  rwa [add_comm, ← sub_eq_add_neg, ← Matrix.sub_mulVec] at hb

/-! ### 3. Lemma 3: One-Step Terminal Tube Evolution -/

/-- Lemma 3 (`lem:term_tube`): one-step contraction bounds for the nominal state `x⁰`, tube
center `z`, and tube radius `β` under the terminal control law `u = K x`. -/
theorem lemma3_term_tube {nx νhat νw : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype νhat] [Nonempty νhat] {V Qhat : Matrix nx nx ℝ} {lamHat σ dPhiHat dTheta L β : ℝ}
    {PhiHat : νhat → Matrix nx nx ℝ} {wVerts : νw → nx → ℝ}
    {PhiBar Phi_k : Matrix nx nx ℝ} {x0 x0_next z z_next e e_next w δ0 : nx → ℝ}
    (hV : V.PosDef) (hVQ : (V - Qhat).PosSemidef) (hlam : lamHat = terminalContractionRate V Qhat)
    (hdPhi : dPhiHat = ldiQuadDiam V PhiHat) (_hσ : 0 ≤ σ)
    (hPhi : ∀ j, ∀ y, quadNormSq V (PhiHat j *ᵥ y) ≤ lamHat * quadNormSq V y)
    (hPhiW : ∀ j r y, quadNormSq V (PhiHat j *ᵥ y + wVerts r) ≤ lamHat * quadNormSq V y + σ ^ 2)
    (hx0 : x0_next ∈ convexHull ℝ (Set.range fun j ↦ PhiHat j *ᵥ x0))
    (hz : z_next ∈ convexHull ℝ (Set.range fun j ↦ PhiHat j *ᵥ z))
    (he_eq : e_next = PhiBar *ᵥ e + w + (PhiBar - Phi_k) *ᵥ z + δ0)
    (hPhiBar : PhiBar ∈ convexHull ℝ (Set.range PhiHat))
    (hPhik : Phi_k ∈ convexHull ℝ (Set.range PhiHat))
    (hw : w ∈ convexHull ℝ (Set.range wVerts)) (hδ0 : quadNorm V δ0 ≤ dTheta * L * quadNorm V x0)
    (_hβ : 0 ≤ β) (he : e ∈ scaledEllipsoid V (β ^ 2)) :
    quadNorm V x0_next ≤ Real.sqrt lamHat * quadNorm V x0 ∧
      quadNorm V z_next ≤ Real.sqrt lamHat * quadNorm V z ∧
      quadNorm V e_next ≤ Real.sqrt (lamHat * β ^ 2 + σ ^ 2) + dPhiHat * quadNorm V z +
        dTheta * L * quadNorm V x0 := by
  have hlam0 : 0 ≤ lamHat := hlam ▸ terminalContractionRate_nonneg hV hVQ
  have h_hull_contract : ∀ {u u_next : nx → ℝ},
      u_next ∈ convexHull ℝ (Set.range fun j ↦ PhiHat j *ᵥ u) →
      quadNorm V u_next ≤ Real.sqrt lamHat * quadNorm V u := fun hu ↦ by
    have hsq := convexHull_le_of_convexOn_univ (quadNormSq_convex hV.posSemidef)
      (by rintro _ ⟨j, rfl⟩; exact hPhi j _) hu
    rw [quadNorm_def, quadNorm_def, ← Real.sqrt_mul hlam0]; exact Real.sqrt_le_sqrt hsq
  refine ⟨h_hull_contract hx0, h_hull_contract hz, ?_⟩
  have he_sq : quadNormSq V e ≤ β ^ 2 := (mem_scaledEllipsoid_iff V (β ^ 2) e).mp he
  set R_e : ℝ := lamHat * β ^ 2 + σ ^ 2
  have hPhiBar_w : quadNormSq V (PhiBar *ᵥ e + w) ≤ R_e := by
    have hj_w : ∀ j : νhat, quadNormSq V (PhiHat j *ᵥ e + w) ≤ R_e := fun j ↦ by
      have hb := convexHull_le_of_convexOn_univ
        (convexOn_univ_comp_affine (quadNormSq_convex hV.posSemidef) LinearMap.id (PhiHat j *ᵥ e))
        (by rintro _ ⟨r, rfl⟩; have h1 := hPhiW j r e
            have h2 : lamHat * quadNormSq V e + σ ^ 2 ≤ R_e := by dsimp [R_e]; nlinarith
            simpa [add_comm] using h1.trans h2) hw
      simpa [add_comm] using hb
    let mulE : Matrix nx nx ℝ →ₗ[ℝ] (nx → ℝ) :=
      { toFun := fun M ↦ M *ᵥ e, map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ e,
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M e }
    have hb := convexHull_le_of_convexOn_univ
      (convexOn_univ_comp_affine (quadNormSq_convex hV.posSemidef) mulE w)
      (by rintro _ ⟨j, rfl⟩; dsimp [mulE]; exact hj_w j) hPhiBar
    dsimp [mulE] at hb; exact hb
  have h1 : quadNorm V (PhiBar *ᵥ e + w) ≤ Real.sqrt R_e := Real.sqrt_le_sqrt hPhiBar_w
  have h2 : quadNorm V ((PhiBar - Phi_k) *ᵥ z) ≤ dPhiHat * quadNorm V z := by
    rw [hdPhi]; exact quadNorm_convexHull_sub_mulVec_le_ldiQuadDiam hV hPhiBar hPhik z
  have htri : quadNorm V e_next ≤
      quadNorm V (PhiBar *ᵥ e + w) + quadNorm V ((PhiBar - Phi_k) *ᵥ z) + quadNorm V δ0 := by
    rw [he_eq]; exact (quadNorm_add_le hV.posSemidef _ δ0).trans
      (add_le_add (quadNorm_add_le hV.posSemidef _ _) le_rfl)
  linarith [show Real.sqrt R_e = Real.sqrt (lamHat * β ^ 2 + σ ^ 2) from rfl]

/-! ### 4. Terminal Constraint Set `Ω(x⁰_N)`, Lemma 4, and Remark 2 Finiteness -/

/-- Terminal constraint set membership `(r, β_N) ∈ Ω(x⁰_N)`. -/
@[expose] def inTerminalSet (lamHat σ dPhiHat dTheta L rhoHat : ℝ) (Nhat : ℕ)
    (normX0 r βN : ℝ) : Prop :=
  0 ≤ r ∧ 0 ≤ βN ∧ βN ≤ rhoHat - (r + normX0) ∧ ∃ βSeq : Fin (Nhat + 1) → ℝ, βSeq 0 = βN ∧
    (∀ m : Fin Nhat, βSeq m.succ ≥ Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) +
      lamHat ^ ((m.1 : ℝ) / 2) * (r * dPhiHat + dTheta * L * normX0)) ∧
    (∀ m : Fin Nhat, βSeq m.succ ≤ rhoHat - lamHat ^ (((m.1 + 1 : ℕ) : ℝ) / 2) * (r + normX0))

/-- Definitional unfolding of `inTerminalSet`. -/
theorem inTerminalSet_def (lamHat σ dPhiHat dTheta L rhoHat : ℝ) (Nhat : ℕ) (normX0 r βN : ℝ) :
    inTerminalSet lamHat σ dPhiHat dTheta L rhoHat Nhat normX0 r βN =
      (0 ≤ r ∧ 0 ≤ βN ∧ βN ≤ rhoHat - (r + normX0) ∧ ∃ βSeq : Fin (Nhat + 1) → ℝ, βSeq 0 = βN ∧
        (∀ m : Fin Nhat, βSeq m.succ ≥ Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) +
          lamHat ^ ((m.1 : ℝ) / 2) * (r * dPhiHat + dTheta * L * normX0)) ∧
        (∀ m : Fin Nhat,
          βSeq m.succ ≤ rhoHat - lamHat ^ (((m.1 + 1 : ℕ) : ℝ) / 2) * (r + normX0))) := rfl

/-- Horizon condition ensuring `Nhat` is large enough for terminal constraint invariance. -/
@[expose] def termHorizonCond (lamHat σ dPhiHat dTheta L rhoHat : ℝ) (Nhat : ℕ)
    (normX0 : ℝ) : Prop :=
  ∀ r βN : ℝ, ∀ βSeq : Fin (Nhat + 1) → ℝ,
    0 ≤ r → 0 ≤ βN → βN ≤ rhoHat - (r + normX0) → βSeq 0 = βN →
    (∀ m : Fin Nhat, βSeq m.succ ≥ Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) +
      lamHat ^ ((m.1 : ℝ) / 2) * (r * dPhiHat + dTheta * L * normX0)) →
    (∀ m : Fin Nhat, βSeq m.succ ≤ rhoHat - lamHat ^ (((m.1 + 1 : ℕ) : ℝ) / 2) * (r + normX0)) →
    Real.sqrt (lamHat * (βSeq (Fin.last Nhat)) ^ 2 + σ ^ 2) +
      lamHat ^ ((Nhat : ℝ) / 2) * (r * dPhiHat + dTheta * L * normX0) +
      lamHat ^ (((Nhat + 1 : ℕ) : ℝ) / 2) * (r + normX0) ≤ rhoHat

/-- Definitional unfolding of `termHorizonCond`. -/
theorem termHorizonCond_def (lamHat σ dPhiHat dTheta L rhoHat : ℝ) (Nhat : ℕ) (normX0 : ℝ) :
    termHorizonCond lamHat σ dPhiHat dTheta L rhoHat Nhat normX0 =
      (∀ r βN : ℝ, ∀ βSeq : Fin (Nhat + 1) → ℝ,
        0 ≤ r → 0 ≤ βN → βN ≤ rhoHat - (r + normX0) → βSeq 0 = βN →
        (∀ m : Fin Nhat, βSeq m.succ ≥ Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) +
          lamHat ^ ((m.1 : ℝ) / 2) * (r * dPhiHat + dTheta * L * normX0)) →
        (∀ m : Fin Nhat,
          βSeq m.succ ≤ rhoHat - lamHat ^ (((m.1 + 1 : ℕ) : ℝ) / 2) * (r + normX0)) →
        Real.sqrt (lamHat * (βSeq (Fin.last Nhat)) ^ 2 + σ ^ 2) +
          lamHat ^ ((Nhat : ℝ) / 2) * (r * dPhiHat + dTheta * L * normX0) +
          lamHat ^ (((Nhat + 1 : ℕ) : ℝ) / 2) * (r + normX0) ≤ rhoHat) := rfl

private theorem rpow_half_step {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    lam ^ ((k : ℝ) / 2) * Real.sqrt lam = lam ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp only [Real.sqrt_zero, mul_zero]; symm; exact Real.zero_rpow (by positivity)
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]; congr 1; push_cast; ring

private theorem rpow_half_mul_step {lam c₀ c₁ : ℝ} (hlam : 0 ≤ lam)
    (hc : c₁ ≤ Real.sqrt lam * c₀) (k : ℕ) :
    lam ^ ((k : ℝ) / 2) * c₁ ≤ lam ^ (((k + 1 : ℕ) : ℝ) / 2) * c₀ := by
  calc lam ^ ((k : ℝ) / 2) * c₁ ≤ lam ^ ((k : ℝ) / 2) * (Real.sqrt lam * c₀) :=
      mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hlam _)
    _ = (lam ^ ((k : ℝ) / 2) * Real.sqrt lam) * c₀ := by ring
    _ = lam ^ (((k + 1 : ℕ) : ℝ) / 2) * c₀ := by rw [rpow_half_step hlam k]

private theorem sqrt_quad_add_sq_le {lamHat β σ : ℝ} (hlam : 0 ≤ lamHat) (hβ : 0 ≤ β) (hσ : 0 ≤ σ) :
    Real.sqrt (lamHat * β ^ 2 + σ ^ 2) ≤ Real.sqrt lamHat * β + σ := by
  rw [show lamHat * β ^ 2 = (Real.sqrt lamHat * β) ^ 2 by rw [mul_pow, Real.sq_sqrt hlam]]
  exact sqrt_sq_add_sq_le_add (mul_nonneg (Real.sqrt_nonneg _) hβ) hσ

private noncomputable def iterBetaSeq (lamHat σ c β0 : ℝ) : ℕ → ℝ
  | 0 => β0
  | m + 1 => Real.sqrt (lamHat * (iterBetaSeq lamHat σ c β0 m) ^ 2 + σ ^ 2) +
      lamHat ^ ((m : ℝ) / 2) * c

private theorem iterBetaSeq_nonneg {lamHat σ c β0 : ℝ} (hlam : 0 ≤ lamHat) (hc : 0 ≤ c)
    (hβ0 : 0 ≤ β0) (m : ℕ) : 0 ≤ iterBetaSeq lamHat σ c β0 m := by
  cases m with
  | zero => exact hβ0
  | succ k => exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg hlam _) hc)

/-- Lemma 4 (`lem:termset`): constraint satisfaction `r_N + ‖x⁰_N‖_V ≤ ρ̂` and one-step
positive invariance of `inTerminalSet`. -/
theorem lemma4_termset_invariant {lamHat σ dPhiHat dTheta L rhoHat : ℝ} {Nhat : ℕ}
    {normX0 rN βN normX1 rN1 βN1 : ℝ}
    (hlam0 : 0 ≤ lamHat) (_hlam1 : lamHat < 1) (_hσ : 0 ≤ σ)
    (hdPhi : 0 ≤ dPhiHat) (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L) (hX0 : 0 ≤ normX0)
    (hin : inTerminalSet lamHat σ dPhiHat dTheta L rhoHat Nhat normX0 rN βN)
    (hhor : termHorizonCond lamHat σ dPhiHat dTheta L rhoHat Nhat normX0)
    (hX1_nonneg : 0 ≤ normX1) (hX1 : normX1 ≤ Real.sqrt lamHat * normX0)
    (hr1_nonneg : 0 ≤ rN1) (hr1 : rN1 ≤ Real.sqrt lamHat * rN)
    (hβ1 : βN1 = Real.sqrt (lamHat * βN ^ 2 + σ ^ 2) + rN * dPhiHat + dTheta * L * normX0) :
    rN + normX0 ≤ rhoHat ∧ inTerminalSet lamHat σ dPhiHat dTheta L rhoHat Nhat normX1 rN1 βN1 := by
  rw [inTerminalSet_def] at hin ⊢
  rcases hin with ⟨hrN, hβN, hβN_ub, βSeq, h0, hlow, hhigh⟩
  have hβN1_nn : 0 ≤ βN1 := by
    rw [hβ1]; exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hrN hdPhi))
      (mul_nonneg (mul_nonneg hdTheta hL) hX0)
  refine ⟨by linarith, hr1_nonneg, hβN1_nn, ?_⟩
  set c₀ : ℝ := rN * dPhiHat + dTheta * L * normX0
  set c₁ : ℝ := rN1 * dPhiHat + dTheta * L * normX1
  have hc₁ : 0 ≤ c₁ := add_nonneg (mul_nonneg hr1_nonneg hdPhi)
    (mul_nonneg (mul_nonneg hdTheta hL) hX1_nonneg)
  have hc_step : c₁ ≤ Real.sqrt lamHat * c₀ := by
    have h1 := mul_le_mul_of_nonneg_right hr1 hdPhi
    have h2 := mul_le_mul_of_nonneg_left hX1 (mul_nonneg hdTheta hL); dsimp [c₁, c₀]; linarith
  have hsum_step : rN1 + normX1 ≤ Real.sqrt lamHat * (rN + normX0) := by linarith
  let βExt : ℕ → ℝ := fun k ↦ if hk : k ≤ Nhat then βSeq ⟨k, Nat.lt_succ_of_le hk⟩
    else Real.sqrt (lamHat * (βSeq (Fin.last Nhat)) ^ 2 + σ ^ 2) + lamHat ^ ((Nhat : ℝ) / 2) * c₀
  have hβExt_le : ∀ k (hk : k ≤ Nhat), βExt k = βSeq ⟨k, Nat.lt_succ_of_le hk⟩ :=
    fun k hk ↦ by simp only [βExt, hk, ↓reduceDIte]
  have hβExt_last : βExt (Nhat + 1) =
      Real.sqrt (lamHat * (βSeq (Fin.last Nhat)) ^ 2 + σ ^ 2) + lamHat ^ ((Nhat : ℝ) / 2) * c₀ := by
    simp only [βExt, Nat.not_succ_le_self, ↓reduceDIte]
  have hβExt_rec : ∀ m (hm : m ≤ Nhat),
      Real.sqrt (lamHat * (βExt m) ^ 2 + σ ^ 2) + lamHat ^ ((m : ℝ) / 2) * c₀ ≤ βExt (m + 1) := by
    intro m hm; rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [hβExt_le m hm, hβExt_le (m + 1) hlt]; exact hlow ⟨m, hlt⟩
    · rw [hβExt_le m le_rfl, hβExt_last]; rfl
  have hβExt_ub : ∀ m (hm : m ≤ Nhat),
      βExt (m + 1) + lamHat ^ (((m + 1 : ℕ) : ℝ) / 2) * (rN + normX0) ≤ rhoHat := by
    intro m hm; rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [hβExt_le (m + 1) (Nat.succ_le_of_lt hlt)]; have hh := hhigh ⟨m, hlt⟩
      rw [show (⟨m, hlt⟩ : Fin Nhat).succ = ⟨m + 1, Nat.succ_lt_succ hlt⟩ from rfl] at hh; linarith
    · rw [hβExt_last]; exact hhor rN βN βSeq hrN hβN hβN_ub h0 hlow hhigh
  have hcomp : ∀ m (hm : m ≤ Nhat), iterBetaSeq lamHat σ c₁ βN1 m ≤ βExt (m + 1) := by
    intro m; induction m with
    | zero =>
      intro _; have hstep0 := hβExt_rec 0 (Nat.zero_le Nhat)
      rw [hβExt_le 0 (Nat.zero_le Nhat),
        show (⟨0, Nat.succ_pos Nhat⟩ : Fin (Nhat + 1)) = 0 from rfl, h0] at hstep0
      simp only [iterBetaSeq, hβ1, c₀, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
        at hstep0 ⊢; linarith
    | succ k ih =>
      intro hk1; have hk : k ≤ Nhat := Nat.le_of_succ_le hk1
      have hsq : lamHat * (iterBetaSeq lamHat σ c₁ βN1 k) ^ 2 + σ ^ 2 ≤
          lamHat * (βExt (k + 1)) ^ 2 + σ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (iterBetaSeq_nonneg hlam0 hc₁ hβN1_nn k) (ih hk) 2) hlam0) le_rfl
      have hpert := rpow_half_mul_step hlam0 hc_step k; have hrec := hβExt_rec (k + 1) hk1
      simp only [iterBetaSeq]; linarith [Real.sqrt_le_sqrt hsq]
  have hβN1_ub : βN1 ≤ rhoHat - (rN1 + normX1) := by
    have hub0 := hβExt_ub 0 (Nat.zero_le Nhat)
    have hc0 := hcomp 0 (Nat.zero_le Nhat); simp only [iterBetaSeq] at hc0
    rw [show lamHat ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt lamHat by
      rw [Real.sqrt_eq_rpow]; norm_num] at hub0; linarith
  refine ⟨hβN1_ub, fun m ↦ iterBetaSeq lamHat σ c₁ βN1 m.1, rfl, fun _ ↦ le_rfl, fun m ↦ ?_⟩
  have h3 := rpow_half_mul_step hlam0 hsum_step (m.1 + 1)
  simp only [Fin.val_succ]; linarith [hcomp (m.1 + 1) m.2, hβExt_ub (m.1 + 1) m.2]

private theorem rpow_nat_half_eq_sqrt_pow {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) :
    lam ^ ((N : ℝ) / 2) = (Real.sqrt lam) ^ N := by
  induction N with | zero => simp | succ k ih => rw [← rpow_half_step hlam k, ih, pow_succ]

/-- Remark 2: if `σ² / (1 - λ̂) < ρ̂²`, there exists a finite terminal horizon `Nhat` satisfying
`termHorizonCond`. -/
theorem remark2_finite_horizon_exists {lamHat σ dPhiHat dTheta L rhoHat normX0 : ℝ}
    (hlam0 : 0 ≤ lamHat) (hlam1 : lamHat < 1) (_hσ : 0 ≤ σ)
    (hdPhi : 0 ≤ dPhiHat) (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L) (hX0 : 0 ≤ normX0)
    (hfeas : σ ^ 2 / (1 - lamHat) < rhoHat ^ 2) :
    ∃ Nhat : ℕ, termHorizonCond lamHat σ dPhiHat dTheta L rhoHat Nhat normX0 := by
  have hrho_ne : rhoHat ≠ 0 := by
    rintro rfl; have h0 := div_nonneg (sq_nonneg σ) (sub_nonneg.mpr hlam1.le); linarith
  by_cases hrho : rhoHat < 0
  · exact ⟨0, fun r βN _ hr hβN hβN_ub _ _ _ ↦ by linarith⟩
  · have hrho_pos : 0 < rhoHat := lt_of_le_of_ne (not_lt.mp hrho) hrho_ne.symm
    have hσ_lt : lamHat * rhoHat ^ 2 + σ ^ 2 < rhoHat ^ 2 := by
      have hmul := (div_lt_iff₀ (sub_pos.mpr hlam1)).mp hfeas; linarith
    set δ : ℝ := rhoHat - Real.sqrt (lamHat * rhoHat ^ 2 + σ ^ 2)
    have hδ : 0 < δ := sub_pos.mpr ((Real.sqrt_lt' hrho_pos).mpr hσ_lt)
    set C : ℝ := rhoHat * dPhiHat + dTheta * L * normX0 + Real.sqrt lamHat * (rhoHat + normX0)
    have hC : 0 ≤ C := add_nonneg
      (add_nonneg (mul_nonneg hrho_pos.le hdPhi) (mul_nonneg (mul_nonneg hdTheta hL) hX0))
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hrho_pos.le hX0))
    have hs_nonneg : 0 ≤ Real.sqrt lamHat := Real.sqrt_nonneg _
    have hs_lt_one : Real.sqrt lamHat < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have hN_exists : ∃ Nhat : ℕ, (Real.sqrt lamHat) ^ Nhat * C ≤ δ := by
      rcases eq_or_lt_of_le hC with hC0 | hCpos
      · exact ⟨0, by simp [← hC0, hδ.le]⟩
      · obtain ⟨Nhat, hN⟩ := (Metric.tendsto_atTop.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hs_nonneg hs_lt_one)) (δ / C) (div_pos hδ hCpos)
        refine ⟨Nhat, (le_div_iff₀ hCpos).mp ?_⟩; have hN0 := hN Nhat le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hs_nonneg _)] at hN0; exact hN0.le
    obtain ⟨Nhat, hNhat⟩ := hN_exists
    refine ⟨Nhat, fun r βN βSeq hr hβN hβN_ub h0 hlow hhigh ↦ ?_⟩
    have hr_le : r ≤ rhoHat := by linarith
    have hβlast_nonneg : 0 ≤ βSeq (Fin.last Nhat) := by
      cases Nhat with
      | zero => simpa [h0] using hβN
      | succ k =>
        have hl := hlow ⟨k, Nat.lt_succ_self k⟩
        rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) from rfl] at hl
        have h2 : 0 ≤ lamHat ^ ((k : ℝ) / 2) * (r * dPhiHat + dTheta * L * normX0) :=
          mul_nonneg (Real.rpow_nonneg hlam0 _)
            (add_nonneg (mul_nonneg hr hdPhi) (mul_nonneg (mul_nonneg hdTheta hL) hX0))
        linarith [Real.sqrt_nonneg
          (lamHat * (βSeq (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc) ^ 2 + σ ^ 2)]
    have hβlast_le : βSeq (Fin.last Nhat) ≤ rhoHat := by
      cases Nhat with
      | zero => simp only [Fin.last_zero, h0]; linarith
      | succ k =>
        have hh := hhigh ⟨k, Nat.lt_succ_self k⟩
        rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) from rfl] at hh
        have h1 : 0 ≤ lamHat ^ (((k + 1 : ℕ) : ℝ) / 2) * (r + normX0) :=
          mul_nonneg (Real.rpow_nonneg hlam0 _) (add_nonneg hr hX0)
        linarith
    have hsq : lamHat * (βSeq (Fin.last Nhat)) ^ 2 + σ ^ 2 ≤ lamHat * rhoHat ^ 2 + σ ^ 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβlast_nonneg hβlast_le 2) hlam0) le_rfl
    have hrt_bound : Real.sqrt (lamHat * (βSeq (Fin.last Nhat)) ^ 2 + σ ^ 2) ≤ rhoHat - δ := by
      have hrt' := Real.sqrt_le_sqrt hsq; dsimp [δ]; linarith
    have htail_bound : lamHat ^ ((Nhat : ℝ) / 2) * (r * dPhiHat + dTheta * L * normX0) +
        lamHat ^ (((Nhat + 1 : ℕ) : ℝ) / 2) * (r + normX0) ≤ (Real.sqrt lamHat) ^ Nhat * C := by
      rw [← rpow_half_step hlam0 Nhat, rpow_nat_half_eq_sqrt_pow hlam0 Nhat]
      have h1 : r * dPhiHat + dTheta * L * normX0 + Real.sqrt lamHat * (r + normX0) ≤ C := by
        have ha := mul_le_mul_of_nonneg_right hr_le hdPhi
        have hb : Real.sqrt lamHat * (r + normX0) ≤ Real.sqrt lamHat * (rhoHat + normX0) :=
          mul_le_mul_of_nonneg_left (by linarith) hs_nonneg
        dsimp [C]; linarith
      calc (Real.sqrt lamHat) ^ Nhat * (r * dPhiHat + dTheta * L * normX0) +
          ((Real.sqrt lamHat) ^ Nhat * Real.sqrt lamHat) * (r + normX0) =
          (Real.sqrt lamHat) ^ Nhat *
            (r * dPhiHat + dTheta * L * normX0 + Real.sqrt lamHat * (r + normX0)) := by ring
        _ ≤ (Real.sqrt lamHat) ^ Nhat * C :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hs_nonneg Nhat)
    linarith

/-! ### 5. Terminal Cost `l̂²`, Repaired `σ̂_corr`, and Lemma 5 -/

/-- Terminal weighting factor `γ = (1 - λ̂^{1/2})^{-1/2}`. -/
@[expose] noncomputable def termGamma (lamHat : ℝ) : ℝ := Real.sqrt (1 / (1 - Real.sqrt lamHat))

/-- Definitional unfolding of `termGamma`. -/
theorem termGamma_def (lamHat : ℝ) :
    termGamma lamHat = Real.sqrt (1 / (1 - Real.sqrt lamHat)) := rfl

/-- Terminal cost squared `l̂²(z_N, β_N, x⁰_N) = ∑_{k=0}^{Nhat} l_{N+k}²`. -/
@[expose] noncomputable def termCostSeqSq (lamHat : ℝ) (Nhat : ℕ) (normX0 rN : ℝ)
    (βSeq : Fin (Nhat + 1) → ℝ) : ℝ :=
  ∑ k : Fin (Nhat + 1),
    (if k.1 < Nhat then lamHat ^ ((k.1 : ℝ) / 2) * (normX0 + rN) + βSeq k
     else termGamma lamHat * (lamHat ^ ((Nhat : ℝ) / 2) * (normX0 + rN) + βSeq k)) ^ 2

/-- Definitional unfolding of `termCostSeqSq`. -/
theorem termCostSeqSq_def (lamHat : ℝ) (Nhat : ℕ) (normX0 rN : ℝ)
    (βSeq : Fin (Nhat + 1) → ℝ) :
    termCostSeqSq lamHat Nhat normX0 rN βSeq =
      ∑ k : Fin (Nhat + 1),
        (if k.1 < Nhat then lamHat ^ ((k.1 : ℝ) / 2) * (normX0 + rN) + βSeq k
         else termGamma lamHat * (lamHat ^ ((Nhat : ℝ) / 2) * (normX0 + rN) + βSeq k)) ^ 2 := rfl

/-- Paper formula for `σ̂` (`eq:hat_sigma_def`):
`γ (σ + λ̂^{Nhat/2} (d_{Φ̂} r_max + d_Θ L ‖x⁰_N‖_V))`. -/
@[expose] noncomputable def termSigmaHatPaper (lamHat σ dPhiHat dTheta L : ℝ) (Nhat : ℕ)
    (normX0 rMax : ℝ) : ℝ :=
  termGamma lamHat * (σ + lamHat ^ ((Nhat : ℝ) / 2) * (dPhiHat * rMax + dTheta * L * normX0))

/-- Definitional unfolding of `termSigmaHatPaper`. -/
theorem termSigmaHatPaper_def (lamHat σ dPhiHat dTheta L : ℝ) (Nhat : ℕ) (normX0 rMax : ℝ) :
    termSigmaHatPaper lamHat σ dPhiHat dTheta L Nhat normX0 rMax =
      termGamma lamHat *
        (σ + lamHat ^ ((Nhat : ℝ) / 2) * (dPhiHat * rMax + dTheta * L * normX0)) := rfl

/-- Repaired formula `σ̂_corr = γ² (σ + λ̂^{Nhat/2} (d_{Φ̂} r_max + d_Θ L ‖x⁰_N‖_V))` carrying
the required `γ² = (1 - λ̂^{1/2})⁻¹` factor so `σ̂_corr² = γ⁴ (...)²` matches Lemma 5. -/
@[expose] noncomputable def termSigmaHatCorr (lamHat σ dPhiHat dTheta L : ℝ) (Nhat : ℕ)
    (normX0 rMax : ℝ) : ℝ :=
  (termGamma lamHat) ^ 2 * (σ + lamHat ^ ((Nhat : ℝ) / 2) * (dPhiHat * rMax + dTheta * L * normX0))

/-- Definitional unfolding of `termSigmaHatCorr`. -/
theorem termSigmaHatCorr_def (lamHat σ dPhiHat dTheta L : ℝ) (Nhat : ℕ) (normX0 rMax : ℝ) :
    termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat normX0 rMax =
      (termGamma lamHat) ^ 2 *
        (σ + lamHat ^ ((Nhat : ℝ) / 2) * (dPhiHat * rMax + dTheta * L * normX0)) := rfl

private theorem termCostSeqSq_split (lamHat : ℝ) (Nhat : ℕ) (normX0 rN : ℝ)
    (βSeq : Fin (Nhat + 1) → ℝ) :
    termCostSeqSq lamHat Nhat normX0 rN βSeq =
      (∑ k : Fin Nhat, (lamHat ^ ((k.1 : ℝ) / 2) * (normX0 + rN) + βSeq k.castSucc) ^ 2) +
      (termGamma lamHat) ^ 2 *
        (lamHat ^ ((Nhat : ℝ) / 2) * (normX0 + rN) + βSeq (Fin.last Nhat)) ^ 2 := by
  rw [termCostSeqSq_def, Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [k.2]
  · simp [mul_pow]

private theorem sum_fin_sub_succ_sq (N : ℕ) (c : Fin (N + 1) → ℝ) :
    (∑ k : Fin N, (c k.castSucc) ^ 2) - (∑ k : Fin N, (c k.succ) ^ 2) =
      (c 0) ^ 2 - (c (Fin.last N)) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; have h := ih fun i ↦ c i.castSucc
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at h
    have hl3 : (Fin.last n).succ = Fin.last (n + 1) := rfl; rw [hl3]; linarith

private theorem betaSeq_nonneg_of_rec {lamHat σ c : ℝ} {Nhat : ℕ} {βSeq : Fin (Nhat + 1) → ℝ}
    (hlam : 0 ≤ lamHat) (hc : 0 ≤ c) (h0 : 0 ≤ βSeq 0)
    (hlow : ∀ m : Fin Nhat,
      Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) + lamHat ^ ((m.1 : ℝ) / 2) * c ≤
        βSeq m.succ) (m : Fin (Nhat + 1)) : 0 ≤ βSeq m := by
  rcases m with ⟨idx, hm⟩; induction idx with
  | zero => exact h0
  | succ k _ =>
    have hk : k < Nhat := Nat.lt_of_succ_lt_succ hm; have hl := hlow ⟨k, hk⟩
    rw [show (⟨k, hk⟩ : Fin Nhat).succ = ⟨k + 1, hm⟩ from rfl] at hl
    have h2 : 0 ≤ lamHat ^ ((k : ℝ) / 2) * c := mul_nonneg (Real.rpow_nonneg hlam _) hc
    linarith [Real.sqrt_nonneg (lamHat * (βSeq (⟨k, hk⟩ : Fin Nhat).castSucc) ^ 2 + σ ^ 2)]

private theorem betaSeq_step_le {lamHat σ c₀ c₁ : ℝ} {Nhat : ℕ} {βSeq βSeq' : Fin (Nhat + 1) → ℝ}
    (hlam : 0 ≤ lamHat) (hc_step : c₁ ≤ Real.sqrt lamHat * c₀)
    (hβ'_nn : ∀ m : Fin (Nhat + 1), 0 ≤ βSeq' m)
    (h0_le : ∀ hm : 0 < Nhat, βSeq' 0 ≤ βSeq ⟨1, Nat.succ_lt_succ hm⟩)
    (hlow : ∀ m : Fin Nhat,
      Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) + lamHat ^ ((m.1 : ℝ) / 2) * c₀ ≤
        βSeq m.succ)
    (hlow' : ∀ m : Fin Nhat,
      βSeq' m.succ = Real.sqrt (lamHat * (βSeq' m.castSucc) ^ 2 + σ ^ 2) +
        lamHat ^ ((m.1 : ℝ) / 2) * c₁)
    (m : ℕ) (hm : m < Nhat) :
    βSeq' ⟨m, Nat.lt_succ_of_lt hm⟩ ≤ βSeq ⟨m + 1, Nat.succ_lt_succ hm⟩ := by
  induction m with
  | zero => exact h0_le hm
  | succ k ih =>
    have hk : k < Nhat := Nat.lt_of_succ_lt hm
    have hsq : lamHat * (βSeq' ⟨k, Nat.lt_succ_of_lt hk⟩) ^ 2 + σ ^ 2 ≤
        lamHat * (βSeq ⟨k + 1, Nat.succ_lt_succ hk⟩) ^ 2 + σ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hβ'_nn _) (ih hk) 2) hlam) le_rfl
    have hpert := rpow_half_mul_step hlam hc_step k; have hl := hlow ⟨k + 1, hm⟩
    have heq := hlow' ⟨k, hk⟩
    rw [show (⟨k, hk⟩ : Fin Nhat).succ = ⟨k + 1, Nat.lt_succ_of_lt hm⟩ from rfl,
      show (⟨k, hk⟩ : Fin Nhat).castSucc = ⟨k, Nat.lt_succ_of_lt hk⟩ from rfl] at heq
    rw [show (⟨k + 1, hm⟩ : Fin Nhat).castSucc = ⟨k + 1, Nat.succ_lt_succ hk⟩ from rfl,
      show (⟨k + 1, hm⟩ : Fin Nhat).succ = ⟨k + 1 + 1, Nat.succ_lt_succ hm⟩ from rfl] at hl
    linarith [Real.sqrt_le_sqrt hsq]

/-- Lemma 5 (`lem:term_cost`, repaired with `termSigmaHatCorr`): one-step terminal cost decrease
inequality along the nominal trajectory under the terminal controller. -/
theorem lemma5_term_cost_repaired {nx : Type*} [Fintype nx] [DecidableEq nx]
    {V Qhat : Matrix nx nx ℝ} {lamHat σ dPhiHat dTheta L normX0 rN rMax βN normX1 rN1 : ℝ}
    {Nhat : ℕ} {βSeq βSeq' : Fin (Nhat + 1) → ℝ} {x0N zN : nx → ℝ}
    (hlam0 : 0 < lamHat) (hlam1 : lamHat < 1) (hσ : 0 ≤ σ) (hdPhi : 0 ≤ dPhiHat)
    (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L) (hX0 : 0 ≤ normX0) (hrN : 0 ≤ rN)
    (hrMax : rN ≤ rMax) (hβN : 0 ≤ βN) (h0 : βSeq 0 = βN)
    (hlow : ∀ m : Fin Nhat, Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) +
      lamHat ^ ((m.1 : ℝ) / 2) * (rN * dPhiHat + dTheta * L * normX0) ≤ βSeq m.succ)
    (hX1_nonneg : 0 ≤ normX1) (hX1 : normX1 ≤ Real.sqrt lamHat * normX0)
    (hr1_nonneg : 0 ≤ rN1) (hr1 : rN1 ≤ Real.sqrt lamHat * rN)
    (h0' : βSeq' 0 = Real.sqrt (lamHat * βN ^ 2 + σ ^ 2) + rN * dPhiHat + dTheta * L * normX0)
    (hlow' : ∀ m : Fin Nhat, βSeq' m.succ = Real.sqrt (lamHat * (βSeq' m.castSucc) ^ 2 + σ ^ 2) +
      lamHat ^ ((m.1 : ℝ) / 2) * (rN1 * dPhiHat + dTheta * L * normX1))
    (hV : V.PosDef) (hVQ : (V - Qhat).PosSemidef)
    (hx0N : quadNorm V x0N ≤ normX0) (hzN : quadNorm V zN ≤ rN) :
    termCostSeqSq lamHat Nhat normX0 rN βSeq - termCostSeqSq lamHat Nhat normX1 rN1 βSeq' ≥
      (quadNorm Qhat (x0N + zN) + βN * Real.sqrt (invQuadNormSq V Qhat)) ^ 2 -
        (termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat normX0 rMax) ^ 2 := by
  have hs1 : Real.sqrt lamHat < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have h1s : 0 < 1 - Real.sqrt lamHat := sub_pos.mpr hs1
  have hgamma_sq : (termGamma lamHat) ^ 2 = 1 / (1 - Real.sqrt lamHat) :=
    Real.sq_sqrt (div_nonneg zero_le_one h1s.le)
  set c₀ : ℝ := rN * dPhiHat + dTheta * L * normX0
  set c₁ : ℝ := rN1 * dPhiHat + dTheta * L * normX1
  have hc₀ : 0 ≤ c₀ := add_nonneg (mul_nonneg hrN hdPhi) (mul_nonneg (mul_nonneg hdTheta hL) hX0)
  have hc₁ : 0 ≤ c₁ := add_nonneg (mul_nonneg hr1_nonneg hdPhi)
    (mul_nonneg (mul_nonneg hdTheta hL) hX1_nonneg)
  have hc_step : c₁ ≤ Real.sqrt lamHat * c₀ := by
    have h1 := mul_le_mul_of_nonneg_right hr1 hdPhi
    have h2 := mul_le_mul_of_nonneg_left hX1 (mul_nonneg hdTheta hL); dsimp [c₁, c₀]; linarith
  have hβ_nn := betaSeq_nonneg_of_rec hlam0.le hc₀ (by rwa [h0]) hlow
  have hβ'_nn := betaSeq_nonneg_of_rec hlam0.le hc₁ (by
    rw [h0']; exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hrN hdPhi))
      (mul_nonneg (mul_nonneg hdTheta hL) hX0)) (fun m ↦ (hlow' m).ge)
  have hβ'_le_β := betaSeq_step_le hlam0.le hc_step hβ'_nn (fun hm0 ↦ by
    have hl := hlow ⟨0, hm0⟩; simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul] at hl
    rw [show (⟨0, hm0⟩ : Fin Nhat).succ = ⟨1, Nat.succ_lt_succ hm0⟩ from rfl,
      show (⟨0, hm0⟩ : Fin Nhat).castSucc = 0 from rfl, h0] at hl
    rw [h0']; dsimp [c₀] at hl; linarith) hlow hlow'
  let c : Fin (Nhat + 1) → ℝ := fun k ↦ lamHat ^ ((k.1 : ℝ) / 2) * (normX0 + rN) + βSeq k
  let c' : Fin (Nhat + 1) → ℝ := fun k ↦ lamHat ^ ((k.1 : ℝ) / 2) * (normX1 + rN1) + βSeq' k
  have hc'_nn : ∀ k : Fin (Nhat + 1), 0 ≤ c' k := fun k ↦
    add_nonneg (mul_nonneg (Real.rpow_nonneg hlam0.le _) (add_nonneg hX1_nonneg hr1_nonneg))
      (hβ'_nn k)
  have hc'_le_c_succ : ∀ k : Fin Nhat, c' k.castSucc ≤ c k.succ := fun k ↦ by
    have h1 := rpow_half_mul_step hlam0.le (show normX1 + rN1 ≤ Real.sqrt lamHat * (normX0 + rN)
      by linarith) k.1
    have h2 : βSeq' k.castSucc ≤ βSeq k.succ := hβ'_le_β k.1 k.2; dsimp [c', c]; linarith
  set Δ : ℝ := σ + lamHat ^ ((Nhat : ℝ) / 2) * (dPhiHat * rMax + dTheta * L * normX0)
  have hc'_last : c' (Fin.last Nhat) ≤ Real.sqrt lamHat * c (Fin.last Nhat) + Δ := by
    have ha_step : lamHat ^ ((Nhat : ℝ) / 2) * (normX1 + rN1) ≤
        Real.sqrt lamHat * (lamHat ^ ((Nhat : ℝ) / 2) * (normX0 + rN)) := by
      have h1 := mul_le_mul_of_nonneg_left (show normX1 + rN1 ≤ Real.sqrt lamHat * (normX0 + rN)
        by linarith) (Real.rpow_nonneg hlam0.le ((Nhat : ℝ) / 2))
      linarith [show lamHat ^ ((Nhat : ℝ) / 2) * (Real.sqrt lamHat * (normX0 + rN)) =
        Real.sqrt lamHat * (lamHat ^ ((Nhat : ℝ) / 2) * (normX0 + rN)) by ring]
    have hβ_last : βSeq' (Fin.last Nhat) ≤ Real.sqrt lamHat * βSeq (Fin.last Nhat) + Δ := by
      rcases eq_or_ne Nhat 0 with rfl | hN_ne
      · simp only [Fin.last_zero, h0', h0]; have hrt := sqrt_quad_add_sq_le hlam0.le hβN hσ
        have hr_le : rN * dPhiHat ≤ dPhiHat * rMax := by nlinarith
        dsimp [Δ]; simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]; linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
        have hk : k < k + 1 := Nat.lt_succ_self k; have heq := hlow' ⟨k, hk⟩
        rw [show (⟨k, hk⟩ : Fin (k + 1)).succ = Fin.last (k + 1) from rfl,
          show (⟨k, hk⟩ : Fin (k + 1)).castSucc = ⟨k, Nat.lt_succ_of_lt hk⟩ from rfl] at heq
        have hsq : lamHat * (βSeq' ⟨k, Nat.lt_succ_of_lt hk⟩) ^ 2 + σ ^ 2 ≤
            lamHat * (βSeq (Fin.last (k + 1))) ^ 2 + σ ^ 2 := by
          have hfl : (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (k + 1 + 1)) = Fin.last (k + 1) := rfl
          rw [← hfl]; exact add_le_add (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hβ'_nn _) (hβ'_le_β k hk) 2) hlam0.le) le_rfl
        have hrt2 := sqrt_quad_add_sq_le hlam0.le (hβ_nn (Fin.last (k + 1))) hσ
        have hpert : lamHat ^ ((k : ℝ) / 2) * c₁ ≤
            lamHat ^ (((k + 1 : ℕ) : ℝ) / 2) * (dPhiHat * rMax + dTheta * L * normX0) := by
          have hr_le : c₀ ≤ dPhiHat * rMax + dTheta * L * normX0 := by dsimp [c₀]; nlinarith
          exact (rpow_half_mul_step hlam0.le hc_step k).trans
            (mul_le_mul_of_nonneg_left hr_le (Real.rpow_nonneg hlam0.le _))
        dsimp [c₁] at heq hpert; dsimp [Δ]; linarith [Real.sqrt_le_sqrt hsq]
    dsimp [c', c]; linarith [show Real.sqrt lamHat * (lamHat ^ ((Nhat : ℝ) / 2) * (normX0 + rN) +
        βSeq (Fin.last Nhat)) + Δ = Real.sqrt lamHat * (lamHat ^ ((Nhat : ℝ) / 2) *
        (normX0 + rN)) + (Real.sqrt lamHat * βSeq (Fin.last Nhat) + Δ) by ring]
  have hsum_telescope : (∑ k : Fin Nhat, (c k.castSucc) ^ 2) -
      (∑ k : Fin Nhat, (c' k.castSucc) ^ 2) ≥ (c 0) ^ 2 - (c (Fin.last Nhat)) ^ 2 := by
    have hterm : ∑ k : Fin Nhat, (c' k.castSucc) ^ 2 ≤ ∑ k : Fin Nhat, (c k.succ) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hc'_nn k.castSucc) (hc'_le_c_succ k) 2
    linarith [sum_fin_sub_succ_sq Nhat c]
  have hlast_bound : (termGamma lamHat) ^ 2 * (c (Fin.last Nhat)) ^ 2 -
      (termGamma lamHat) ^ 2 * (c' (Fin.last Nhat)) ^ 2 ≥ (c (Fin.last Nhat)) ^ 2 -
      (termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat normX0 rMax) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (hc'_nn (Fin.last Nhat)) hc'_last 2).trans
        (sq_add_le_weighted_sq (a := c (Fin.last Nhat)) (b := Δ) hlam0 hlam1))
      (sq_nonneg (termGamma lamHat))
    rw [hgamma_sq] at hmul
    have hcancel : (1 / (1 - Real.sqrt lamHat)) * (c (Fin.last Nhat)) ^ 2 -
        (1 / (1 - Real.sqrt lamHat)) *
          (Real.sqrt lamHat * (c (Fin.last Nhat)) ^ 2 + Δ ^ 2 / (1 - Real.sqrt lamHat)) =
        (c (Fin.last Nhat)) ^ 2 - ((1 / (1 - Real.sqrt lamHat)) * Δ) ^ 2 := by
      field_simp [h1s.ne']; ring
    have hcorr_eq : termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat normX0 rMax =
        (1 / (1 - Real.sqrt lamHat)) * Δ := by rw [termSigmaHatCorr_def, hgamma_sq]
    rw [hgamma_sq, hcorr_eq]; linarith
  have hcost_eq : termCostSeqSq lamHat Nhat normX0 rN βSeq =
      (∑ k : Fin Nhat, (c k.castSucc) ^ 2) + (termGamma lamHat) ^ 2 * (c (Fin.last Nhat)) ^ 2 :=
    termCostSeqSq_split lamHat Nhat normX0 rN βSeq
  have hcost'_eq : termCostSeqSq lamHat Nhat normX1 rN1 βSeq' =
      (∑ k : Fin Nhat, (c' k.castSucc) ^ 2) + (termGamma lamHat) ^ 2 * (c' (Fin.last Nhat)) ^ 2 :=
    termCostSeqSq_split lamHat Nhat normX1 rN1 βSeq'
  have hc0_val : c 0 = normX0 + rN + βN := by
    dsimp [c]; simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, h0]
  have hstage_le_c0 : quadNorm Qhat (x0N + zN) + βN * Real.sqrt (invQuadNormSq V Qhat) ≤ c 0 := by
    have h1 := quadNorm_mono_of_sub_posSemidef hVQ (x0N + zN)
    have h2 := quadNorm_add_le hV.posSemidef x0N zN
    have h3 := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_one.mpr (invQuadNormSq_le_one_of_sub_posSemidef hV hVQ)) hβN
    linarith
  have hstage_sq :
      (quadNorm Qhat (x0N + zN) + βN * Real.sqrt (invQuadNormSq V Qhat)) ^ 2 ≤ (c 0) ^ 2 :=
    pow_le_pow_left₀
      (add_nonneg (quadNorm_nonneg Qhat _) (mul_nonneg hβN (Real.sqrt_nonneg _))) hstage_le_c0 2
  linarith

end Papers.arxiv_2501_14670

end
