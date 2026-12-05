module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.PentagonalLemmas
public import Papers.arxiv_2510_25030.BoundedRatios

/-! # The Pentagonal Inequality and Optimal Bounding Constants

This module formalizes the pentagonal inequality on Lorentzian matrices, optimality of `4`,
degenerate specializations, triangular decompositions, and the `Δ_5^+(𝕋_p)` comparison bound
from *Bounded ratios for Lorentzian matrices* (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`,
Section 1 Theorem A `\label{mth:pentagonal}` lines 317–341 and Section 2 Proposition 2.4 lines
867–898; Lemmas 2.1–2.3 are in `PentagonalLemmas` and cone generation is in `PentagonalCone`).

## Main declarations

- `pentagonalRatio_degenerate_triangular`, `triangularRatio_degenerate_af`,
  `pentagonalRatio_triangular_decomp`, `pentagonalRatio_triangular_decomp_alt`,
  `ratioMonomial_pentagonalRatio_eq_mul_triangular`, `neg_triangularRatio_notMem_boundedRatios`
- `pentagonal_inequality`, `pentagonalRatio_mem_boundedRatios`,
  `optimalConst_pentagonalRatio_le_four`, `optimalConst_pentagonalRatio_eq_four`
- `triangular_p_pentagonal_inequality`, `triangularPentagonalWitness`,
  `triangular_p_pentagonal_equality`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset Filter

private lemma forall_fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i, P i := fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3, h4]

private lemma pentagonalFactorC_quad_form (a b c : ℝ) (w : Fin 5 → ℝ) :
    dotProduct w (pentagonalFactorC a b c *ᵥ w) = (w 0 + w 1 + w 2) ^ 2 -
      (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) + (a * w 3 ^ 2 + 2 * b * w 3 * w 4 + c * w 4 ^ 2) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_five, pentagonalFactorC_def, of_apply,
    cons_val_zero, cons_val_one, Matrix.cons_val]; ring

private def pentagonalCongrMat (b14 b24 b34 b15 b25 b35 c44 c45 c55 : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let m33 := 2 * b14 * b24 + 2 * b14 * b34 + 2 * b24 * b34 + c44
  let m34 := b14 * b25 + b14 * b35 + b24 * b15 + b24 * b35 + b34 * b15 + b34 * b25 + c45
  let m44 := 2 * b15 * b25 + 2 * b15 * b35 + 2 * b25 * b35 + c55
  Matrix.of ![![0, 1, 1, b24 + b34, b25 + b35], ![1, 0, 1, b14 + b34, b15 + b35],
    ![1, 1, 0, b14 + b24, b15 + b25], ![b24 + b34, b14 + b34, b14 + b24, m33, m34],
    ![b25 + b35, b15 + b35, b15 + b25, m34, m44]]

private lemma pentagonalFactor_mul_apply (b14 b24 b34 b15 b25 b35 c44 c45 c55 : ℝ) :
    pentagonalFactorB b14 b24 b34 b15 b25 b35 * pentagonalFactorC c44 c45 c55 *
      (pentagonalFactorB b14 b24 b34 b15 b25 b35)ᵀ =
      pentagonalCongrMat b14 b24 b34 b15 b25 b35 c44 c45 c55 := by
  rw [← Matrix.ext_iff]; refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_five, pentagonalFactorB_def,
      pentagonalFactorC_def, pentagonalCongrMat, of_apply, cons_val_zero, cons_val_one,
      Matrix.cons_val] <;> ring

private def symMat2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, c]]
private lemma symMat2_isSymm (a b c : ℝ) : (symMat2 a b c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma isLorentzian_symMat2 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hdet : a * c ≤ b ^ 2) : IsLorentzian (symMat2 a b c) := by
  rw [isLorentzian_two_iff (symMat2_isSymm a b c)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [symMat2, ha, hb, hc])]; exact hdet
private lemma negSemidef_quad_two {M₂ : Matrix (Fin 2) (Fin 2) ℝ} (hM₂ : (-M₂).PosSemidef)
    (x0 x1 : ℝ) : M₂ 0 0 * x0 ^ 2 + 2 * M₂ 0 1 * x0 * x1 + M₂ 1 1 * x1 ^ 2 ≤ 0 := by
  have hsymm : M₂ 1 0 = M₂ 0 1 := by
    have hH := hM₂.1; rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
      transpose_neg, neg_inj] at hH; exact congrFun (congrFun hH 0) 1
  have h := hM₂.dotProduct_mulVec_nonneg ![x0, x1]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.neg_apply,
    cons_val_zero, cons_val_one, hsymm] at h; linarith
private lemma negSemidef_symMat2_of_quad_nonpos {α β γ : ℝ}
    (hq : ∀ u v : ℝ, α * u ^ 2 + 2 * β * u * v + γ * v ^ 2 ≤ 0) :
    (-(symMat2 α β γ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, neg_inj]
    exact symMat2_isSymm α β γ
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.neg_apply,
      symMat2, of_apply, cons_val_zero, cons_val_one]; linarith [hq (x 0) (x 1)]
private lemma negSemidef_two_entries {M₂ : Matrix (Fin 2) (Fin 2) ℝ} (hM₂ : (-M₂).PosSemidef) :
    M₂ 0 0 ≤ 0 ∧ M₂ 1 1 ≤ 0 ∧ (M₂ 0 1) ^ 2 ≤ M₂ 0 0 * M₂ 1 1 := by
  set α := M₂ 0 0; set β := M₂ 0 1; set γ := M₂ 1 1
  have hq : ∀ x0 x1 : ℝ, 0 ≤ -α * x0 ^ 2 - 2 * β * x0 * x1 - γ * x1 ^ 2 := fun x0 x1 ↦ by
    linarith [negSemidef_quad_two hM₂ x0 x1]
  refine ⟨by linarith [hq 1 0], by linarith [hq 0 1], ?_⟩
  by_cases hγ0 : γ = 0
  · have hβ0 : β = 0 := by
      by_contra hne; have h := hq 1 ((-α + 1) / (2 * β)); rw [hγ0] at h
      have hc : -α * 1 ^ 2 - 2 * β * 1 * ((-α + 1) / (2 * β)) -
          0 * ((-α + 1) / (2 * β)) ^ 2 = -1 := by
        rw [zero_mul, sub_zero, one_pow, mul_one, mul_one]; field_simp [hne]; ring
      linarith
    rw [hγ0, hβ0]; norm_num
  · have h := hq (-γ) β; rw [show -α * (-γ) ^ 2 - 2 * β * (-γ) * β - γ * β ^ 2 =
      (-γ) * (α * γ - β ^ 2) by ring] at h
    nlinarith [neg_pos.mpr (lt_of_le_of_ne (by linarith [hq 0 1]) hγ0)]

private def pentX (x1 x2 x3 : ℝ) : ℝ :=
  2 * x1 * x2 + 2 * x1 * x3 + 2 * x2 * x3 - x1 ^ 2 - x2 ^ 2 - x3 ^ 2
private def pentZ (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ :=
  x1 * (y2 + y3 - y1) + x2 * (y1 + y3 - y2) + x3 * (y1 + y2 - y3)
private lemma pentX_cyc (a b c : ℝ) : pentX c a b = pentX a b c := by dsimp only [pentX]; ring
private lemma pentX_swap12 (a b c : ℝ) : pentX b a c = pentX a b c := by dsimp only [pentX]; ring
private lemma pentZ_symm (a1 a2 a3 b1 b2 b3 : ℝ) :
    pentZ a1 a2 a3 b1 b2 b3 = pentZ b1 b2 b3 a1 a2 a3 := by dsimp only [pentZ]; ring
private lemma pentZ_cyc (a1 a2 a3 b1 b2 b3 : ℝ) :
    pentZ a3 a1 a2 b3 b1 b2 = pentZ a1 a2 a3 b1 b2 b3 := by dsimp only [pentZ]; ring
private lemma pentZ_swap12 (a1 a2 a3 b1 b2 b3 : ℝ) :
    pentZ a2 a1 a3 b2 b1 b3 = pentZ a1 a2 a3 b1 b2 b3 := by dsimp only [pentZ]; ring

/-! ### Degenerate Specializations and Triangular Decompositions -/

/-- Specializing the last three indices of a pentagonal ratio to a single index `k` yields the
triangular ratio `triangularRatio i j k`. -/
theorem pentagonalRatio_degenerate_triangular {n : ℕ} (i j k : Fin n) :
    pentagonalRatio i j k k k = triangularRatio i j k := pentagonalRatio_deg i j k

/-- Specializing the first two indices of `triangularRatio` to be equal yields the
Alexandrov--Fenchel ratio `afRatio i j`. -/
theorem triangularRatio_degenerate_af {n : ℕ} (i j : Fin n) :
    triangularRatio i i j = afRatio i j := triangularRatio_self_left i j

/-- Decomposition of the standard pentagonal ratio `pentagonalRatio 0 1 2 3 4` on `Fin 5` into
three triangular ratios minus a fourth triangular ratio. -/
theorem pentagonalRatio_triangular_decomp :
    pentagonalRatio (0 : Fin 5) 1 2 3 4 = triangularRatio 0 1 3 + triangularRatio 0 2 4 +
      triangularRatio 3 4 1 - triangularRatio 2 3 1 :=
  pentagonalRatio_eq_four_triangular 0 1 2 3 4

/-- Non-uniqueness of the four-term triangular decomposition of `pentagonalRatio 0 1 2 3 4`:
swapping roles of `0` and `1` produces a distinct subtracted triangular ratio. -/
theorem pentagonalRatio_triangular_decomp_alt :
    pentagonalRatio (0 : Fin 5) 1 2 3 4 = triangularRatio 1 0 3 + triangularRatio 1 2 4 +
      triangularRatio 3 4 0 - triangularRatio 2 3 0 ∧
      triangularRatio (2 : Fin 5) 3 1 ≠ triangularRatio 2 3 0 := by
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [← pentagonalRatio_eq_four_triangular 1 0 2 3 4]; ext e
    have h01 : basisVec (0 : Fin 5) 1 e = basisVec 1 0 e := congrFun (basisVec_symm 0 1) e
    rw [pentagonalRatio_def, pentagonalRatio_def]; simp only [Pi.add_apply, Pi.sub_apply]; linarith
  · have h0 := congrFun heq (UpperIndex.ofPair 0 0)
    rw [triangularRatio_def, triangularRatio_def] at h0
    simp only [Pi.add_apply, Pi.sub_apply, basisVec_apply, UpperIndex.ofPair_def] at h0
    norm_num at h0

/-! ### Pentagonal Inequality and Optimality of `4` -/

private lemma pentagonalFactorB_transpose_mulVec (b14 b24 b34 b15 b25 b35 u v : ℝ) :
    let w := (pentagonalFactorB b14 b24 b34 b15 b25 b35)ᵀ *ᵥ ![0, 0, 0, u, v]
    w 0 + w 1 + w 2 = (b14 + b24 + b34) * u + (b15 + b25 + b35) * v := by
  simp only [mulVec, dotProduct, Fin.sum_univ_five, transpose_apply, pentagonalFactorB_def,
    of_apply, cons_val_zero, cons_val_one, Matrix.cons_val]; ring
private lemma quad_congr_mulVec (B C : Matrix (Fin 5) (Fin 5) ℝ) (v : Fin 5 → ℝ) :
    dotProduct v ((B * C * Bᵀ) *ᵥ v) = dotProduct (Bᵀ *ᵥ v) (C *ᵥ (Bᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
private lemma pentX_mul_pentZ_eq_zero_of_eq_zero {a1 a2 a3 b1 b2 b3 : ℝ}
    (hzero : a1 = 0 ∨ a2 = 0 ∨ a3 = 0) (hX : 0 ≤ pentX a1 a2 a3) :
    pentX a1 a2 a3 * pentZ a1 a2 a3 b1 b2 b3 = 0 := by
  have h0 : ∀ u v c1 c2 c3 : ℝ, 0 ≤ pentX 0 u v → pentX 0 u v * pentZ 0 u v c1 c2 c3 = 0 := by
    intro u v c1 c2 c3 hX0'; have hX0 : pentX 0 u v = -(u - v) ^ 2 := by dsimp only [pentX]; ring
    rw [hX0, show u = v by nlinarith [sq_nonneg (u - v)]]; norm_num
  rcases hzero with rfl | rfl | rfl
  · exact h0 a2 a3 b1 b2 b3 hX
  · rw [← pentX_swap12 a1 0 a3, ← pentZ_swap12 a1 0 a3 b1 b2 b3]
    exact h0 a1 a3 b2 b1 b3 (by rwa [pentX_swap12 a1 0 a3])
  · rw [← pentX_cyc a1 a2 0, ← pentZ_cyc a1 a2 0 b1 b2 b3]
    exact h0 a1 a2 b3 b1 b2 (by rwa [pentX_cyc a1 a2 0])

private lemma pentagonal_inequality_of_factors {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : IsLorentzian A) (b14 b24 b34 b15 b25 b35 c44 c45 c55 : ℝ)
    (hABC : A = pentagonalFactorB b14 b24 b34 b15 b25 b35 * pentagonalFactorC c44 c45 c55 *
      (pentagonalFactorB b14 b24 b34 b15 b25 b35)ᵀ) :
    A 3 3 * A 3 4 * A 4 4 ≤ 4 * A 0 3 * A 1 3 * A 2 3 * A 0 4 * A 1 4 * A 2 4 := by
  obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hA.isSymm hA.nonneg).mp hA
  let B := pentagonalFactorB b14 b24 b34 b15 b25 b35; let C := pentagonalFactorC c44 c45 c55
  let BinvT : Matrix (Fin 5) (Fin 5) ℝ :=
    (pentagonalFactorB (-b14) (-b24) (-b34) (-b15) (-b25) (-b35))ᵀ
  have hBT_inv : Bᵀ * BinvT = 1 := by
    rw [← Matrix.ext_iff]; refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
      refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_five, B, BinvT,
        pentagonalFactorB_def, of_apply, cons_val_zero, cons_val_one, Matrix.cons_val] <;> norm_num
  let g : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := f.comp BinvT.mulVecLin
  have hg_nonpos : ∀ y : Fin 5 → ℝ, g y = 0 → dotProduct y (C *ᵥ y) ≤ 0 := fun y hgy ↦ by
    rw [← show dotProduct (BinvT *ᵥ y) (A *ᵥ (BinvT *ᵥ y)) = dotProduct y (C *ᵥ y) by
      rw [hABC, quad_congr_mulVec, mulVec_mulVec, hBT_inv, one_mulVec]]
    exact hf (BinvT *ᵥ y) hgy
  have hM₂_nsd : (-(symMat2 c44 c45 c55)).PosSemidef := by
    refine negSemidef_symMat2_of_quad_nonpos fun w0 w1 ↦ ?_
    let v₀ : Fin 5 → ℝ := ![1, 1, 1, 0, 0]; let w₅ : Fin 5 → ℝ := ![0, 0, 0, w0, w1]
    have hqc : ∀ a b : ℝ, dotProduct (a • v₀ + b • w₅) (C *ᵥ (a • v₀ + b • w₅)) =
        6 * a ^ 2 + b ^ 2 * (c44 * w0 ^ 2 + 2 * c45 * w0 * w1 + c55 * w1 ^ 2) := fun a b ↦ by
      rw [pentagonalFactorC_quad_form]; simp only [v₀, w₅, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val_zero, cons_val_one, Matrix.cons_val]; ring
    have hgv₀ : g v₀ ≠ 0 := fun h0 ↦ by
      have hq := hg_nonpos ((1 : ℝ) • v₀ + (0 : ℝ) • w₅)
        (by rw [map_add, map_smul, map_smul, h0]; norm_num)
      rw [hqc] at hq; linarith only [hq]
    have hq := hg_nonpos ((-g w₅) • v₀ + (g v₀) • w₅)
      (by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
    rw [hqc] at hq; exact nonpos_of_mul_nonpos_right
      (by linarith only [hq, mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg (-g w₅))])
      (sq_pos_of_ne_zero hgv₀)
  obtain ⟨hc44, hc55, hdet_c⟩ := negSemidef_two_entries hM₂_nsd
  simp only [symMat2, of_apply, cons_val_zero, cons_val_one] at hc44 hc55 hdet_c
  have hij : ∀ a b : Fin 5,
      A a b = pentagonalCongrMat b14 b24 b34 b15 b25 b35 c44 c45 c55 a b := fun a b ↦ by
    rw [hABC, pentagonalFactor_mul_apply]
  have h03 := hij 0 3; have h13 := hij 1 3; have h23 := hij 2 3
  have h04 := hij 0 4; have h14 := hij 1 4; have h24 := hij 2 4
  have h33 := hij 3 3; have h34 := hij 3 4; have h44 := hij 4 4
  simp only [pentagonalCongrMat, of_apply, cons_val_zero, cons_val_one, Matrix.cons_val]
    at h03 h13 h23 h04 h14 h24 h33 h34 h44
  set X₀ := A 3 3 - c44; set Y₀ := A 3 4 - c45; set Z₀ := A 4 4 - c55
  have hX₀_b : X₀ = 2 * b14 * b24 + 2 * b14 * b34 + 2 * b24 * b34 := by dsimp only [X₀]; linarith
  have hY₀_b : Y₀ = b14 * b25 + b14 * b35 + b24 * b15 + b24 * b35 + b34 * b15 + b34 * b25 := by
    dsimp only [Y₀]; linarith
  have hZ₀_b : Z₀ = 2 * b15 * b25 + 2 * b15 * b35 + 2 * b25 * b35 := by dsimp only [Z₀]; linarith
  have hX₀_eq : 2 * X₀ = pentX (A 0 3) (A 1 3) (A 2 3) := by
    rw [hX₀_b, h03, h13, h23]; dsimp only [pentX]; ring
  have hZ₀_eq : 2 * Z₀ = pentX (A 0 4) (A 1 4) (A 2 4) := by
    rw [hZ₀_b, h04, h14, h24]; dsimp only [pentX]; ring
  have hY₀_eq : 2 * Y₀ = pentZ (A 0 3) (A 1 3) (A 2 3) (A 0 4) (A 1 4) (A 2 4) := by
    rw [hY₀_b, h03, h13, h23, h04, h14, h24]; dsimp only [pentZ]; ring
  have hX₀_nn : 0 ≤ X₀ := by dsimp only [X₀]; linarith only [hc44, hA.nonneg 3 3]
  have hZ₀_nn : 0 ≤ Z₀ := by dsimp only [Z₀]; linarith only [hc55, hA.nonneg 4 4]
  have hquad_step : ∀ (t x y z : ℝ), (∀ w : Fin 5 → ℝ, w 0 + w 1 + w 2 = 0 →
      dotProduct w (pentagonalFactorC (t * c44) (t * c45) (t * c55) *ᵥ w) ≤ 0) →
      X₀ + t * c44 = x → Y₀ + t * c45 = y → Z₀ + t * c55 = z → 0 ≤ x → x * z ≤ y ^ 2 := by
    intro t x y z hCt hx hy hz hx_nn
    have hAt_quad : ∀ u v : ℝ, dotProduct (Bᵀ *ᵥ ![0, 0, 0, u, v])
        (pentagonalFactorC (t * c44) (t * c45) (t * c55) *ᵥ (Bᵀ *ᵥ ![0, 0, 0, u, v])) =
        x * u ^ 2 + 2 * y * u * v + z * v ^ 2 := fun u v ↦ by
      rw [← quad_congr_mulVec, pentagonalFactor_mul_apply]
      simp only [dotProduct, mulVec, Fin.sum_univ_five, pentagonalCongrMat, of_apply,
        cons_val_zero, cons_val_one, Matrix.cons_val]
      rw [← hX₀_b, ← hY₀_b, ← hZ₀_b, hx, hy, hz]; ring
    let l1 := b14 + b24 + b34; let l2 := b15 + b25 + b35
    have hL : ∀ u v : ℝ, (Bᵀ *ᵥ ![0, 0, 0, u, v]) 0 + (Bᵀ *ᵥ ![0, 0, 0, u, v]) 1 +
        (Bᵀ *ᵥ ![0, 0, 0, u, v]) 2 = l1 * u + l2 * v :=
      fun u v ↦ pentagonalFactorB_transpose_mulVec b14 b24 b34 b15 b25 b35 u v
    by_cases hl1 : l1 = 0
    · have hq := hCt (Bᵀ *ᵥ ![0, 0, 0, 1, 0]) (by rw [hL, hl1]; ring)
      rw [hAt_quad 1 0] at hq; rw [show x = 0 by linarith only [hq, hx_nn], zero_mul]
      exact sq_nonneg y
    · have hq := hCt (Bᵀ *ᵥ ![0, 0, 0, l2, -l1]) (by rw [hL]; ring); rw [hAt_quad] at hq
      have hmul := mul_nonpos_of_nonneg_of_nonpos hx_nn hq
      rw [show x * (x * l2 ^ 2 + 2 * y * l2 * (-l1) + z * (-l1) ^ 2) =
          (x * l2 - y * l1) ^ 2 + (x * z - y ^ 2) * l1 ^ 2 by ring] at hmul
      linarith only [nonpos_of_mul_nonpos_left (show (x * z - y ^ 2) * l1 ^ 2 ≤ 0 by
        linarith only [hmul, sq_nonneg (x * l2 - y * l1)]) (sq_pos_of_ne_zero hl1)]
  have hCt_nonpos : ∀ t : ℝ, 0 ≤ t → ∀ w : Fin 5 → ℝ, w 0 + w 1 + w 2 = 0 →
      dotProduct w (pentagonalFactorC (t * c44) (t * c45) (t * c55) *ᵥ w) ≤ 0 :=
    fun t ht w hw ↦ by
      rw [pentagonalFactorC_quad_form, hw]; have hnsd := negSemidef_quad_two hM₂_nsd (w 3) (w 4)
      simp only [symMat2, of_apply, cons_val_zero, cons_val_one] at hnsd
      linarith only [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2),
        mul_nonpos_of_nonneg_of_nonpos ht hnsd]
  by_cases hY₀_neg : Y₀ < 0
  · have hc45_pos : 0 < c45 := by dsimp only [Y₀] at hY₀_neg; linarith only [hY₀_neg, hA.nonneg 3 4]
    let t₁ := -Y₀ / c45; have ht₁_pos : 0 < t₁ := div_pos (neg_pos.mpr hY₀_neg) hc45_pos
    have ht₁_le_one : t₁ ≤ 1 := by
      rw [div_le_one hc45_pos]; dsimp only [Y₀]; linarith only [hA.nonneg 3 4]
    have hY_zero : Y₀ + t₁ * c45 = 0 := by dsimp only [t₁]; field_simp [ne_of_gt hc45_pos]; ring
    have hconv_id : ∀ U cU Aii : ℝ, Aii - cU = U → U + t₁ * cU = (1 - t₁) * U + t₁ * Aii :=
      fun U cU Aii h ↦ by rw [← h]; ring
    have hXt_nn : 0 ≤ X₀ + t₁ * c44 := by
      rw [hconv_id X₀ c44 (A 3 3) rfl]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁_le_one) hX₀_nn)
        (mul_nonneg (le_of_lt ht₁_pos) (hA.nonneg 3 3))
    have hZt_nn : 0 ≤ Z₀ + t₁ * c55 := by
      rw [hconv_id Z₀ c55 (A 4 4) rfl]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁_le_one) hZ₀_nn)
        (mul_nonneg (le_of_lt ht₁_pos) (hA.nonneg 4 4))
    have hdet_t₁ := hquad_step t₁ (X₀ + t₁ * c44) (Y₀ + t₁ * c45) (Z₀ + t₁ * c55)
      (hCt_nonpos t₁ (le_of_lt ht₁_pos)) rfl rfl rfl hXt_nn
    rw [hY_zero] at hdet_t₁; have ht₁_eq_one : t₁ = 1 := by
      by_contra hne1; have hlt1 : t₁ < 1 := lt_of_le_of_ne ht₁_le_one hne1
      have hcz : ∀ U cU Aii : ℝ, Aii - cU = U → 0 ≤ U → 0 ≤ Aii →
          U + t₁ * cU = 0 → cU = 0 := fun U cU Aii h hU hAii hs ↦ by
        rw [hconv_id U cU Aii h] at hs
        have h1 : 0 ≤ (1 - t₁) * U := mul_nonneg (le_of_lt (sub_pos.mpr hlt1)) hU
        have h2 : 0 ≤ t₁ * Aii := mul_nonneg (le_of_lt ht₁_pos) hAii
        have hU0 := (mul_eq_zero.mp (show (1 - t₁) * U = 0 by linarith only [hs, h1, h2])
          ).resolve_left (ne_of_gt (sub_pos.mpr hlt1))
        have hA0 := (mul_eq_zero.mp (show t₁ * Aii = 0 by linarith only [hs, h1, h2])
          ).resolve_left (ne_of_gt ht₁_pos)
        linarith only [h, hU0, hA0]
      by_cases hX0 : X₀ + t₁ * c44 = 0
      · rw [hcz X₀ c44 (A 3 3) rfl hX₀_nn (hA.nonneg 3 3) hX0, zero_mul] at hdet_c
        linarith only [hdet_c, sq_pos_of_ne_zero (ne_of_gt hc45_pos)]
      · have hZ0 : Z₀ + t₁ * c55 = 0 := by
          by_contra hZ_ne; linarith only [hdet_t₁, mul_pos (lt_of_le_of_ne hXt_nn (Ne.symm hX0))
            (lt_of_le_of_ne hZt_nn (Ne.symm hZ_ne))]
        rw [hcz Z₀ c55 (A 4 4) rfl hZ₀_nn (hA.nonneg 4 4) hZ0, mul_zero] at hdet_c
        linarith only [hdet_c, sq_pos_of_ne_zero (ne_of_gt hc45_pos)]
    rw [show A 3 4 = Y₀ + t₁ * c45 by rw [ht₁_eq_one]; dsimp only [Y₀]; ring,
      hY_zero, mul_zero, zero_mul]
    have := hA.nonneg 0 3; have := hA.nonneg 1 3; have := hA.nonneg 2 3
    have := hA.nonneg 0 4; have := hA.nonneg 1 4; have := hA.nonneg 2 4; positivity
  · push Not at hY₀_neg; have hprod_le : A 3 3 * A 3 4 * A 4 4 ≤ X₀ * Y₀ * Z₀ := by
      have h := two_by_two_lorentzian_add_negSemidef_prod_le
        (isLorentzian_symMat2 hX₀_nn hY₀_neg hZ₀_nn
          (hquad_step 0 X₀ Y₀ Z₀ (hCt_nonpos 0 le_rfl) (by ring) (by ring) (by ring) hX₀_nn))
        hM₂_nsd (fun i j ↦ by
          rw [show symMat2 X₀ Y₀ Z₀ + symMat2 c44 c45 c55 = symMat2 (A 3 3) (A 3 4) (A 4 4) by
            ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.add_apply, symMat2, X₀, Y₀, Z₀]]
          fin_cases i <;> fin_cases j <;>
            simp [symMat2, hA.nonneg 3 3, hA.nonneg 3 4, hA.nonneg 4 4])
      simp only [symMat2, of_apply, cons_val_zero, cons_val_one] at h
      rwa [show X₀ + c44 = A 3 3 by dsimp only [X₀]; ring,
        show Y₀ + c45 = A 3 4 by dsimp only [Y₀]; ring,
        show Z₀ + c55 = A 4 4 by dsimp only [Z₀]; ring] at h
    have hx1_nn := hA.nonneg 0 3; have hx2_nn := hA.nonneg 1 3; have hx3_nn := hA.nonneg 2 3
    have hy1_nn := hA.nonneg 0 4; have hy2_nn := hA.nonneg 1 4; have hy3_nn := hA.nonneg 2 4
    by_cases hall_pos : 0 < A 0 3 ∧ 0 < A 1 3 ∧ 0 < A 2 3 ∧ 0 < A 0 4 ∧ 0 < A 1 4 ∧ 0 < A 2 4
    · obtain ⟨hx1, hx2, hx3, hy1, hy2, hy3⟩ := hall_pos
      have hhard := pentagonal_hard_inequality hx1 hx2 hx3 hy1 hy2 hy3
        (by change 0 ≤ pentX (A 0 3) (A 1 3) (A 2 3); linarith only [hX₀_eq, hX₀_nn])
        (by change 0 ≤ pentX (A 0 4) (A 1 4) (A 2 4); linarith only [hZ₀_eq, hZ₀_nn])
        (by change 0 ≤ pentZ (A 0 3) (A 1 3) (A 2 3) (A 0 4) (A 1 4) (A 2 4)
            linarith only [hY₀_eq, hY₀_neg])
      change pentX (A 0 3) (A 1 3) (A 2 3) * pentX (A 0 4) (A 1 4) (A 2 4) *
        pentZ (A 0 3) (A 1 3) (A 2 3) (A 0 4) (A 1 4) (A 2 4) <
        32 * A 0 3 * A 1 3 * A 2 3 * A 0 4 * A 1 4 * A 2 4 at hhard
      rw [← hX₀_eq, ← hZ₀_eq, ← hY₀_eq] at hhard; linarith only [hprod_le, hhard]
    · have hXYZ_zero : X₀ * Y₀ * Z₀ = 0 := by
        by_cases hx_zero : A 0 3 = 0 ∨ A 1 3 = 0 ∨ A 2 3 = 0
        · have h1 := pentX_mul_pentZ_eq_zero_of_eq_zero (b1 := A 0 4) (b2 := A 1 4) (b3 := A 2 4)
            hx_zero (by linarith only [hX₀_eq, hX₀_nn])
          rw [← hX₀_eq, ← hY₀_eq] at h1; rw [show X₀ * Y₀ = 0 by linarith only [h1], zero_mul]
        · push Not at hx_zero; have hy_zero : A 0 4 = 0 ∨ A 1 4 = 0 ∨ A 2 4 = 0 := by
            by_contra hy_ne; push Not at hy_ne
            exact hall_pos ⟨lt_of_le_of_ne hx1_nn (Ne.symm hx_zero.1), lt_of_le_of_ne hx2_nn
              (Ne.symm hx_zero.2.1), lt_of_le_of_ne hx3_nn (Ne.symm hx_zero.2.2), lt_of_le_of_ne
              hy1_nn (Ne.symm hy_ne.1), lt_of_le_of_ne hy2_nn (Ne.symm hy_ne.2.1),
              lt_of_le_of_ne hy3_nn (Ne.symm hy_ne.2.2)⟩
          have h1 := pentX_mul_pentZ_eq_zero_of_eq_zero (b1 := A 0 3) (b2 := A 1 3) (b3 := A 2 3)
            hy_zero (by linarith only [hZ₀_eq, hZ₀_nn])
          rw [pentZ_symm, ← hZ₀_eq, ← hY₀_eq] at h1
          rw [show X₀ * Y₀ * Z₀ = X₀ * (Z₀ * Y₀) by ring,
            show Z₀ * Y₀ = 0 by linarith only [h1], mul_zero]
      rw [hXYZ_zero] at hprod_le; linarith only [hprod_le,
        show (0 : ℝ) ≤ 4 * A 0 3 * A 1 3 * A 2 3 * A 0 4 * A 1 4 * A 2 4 by positivity]

private lemma pentagonal_inequality_five {P : Matrix (Fin 5) (Fin 5) ℝ}
    (hP : P ∈ lorentzianSet 5) :
    P 0 1 * P 0 2 * P 1 2 * P 3 3 * P 3 4 * P 4 4 ≤
      4 * P 0 3 * P 1 3 * P 2 3 * P 0 4 * P 1 4 * P 2 4 := by
  let P₁ : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun a b ↦ if a = b ∧ a ∈ ({0, 1, 2} : Finset (Fin 5)) then 0 else P a b
  have hP₁ : IsLorentzian P₁ := hP.zeroDiagOn {0, 1, 2}
  have e_eq : ∀ a b : Fin 5, ¬(a = b ∧ a ∈ ({0, 1, 2} : Finset (Fin 5))) → P₁ a b = P a b :=
    fun a b h ↦ by simp only [P₁, of_apply, h, ↓reduceIte]
  rw [← e_eq 0 1 (by decide), ← e_eq 0 2 (by decide), ← e_eq 1 2 (by decide),
    ← e_eq 3 3 (by decide), ← e_eq 3 4 (by decide), ← e_eq 4 4 (by decide),
    ← e_eq 0 3 (by decide), ← e_eq 1 3 (by decide), ← e_eq 2 3 (by decide),
    ← e_eq 0 4 (by decide), ← e_eq 1 4 (by decide), ← e_eq 2 4 (by decide)]
  have := hP₁.nonneg 0 1; have := hP₁.nonneg 0 2; have := hP₁.nonneg 1 2
  have := hP₁.nonneg 0 3; have := hP₁.nonneg 1 3; have := hP₁.nonneg 2 3
  have := hP₁.nonneg 0 4; have := hP₁.nonneg 1 4; have := hP₁.nonneg 2 4
  by_cases htop : P₁ 0 1 = 0 ∨ P₁ 0 2 = 0 ∨ P₁ 1 2 = 0
  · rcases htop with h0 | h0 | h0 <;> simp only [h0, zero_mul, mul_zero] <;> positivity
  · push Not at htop; obtain ⟨h01_ne, h02_ne, h12_ne⟩ := htop; let c : Fin 5 → ℝ :=
      ![Real.sqrt (P₁ 1 2 / (P₁ 0 1 * P₁ 0 2)), Real.sqrt (P₁ 0 2 / (P₁ 0 1 * P₁ 1 2)),
        Real.sqrt (P₁ 0 1 / (P₁ 0 2 * P₁ 1 2)), 1, 1]
    let A := Matrix.diagonal c * P₁ * Matrix.diagonal c
    have hA : IsLorentzian A := hP₁.diagScaling (by
      refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
        simp only [c, cons_val_zero, cons_val_one, Matrix.cons_val] <;> positivity)
    have hA_ab : ∀ a b : Fin 5, A a b = c a * c b * P₁ a b := fun a b ↦ by
      simp only [A, diagonal_mul, mul_diagonal]; ring
    have hA_top : ∀ a b : Fin 5, (c a * c b * P₁ a b) ^ 2 = 1 → A a b = 1 := fun a b hsq ↦ by
      rw [hA_ab]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [hA.nonneg a b, hA_ab a b])
    have hc0 : c 0 = Real.sqrt (P₁ 1 2 / (P₁ 0 1 * P₁ 0 2)) := rfl
    have hc1 : c 1 = Real.sqrt (P₁ 0 2 / (P₁ 0 1 * P₁ 1 2)) := rfl
    have hc2 : c 2 = Real.sqrt (P₁ 0 1 / (P₁ 0 2 * P₁ 1 2)) := rfl
    have hc3 : c 3 = 1 := rfl; have hc4 : c 4 = 1 := rfl
    have htop1 : A 0 1 = 1 ∧ A 0 2 = 1 ∧ A 1 2 = 1 := by
      refine ⟨hA_top 0 1 ?_, hA_top 0 2 ?_, hA_top 1 2 ?_⟩ <;>
        (simp only [hc0, hc1, hc2]; rw [mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)];
          field_simp [h01_ne, h02_ne, h12_ne])
    obtain ⟨⟨⟨b14, b24, b34⟩, ⟨b15, b25, b35⟩, ⟨c44, c45, c55⟩⟩, hABC, _⟩ :=
      existsUnique_pentagonal_factors hA.isSymm
        (by simp [A, P₁]) htop1.1 htop1.2.1 (by simp [A, P₁]) htop1.2.2 (by simp [A, P₁])
    have hnorm := pentagonal_inequality_of_factors hA b14 b24 b34 b15 b25 b35 c44 c45 c55 hABC
    have hc_prod : (c 0 * c 1 * c 2) ^ 2 * (P₁ 0 1 * P₁ 0 2 * P₁ 1 2) = 1 := by
      simp only [hc0, hc1, hc2]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; field_simp [h01_ne, h02_ne, h12_ne]
    rw [show A 3 3 * A 3 4 * A 4 4 = P₁ 3 3 * P₁ 3 4 * P₁ 4 4 by simp only [hA_ab, hc3, hc4]; ring,
      show 4 * A 0 3 * A 1 3 * A 2 3 * A 0 4 * A 1 4 * A 2 4 =
        4 * ((c 0 * c 1 * c 2) ^ 2 * (P₁ 0 3 * P₁ 1 3 * P₁ 2 3 * P₁ 0 4 * P₁ 1 4 * P₁ 2 4)) by
        simp only [hA_ab, hc3, hc4]; ring] at hnorm
    have hmul_le :=
      mul_le_mul_of_nonneg_left hnorm (show 0 ≤ P₁ 0 1 * P₁ 0 2 * P₁ 1 2 by positivity)
    linarith only [hmul_le,
      show (P₁ 0 1 * P₁ 0 2 * P₁ 1 2) * (4 * ((c 0 * c 1 * c 2) ^ 2 *
          (P₁ 0 3 * P₁ 1 3 * P₁ 2 3 * P₁ 0 4 * P₁ 1 4 * P₁ 2 4))) =
        4 * P₁ 0 3 * P₁ 1 3 * P₁ 2 3 * P₁ 0 4 * P₁ 1 4 * P₁ 2 4 by
        linear_combination 4 * (P₁ 0 3 * P₁ 1 3 * P₁ 2 3 * P₁ 0 4 * P₁ 1 4 * P₁ 2 4) * hc_prod]

/-- For every Lorentzian matrix `p ∈ 𝕃_n` and all indices `i, j, k, l, m : Fin n`,
`p i j * p i k * p j k * p l l * p l m * p m m ≤ 4 * p i l * p j l * p k l * p i m * p j m * p k m`.
-/
theorem pentagonal_inequality {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ lorentzianSet n)
    (i j k l m : Fin n) :
    p i j * p i k * p j k * p l l * p l m * p m m ≤
      4 * p i l * p j l * p k l * p i m * p j m * p k m := by
  let e : Fin 5 → Fin n := ![i, j, k, l, m]
  simpa [e] using pentagonal_inequality_five (hp.submatrix e)

private lemma ratioMonomial_basisVec {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : p.IsSymm) (a b : Fin n) : ratioMonomial p (basisVec a b) = p a b := by
  rw [ratioMonomial_def, Finset.prod_eq_single (UpperIndex.ofPair a b)]
  · simp only [basisVec_apply, ↓reduceIte, Real.rpow_one]; by_cases hab : a ≤ b
    · rw [UpperIndex.ofPair_of_le hab]
    · rw [UpperIndex.ofPair_of_gt (lt_of_not_ge hab), hSymm.apply b a]
  · intro e _ hne; simp only [basisVec_apply, hne, ↓reduceIte, Real.rpow_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
private lemma ratioMonomial_sub {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ a b, 0 < p a b) (α β : UpperIndex n → ℝ) :
    ratioMonomial p (α - β) = ratioMonomial p α / ratioMonomial p β :=
  eq_div_of_mul_eq (ne_of_gt (ratioMonomial_pos hp β))
    (by have h := (ratioMonomial_add hp (α - β) β).symm; rwa [sub_add_cancel] at h)
private lemma ratioMonomial_pentagonalRatio {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : p.IsSymm) (hp : ∀ a b, 0 < p a b) (i j k l m : Fin n) :
    ratioMonomial p (pentagonalRatio i j k l m) = (p i j * p i k * p j k * p l l *
      p l m * p m m) / (p i l * p j l * p k l * p i m * p j m * p k m) := by
  rw [pentagonalRatio_def]
  simp only [ratioMonomial_sub hp, ratioMonomial_add hp, ratioMonomial_basisVec hSymm]; ring

/-- Multiplicative factorization of a pentagonal ratio monomial into three triangular ratio
monomials times the reciprocal of a fourth triangular ratio monomial. -/
theorem ratioMonomial_pentagonalRatio_eq_mul_triangular {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ a b, 0 < p a b) (i j k l m : Fin n) :
    ratioMonomial p (pentagonalRatio i j k l m) =
      ratioMonomial p (triangularRatio i j l) * ratioMonomial p (triangularRatio i k m) *
        ratioMonomial p (triangularRatio l m j) * (ratioMonomial p (triangularRatio k l j))⁻¹ := by
  rw [pentagonalRatio_eq_four_triangular i j k l m,
    ratioMonomial_sub hp, ratioMonomial_add hp, ratioMonomial_add hp, div_eq_mul_inv]

/-- For `i ≠ k` and `j ≠ k`, the negated triangular ratio `-triangularRatio i j k` is unbounded on
`𝕃_n^+`. -/
theorem neg_triangularRatio_notMem_boundedRatios {n : ℕ} {i j k : Fin n}
    (hik : i ≠ k) (hjk : j ≠ k) :
    -triangularRatio i j k ∉ boundedRatios (posLorentzianSet n) := by
  rintro ⟨C, hC, hbdd⟩; let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ_lor : IsLorentzian J := by
    rw [isLorentzian_iff_exists_linearMap_nonpos (M := J) (by ext a b; rfl) (fun _ _ ↦ zero_le_one)]
    refine ⟨{ toFun := fun x ↦ ∑ a : Fin n, x a
              map_add' := fun _ _ ↦ Finset.sum_add_distrib
              map_smul' := fun c x ↦ by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] },
      fun x hfx ↦ ?_⟩
    have hquad : dotProduct x (J *ᵥ x) = (∑ a : Fin n, x a) ^ 2 := by
      simp only [dotProduct, mulVec, J, of_apply, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hquad, show ∑ a : Fin n, x a = 0 from hfx]; norm_num
  let M : ℝ := C + 1; let ε : ℝ := M⁻¹; have hM_gt1 : 1 < M := by dsimp only [M]; linarith
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
  have hε_lt1 : ε < 1 := inv_lt_one_of_one_lt₀ hM_gt1
  let d : Fin n → ℝ := fun a ↦ if a = k then 1 - ε else 0
  let P : Matrix (Fin n) (Fin n) ℝ := J - Matrix.diagonal d
  have hP_pos : ∀ a b : Fin n, 0 < P a b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; by_cases hak : a = k
      · subst hak; simp only [P, J, d, Matrix.sub_apply, of_apply, diagonal_apply_eq, ↓reduceIte]
        linarith
      · simp only [P, J, d, Matrix.sub_apply, of_apply, diagonal_apply_eq, hak, ↓reduceIte]
        norm_num
    · simp only [P, J, Matrix.sub_apply, of_apply, diagonal_apply_ne _ hab]; norm_num
  have hP_lor : IsLorentzian P := hJ_lor.sub_diagonal_nonneg d
    (fun a ↦ by dsimp only [d]; split_ifs <;> linarith) (fun a ↦ le_of_lt (hP_pos a a))
  have hval : ratioMonomial P (-triangularRatio i j k) = M := by
    rw [show -triangularRatio i j k = basisVec i k + basisVec j k - basisVec i j - basisVec k k by
      ext e; rw [Pi.neg_apply, triangularRatio_def]; simp only [Pi.add_apply, Pi.sub_apply]; ring]
    simp only [ratioMonomial_sub hP_pos, ratioMonomial_add hP_pos,
      ratioMonomial_basisVec hP_lor.isSymm]
    rw [show P i k = 1 by simp [P, J, diagonal_apply_ne _ hik],
      show P j k = 1 by simp [P, J, diagonal_apply_ne _ hjk],
      show P k k = ε by
        simp only [P, J, d, Matrix.sub_apply, of_apply, diagonal_apply_eq, ↓reduceIte]; ring,
      show P i j = 1 by
        by_cases hij : i = j
        · subst hij; simp [P, J, d, hik]
        · simp [P, J, diagonal_apply_ne _ hij],
      mul_one, div_one, one_div, inv_inv]
  have hle := hbdd P ⟨hP_lor, hP_pos⟩; rw [hval] at hle; dsimp only [M] at hle; linarith

private lemma ratioMonomial_pentagonalRatio_le_four {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ posLorentzianSet n) (i j k l m : Fin n) :
    ratioMonomial p (pentagonalRatio i j k l m) ≤ 4 := by
  rw [ratioMonomial_pentagonalRatio hp.1.isSymm hp.2]; have := hp.2 i l; have := hp.2 j l
  have := hp.2 k l; have := hp.2 i m; have := hp.2 j m; have := hp.2 k m
  rw [div_le_iff₀ (by positivity)]; linarith [pentagonal_inequality hp.1 i j k l m]

/-- Every pentagonal ratio `pentagonalRatio i j k l m` belongs to `BR(𝕃_n^+)`. -/
theorem pentagonalRatio_mem_boundedRatios {n : ℕ} (i j k l m : Fin n) :
    pentagonalRatio i j k l m ∈ boundedRatios (posLorentzianSet n) :=
  ⟨4, by norm_num, fun _ hp ↦ ratioMonomial_pentagonalRatio_le_four hp i j k l m⟩

/-- For all indices `i, j, k, l, m : Fin n`, the optimal bounding constant of
`pentagonalRatio i j k l m` on `𝕃_n^+` is at most `4`. -/
theorem optimalConst_pentagonalRatio_le_four {n : ℕ} (i j k l m : Fin n) :
    optimalConst (posLorentzianSet n) (pentagonalRatio i j k l m) ≤ 4 :=
  (optimalConst_le_iff (pentagonalRatio_mem_boundedRatios i j k l m) (by norm_num)).mpr
    fun _ hp ↦ ratioMonomial_pentagonalRatio_le_four hp i j k l m

/-- When the five indices `i, j, k, l, m : Fin n` are pairwise distinct, the optimal bounding
constant of `pentagonalRatio i j k l m` on `𝕃_n^+` equals `4`. -/
theorem optimalConst_pentagonalRatio_eq_four {n : ℕ} {i j k l m : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    optimalConst (posLorentzianSet n) (pentagonalRatio i j k l m) = 4 := by
  have hmem := pentagonalRatio_mem_boundedRatios i j k l m
  refine le_antisymm (optimalConst_pentagonalRatio_le_four i j k l m)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp pentagonalWitness_ratio_tendsto) ε hε
  let t := min (δ / 2) 1; have ht_pos : 0 < t := lt_min (half_pos hδ_pos) zero_lt_one
  have hclose := hδ ht_pos (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
  rw [Real.dist_eq, abs_sub_lt_iff] at hclose; obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
    IsLorentzian.exists_posLorentzian_tendsto (isLorentzian_pentagonalWitness (le_of_lt ht_pos))
  let f_seq : ℕ → ℝ := fun r ↦
    (seq r 0 1 * seq r 0 2 * seq r 1 2 * seq r 3 3 * seq r 3 4 * seq r 4 4) /
      (seq r 0 3 * seq r 0 4 * seq r 1 3 * seq r 1 4 * seq r 2 3 * seq r 2 4)
  have hf_lim : Tendsto f_seq atTop
      (nhds ((pentagonalWitness t 0 1 * pentagonalWitness t 0 2 * pentagonalWitness t 1 2 *
        pentagonalWitness t 3 3 * pentagonalWitness t 3 4 * pentagonalWitness t 4 4) /
        (pentagonalWitness t 0 3 * pentagonalWitness t 0 4 * pentagonalWitness t 1 3 *
          pentagonalWitness t 1 4 * pentagonalWitness t 2 3 * pentagonalWitness t 2 4))) := by
    refine Tendsto.div (((((hseq_lim 0 1).mul (hseq_lim 0 2)).mul (hseq_lim 1 2)).mul
        (hseq_lim 3 3)).mul (hseq_lim 3 4) |>.mul (hseq_lim 4 4))
      (((((hseq_lim 0 3).mul (hseq_lim 0 4)).mul (hseq_lim 1 3)).mul
        (hseq_lim 1 4)).mul (hseq_lim 2 3) |>.mul (hseq_lim 2 4)) ?_
    rw [pentagonalWitness_def]; change t * (2 + t) * 2 * 2 * (2 + t) * t ≠ 0; positivity
  let idx : Fin n → Fin 5 := fun a ↦ if a = i then 0 else if a = j then 1 else
    if a = k then 2 else if a = l then 3 else if a = m then 4 else 0
  have hidx : idx i = 0 ∧ idx j = 1 ∧ idx k = 2 ∧ idx l = 3 ∧ idx m = 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [idx, hij.symm, hik.symm, hil.symm, him.symm,
      hjk.symm, hjl.symm, hjm.symm, hkl.symm, hkm.symm, hlm.symm]
  have hle_seq : ∀ r : ℕ,
      f_seq r ≤ optimalConst (posLorentzianSet n) (pentagonalRatio i j k l m) := fun r ↦ by
    let Q := (seq r).submatrix idx idx; have hQ : Q ∈ posLorentzianSet n :=
      mem_posLorentzianSet.mpr ((mem_posLorentzianSet.mp (hseq_mem r)).submatrix idx)
    have hrat := ratioMonomial_le_optimalConst hmem hQ
    rw [ratioMonomial_pentagonalRatio hQ.1.isSymm hQ.2, show (Q i j * Q i k * Q j k * Q l l *
        Q l m * Q m m) / (Q i l * Q j l * Q k l * Q i m * Q j m * Q k m) = f_seq r by
        simp only [Q, f_seq, submatrix_apply, hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2.1,
          hidx.2.2.2.2]; ring] at hrat; exact hrat
  linarith [le_of_tendsto' hf_lim hle_seq]

/-! ### Pentagonal Inequality over Triangular Hyperfields -/

/-- For every `p ≥ 0`, every matrix `M ∈ Δ_n^+(𝕋_p)`, and all indices `i, j, k, l, m : Fin n`,
`(M i j * M i k * M j k * M l m * M l l * M m m) / (M i l * M i m * M j l * M j m * M k l * M k m)`
is at most `8^p`. -/
theorem triangular_p_pentagonal_inequality {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ posTriangularSet n p) (i j k l m : Fin n) :
    (M i j * M i k * M j k * M l m * M l l * M m m) /
      (M i l * M i m * M j l * M j m * M k l * M k m) ≤ (8 : ℝ) ^ p := by
  by_cases hp0 : p = 0
  · subst hp0; rw [mem_posTriangularSet_zero] at hM; obtain ⟨⟨hSymm, _, htri0⟩, hpos⟩ := hM
    have := hpos l l; have := hpos m m; have := hpos i k; have := hpos j k; have := hpos i l
    have := hpos i m; have := hpos j l; have := hpos j m; have := hpos k l; have := hpos k m
    rw [div_le_iff₀ (by positivity), Real.rpow_zero, one_mul]
    have hdiag_le : ∀ a b : Fin n, M a a * M b k ≤ M b a * M k a := fun a b ↦ by
      have h := (htri0 a a b k).1
      rwa [hSymm.apply b a, hSymm.apply k a, mul_comm (M k a), max_self] at h
    have h5 : M i j * M l m ≤ max (M i l * M j m) (M i m * M j l) := (htri0 i j l m).1
    rcases le_total (M i l * M j m) (M i m * M j l) with hle | hge
    · rw [max_eq_right hle] at h5; linarith [mul_le_mul h5 (mul_le_mul (hdiag_le l i)
        (hdiag_le m j) (by positivity) (by positivity)) (by positivity) (by positivity)]
    · rw [max_eq_left hge] at h5; linarith [mul_le_mul h5 (mul_le_mul (hdiag_le l j)
        (hdiag_le m i) (by positivity) (by positivity)) (by positivity) (by positivity)]
  · rw [mem_posTriangularSet_of_ne hp0] at hM; obtain ⟨⟨hSymm, _, htrip⟩, hpos⟩ := hM
    set r := p⁻¹; have hij := hpos i j; have hik := hpos i k; have hjk := hpos j k
    have hlm := hpos l m; have hll := hpos l l; have hmm := hpos m m; have hil := hpos i l
    have him := hpos i m; have hjl := hpos j l; have hjm := hpos j m; have hkl := hpos k l
    have hkm := hpos k m
    have hden_pos : 0 < M i l * M i m * M j l * M j m * M k l * M k m := by positivity
    have hdiag_le : ∀ a b : Fin n, (M a a * M b k) ^ r ≤ 2 * (M b a * M k a) ^ r := fun a b ↦ by
      have h := htrip a a b k
      rwa [hSymm.apply b a, hSymm.apply k a, mul_comm (M k a), ← two_mul] at h
    have hprod : ∀ a b : Fin n, 0 < M a l → 0 < M b m → M a k * M b k = M i k * M j k →
        (M l l * M m m * M i k * M j k) ^ r ≤ 4 * (M a l * M k l * (M b m * M k m)) ^ r := by
      intro a b hal hbm habk; have hak := hpos a k; have hbk := hpos b k
      have hm := mul_le_mul (hdiag_le l a) (hdiag_le m b)
        (Real.rpow_nonneg (mul_nonneg (le_of_lt hmm) (le_of_lt hbk)) r) (by positivity)
      rw [← Real.mul_rpow (mul_nonneg (le_of_lt hll) (le_of_lt hak))
        (mul_nonneg (le_of_lt hmm) (le_of_lt hbk))] at hm
      conv_rhs at hm =>
        rw [show (2 : ℝ) * (M a l * M k l) ^ r * (2 * (M b m * M k m) ^ r) =
            4 * ((M a l * M k l) ^ r * (M b m * M k m) ^ r) by ring,
          ← Real.mul_rpow (mul_nonneg (le_of_lt hal) (le_of_lt hkl))
            (mul_nonneg (le_of_lt hbm) (le_of_lt hkm))]
      rwa [show M l l * M a k * (M m m * M b k) = M l l * M m m * M i k * M j k by
        linear_combination M l l * M m m * habk] at hm
    have htot_r : (M i j * M i k * M j k * M l m * M l l * M m m) ^ r ≤
        8 * (M i l * M i m * M j l * M j m * M k l * M k m) ^ r := by
      set B := M l l * M m m * M i k * M j k; have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
      have hmul := mul_le_mul_of_nonneg_left (htrip i j l m) (Real.rpow_nonneg hB_nn r)
      rw [← Real.mul_rpow hB_nn (by positivity), show B * (M i j * M l m) =
          M i j * M i k * M j k * M l m * M l l * M m m by dsimp only [B]; ring, mul_add] at hmul
      have hterm : ∀ a b c d : Fin n, 0 < M a l → 0 < M b m → 0 < M c m → 0 < M d l →
          M a k * M b k = M i k * M j k → M a l * M b m * M c m * M d l =
          M i l * M i m * M j l * M j m → B ^ r * (M c m * M d l) ^ r ≤
          4 * (M i l * M i m * M j l * M j m * M k l * M k m) ^ r := by
        intro a b c d hal hbm hcm hdl habk heq
        calc B ^ r * (M c m * M d l) ^ r
          ≤ (4 * (M a l * M k l * (M b m * M k m)) ^ r) * (M c m * M d l) ^ r :=
            mul_le_mul_of_nonneg_right (hprod a b hal hbm habk) (Real.rpow_nonneg (by positivity) r)
          _ = 4 * ((M a l * M k l * (M b m * M k m)) * (M c m * M d l)) ^ r := by
            rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
          _ = 4 * (M i l * M i m * M j l * M j m * M k l * M k m) ^ r := by
            congr 2; linear_combination M k l * M k m * heq
      have ht1 := hterm i j i j hil hjm him hjl rfl (by ring)
      have ht2 := hterm j i j i hjl him hjm hil (mul_comm _ _) (by ring)
      rw [mul_comm (M j m) (M i l)] at ht2; linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) r) htot_r hp
    rw [Real.rpow_inv_rpow (by positivity) hp0,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hden_pos) r),
      Real.rpow_inv_rpow (le_of_lt hden_pos) hp0] at hpow; rwa [div_le_iff₀ hden_pos]

/-- Explicit `5 × 5` positive symmetric matrix in `Δ_5^+(𝕋_p)` attaining equality `8^p` for the
pentagonal ratio. -/
noncomputable def triangularPentagonalWitness (p : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let r := (2 : ℝ) ^ (p / 2)
  Matrix.of ![![1, r, r, 1, 1], ![r, 1, r, 1, 1], ![r, r, 1, 1, 1],
              ![1, 1, 1, r, r], ![1, 1, 1, r, r]]

/-- For every `p ≥ 0`, `triangularPentagonalWitness p` belongs to `Δ_5^+(𝕋_p)` and achieves
equality `8^p` in the pentagonal ratio. -/
theorem triangular_p_pentagonal_equality {p : ℝ} (hp : 0 ≤ p) :
    triangularPentagonalWitness p ∈ posTriangularSet 5 p ∧
    (triangularPentagonalWitness p 0 1 * triangularPentagonalWitness p 0 2 *
      triangularPentagonalWitness p 1 2 * triangularPentagonalWitness p 3 4 *
      triangularPentagonalWitness p 3 3 * triangularPentagonalWitness p 4 4) /
      (triangularPentagonalWitness p 0 3 * triangularPentagonalWitness p 0 4 *
        triangularPentagonalWitness p 1 3 * triangularPentagonalWitness p 1 4 *
        triangularPentagonalWitness p 2 3 * triangularPentagonalWitness p 2 4) =
      (8 : ℝ) ^ p := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hp with rfl | hp_pos
    · rw [mem_posTriangularSet_zero]
      have h1 : ∀ a b : Fin 5, triangularPentagonalWitness 0 a b = 1 := by
        refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
          simp only [triangularPentagonalWitness, of_apply, cons_val_zero, cons_val_one,
            Matrix.cons_val, zero_div, Real.rpow_zero]
      refine ⟨⟨by ext i j; rw [transpose_apply, h1, h1], fun i j ↦ by rw [h1]; norm_num,
        fun i j k l ↦ by simp only [h1, mul_one, max_self, le_refl, and_self]⟩,
        fun i j ↦ by rw [h1]; norm_num⟩
    · have hp0 : p ≠ 0 := ne_of_gt hp_pos; rw [mem_posTriangularSet_of_ne hp0]
      set r := (2 : ℝ) ^ (p / 2); set s := (2 : ℝ) ^ (1 / 2 : ℝ)
      have hent : ∀ a b : Fin 5,
          triangularPentagonalWitness p a b = 1 ∨ triangularPentagonalWitness p a b = r := by
        refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
          simp only [triangularPentagonalWitness, of_apply, cons_val_zero, cons_val_one,
            Matrix.cons_val, r, true_or, or_true]
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
      have hpos : ∀ a b : Fin 5, 0 < triangularPentagonalWitness p a b := fun a b ↦ by
        rcases hent a b with h | h <;> rw [h]
        · norm_num
        · exact hr_pos
      have hnn : ∀ a b : Fin 5, 0 ≤ triangularPentagonalWitness p a b :=
        fun a b ↦ le_of_lt (hpos a b)
      have hr_rpow : r ^ p⁻¹ = s := by
        dsimp only [r, s]; rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp [hp0]
      have hs1 : 1 ≤ s := Real.one_le_rpow (by norm_num) (by norm_num)
      have hs2 : s * s = 2 := by dsimp only [s]; rw [← Real.rpow_add (by norm_num)]; norm_num
      have hbounds : ∀ a b : Fin 5,
          1 ≤ (triangularPentagonalWitness p a b) ^ p⁻¹ ∧
            (triangularPentagonalWitness p a b) ^ p⁻¹ ≤ s := fun a b ↦ by
        rcases hent a b with h | h
        · rw [h, Real.one_rpow]; exact ⟨le_rfl, hs1⟩
        · rw [h, hr_rpow]; exact ⟨hs1, le_rfl⟩
      have hsymm : (triangularPentagonalWitness p).IsSymm := by
        ext i j; revert i j
        refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> rfl
      refine ⟨⟨hsymm, hnn, fun i j k l ↦ ?_⟩, hpos⟩
      rw [Real.mul_rpow (hnn i j) (hnn k l), Real.mul_rpow (hnn i k) (hnn j l),
        Real.mul_rpow (hnn i l) (hnn j k)]
      have h1 := hbounds i j; have h2 := hbounds k l; have h3 := hbounds i k
      have h4 := hbounds j l; have h5 := hbounds i l; have h6 := hbounds j k
      calc (triangularPentagonalWitness p i j) ^ p⁻¹ * (triangularPentagonalWitness p k l) ^ p⁻¹
          ≤ s * s := mul_le_mul h1.2 h2.2 (by linarith [h2.1]) (by linarith)
        _ = 1 * 1 + 1 * 1 := by linarith [hs2]
        _ ≤ (triangularPentagonalWitness p i k) ^ p⁻¹ * (triangularPentagonalWitness p j l) ^ p⁻¹ +
            (triangularPentagonalWitness p i l) ^ p⁻¹ * (triangularPentagonalWitness p j k) ^ p⁻¹ :=
          add_le_add (mul_le_mul h3.1 h4.1 zero_le_one (by linarith [h3.1]))
            (mul_le_mul h5.1 h6.1 zero_le_one (by linarith [h5.1]))
  · change ((2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2) *
      (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2)) / (1 * 1 * 1 * 1 * 1 * 1) = (8 : ℝ) ^ p
    rw [mul_one, mul_one, mul_one, mul_one, mul_one, div_one]
    repeat rw [← Real.rpow_add (by norm_num)]
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1; ring

end Papers.arxiv_2510_25030
