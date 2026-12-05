module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Convex.Cone.Basic
public import Papers.arxiv_2501_13695.CompleteMonotoneExamples
public import Papers.arxiv_2501_13695.CompleteMonotonicity
public import Papers.arxiv_2501_13695.MatrixTraceAndDet

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Siegel–Wishart Sufficiency for Wallach Determinant Powers

Formalization of the lower-triangular Cholesky decomposition, the Siegel–Wishart Laplace
integral representation for `β > (n - 1) / 2`, and the sufficiency direction of the
Gindikin–Wallach complete monotonicity and strong superadditivity theorems in Section 4 of
Constantin P. Niculescu, *Old and New on Strongly Subadditive/Superadditive Functions*
(`arXiv:2501.13695`), under standard Lean axioms:

- `det_one_add_rpow_neg_isCompletelyMonotoneOnClosureCone`: for every `n : ℕ` and Wallach exponent
  `β`, `A ↦ (det (I + A)) ^ (-β)` is completely monotone on `closure (selfAdjointPosDefCone n)`.
- `det_one_add_rpow_neg_sub_one_isStronglySuperadditiveOn`: for every `n : ℕ` and Wallach exponent
  `β`, `A ↦ (det (I + A)) ^ (-β) - 1` is strongly superadditive on `posSemidefCone n`.
- `isCompletelyMonotoneOnCone_det_rpow_neg_of_one_add`: congruence transfer from shifted complete
  monotonicity on `closure (selfAdjointPosDefCone n)` to `A ↦ (det A) ^ (-β)` on the open cone.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13695

open Filter Set Topology MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.L2Operator NNReal ENNReal MeasureTheory

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev SymMat (n : ℕ) := selfAdjoint (Matrix (Fin n) (Fin n) ℝ)

/-! ### 1. Lower-Triangular Cholesky Decomposition -/

section Cholesky

private lemma exists_lowerTriangular_cholesky :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}, M.PosDef →
      ∃ L : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j : Fin n, i < j → L i j = 0) ∧ (∀ i : Fin n, 0 < L i i) ∧ Lᵀ * L = M := by
  intro n; induction n with
  | zero => intro M _; exact ⟨0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    intro M hM
    have hlast_pos : 0 < M (Fin.last n) (Fin.last n) := by
      have h1 := hM.dotProduct_mulVec_pos (x := Pi.single (Fin.last n) (1 : ℝ)) (fun h ↦ by
        have := congrFun h (Fin.last n); simp at this)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h1
    let r : ℝ := Real.sqrt (M (Fin.last n) (Fin.last n))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hlast_pos
    have hr_sq : r * r = M (Fin.last n) (Fin.last n) := Real.mul_self_sqrt hlast_pos.le
    let w : Fin n → ℝ := fun i ↦ M (Fin.castSucc i) (Fin.last n) / r
    have hrw : ∀ i : Fin n, r * w i = M (Fin.castSucc i) (Fin.last n) := fun i ↦
      mul_div_cancel₀ _ hr_pos.ne'
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ M (Fin.castSucc i) (Fin.castSucc j) - w i * w j
    have hS_herm : S.IsHermitian := by
      ext i j; simp only [S, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      rw [show M (Fin.castSucc j) (Fin.castSucc i) = M (Fin.castSucc i) (Fin.castSucc j) by
        simpa using hM.isHermitian.apply (Fin.castSucc i) (Fin.castSucc j), mul_comm (w j) (w i)]
    have hS_pd : S.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ by
      let c : ℝ := -(∑ i : Fin n, w i * x i) / r
      let y : Fin (n + 1) → ℝ := Fin.snoc x c
      have hy_ne : y ≠ 0 := fun hy0 ↦ hx <| funext fun i ↦ by
        have := congrFun hy0 (Fin.castSucc i); simpa [y] using this
      have hquad : star y ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ (S *ᵥ x) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, y,
          Fin.snoc_castSucc, Fin.snoc_last]
        have h1 : ∑ i : Fin n, x i *
            ((∑ j : Fin n, M (Fin.castSucc i) (Fin.castSucc j) * x j) +
              M (Fin.castSucc i) (Fin.last n) * c) =
            (∑ i : Fin n, x i * ∑ j : Fin n, M (Fin.castSucc i) (Fin.castSucc j) * x j) +
              r * (∑ i : Fin n, w i * x i) * c := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← hrw]; congr 1
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑ j : Fin n, M (Fin.last n) (Fin.castSucc j) * x j =
            r * ∑ j : Fin n, w j * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show M (Fin.last n) (Fin.castSucc j) = M (Fin.castSucc j) (Fin.last n) by
            simpa using hM.isHermitian.apply (Fin.castSucc j) (Fin.last n), ← hrw]; ring
        have h3 : ∑ i : Fin n, x i * ∑ j : Fin n, S i j * x j =
            (∑ i : Fin n, x i * ∑ j : Fin n, M (Fin.castSucc i) (Fin.castSucc j) * x j) -
              (∑ i : Fin n, w i * x i) ^ 2 := by
          simp only [S, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]; congr 1
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hrc : r * c = -(∑ i : Fin n, w i * x i) := mul_div_cancel₀ _ hr_pos.ne'
        rw [h1, h2, h3, ← hr_sq]
        calc _ = (∑ i : Fin n, x i * ∑ j : Fin n, M (Fin.castSucc i) (Fin.castSucc j) * x j) +
              2 * (∑ i : Fin n, w i * x i) * (r * c) + (r * c) ^ 2 := by ring
          _ = _ := by rw [hrc]; ring
      exact hquad ▸ hM.dotProduct_mulVec_pos hy_ne
    obtain ⟨L₁, hL₁_lt, hL₁_pos, hL₁_eq⟩ := ih hS_pd
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases r w j) (fun i' ↦ Fin.lastCases 0 (fun j' ↦ L₁ i' j') j) i
    refine ⟨L, ?_, fun i ↦ Fin.lastCases (by simpa [L] using hr_pos)
        (fun i' ↦ by simpa [L] using hL₁_pos i') i, ?_⟩
    · intro i j
      refine Fin.lastCases (fun hij ↦ absurd hij (not_lt.mpr (Fin.le_last j))) (fun i' ↦ ?_) i
      exact Fin.lastCases (fun _ ↦ by simp [L])
        (fun j' hij ↦ by simpa [L] using hL₁_lt i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)) j
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (by simp [L, hr_sq]) (fun j' ↦ ?_) j
        have hsym : M (Fin.last n) (Fin.castSucc j') = M (Fin.castSucc j') (Fin.last n) := by
          simpa using hM.isHermitian.apply (Fin.castSucc j') (Fin.last n)
        simp [L, hsym, hrw]
      · refine Fin.lastCases (by simp [L, mul_comm (w i') r, hrw]) (fun j' ↦ ?_) j
        have h1 := congrFun (congrFun hL₁_eq i') j'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, S, Matrix.of_apply] at h1
        simp only [L, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]; linarith

private lemma cholesky_det_eq {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hL_lt : ∀ i j : Fin n, i < j → L i j = 0) (hML : Lᵀ * L = M) :
    M.det = (∏ i : Fin n, L i i) ^ 2 := by
  have hlt : L.IsLowerTriangular := fun i j hij ↦ hL_lt i j hij
  rw [← hML, Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_of_isLowerTriangular L hlt]

end Cholesky

/-! ### 2. Siegel–Wishart Laplace Integral for `β > (n - 1) / 2` -/

section WishartIntegral

/-- Lower-triangular matrix index pairs `(i, j)` with `j ≤ i`. -/
abbrev LTIdx (n : ℕ) := {p : Fin n × Fin n // p.2 ≤ p.1}

/-- Real coordinate space of lower-triangular `n × n` matrices. -/
abbrev LT (n : ℕ) := LTIdx n → ℝ

/-- Embed lower-triangular coordinates into an `n × n` real matrix. -/
def toLowerMat {n : ℕ} (L : LT n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : j ≤ i then L ⟨(i, j), h⟩ else 0

theorem toLowerMat_apply_of_le {n : ℕ} (L : LT n) {i j : Fin n} (h : j ≤ i) :
    toLowerMat L i j = L ⟨(i, j), h⟩ := by simp [toLowerMat, h]

theorem toLowerMat_apply_of_lt {n : ℕ} (L : LT n) {i j : Fin n} (h : i < j) :
    toLowerMat L i j = 0 := by simp [toLowerMat, not_le.mpr h]

private def leftMulLT {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) ℝ) : LT n →ₗ[ℝ] LT n where
  toFun L p := (L₀ * toLowerMat L) p.1.1 p.1.2
  map_add' L₁ L₂ := by
    ext p
    have hadd : toLowerMat (L₁ + L₂) = toLowerMat L₁ + toLowerMat L₂ := by
      ext i j; by_cases h : j ≤ i <;> simp [toLowerMat, h]
    simp [hadd, Matrix.mul_add]
  map_smul' c L := by
    ext p
    have hsmul : toLowerMat (c • L) = c • toLowerMat L := by
      ext i j; by_cases h : j ≤ i <;> simp [toLowerMat, h]
    simp [hsmul]

private lemma toLowerMat_leftMulLT {n : ℕ} {L₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL₀ : ∀ i j : Fin n, i < j → L₀ i j = 0) (L : LT n) :
    toLowerMat (leftMulLT L₀ L) = L₀ * toLowerMat L := by
  ext i j; by_cases h : j ≤ i
  · rw [toLowerMat_apply_of_le (leftMulLT L₀ L) h]; rfl
  · have hij : i < j := lt_of_not_ge h
    rw [toLowerMat_apply_of_lt (leftMulLT L₀ L) hij, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i < k
    · rw [hL₀ i k hik, zero_mul]
    · rw [toLowerMat_apply_of_lt L (lt_of_le_of_lt (le_of_not_gt hik) hij), mul_zero]

private lemma leftMulLT_diag {n : ℕ} {L₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL₀ : ∀ i j : Fin n, i < j → L₀ i j = 0) (L : LT n) (i : Fin n) :
    leftMulLT L₀ L ⟨(i, i), le_rfl⟩ = L₀ i i * L ⟨(i, i), le_rfl⟩ := by
  simp only [leftMulLT, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [toLowerMat_apply_of_lt L hlt, mul_zero]
    · rw [hL₀ i k hgt, zero_mul]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    toLowerMat_apply_of_le L le_rfl]

private lemma det_leftMulLT {n : ℕ} {L₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL₀ : ∀ i j : Fin n, i < j → L₀ i j = 0) :
    LinearMap.det (leftMulLT L₀) = ∏ i : Fin n, (L₀ i i) ^ (i.val + 1) := by
  let b := Pi.basisFun ℝ (LTIdx n)
  let A : Matrix (LTIdx n) (LTIdx n) ℝ := LinearMap.toMatrix b b (leftMulLT L₀)
  rw [(LinearMap.det_toMatrix b (leftMulLT L₀)).symm]
  have hA : ∀ p q : LTIdx n, A p q = if p.1.2 = q.1.2 then L₀ p.1.1 q.1.1 else 0 := fun p q ↦ by
    change leftMulLT L₀ (Pi.single q (1 : ℝ)) p = _
    simp only [leftMulLT, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply]
    have hsingle : ∀ k : Fin n, toLowerMat (Pi.single q (1 : ℝ)) k p.1.2 =
        if k = q.1.1 ∧ p.1.2 = q.1.2 then (1 : ℝ) else 0 := fun k ↦ by
      by_cases hle : p.1.2 ≤ k
      · rw [toLowerMat_apply_of_le _ hle, Pi.single_apply]
        by_cases heq : (⟨(k, p.1.2), hle⟩ : LTIdx n) = q
        · subst heq; simp
        · simp [heq, show ¬ (k = q.1.1 ∧ p.1.2 = q.1.2) by
            rintro ⟨rfl, hj⟩; exact heq (Subtype.ext (Prod.ext rfl hj))]
      · rw [toLowerMat_apply_of_lt _ (lt_of_not_ge hle)]
        simp [show ¬ (k = q.1.1 ∧ p.1.2 = q.1.2) by rintro ⟨rfl, hj⟩; exact hle (hj ▸ q.2)]
    simp_rw [hsingle]; by_cases hj : p.1.2 = q.1.2 <;> simp [hj]
  let key : LTIdx n → (Fin n)ᵒᵈ := fun p ↦ OrderDual.toDual p.1.1
  have hbt : A.BlockTriangular key := fun p q hpq ↦ by rw [hA, hL₀ p.1.1 q.1.1 hpq, ite_self]
  rw [hbt.det_fintype]
  refine Fintype.prod_equiv OrderDual.ofDual _ _ fun d ↦ ?_
  let i : Fin n := OrderDual.ofDual d
  have hblock : A.toSquareBlock key d = Matrix.diagonal (fun _ ↦ L₀ i i) := by
    ext p q; simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.diagonal_apply]
    have hp : p.1.1.1 = i := p.2; have hq : q.1.1.1 = i := q.2; rw [hA, hp, hq]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, show p.1.1.2 ≠ q.1.1.2 from fun h2 ↦
        hpq (Subtype.ext (Subtype.ext (Prod.ext (hp.trans hq.symm) h2)))]
  rw [hblock, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_congr (α := {p : LTIdx n // key p = d}) (β := Fin (i.val + 1))
      { toFun := fun p ↦ ⟨p.1.1.2.val,
          Nat.lt_succ_of_le (show p.1.1.2.val ≤ i.val from (show p.1.1.1 = i from p.2) ▸ p.1.2)⟩
        invFun := fun k ↦ ⟨⟨(i, ⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩),
          Nat.le_of_lt_succ k.isLt⟩, rfl⟩
        left_inv := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext p.2.symm rfl))
        right_inv := fun _ ↦ rfl }, Fintype.card_fin]

private lemma trace_mul_lower_transpose {n : ℕ} {M L₀ : Matrix (Fin n) (Fin n) ℝ}
    (hL₀ : ∀ i j : Fin n, i < j → L₀ i j = 0) (hML : L₀ᵀ * L₀ = M) (L : LT n) :
    (M * (toLowerMat L * (toLowerMat L)ᵀ)).trace = ∑ p : LTIdx n, (leftMulLT L₀ L p) ^ 2 := by
  let B : Matrix (Fin n) (Fin n) ℝ := L₀ * toLowerMat L
  have htr : (M * (toLowerMat L * (toLowerMat L)ᵀ)).trace = (B * Bᵀ).trace := by
    calc _ = (L₀ᵀ * (L₀ * toLowerMat L * (toLowerMat L)ᵀ)).trace := by
          rw [← hML]; simp only [Matrix.mul_assoc]
      _ = ((L₀ * toLowerMat L * (toLowerMat L)ᵀ) * L₀ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (B * Bᵀ).trace := by simp only [Matrix.mul_assoc, ← Matrix.transpose_mul, B]
  rw [htr, show B = toLowerMat (leftMulLT L₀ L) from (toLowerMat_leftMulLT hL₀ L).symm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let f : Fin n × Fin n → ℝ := fun x ↦ (toLowerMat (leftMulLT L₀ L) x.1 x.2) ^ 2
  calc ∑ x : Fin n × Fin n, f x
      = ∑ x ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 ≤ p.1), f x := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with h
        · rfl
        · simp [f, toLowerMat_apply_of_lt _ (lt_of_not_ge h)]
    _ = ∑ p : LTIdx n, f p.1 :=
        (Finset.sum_subtype (p := fun p : Fin n × Fin n ↦ p.2 ≤ p.1)
          (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 ≤ p.1))
          (fun _ ↦ by simp) f)
    _ = ∑ p : LTIdx n, (leftMulLT L₀ L p) ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by simp only [f, toLowerMat_apply_of_le (leftMulLT L₀ L) p.2]

theorem sum_sq_LT_eq_trace {n : ℕ} (L : LT n) :
    ∑ p : LTIdx n, (L p) ^ 2 =
      ((1 : Matrix (Fin n) (Fin n) ℝ) * (toLowerMat L * (toLowerMat L)ᵀ)).trace := by
  rw [trace_mul_lower_transpose (L₀ := (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun i j hij ↦ by simp [Matrix.one_apply_ne hij.ne]) (by simp) L]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [leftMulLT, toLowerMat_apply_of_le L p.2]

private def wishartFactor (n : ℕ) (β : ℝ) (p : LTIdx n) (t : ℝ) : ℝ :=
  if p.1.1 = p.1.2 then
    Set.indicator (Ioi (0 : ℝ)) (fun s : ℝ ↦ s ^ (2 * β - (p.1.1.val : ℝ) - 1)) t *
      Real.exp (-t ^ 2)
  else Real.exp (-t ^ 2)

/-- Diagonal power weight in the Cholesky-parametrized Siegel–Wishart integral. -/
def wishartDiagWeight (n : ℕ) (β : ℝ) (L : LT n) : ℝ :=
  ∏ i : Fin n, Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (2 * β - (i.val : ℝ) - 1))
    (L ⟨(i, i), le_rfl⟩)

theorem wishartDiagWeight_apply (n : ℕ) (β : ℝ) (L : LT n) :
    wishartDiagWeight n β L =
      ∏ i : Fin n, Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (2 * β - (i.val : ℝ) - 1))
        (L ⟨(i, i), le_rfl⟩) := by rfl

theorem wishartDiagWeight_nonneg (n : ℕ) (β : ℝ) (L : LT n) : 0 ≤ wishartDiagWeight n β L :=
  Finset.prod_nonneg fun i _ ↦ by
    by_cases h : 0 < L ⟨(i, i), le_rfl⟩
    · rw [Set.indicator_of_mem (mem_Ioi.mpr h)]; exact Real.rpow_nonneg h.le _
    · rw [Set.indicator_of_notMem h]

private lemma wishartDiagWeight_mul_exp_eq_prod (n : ℕ) (β : ℝ) (L : LT n) :
    wishartDiagWeight n β L * Real.exp (-∑ p : LTIdx n, (L p) ^ 2) =
      ∏ p : LTIdx n, wishartFactor n β p (L p) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum,
    show wishartDiagWeight n β L = ∏ p : LTIdx n, if p.1.1 = p.1.2 then
        Set.indicator (Ioi (0 : ℝ)) (fun s : ℝ ↦ s ^ (2 * β - (p.1.1.val : ℝ) - 1)) (L p) else 1 by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      exact Finset.prod_nbij' (fun i : Fin n ↦ (⟨(i, i), le_rfl⟩ : LTIdx n)) (fun p ↦ p.1.1)
        (fun _ _ ↦ by simp) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl)
        (fun p hp ↦ Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp hp).2)) (fun _ _ ↦ rfl),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by by_cases h : p.1.1 = p.1.2 <;> simp [wishartFactor, h]

private lemma wishartFactor_nonneg (n : ℕ) (β : ℝ) (p : LTIdx n) (t : ℝ) :
    0 ≤ wishartFactor n β p t := by
  unfold wishartFactor; split_ifs
  · refine mul_nonneg ?_ (Real.exp_nonneg _)
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]; exact Real.rpow_nonneg ht.le _
    · rw [Set.indicator_of_notMem ht]
  · exact Real.exp_nonneg _

private lemma measurable_wishartFactor (n : ℕ) (β : ℝ) (p : LTIdx n) :
    Measurable (wishartFactor n β p) := by
  unfold wishartFactor; split_ifs
  · exact ((measurable_id.pow_const _).indicator measurableSet_Ioi).mul
      (Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg)
  · exact Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg

private lemma integral_wishartFactor_diag {n : ℕ} {β : ℝ} (hβ : ((n : ℝ) - 1) / 2 < β)
    (p : LTIdx n) (hp : p.1.1 = p.1.2) :
    ∫ t : ℝ, wishartFactor n β p t = (1 / 2 : ℝ) * Real.Gamma (β - (p.1.1.val : ℝ) / 2) := by
  have h2 : (p.1.1.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.1.1.isLt
  have heq : (fun t : ℝ ↦ wishartFactor n β p t) = Set.indicator (Ioi (0 : ℝ))
      (fun t : ℝ ↦ t ^ (2 * β - (p.1.1.val : ℝ) - 1) * Real.exp (-t ^ 2)) := by
    ext t; simp only [wishartFactor, hp, ↓reduceIte]; by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht]
  rw [heq, integral_indicator measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [← Real.rpow_two t],
    integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := 2 * β - (p.1.1.val : ℝ) - 1)
      (by norm_num) (by linarith)]
  congr 2; ring

private lemma integral_wishartFactor_offDiag (n : ℕ) (β : ℝ) (p : LTIdx n) (hp : p.1.1 ≠ p.1.2) :
    ∫ t : ℝ, wishartFactor n β p t = Real.sqrt Real.pi := by
  rw [show (fun t : ℝ ↦ wishartFactor n β p t) = fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2) by
    ext t; simp [wishartFactor, hp], integral_gaussian (1 : ℝ)]
  simp

private lemma integrable_wishartFactor {n : ℕ} {β : ℝ} (hβ : ((n : ℝ) - 1) / 2 < β) (p : LTIdx n) :
    Integrable (wishartFactor n β p) volume := by
  by_cases hp : p.1.1 = p.1.2
  · have h2 : (p.1.1.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.1.1.isLt
    have heq : (fun t : ℝ ↦ wishartFactor n β p t) = Set.indicator (Ioi (0 : ℝ))
        (fun t : ℝ ↦ t ^ (2 * β - (p.1.1.val : ℝ) - 1) * Real.exp (-t ^ 2)) := by
      ext t; simp only [wishartFactor, hp, ↓reduceIte]; by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht]
    change Integrable (fun t : ℝ ↦ wishartFactor n β p t) volume
    rw [heq, integrable_indicator_iff measurableSet_Ioi]
    have hval := integral_wishartFactor_diag hβ p hp
    have hpos : 0 < (1 / 2 : ℝ) * Real.Gamma (β - (p.1.1.val : ℝ) / 2) :=
      mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by linarith))
    by_contra hnot
    linarith [show ∫ t : ℝ, wishartFactor n β p t = 0 by
      rw [heq, integral_indicator measurableSet_Ioi]; exact integral_undef hnot]
  · change Integrable (fun t : ℝ ↦ wishartFactor n β p t) volume
    rw [show (fun t : ℝ ↦ wishartFactor n β p t) = fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2) by
      ext t; simp [wishartFactor, hp]]
    exact integrable_exp_neg_mul_sq zero_lt_one

/-- Normalization constant for the Siegel–Wishart probability density. -/
def wishartConst (n : ℕ) (β : ℝ) : ℝ := ∏ p : LTIdx n, ∫ t : ℝ, wishartFactor n β p t

theorem wishartConst_pos {n : ℕ} {β : ℝ} (hβ : ((n : ℝ) - 1) / 2 < β) :
    0 < wishartConst n β :=
  Finset.prod_pos fun p _ ↦ by
    by_cases hp : p.1.1 = p.1.2
    · rw [integral_wishartFactor_diag hβ p hp]
      have h2 : (p.1.1.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.1.1.isLt
      exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by linarith))
    · rw [integral_wishartFactor_offDiag n β p hp]; exact Real.sqrt_pos.mpr Real.pi_pos

theorem wishartConst_add_one_div {n : ℕ} {β : ℝ} (hβ : ((n : ℝ) - 1) / 2 < β) :
    wishartConst n (β + 1) / wishartConst n β = ∏ j : Fin n, (β - (j.val : ℝ) / 2) := by
  unfold wishartConst; rw [← Finset.prod_div_distrib,
    show ∏ p : LTIdx n, (∫ t : ℝ, wishartFactor n (β + 1) p t) / (∫ t : ℝ, wishartFactor n β p t) =
        ∏ p : LTIdx n, if p.1.1 = p.1.2 then β - (p.1.1.val : ℝ) / 2 else 1 by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1.1 = p.1.2 <;> simp only [hp, ↓reduceIte]
      · rw [integral_wishartFactor_diag (by linarith) p hp, integral_wishartFactor_diag hβ p hp]
        have h2 : (p.1.1.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.1.1.isLt
        have harg : 0 < β - (p.1.1.val : ℝ) / 2 := by linarith
        rw [show β + 1 - (p.1.1.val : ℝ) / 2 = (β - (p.1.1.val : ℝ) / 2) + 1 by ring,
          Real.Gamma_add_one harg.ne']
        have hgn : Real.Gamma (β - (p.1.1.val : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos harg).ne'
        rw [mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_div_cancel_right₀ _ hgn, hp]
      · rw [integral_wishartFactor_offDiag n (β + 1) p hp, integral_wishartFactor_offDiag n β p hp,
          div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'],
    Finset.prod_ite, Finset.prod_const_one, mul_one]
  exact Finset.prod_nbij' (fun p : LTIdx n ↦ p.1.1) (fun j : Fin n ↦ (⟨(j, j), le_rfl⟩ : LTIdx n))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp)
    (fun p hp ↦ Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp hp).2))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma lintegral_wishart_one {n : ℕ} {β : ℝ} (hβ : ((n : ℝ) - 1) / 2 < β) :
    ∫⁻ L : LT n, ENNReal.ofReal (wishartDiagWeight n β L * Real.exp (-∑ p : LTIdx n, (L p) ^ 2)) =
      ENNReal.ofReal (wishartConst n β) := by
  rw [show (fun L : LT n ↦ ENNReal.ofReal
      (wishartDiagWeight n β L * Real.exp (-∑ p : LTIdx n, (L p) ^ 2))) =
      fun L : LT n ↦ ∏ p : LTIdx n, (ENNReal.ofReal ∘ wishartFactor n β p) (L p) by
    ext L; rw [wishartDiagWeight_mul_exp_eq_prod,
      ENNReal.ofReal_prod_of_nonneg fun p _ ↦ wishartFactor_nonneg n β p (L p)]; rfl]
  change ∫⁻ L : LT n, ∏ p : LTIdx n, (ENNReal.ofReal ∘ wishartFactor n β p) (L p)
      ∂(Measure.pi fun _ : LTIdx n ↦ (volume : Measure ℝ)) = _
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : LTIdx n ↦ (volume : Measure ℝ))
    (fun p ↦ ENNReal.measurable_ofReal.comp (measurable_wishartFactor n β p)),
    wishartConst, ENNReal.ofReal_prod_of_nonneg fun p _ ↦
      integral_nonneg fun t ↦ wishartFactor_nonneg n β p t]
  exact Finset.prod_congr rfl fun p _ ↦ (ofReal_integral_eq_lintegral_ofReal
    (integrable_wishartFactor hβ p)
      (Eventually.of_forall fun t ↦ wishartFactor_nonneg n β p t)).symm

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem integral_wishart_posDef {n : ℕ} {β : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∫ L : LT n,
      wishartDiagWeight n β L * Real.exp (-(M * (toLowerMat L * (toLowerMat L)ᵀ)).trace) =
      wishartConst n β * M.det ^ (-β) := by
  obtain ⟨L₀, hL₀_lt, hL₀_pos, hML⟩ := exists_lowerTriangular_cholesky hM
  let T : LT n →ₗ[ℝ] LT n := leftMulLT L₀
  have hdetT_pos : 0 < LinearMap.det T := by
    rw [det_leftMulLT hL₀_lt]; exact Finset.prod_pos fun i _ ↦ pow_pos (hL₀_pos i) _
  let g : LT n → ℝ := fun L' ↦ wishartDiagWeight n β L' * Real.exp (-∑ p : LTIdx n, (L' p) ^ 2)
  have hg_meas : Measurable g := by
    rw [show g = fun L' ↦ ∏ p : LTIdx n, wishartFactor n β p (L' p) from
      funext fun L' ↦ wishartDiagWeight_mul_exp_eq_prod n β L']
    exact Finset.measurable_prod Finset.univ fun p _ ↦
      (measurable_wishartFactor n β p).comp (measurable_pi_apply p)
  have hcov : ∫ L : LT n, g (T L) = (LinearMap.det T)⁻¹ * wishartConst n β := by
    rw [← integral_map (LinearMap.continuous_of_finiteDimensional T).measurable.aemeasurable
      hg_meas.aestronglyMeasurable,
      Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdetT_pos.ne' (volume : Measure (LT n)),
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr hdetT_pos), smul_eq_mul]
    congr 1; simp_rw [g, wishartDiagWeight_mul_exp_eq_prod]
    exact MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : LTIdx n ↦ (volume : Measure ℝ))
      (wishartFactor n β)
  let c : ℝ := ∏ i : Fin n, (L₀ i i) ^ (2 * β - (i.val : ℝ) - 1)
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hL₀_pos i) _
  have hpoint : ∀ L : LT n, g (T L) = c * (wishartDiagWeight n β L *
      Real.exp (-(M * (toLowerMat L * (toLowerMat L)ᵀ)).trace)) := fun L ↦ by
    dsimp only [g]; rw [trace_mul_lower_transpose hL₀_lt hML L, ← mul_assoc]
    congr 1; dsimp only [wishartDiagWeight, c]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [leftMulLT_diag hL₀_lt L i]
    by_cases ht : 0 < L ⟨(i, i), le_rfl⟩
    · rw [Set.indicator_of_mem (mem_Ioi.mpr (mul_pos (hL₀_pos i) ht)),
        Set.indicator_of_mem (mem_Ioi.mpr ht), Real.mul_rpow (hL₀_pos i).le ht.le]
    · rw [Set.indicator_of_notMem (fun h ↦ ht (pos_of_mul_pos_right h (hL₀_pos i).le)),
        Set.indicator_of_notMem ht, mul_zero]
  simp_rw [hpoint, integral_const_mul] at hcov
  have hcomb : c⁻¹ * (LinearMap.det T)⁻¹ = M.det ^ (-β) := by
    rw [cholesky_det_eq hL₀_lt hML, det_leftMulLT hL₀_lt]
    dsimp only [c]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ (hL₀_pos i).le),
      finset_prod_rpow Finset.univ (fun i ↦ L₀ i i) _ fun i _ ↦ (hL₀_pos i).le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_neg (hL₀_pos i).le, ← Real.rpow_natCast (L₀ i i) (i.val + 1),
      ← Real.rpow_neg (hL₀_pos i).le, ← Real.rpow_add (hL₀_pos i)]
    congr 1; push_cast; ring
  calc ∫ L : LT n, wishartDiagWeight n β L *
          Real.exp (-(M * (toLowerMat L * (toLowerMat L)ᵀ)).trace)
      = c⁻¹ * (c * ∫ L : LT n, wishartDiagWeight n β L *
          Real.exp (-(M * (toLowerMat L * (toLowerMat L)ᵀ)).trace)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    _ = wishartConst n β * M.det ^ (-β) := by rw [hcov, ← hcomb]; ring

private def symEntryCLM (n : ℕ) (i j : Fin n) : SymMat n →L[ℝ] ℝ where
  toFun A := (A : Mat n) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- Continuous linear functional `A ↦ tr(A L Lᵀ)` associated with lower-triangular `L`. -/
def wishartQuadCLM (n : ℕ) (L : LT n) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ((toLowerMat L * (toLowerMat L)ᵀ) j i) • symEntryCLM n i j

theorem wishartQuadCLM_apply (n : ℕ) (L : LT n)
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    wishartQuadCLM n L A =
      ((A : Matrix (Fin n) (Fin n) ℝ) * (toLowerMat L * (toLowerMat L)ᵀ)).trace := by
  simp only [wishartQuadCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, symEntryCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, Matrix.trace,
    Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem continuous_wishartQuadCLM (n : ℕ) : Continuous (wishartQuadCLM n) := by
  unfold wishartQuadCLM
  have hent : ∀ i j : Fin n, Continuous (fun L : LT n ↦ toLowerMat L i j) := fun i j ↦ by
    by_cases h : j ≤ i
    · simpa [toLowerMat, h] using continuous_apply (⟨(i, j), h⟩ : LTIdx n)
    · simpa [toLowerMat, h] using continuous_const
  have h1 : ∀ i j : Fin n, Continuous (fun L : LT n ↦ (toLowerMat L * (toLowerMat L)ᵀ) j i) :=
    fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have := fun k ↦ (hent j k).mul (hent i k); fun_prop
  fun_prop

private lemma wishartQuadCLM_mem_dualCone (n : ℕ) (L : LT n) :
    wishartQuadCLM n L ∈ dualCone (selfAdjointPosDefCone n) := fun A hA ↦ by
  have hApd := mem_selfAdjointPosDefCone.mp hA; rw [wishartQuadCLM_apply]
  have hpsd : (toLowerMat L * (toLowerMat L)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (toLowerMat L)ᵀ
  exact (posSemidefCone_self_dual hApd.isHermitian).mpr hApd.posSemidef _ hpsd

/-- Normalized Siegel–Wishart density on lower-triangular coordinates. -/
def wishartDensity (n : ℕ) (β : ℝ) (L : LT n) : ℝ≥0∞ :=
  ENNReal.ofReal ((wishartConst n β)⁻¹ *
    (wishartDiagWeight n β L * Real.exp (-∑ p : LTIdx n, (L p) ^ 2)))

theorem wishartDensity_apply (n : ℕ) (β : ℝ) (L : LT n) :
    wishartDensity n β L = ENNReal.ofReal ((wishartConst n β)⁻¹ *
      (wishartDiagWeight n β L * Real.exp (-∑ p : LTIdx n, (L p) ^ 2))) := by rfl

theorem measurable_wishartDensity (n : ℕ) (β : ℝ) : Measurable (wishartDensity n β) := by
  unfold wishartDensity; simp_rw [wishartDiagWeight_mul_exp_eq_prod]
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Finset.measurable_prod Finset.univ fun p _ ↦
      (measurable_wishartFactor n β p).comp (measurable_pi_apply p)))

/-- Pushforward Siegel–Wishart probability measure on dual functionals of `Sym(n, ℝ)`. -/
def wishartLaplaceMeasure (n : ℕ) (β : ℝ) :
    Measure (selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ) :=
  (volume.withDensity (wishartDensity n β)).map (wishartQuadCLM n)

theorem wishartLaplaceMeasure_def (n : ℕ) (β : ℝ) :
    wishartLaplaceMeasure n β = (volume.withDensity (wishartDensity n β)).map (wishartQuadCLM n) :=
  by rfl

theorem wishartLaplaceMeasure_rep {n : ℕ} {β : ℝ} (hβ : ((n : ℝ) - 1) / 2 < β) :
    IsProbabilityMeasure (wishartLaplaceMeasure n β) ∧
    wishartLaplaceMeasure n β
      (dualCone (selfAdjointPosDefCone n) :
        Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ))ᶜ = 0 ∧
    ∀ A ∈ selfAdjointPosSemidefCone n,
      ((1 + (A : Matrix (Fin n) (Fin n) ℝ)).det) ^ (-β) =
      laplaceConeTransform (selfAdjointPosDefCone n) (wishartLaplaceMeasure n β) A := by
  have hc := wishartConst_pos hβ; have hmeas := (continuous_wishartQuadCLM n).measurable
  have hprob : IsProbabilityMeasure (wishartLaplaceMeasure n β) := ⟨by
    rw [wishartLaplaceMeasure, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      show wishartDensity n β = fun L : LT n ↦ ENNReal.ofReal (wishartConst n β)⁻¹ *
        ENNReal.ofReal (wishartDiagWeight n β L * Real.exp (-∑ p : LTIdx n, (L p) ^ 2)) from
        funext fun _ ↦ ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_wishart_one hβ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]⟩
  have hcompl : wishartLaplaceMeasure n β
      (dualCone (selfAdjointPosDefCone n) : Set (SymMat n →L[ℝ] ℝ))ᶜ = 0 := by
    rw [wishartLaplaceMeasure,
      Measure.map_apply hmeas (isClosed_dualCone (selfAdjointPosDefCone n)).measurableSet.compl,
      show wishartQuadCLM n ⁻¹' (dualCone (selfAdjointPosDefCone n) : Set (SymMat n →L[ℝ] ℝ))ᶜ = ∅
        by ext L; simp [wishartQuadCLM_mem_dualCone n L], measure_empty]
  refine ⟨hprob, hcompl, fun A hA ↦ ?_⟩
  rw [laplaceConeTransform_apply, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl),
    wishartLaplaceMeasure,
    integral_map (f := fun y : SymMat n →L[ℝ] ℝ ↦ Real.exp (-y A)) hmeas.aemeasurable
      (Real.continuous_exp.comp
        ((ContinuousLinearMap.apply ℝ ℝ A).continuous.neg)).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_wishartDensity n β)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpoint : ∀ L : LT n,
      (wishartDensity n β L).toReal • Real.exp (-wishartQuadCLM n L A) =
        (wishartConst n β)⁻¹ * (wishartDiagWeight n β L *
          Real.exp (-((1 + (A : Mat n)) * (toLowerMat L * (toLowerMat L)ᵀ)).trace)) := fun L ↦ by
    rw [wishartDensity, smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hc.le)
      (mul_nonneg (wishartDiagWeight_nonneg n β L) (Real.exp_nonneg _))),
      wishartQuadCLM_apply, mul_assoc, mul_assoc, ← Real.exp_add, sum_sq_LT_eq_trace, add_mul,
      Matrix.trace_add]
    congr 2; congr 1; ring
  simp_rw [hpoint, integral_const_mul]
  rw [integral_wishart_posDef (Matrix.PosDef.one.add_posSemidef hA), ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

end WishartIntegral

/-! ### 3. Sufficiency for All Wallach Exponents and Congruence Transfer -/

section Sufficiency

theorem iteratedFDeriv_comp_clm_of_contDiffOn {G E : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : G →L[ℝ] E) {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (k : ℕ) {x : G}, g x ∈ U →
      iteratedFDeriv ℝ k (f ∘ g) x =
        (iteratedFDeriv ℝ k f (g x)).compContinuousLinearMap fun _ ↦ g := by
  intro k; induction k with
  | zero => intro x _; ext v; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro x hx
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ G) ℝ :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ : Fin k ↦ g
    have hev : iteratedFDeriv ℝ k (f ∘ g) =ᶠ[𝓝 x] fun y ↦ L (iteratedFDeriv ℝ k f (g y)) := by
      filter_upwards [(hU.preimage g.continuous).mem_nhds hx] with y hy; exact ih hy
    have hdiff := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv (m := k)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    ext v
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq]
    change ((fderiv ℝ (⇑L ∘ iteratedFDeriv ℝ k f ∘ ⇑g) x) (v 0)) (Fin.tail v) = _
    rw [(L.hasFDerivAt.comp x (hdiff.hasFDerivAt.comp x g.hasFDerivAt)).fderiv]
    simp [L, iteratedFDeriv_succ_apply_left]; rfl

theorem finiteDimensional_selfAdjoint (n : ℕ) :
    FiniteDimensional ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
  FiniteDimensional.of_injective
    ({ toFun := fun A : SymMat n ↦ (A : Mat n), map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : SymMat n →ₗ[ℝ] Mat n) Subtype.val_injective

theorem contDiff_selfAdjoint_det (n : ℕ) :
    ContDiff ℝ ∞ (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      (A : Matrix (Fin n) (Fin n) ℝ).det) := by
  rw [show (fun A : SymMat n ↦ (A : Mat n).det) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, symEntryCLM n (σ i) i A by
    ext A; simp [Matrix.det_apply, symEntryCLM, Units.smul_def, zsmul_eq_mul]; rfl]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hprod : ∀ s : Finset (Fin n), ContDiff ℝ ∞ (fun A : SymMat n ↦ ∏ i ∈ s,
    symEntryCLM n (σ i) i A) :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]; exact (symEntryCLM n (σ a) a).contDiff.mul ih
  exact hprod Finset.univ

private lemma isCompletelyMonotoneOnClosureCone_congr_open {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V} (hopen : IsOpen (C : Set V))
    {f g : V → ℝ} (hf : IsCompletelyMonotoneOnClosureCone C f)
    (heq : ∀ x ∈ closure (C : Set V), g x = f x) : IsCompletelyMonotoneOnClosureCone C g := by
  refine ⟨hf.1.congr heq, fun x hx ↦ heq x (subset_closure hx) ▸ hf.2.1 x hx,
    hf.2.2.1.congr fun x hx ↦ heq x (subset_closure hx), fun k hk x hx v hv ↦ ?_⟩
  have hev : g =ᶠ[𝓝 x] f := by
    filter_upwards [hopen.mem_nhds hx] with y hy; exact heq y (subset_closure hy)
  rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]; exact hf.2.2.2 k hk x hx v hv

/-- **Complete monotonicity of `A ↦ (det (I + A)) ^ (-β)` on `Sym⁺(n, ℝ)`** for every Wallach
exponent `β ∈ {k / 2 | k : ℕ} ∪ [(n - 1) / 2, ∞)`. -/
theorem det_one_add_rpow_neg_isCompletelyMonotoneOnClosureCone (n : ℕ) {β : ℝ}
    (hβ : (∃ k : ℕ, β = (k : ℝ) / 2) ∨ ((n : ℝ) - 1) / 2 ≤ β) :
    IsCompletelyMonotoneOnClosureCone (selfAdjointPosDefCone n)
      (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
        (1 + (A : Matrix (Fin n) (Fin n) ℝ)).det ^ (-β)) := by
  have hhalf : ∀ k : ℕ, IsCompletelyMonotoneOnClosureCone (selfAdjointPosDefCone n)
      (fun A : SymMat n ↦ (1 + (A : Mat n)).det ^ (-((k : ℝ) / 2))) := fun k ↦ by
    simpa [neg_div] using det_one_add_rpow_neg_half_mul_nat_isCompletelyMonotoneOnClosureCone n k
  rcases hβ with ⟨k, rfl⟩ | hge
  · exact hhalf k
  · rcases hge.eq_or_lt with rfl | hgt
    · cases n with
      | zero =>
        exact isCompletelyMonotoneOnClosureCone_congr_open (isOpen_selfAdjointPosDefCone 0)
          (hhalf 0) fun _ _ ↦ by simp
      | succ m =>
        rw [show (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 by push_cast; ring]; exact hhalf m
    · have := finiteDimensional_selfAdjoint n
      obtain ⟨hprob, _, hlap⟩ := wishartLaplaceMeasure_rep hgt
      have : IsFiniteMeasure (wishartLaplaceMeasure n β) := inferInstance
      refine isCompletelyMonotoneOnClosureCone_congr_open (isOpen_selfAdjointPosDefCone n)
        (laplaceConeTransform_isCompletelyMonotoneOnClosureCone
          (isOpen_selfAdjointPosDefCone n) (wishartLaplaceMeasure n β)) fun A hA ↦ ?_
      rw [closure_selfAdjointPosDefCone_eq] at hA; exact hlap A hA

/-- **Strong superadditivity of `A ↦ (det (I + A)) ^ (-β) - 1` on `Sym⁺(n, ℝ)`** for every Wallach
exponent `β ∈ {k / 2 | k : ℕ} ∪ [(n - 1) / 2, ∞)`. -/
theorem det_one_add_rpow_neg_sub_one_isStronglySuperadditiveOn (n : ℕ) {β : ℝ}
    (hβ : (∃ k : ℕ, β = (k : ℝ) / 2) ∨ ((n : ℝ) - 1) / 2 ≤ β) :
    IsStronglySuperadditiveOn (posSemidefCone n)
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (1 + A).det ^ (-β) - 1) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_posSemidefCone n)]
  refine ⟨by simp, fun A B C hA hB hC ↦ ?_⟩
  have hmem : ∀ {M : Mat n} (hM : M.PosSemidef),
      (⟨M, hM.isHermitian⟩ : SymMat n) ∈ closure (selfAdjointPosDefCone n : Set (SymMat n)) :=
    fun hM ↦ by rw [closure_selfAdjointPosDefCone_eq]; exact hM
  have h2 := isCompletelyMonotoneOnClosureCone_secondDiffOp_nonneg (isOpen_selfAdjointPosDefCone n)
    (det_one_add_rpow_neg_isCompletelyMonotoneOnClosureCone n hβ) (hmem hA) (hmem hB) (hmem hC)
  rw [secondDiffOp_eq] at h2; simp only [AddSubgroup.coe_add] at h2
  change ((1 + (A + C)).det ^ (-β) - 1) + ((1 + (B + C)).det ^ (-β) - 1) ≤
    ((1 + (A + B + C)).det ^ (-β) - 1) + ((1 + C).det ^ (-β) - 1)
  linarith

theorem isCompletelyMonotoneOnCone_det_rpow_neg_of_one_add {n : ℕ} {β : ℝ}
    (h : IsCompletelyMonotoneOnClosureCone (selfAdjointPosDefCone n)
      (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
        (1 + (A : Matrix (Fin n) (Fin n) ℝ)).det ^ (-β))) :
    IsCompletelyMonotoneOnCone (selfAdjointPosDefCone n)
      (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
        (A : Matrix (Fin n) (Fin n) ℝ).det ^ (-β)) := by
  have := finiteDimensional_selfAdjoint n
  refine ⟨fun A hA ↦ Real.rpow_nonneg (mem_selfAdjointPosDefCone.mp hA).det_pos.le _,
    (contDiff_selfAdjoint_det n).contDiffOn.rpow_const_of_ne
      fun A hA ↦ (mem_selfAdjointPosDefCone.mp hA).det_pos.ne',
    fun k hk A₀ hA₀ v hv ↦ ?_⟩
  let B₀ : Mat n := (1 / 2 : ℝ) • (A₀ : Mat n)
  have hB₀_pd : B₀.PosDef := (mem_selfAdjointPosDefCone.mp hA₀).smul (by norm_num)
  obtain ⟨L₀, hL₀_lt, hL₀_pos, hB₀_eq⟩ := exists_lowerTriangular_cholesky hB₀_pd
  have hU : IsUnit L₀.det :=
    (Matrix.det_of_isLowerTriangular L₀ (fun i j hij ↦ hL₀_lt i j hij) ▸
      Finset.prod_pos fun i _ ↦ hL₀_pos i).ne'.isUnit
  have hUT : IsUnit (L₀ᵀ).det := by rwa [Matrix.det_transpose]
  have hmul : L₀ * L₀⁻¹ = 1 := Matrix.mul_nonsing_inv L₀ hU
  have hinv : L₀⁻¹ * L₀ = 1 := Matrix.nonsing_inv_mul L₀ hU
  have hTmul : L₀ᵀ * (L₀⁻¹)ᵀ = 1 := by
    rw [Matrix.transpose_nonsing_inv]; exact Matrix.mul_nonsing_inv L₀ᵀ hUT
  have hTinv : (L₀⁻¹)ᵀ * L₀ᵀ = 1 := by
    rw [Matrix.transpose_nonsing_inv]; exact Matrix.nonsing_inv_mul L₀ᵀ hUT
  have hconj : ∀ M : Mat n, M.IsHermitian → ((L₀⁻¹)ᵀ * M * L₀⁻¹).IsHermitian := fun M hM ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      show Mᵀ = M from by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq,
      Matrix.mul_assoc]
  let Φ : SymMat n →L[ℝ] SymMat n := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ⟨(L₀⁻¹)ᵀ * (X : Mat n) * L₀⁻¹, hconj X (selfAdjoint.mem_iff.mp X.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hΦ_pd : ∀ X ∈ (selfAdjointPosDefCone n : Set (SymMat n)),
      Φ X ∈ (selfAdjointPosDefCone n : Set (SymMat n)) :=
        fun X hX ↦ mem_selfAdjointPosDefCone.mpr <|
    Matrix.PosDef.of_dotProduct_mulVec_pos (hconj X (selfAdjoint.mem_iff.mp X.2)) fun x hx ↦ by
      have hLx : L₀⁻¹ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
        simpa [Matrix.mulVec_mulVec, hmul] using congrArg (L₀ *ᵥ ·) h0
      have hq : star x ⬝ᵥ (((Φ X : SymMat n) : Mat n) *ᵥ x) =
          star (L₀⁻¹ *ᵥ x) ⬝ᵥ ((X : Mat n) *ᵥ (L₀⁻¹ *ᵥ x)) := by
        change x ⬝ᵥ (((L₀⁻¹)ᵀ * (X : Mat n) * L₀⁻¹) *ᵥ x) =
          (L₀⁻¹ *ᵥ x) ⬝ᵥ ((X : Mat n) *ᵥ (L₀⁻¹ *ᵥ x))
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      exact hq ▸ (mem_selfAdjointPosDefCone.mp hX).dotProduct_mulVec_pos hLx
  have hΦ_A₀ : Φ A₀ + (-1 : SymMat n) = 1 := by
    apply Subtype.ext; change (L₀⁻¹)ᵀ * (A₀ : Mat n) * L₀⁻¹ + (-1) = 1
    rw [show (A₀ : Mat n) = (2 : ℝ) • (L₀ᵀ * L₀) by rw [hB₀_eq]; simp [B₀, smul_smul],
      Matrix.mul_smul, Matrix.smul_mul,
      show (L₀⁻¹)ᵀ * (L₀ᵀ * L₀) * L₀⁻¹ = 1 by
        calc _ = ((L₀⁻¹)ᵀ * L₀ᵀ) * (L₀ * L₀⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hTinv, hmul, Matrix.one_mul], two_smul]; abel
  let g : SymMat n → ℝ := fun X ↦ (1 + (X : Mat n)).det ^ (-β)
  have hev : (fun A : SymMat n ↦ (A : Mat n).det ^ (-β)) =ᶠ[𝓝 A₀]
      B₀.det ^ (-β) • ((fun Y ↦ g (Y + (-1))) ∘ Φ) := by
    filter_upwards [(isOpen_selfAdjointPosDefCone n).mem_nhds hA₀] with A hA
    have hA_eq : (A : Mat n) = L₀ᵀ * (1 + ((Φ A + (-1) : SymMat n) : Mat n)) * L₀ := by
      rw [show (1 + ((Φ A + (-1) : SymMat n) : Mat n)) = (L₀⁻¹)ᵀ * (A : Mat n) * L₀⁻¹ by
        simp [AddSubgroup.coe_add, Φ]]
      calc _ = (L₀ᵀ * (L₀⁻¹)ᵀ) * (A : Mat n) * (L₀⁻¹ * L₀) := by
            rw [hTmul, hinv, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hdet_eq : (A : Mat n).det = B₀.det * (1 + ((Φ A + (-1) : SymMat n) : Mat n)).det := by
      rw [hA_eq, Matrix.det_mul, Matrix.det_mul, ← hB₀_eq, Matrix.det_mul]; ring
    have hpos2 : 0 < (1 + ((Φ A + (-1) : SymMat n) : Mat n)).det :=
      pos_of_mul_pos_right (hdet_eq ▸ (mem_selfAdjointPosDefCone.mp hA).det_pos) hB₀_pd.det_pos.le
    change (A : Mat n).det ^ (-β) =
      B₀.det ^ (-β) * (1 + ((Φ A + (-1) : SymMat n) : Mat n)).det ^ (-β)
    rw [hdet_eq, Real.mul_rpow hB₀_pd.det_pos.le hpos2.le]
  have h1_mem : (1 : SymMat n) ∈ selfAdjointPosDefCone n :=
    mem_selfAdjointPosDefCone.mpr Matrix.PosDef.one
  let U : Set (SymMat n) := (fun Y ↦ Y + (-1)) ⁻¹' (selfAdjointPosDefCone n : Set (SymMat n))
  have hU_open : IsOpen U :=
    (isOpen_selfAdjointPosDefCone n).preimage (continuous_id.add continuous_const)
  have hg_cd : ContDiffOn ℝ ∞ (fun Y ↦ g (Y + (-1))) U :=
    h.2.2.1.comp (contDiffOn_id.add contDiffOn_const) fun _ hY ↦ hY
  have hΦA₀_U : Φ A₀ ∈ U := by change Φ A₀ + (-1) ∈ selfAdjointPosDefCone n; rwa [hΦ_A₀]
  rw [(hev.iteratedFDeriv ℝ k).self_of_nhds,
    iteratedFDeriv_const_smul_apply
      (((hg_cd.contDiffAt (hU_open.mem_nhds hΦA₀_U)).comp A₀ Φ.contDiff.contDiffAt).of_le
        (by simp)),
    smul_apply, smul_eq_mul, iteratedFDeriv_comp_clm_of_contDiffOn Φ hU_open hg_cd k hΦA₀_U,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_right, hΦ_A₀, mul_left_comm]
  exact mul_nonneg (Real.rpow_nonneg hB₀_pd.det_pos.le _)
    (h.2.2.2 k hk 1 h1_mem (fun i ↦ Φ (v i)) fun i ↦ hΦ_pd (v i) (hv i))

end Sufficiency

end Papers.arxiv_2501_13695
