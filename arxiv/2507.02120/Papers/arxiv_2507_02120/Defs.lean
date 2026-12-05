module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Dick den Hertog,
   Thodoris Koukouvinos, "A novel exact approach to polynomial optimization", arXiv:2507.02120,
   https://arxiv.org/abs/2507.02120v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions and Conic-Quadratic Infrastructure for RPT Polynomial Optimization

This module establishes the shared definitions and foundational lemmas for our formalization of
Dimitris Bertsimas, Dick den Hertog, and Thodoris Koukouvinos, *"A novel exact approach to
polynomial optimization"* (`arXiv:2507.02120`):

1. **Quadratic forms and PSD convexity**: `quadEval`, `quadNormSq`, quadratic convexity
   `convexOn_quadEval_of_posSemidef` from positive semidefiniteness, and diagonal-dominance shifts
   `gershgorinShift` proved positive semidefinite via
   `Matrix.IsHermitian.posSemidef_of_isRowDiagDominant`.
2. **Schur-complement characterization of block arrow LMIs**: `arrowBlock`, boundary-safe
   positive semidefiniteness equivalence `posSemidef_arrowBlock_iff`, and Frobenius trace-duality
   bridge `arrowBlock_posSemidef_iff_forall_trace_nonneg`.
3. **Product cones and Slater conic minimax duality**: `innerDual_top_eq_bot` and
   `conic_max_sSup_eq_dual_sInf` specializing `ProperCone.HasPrimalSlater` strong duality to
   equality-constrained conic maximization.

## Main declarations

- `Papers.«arxiv-2507.02120».quadEval`, `Papers.«arxiv-2507.02120».quadNormSq`,
  `Papers.«arxiv-2507.02120».convexOn_quadEval_of_posSemidef`.
- `Papers.«arxiv-2507.02120».rowDiagMargin`, `Papers.«arxiv-2507.02120».gershgorinShift`,
  `Papers.«arxiv-2507.02120».posSemidef_add_smul_one_of_gershgorinShift_le`.
- `Papers.«arxiv-2507.02120».arrowBlock`, `Papers.«arxiv-2507.02120».posSemidef_arrowBlock_iff`,
  `Papers.«arxiv-2507.02120».arrowBlock_posSemidef_iff_forall_trace_nonneg`.
- `Papers.«arxiv-2507.02120».conic_max_sSup_eq_dual_sInf`.

## Source correspondence

- `RPT_paper1.tex`, Section 2.1 (`\label{thm:exist_degree3}`),
  Section 2.2 (`\label{thm:reformulation_degree3}`), Section 3.1 (`\label{thm:exist_degree4}`),
  Section 3.2 (`\label{thm:reformulation_degree4}`), Section 4.1 (`\label{thm:exists_degree_arb}`),
  and Appendix A (`\label{thm:gersh_degree3}`).
-/

public section

namespace Papers.arxiv_2507_02120

open Matrix

/-! ### Quadratic forms, PSD convexity, and Gershgorin diagonal shifts -/

/-- Evaluation of a quadratic polynomial $q(x) = x^T P x + r^T x + w$ on $\mathbb{R}^n$. -/
@[expose] def quadEval {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (w : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  dotProduct x (P *ᵥ x) + dotProduct r x + w

/-- Definitional expansion of `quadEval`. -/
lemma quadEval_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (w : ℝ)
    (x : Fin n → ℝ) :
    quadEval P r w x = dotProduct x (P *ᵥ x) + dotProduct r x + w := rfl

/-- Squared Euclidean norm $\|x\|_2^2 = \sum_{i=1}^n x_i^2$ on $\mathbb{R}^n$. -/
@[expose] def quadNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  dotProduct x x

/-- Definitional expansion of `quadNormSq`. -/
lemma quadNormSq_def {n : ℕ} (x : Fin n → ℝ) : quadNormSq x = dotProduct x x := rfl

/-- Coordinate sum formula for `quadNormSq`. -/
lemma quadNormSq_eq_sum {n : ℕ} (x : Fin n → ℝ) : quadNormSq x = ∑ i : Fin n, x i ^ 2 := by
  simp [quadNormSq, dotProduct, sq]

/-- Evaluating `quadEval` with zero coefficients gives `0`. -/
@[simp] lemma quadEval_zero {n : ℕ} (x : Fin n → ℝ) :
    quadEval (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 x = 0 := by
  simp [quadEval]

/-- Pointwise addition of two quadratic forms. -/
lemma quadEval_add {n : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) (r₁ r₂ : Fin n → ℝ)
    (w₁ w₂ : ℝ) (x : Fin n → ℝ) :
    quadEval (P₁ + P₂) (r₁ + r₂) (w₁ + w₂) x = quadEval P₁ r₁ w₁ x + quadEval P₂ r₂ w₂ x := by
  simp only [quadEval, add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-- Scalar multiplication of a quadratic form. -/
lemma quadEval_smul {n : ℕ} (c : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (w : ℝ) (x : Fin n → ℝ) :
    quadEval (c • P) (c • r) (c * w) x = c * quadEval P r w x := by
  simp only [quadEval, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Quadratic representation of `α * quadNormSq x - β * x i`. -/
lemma quadEval_diag_shift_eq {n : ℕ} (α β : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    quadEval (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(β • Pi.single i 1)) 0 x =
      α * quadNormSq x - β * x i := by
  simp only [quadEval, quadNormSq, smul_mulVec, one_mulVec, dotProduct_smul, neg_dotProduct,
    smul_dotProduct, single_dotProduct, smul_eq_mul, add_zero]
  ring

/-- Affine combination identity for a symmetric quadratic form. -/
lemma quadEval_affine_combo {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (r : Fin n → ℝ) (w : ℝ) {x y : Fin n → ℝ} {a b : ℝ} (hab : a + b = 1) :
    a * quadEval P r w x + b * quadEval P r w y - quadEval P r w (a • x + b • y) =
      a * b * dotProduct (x - y) (P *ᵥ (x - y)) := by
  have hsym : dotProduct y (P *ᵥ x) = dotProduct x (P *ᵥ y) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP.apply]
    ring
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [quadEval, mulVec_add, mulVec_smul, mulVec_sub, dotProduct_add, dotProduct_sub,
    dotProduct_smul, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, hsym]
  ring

/-- Every quadratic polynomial `x ↦ x^T P x + r^T x + w` with positive semidefinite `P` is
convex on all of `ℝ^n`. -/
theorem convexOn_quadEval_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (r : Fin n → ℝ) (w : ℝ) :
    ConvexOn ℝ Set.univ (quadEval P r w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hquad : 0 ≤ dotProduct (x - y) (P *ᵥ (x - y)) := by
    simpa using hP.dotProduct_mulVec_nonneg (x - y)
  have hdiff :
      0 ≤ a * quadEval P r w x + b * quadEval P r w y - quadEval P r w (a • x + b • y) := by
    rw [quadEval_affine_combo hsym r w hab]
    exact mul_nonneg (mul_nonneg ha hb) hquad
  simp only [smul_eq_mul]
  linarith

/-- Row Gershgorin diagonal-dominance deficit $\sum_{j \ne k} |F_{kj}| - F_{kk}$. -/
@[expose] def rowDiagMargin {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, |F k j|) - F k k

/-- Definitional expansion of `rowDiagMargin`. -/
lemma rowDiagMargin_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    rowDiagMargin F k = (∑ j ∈ Finset.univ.erase k, |F k j|) - F k k := rfl

/-- Nonnegative diagonal shift $\max(0, \max_k (\sum_{j \ne k} |F_{kj}| - F_{kk}))$ making a
symmetric matrix `F` diagonally dominant and hence positive semidefinite. -/
@[expose] def gershgorinShift {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold max 0 (rowDiagMargin F)

/-- Definitional expansion of `gershgorinShift`. -/
lemma gershgorinShift_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    gershgorinShift F = (Finset.univ : Finset (Fin n)).fold max 0 (rowDiagMargin F) := rfl

private lemma zero_le_fold_max {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    0 ≤ s.fold max 0 (rowDiagMargin F) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private lemma rowDiagMargin_le_fold_max {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) {k : Fin n} (hk : k ∈ s) :
    rowDiagMargin F k ≤ s.fold max 0 (rowDiagMargin F) := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty k hk)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hks)

/-- `gershgorinShift F` is always nonnegative. -/
lemma zero_le_gershgorinShift {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ gershgorinShift F :=
  zero_le_fold_max F Finset.univ

/-- Every row deficit `rowDiagMargin F k` is bounded above by `gershgorinShift F`. -/
lemma rowDiagMargin_le_gershgorinShift {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    rowDiagMargin F k ≤ gershgorinShift F :=
  rowDiagMargin_le_fold_max F Finset.univ (Finset.mem_univ k)

/-- Adding `α • 1` with `gershgorinShift F ≤ α` to a symmetric matrix `F` yields a positive
semidefinite matrix by Gershgorin's diagonal-dominance theorem. -/
theorem posSemidef_add_smul_one_of_gershgorinShift_le {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.IsSymm) {α : ℝ} (hα : gershgorinShift F ≤ α) :
    (F + α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hsym : (F + α • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    hF.add (Matrix.isSymm_one.smul α)
  have hherm : (F + α • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr hsym
  refine hherm.posSemidef_of_isRowDiagDominant (fun k ↦ ?_) (fun k ↦ ?_)
  · have hm : rowDiagMargin F k ≤ α := (rowDiagMargin_le_gershgorinShift F k).trans hα
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, |F k j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [RCLike.re_to_real, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    linarith [rowDiagMargin_def F k]
  · have hm : rowDiagMargin F k ≤ α := (rowDiagMargin_le_gershgorinShift F k).trans hα
    have hdiag : 0 ≤ F k k + α := by
      have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, |F k j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [rowDiagMargin_def F k]
    have hoff : (F + α • (1 : Matrix (Fin n) (Fin n) ℝ)).offDiagRowSum k =
        ∑ j ∈ Finset.univ.erase k, |F k j| := by
      rw [Matrix.offDiagRowSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : k ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, Real.norm_eq_abs]
    rw [hoff, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hdiag]
    linarith [rowDiagMargin_def F k]

/-! ### Block arrow LMI and Schur complement equivalence -/

/-- Block arrow matrix $\begin{pmatrix} Y & u \\ u^T & t \end{pmatrix}$ of size
$(n+1) \times (n+1)$. -/
@[expose] def arrowBlock {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks Y (Matrix.replicateCol Unit u) (Matrix.replicateRow Unit u)
    (Matrix.of fun _ _ ↦ t)

/-- Definitional expansion of `arrowBlock`. -/
lemma arrowBlock_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (t : ℝ) :
    arrowBlock Y u t =
      Matrix.fromBlocks Y (Matrix.replicateCol Unit u) (Matrix.replicateRow Unit u)
        (Matrix.of fun _ _ ↦ t) :=
  rfl

/-- Symmetry of `arrowBlock Y u t` when `Y` is symmetric. -/
lemma arrowBlock_isSymm {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm)
    (u : Fin n → ℝ) (t : ℝ) :
    (arrowBlock Y u t).IsSymm := by
  ext i j
  cases i <;> cases j <;> simp [arrowBlock, hY.apply]

/-- Quadratic form evaluation of `arrowBlock Y u t` on `(v, s)`. -/
lemma dotProduct_arrowBlock_mulVec {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (t : ℝ)
    (v : Fin n → ℝ) (s : ℝ) :
    dotProduct (Sum.elim v fun _ ↦ s) (arrowBlock Y u t *ᵥ Sum.elim v fun _ ↦ s) =
      dotProduct v (Y *ᵥ v) + 2 * s * dotProduct u v + t * s ^ 2 := by
  simp only [arrowBlock, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, replicateCol_apply, replicateRow_apply, of_apply,
    Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hcross : (∑ i : Fin n, v i * (u i * s)) = s * ∑ i : Fin n, u i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcross2 : (∑ i : Fin n, s * (u i * v i)) = s * ∑ i : Fin n, u i * v i := by
    rw [← Finset.mul_sum]
  rw [hcross, hcross2, ← Finset.mul_sum]
  ring

private lemma dotProduct_smul_vecMulVec_mulVec {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    dotProduct v ((c • Matrix.vecMulVec u u) *ᵥ v) = c * (dotProduct u v) ^ 2 := by
  simp only [dotProduct, mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Boundary-safe Schur complement equivalence for `arrowBlock Y u t` when `0 ≤ t`:
`arrowBlock Y u t` is positive semidefinite iff `Y` is positive semidefinite, `(t = 0 → u = 0)`,
and `(0 < t → (Y - t⁻¹ • vecMulVec u u).PosSemidef)`. -/
theorem posSemidef_arrowBlock_iff {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm)
    {u : Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (arrowBlock Y u t).PosSemidef ↔
      Y.PosSemidef ∧ (t = 0 → u = 0) ∧ (0 < t → (Y - t⁻¹ • Matrix.vecMulVec u u).PosSemidef) := by
  have hherm : (arrowBlock Y u t).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (arrowBlock_isSymm hY u t)
  constructor
  · intro hpsd
    refine ⟨?_, fun ht0 ↦ ?_, fun htpos ↦ ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr hY) fun v ↦ ?_
      have hquad := hpsd.dotProduct_mulVec_nonneg (Sum.elim v fun _ ↦ 0)
      simp only [star_trivial] at hquad ⊢
      rw [dotProduct_arrowBlock_mulVec] at hquad
      linarith
    · ext i
      by_contra hui
      let v : Fin n → ℝ := Pi.single i 1
      have huv : dotProduct u v = u i := by simp [v]
      have hvYv : dotProduct v (Y *ᵥ v) = Y i i := by
        simp [v, dotProduct, mulVec, Pi.single_apply]
      let s : ℝ := -(Y i i + 1) / (2 * u i)
      have hquad := hpsd.dotProduct_mulVec_nonneg (Sum.elim v fun _ ↦ s)
      simp only [star_trivial] at hquad
      rw [dotProduct_arrowBlock_mulVec, ht0, huv, hvYv] at hquad
      have hcalc : Y i i + 2 * s * u i + 0 * s ^ 2 = -1 := by
        dsimp [s]
        have hu_ne : u i ≠ 0 := hui
        field_simp [hu_ne]
        ring
      linarith
    · have hschurSymm : (Y - t⁻¹ • Matrix.vecMulVec u u).IsSymm := by
        refine hY.sub ((Matrix.IsSymm.ext fun i j ↦ ?_).smul t⁻¹)
        simp [Matrix.vecMulVec_apply, mul_comm]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr hschurSymm) fun v ↦ ?_
      simp only [star_trivial]
      let s : ℝ := -(dotProduct u v) / t
      have hquad := hpsd.dotProduct_mulVec_nonneg (Sum.elim v fun _ ↦ s)
      simp only [star_trivial] at hquad
      rw [dotProduct_arrowBlock_mulVec] at hquad
      rw [sub_mulVec, dotProduct_sub, dotProduct_smul_vecMulVec_mulVec]
      have htne : t ≠ 0 := htpos.ne'
      have hcomplete : dotProduct v (Y *ᵥ v) - t⁻¹ * (dotProduct u v) ^ 2 =
          dotProduct v (Y *ᵥ v) + 2 * s * dotProduct u v + t * s ^ 2 := by
        dsimp [s]
        field_simp [htne]
        ring
      linarith
  · rintro ⟨hYpsd, hu0, hschur⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_
    simp only [star_trivial]
    have hz : z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun _ ↦ z (Sum.inr ())) := by
      ext x; cases x <;> rfl
    rw [hz, dotProduct_arrowBlock_mulVec]
    set v : Fin n → ℝ := fun i ↦ z (Sum.inl i)
    set s : ℝ := z (Sum.inr ())
    rcases eq_or_lt_of_le ht with rfl | htpos
    · have hu : u = 0 := hu0 rfl
      have hvYv : 0 ≤ dotProduct v (Y *ᵥ v) := by
        simpa using hYpsd.dotProduct_mulVec_nonneg v
      simp [hu, hvYv]
    · have hSpsd := hschur htpos
      have hvSv : 0 ≤ dotProduct v ((Y - t⁻¹ • Matrix.vecMulVec u u) *ᵥ v) := by
        simpa using hSpsd.dotProduct_mulVec_nonneg v
      rw [sub_mulVec, dotProduct_sub, dotProduct_smul_vecMulVec_mulVec] at hvSv
      have hsq : 0 ≤ t * (s + dotProduct u v / t) ^ 2 := mul_nonneg htpos.le (sq_nonneg _)
      have htne : t ≠ 0 := htpos.ne'
      have hid : dotProduct v (Y *ᵥ v) + 2 * s * dotProduct u v + t * s ^ 2 =
          (dotProduct v (Y *ᵥ v) - t⁻¹ * (dotProduct u v) ^ 2) +
            t * (s + dotProduct u v / t) ^ 2 := by
        field_simp [htne]
        ring
      linarith

/-- Frobenius trace-pairing characterization of `arrowBlock Y u t` positive semidefiniteness
when `0 ≤ t` and `(t = 0 → u = 0)`. -/
theorem arrowBlock_posSemidef_iff_forall_trace_nonneg {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.IsSymm) {u : Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t) (hu0 : t = 0 → u = 0) :
    (arrowBlock Y u t).PosSemidef ↔
      ∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef →
        0 ≤ (P * (Y - t⁻¹ • Matrix.vecMulVec u u)).trace := by
  have hSsymm : (Y - t⁻¹ • Matrix.vecMulVec u u).IsSymm := by
    refine hY.sub ((Matrix.IsSymm.ext fun i j ↦ ?_).smul t⁻¹)
    simp [Matrix.vecMulVec_apply, mul_comm]
  rw [posSemidef_arrowBlock_iff hY ht]
  constructor
  · rintro ⟨hYpsd, _, hschur⟩ P hP
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [hu0 rfl, Matrix.vecMulVec_zero, smul_zero, sub_zero, Matrix.trace_mul_comm]
      exact hYpsd.trace_mul_nonneg hP
    · rw [Matrix.trace_mul_comm]
      exact (hschur htpos).trace_mul_nonneg hP
  · intro htr
    have hSpsd : (Y - t⁻¹ • Matrix.vecMulVec u u).PosSemidef := by
      rw [hSsymm.posSemidef_iff_forall_trace_mul_nonneg]
      intro P hP
      rw [Matrix.trace_mul_comm]
      exact htr P hP
    have hYpsd : Y.PosSemidef := by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simpa [hu0 rfl] using hSpsd
      · have hrank : (t⁻¹ • Matrix.vecMulVec u u).PosSemidef :=
          (Matrix.posSemidef_vecMulVec_self_star u).smul (inv_nonneg.mpr htpos.le)
        simpa using hSpsd.add hrank
    exact ⟨hYpsd, hu0, fun _ ↦ hSpsd⟩

/-! ### Conic duality helpers for linear-conic minimax reformulations -/

/-- The inner dual of the whole Hilbert space cone `⊤` is `{0}`. -/
lemma innerDual_top_eq_bot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    ProperCone.innerDual ((⊤ : ProperCone ℝ E) : Set E) = ⊥ := by
  ext y
  rw [ProperCone.mem_innerDual, ProperCone.mem_bot]
  constructor
  · intro hy
    have h1 := hy (x := -y) trivial
    rw [inner_neg_left, Right.nonneg_neg_iff] at h1
    exact inner_self_eq_zero.mp (le_antisymm h1 real_inner_self_nonneg)
  · rintro rfl x _
    simp

/-- Strong conic duality for equality-constrained conic maximization
$\sup \{ \langle c, z \rangle : z \in K,\, A z = b \}$ over a finite-dimensional real Hilbert
space `E` under primal Slater strict feasibility `K.HasPrimalSlater A b`. -/
theorem conic_max_sSup_eq_dual_sInf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (K : ProperCone ℝ E)
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m)) (c : E)
    (hSlater : K.HasPrimalSlater A b)
    (hDualNonempty : ∃ lam : Fin m → ℝ,
      c + ∑ j : Fin m, lam j • A.adjoint (EuclideanSpace.single j 1) ∈ ProperCone.polar K) :
    ∃ lamStar : Fin m → ℝ,
      c + ∑ j : Fin m, lamStar j • A.adjoint (EuclideanSpace.single j 1) ∈ ProperCone.polar K ∧
      sSup {inner ℝ c z | (z : E) (_ : z ∈ K) (_ : A z = b)} =
        - ∑ j : Fin m, lamStar j * b.ofLp j ∧
      sInf {- ∑ j : Fin m, lam j * b.ofLp j | (lam : Fin m → ℝ)
        (_ : c + ∑ j : Fin m, lam j • A.adjoint (EuclideanSpace.single j 1) ∈ ProperCone.polar K)} =
        - ∑ j : Fin m, lamStar j * b.ofLp j := by
  have hAdjSum : ∀ lam : Fin m → ℝ,
      A.adjoint ((WithLp.equiv 2 (Fin m → ℝ)).symm lam) =
        ∑ j : Fin m, lam j • A.adjoint (EuclideanSpace.single j 1) := by
    intro lam
    have hvec : (WithLp.equiv 2 (Fin m → ℝ)).symm lam =
        ∑ j : Fin m, lam j • EuclideanSpace.single j (1 : ℝ) := by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hvec, map_sum]
    simp only [map_smul]
  have hDualMemIff : ∀ lam : Fin m → ℝ,
      (WithLp.equiv 2 (Fin m → ℝ)).symm lam ∈ K.dualFeasible A (-c) ↔
        c + ∑ j : Fin m, lam j • A.adjoint (EuclideanSpace.single j 1) ∈ ProperCone.polar K := by
    intro lam
    rw [K.mem_dualFeasible_iff, ← ProperCone.neg_mem_polar_iff_mem_innerDual, neg_sub,
      hAdjSum, add_comm, sub_neg_eq_add]
  obtain ⟨lam₀, hlam₀⟩ := hDualNonempty
  have hD : (K.dualFeasible A (-c)).Nonempty :=
    ⟨(WithLp.equiv 2 (Fin m → ℝ)).symm lam₀, (hDualMemIff lam₀).mpr hlam₀⟩
  obtain ⟨yStar, hyStarOpt, hyStarEq⟩ :=
    hSlater.exists_isDualOptimal_of_dualFeasible_nonempty hD
  let lamStar : Fin m → ℝ := yStar.ofLp
  have hyStar_eq_symm : (WithLp.equiv 2 (Fin m → ℝ)).symm lamStar = yStar := rfl
  have hlamStarFeas :
      c + ∑ j : Fin m, lamStar j • A.adjoint (EuclideanSpace.single j 1) ∈ ProperCone.polar K :=
    (hDualMemIff lamStar).mp (hyStar_eq_symm.symm ▸ hyStarOpt.1)
  have hInnerBy : inner ℝ b yStar = ∑ j : Fin m, lamStar j * b.ofLp j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, lamStar, mul_comm]
  have hPrimalSetNonempty : {inner ℝ c z | (z : E) (_ : z ∈ K) (_ : A z = b)}.Nonempty := by
    obtain ⟨z₀, hz₀K, hz₀A⟩ := hSlater.primalFeasible_nonempty
    exact ⟨inner ℝ c z₀, z₀, hz₀K, hz₀A, rfl⟩
  have hDualSetNonempty : {- ∑ j : Fin m, lam j * b.ofLp j | (lam : Fin m → ℝ)
      (_ : c + ∑ j : Fin m, lam j • A.adjoint (EuclideanSpace.single j 1) ∈
        ProperCone.polar K)}.Nonempty :=
    ⟨- ∑ j : Fin m, lamStar j * b.ofLp j, lamStar, hlamStarFeas, rfl⟩
  have hWeakBound : ∀ z ∈ K, A z = b → ∀ lam : Fin m → ℝ,
      c + ∑ j : Fin m, lam j • A.adjoint (EuclideanSpace.single j 1) ∈ ProperCone.polar K →
      inner ℝ c z ≤ - ∑ j : Fin m, lam j * b.ofLp j := by
    intro z hzK hzA lam hlam
    have hyFeas : (WithLp.equiv 2 (Fin m → ℝ)).symm lam ∈ K.dualFeasible A (-c) :=
      (hDualMemIff lam).mpr hlam
    have hw := K.weak_duality_of_mem ⟨hzK, hzA⟩ hyFeas
    have hinnerB : inner ℝ b ((WithLp.equiv 2 (Fin m → ℝ)).symm lam) =
        ∑ j : Fin m, lam j * b.ofLp j := by
      simp [PiLp.inner_apply]
    rw [inner_neg_left, hinnerB] at hw
    linarith
  have hPrimalBdd : BddAbove {inner ℝ c z | (z : E) (_ : z ∈ K) (_ : A z = b)} :=
    ⟨- ∑ j : Fin m, lamStar j * b.ofLp j, by
      rintro _ ⟨z, hzK, hzA, rfl⟩
      exact hWeakBound z hzK hzA lamStar hlamStarFeas⟩
  have hDualBdd : BddBelow {- ∑ j : Fin m, lam j * b.ofLp j | (lam : Fin m → ℝ)
      (_ : c + ∑ j : Fin m, lam j • A.adjoint (EuclideanSpace.single j 1) ∈
        ProperCone.polar K)} := by
    obtain ⟨z₀, hz₀K, hz₀A⟩ := hSlater.primalFeasible_nonempty
    exact ⟨inner ℝ c z₀, by
      rintro _ ⟨lam, hlam, rfl⟩
      exact hWeakBound z₀ hz₀K hz₀A lam hlam⟩
  have hsSup_le : sSup {inner ℝ c z | (z : E) (_ : z ∈ K) (_ : A z = b)} ≤
      - ∑ j : Fin m, lamStar j * b.ofLp j :=
    csSup_le hPrimalSetNonempty (by
      rintro _ ⟨z, hzK, hzA, rfl⟩
      exact hWeakBound z hzK hzA lamStar hlamStarFeas)
  have hle_sSup : - ∑ j : Fin m, lamStar j * b.ofLp j ≤
      sSup {inner ℝ c z | (z : E) (_ : z ∈ K) (_ : A z = b)} := by
    by_contra hlt; push Not at hlt
    let s : ℝ := sSup {inner ℝ c z | (z : E) (_ : z ∈ K) (_ : A z = b)}
    have hmem_le : ∀ z ∈ K.primalFeasible A b, (-s : EReal) ≤ (inner ℝ (-c) z : EReal) := by
      intro z ⟨hzK, hzA⟩
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff, inner_neg_left]
      have hle_s : inner ℝ c z ≤ s := le_csSup hPrimalBdd ⟨z, hzK, hzA, rfl⟩
      linarith
    have hp_le : (-s : EReal) ≤ K.primalOptVal A b (-c) :=
      (K.le_primalOptVal_iff).mpr hmem_le
    rw [← hyStarEq, hInnerBy, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hp_le
    linarith
  have hsSup_eq : sSup {inner ℝ c z | (z : E) (_ : z ∈ K) (_ : A z = b)} =
      - ∑ j : Fin m, lamStar j * b.ofLp j :=
    le_antisymm hsSup_le hle_sSup
  have hsInf_eq : sInf {- ∑ j : Fin m, lam j * b.ofLp j | (lam : Fin m → ℝ)
      (_ : c + ∑ j : Fin m, lam j • A.adjoint (EuclideanSpace.single j 1) ∈ ProperCone.polar K)} =
      - ∑ j : Fin m, lamStar j * b.ofLp j :=
    le_antisymm (csInf_le hDualBdd ⟨lamStar, hlamStarFeas, rfl⟩)
      (le_csInf hDualSetNonempty (by
        rintro _ ⟨lam, hlam, rfl⟩
        rw [← hsSup_eq]
        exact csSup_le hPrimalSetNonempty (by
          rintro _ ⟨z, hzK, hzA, rfl⟩
          exact hWeakBound z hzK hzA lam hlam)))
  exact ⟨lamStar, hlamStarFeas, hsSup_eq, hsInf_eq⟩

end Papers.arxiv_2507_02120
