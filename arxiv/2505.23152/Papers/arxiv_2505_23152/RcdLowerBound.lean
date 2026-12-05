module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23152.Diagonalizability
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Almost-Everywhere Convergence Lower Bound for Random Coordinate Descent

This module formalizes Theorem 1 (`thm:rcdlb`), Lemma 2 (`lem:diagineq`, Nesterov 2012 Lemma 1),
and the quadratic-objective convergence corollary (`sec3.tex:126-133`) of `arXiv:2505.23152` under
standard Lean axioms.

## Main declarations

- `rcdExpNormSq_ge_one_sub_inv_pow`: the $\sigma$-independent finite-step lower bound
  $\mathbb{E}[\|x_T\|^2] \ge (1 - \frac{1}{n})^T \|x_0\|^2$ for unit-diagonal positive-definite $A$.
- `posSemidef_le_card_smul_diagPart`: Nesterov's diagonal inequality $X \preceq n\,\mathrm{diag}(X)$
  for every positive-semidefinite $n \times n$ real matrix $X$ (`lem:diagineq`).
- `rcdHatOp`, `rcdHatOp_mono`, `rcdHatOp_le_rcdOp`, `rcdHatOp_pow_le_rcdOp_pow`,
  `rcdHatOp_pow_one`, `rcdExpNormSq_ge_hat_quad`: the auxiliary contraction operator
  $\widehat{\mathcal{M}}_A^{\mathrm{RCD}}(X) = (I - \frac{A}{n})^\top X (I - \frac{A}{n})$ and
  the Loewner domination $(\widehat{\mathcal{M}}_A^{\mathrm{RCD}})^k(X) \preceq
  (\mathcal{M}_A^{\mathrm{RCD}})^k(X)$ (`eq:rcdhat`).
- `rcd_lower_bound_unitDiag`, `rcd_lower_bound`: Theorem 1 (`thm:rcdlb`), showing that for
  Lebesgue almost every $x_0 \in \mathbb{R}^n$, the asymptotic RCD rate exists and is at least
  $\max\{1 - \frac{1}{n}, (1 - \frac{\sigma}{n})^2\}$, first for unit-diagonal positive-definite
  $A$ and then for arbitrary positive-definite $A$ via diagonal scaling.
- `rcd_lower_bound_quadObj`: the function-value corollary for $f(x_T) = \frac{1}{2} x_T^\top A x_T$
  (`sec3.tex:126-133`).

## Source correspondence

Formalizes Section 3.1 (`sec3.tex:16-40`, `thm:rcdlb`), the function-value remark in Section 3.3
(`sec3.tex:126-133`), and Appendix B.1 (`secb.tex:5-115`, `lem:diagineq`, `eq:rcdhat`) of
`arXiv:2505.23152`.

## Formalization Notes

None.
-/

open scoped Matrix MatrixOrder InnerProductSpace BigOperators

namespace Papers.arxiv_2505_23152

public section

variable {n : ℕ}

/-! ### First lower bound: $(1 - 1/n)^T \|x_0\|^2$ (`secb.tex:18-33`) -/

theorem rcdOp_mono (A : Matrix (Fin n) (Fin n) ℝ) {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hXY : (Y - X).PosSemidef) : (rcdOp A Y - rcdOp A X).PosSemidef := by
  rw [← map_sub]
  exact rcdOp_posSemidef A hXY

theorem rcdOp_one_sub_ge_zero [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : IsUnitDiag A) :
    (rcdOp A 1 - (1 - 1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hdiff : rcdOp A 1 - (1 - 1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (n : ℝ)⁻¹ • ((A - 1)ᴴ * (A - 1)) := by
    rw [rcdOp_one_eq_of_isUnitDiag hu hA.isHermitian]
    have hAh : (A - 1)ᴴ = A - 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, hAT,
        Matrix.transpose_one]
    rw [hAh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hn]
    ring
  rw [hdiff]
  exact (Matrix.posSemidef_conjTranspose_mul_self (A - 1)).smul
    (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem rcdOp_pow_one_ge_one_sub_inv_pow [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hu : IsUnitDiag A) (T : ℕ) :
    ((rcdOp A ^ T) 1 - (1 - 1 / (n : ℝ)) ^ T • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hn1
  induction T with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  | succ T ih =>
    have hstep1 : (rcdOp A ((rcdOp A ^ T) 1) -
        (1 - 1 / (n : ℝ)) ^ T • rcdOp A 1).PosSemidef := by
      simpa only [map_smul] using rcdOp_mono A ih
    have hstep2 : ((1 - 1 / (n : ℝ)) ^ T • rcdOp A 1 -
        (1 - 1 / (n : ℝ)) ^ (T + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      have hsc := (rcdOp_one_sub_ge_zero hA hu).smul (pow_nonneg hbase_nn T)
      rw [smul_sub, smul_smul, ← pow_succ] at hsc
      exact hsc
    have hsum := hstep1.add hstep2
    have hcancel : (rcdOp A ((rcdOp A ^ T) 1) - (1 - 1 / (n : ℝ)) ^ T • rcdOp A 1) +
        ((1 - 1 / (n : ℝ)) ^ T • rcdOp A 1 -
          (1 - 1 / (n : ℝ)) ^ (T + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (rcdOp A ^ (T + 1)) 1 -
          (1 - 1 / (n : ℝ)) ^ (T + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [pow_succ' (rcdOp A) T, mul_apply_eq_comp]
      abel
    rwa [hcancel] at hsum

/-- Finite-step $\sigma$-independent lower bound for RCD under unit diagonals (`secb.tex:32`):
$\mathbb{E}[\|x_T\|^2] \ge (1 - \frac{1}{n})^T \|x_0\|^2$. -/
theorem rcdExpNormSq_ge_one_sub_inv_pow [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hu : IsUnitDiag A) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    (1 - 1 / (n : ℝ)) ^ T * ‖x₀‖ ^ 2 ≤ rcdExpNormSq A x₀ T := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (rcdOp_pow_one_ge_one_sub_inv_pow hA hu T)).2 (WithLp.ofLp x₀)
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hpsd
  have hnorm : WithLp.ofLp x₀ ⬝ᵥ WithLp.ofLp x₀ = ‖x₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    simp only [sq]
  rw [← rcdExpNormSq_eq_dotProduct, hnorm] at hpsd
  linarith

/-! ### Nesterov's diagonal inequality (`lem:diagineq`, `secb.tex:36-42`) -/

/-- Nesterov's diagonal inequality (`lem:diagineq`, `secb.tex:36-42`): for every
positive-semidefinite real $n \times n$ matrix $X$, $X \preceq n \cdot \mathrm{diag}(X)$. -/
theorem posSemidef_le_card_smul_diagPart {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    ((n : ℝ) • diagPart X - X).PosSemidef := by
  have hS_tr : (CFC.sqrt X)ᵀ = CFC.sqrt X := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).isHermitian.eq
  have hS_sq : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · have hD : (diagPart X).IsHermitian := (diagPart_posSemidef_of_posSemidef hX).isHermitian
    exact (hD.smul (RCLike.conj_ofReal (n : ℝ))).sub hX.isHermitian
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    have hX_quad : v ⬝ᵥ (X *ᵥ v) =
        ∑ k : Fin n, (∑ i : Fin n, CFC.sqrt X k i * v i) ^ 2 := by
      have hfac : (CFC.sqrt X)ᵀ * CFC.sqrt X = X := by rw [hS_tr, hS_sq]
      calc v ⬝ᵥ (X *ᵥ v)
          = v ⬝ᵥ (((CFC.sqrt X)ᵀ * CFC.sqrt X) *ᵥ v) := by rw [hfac]
        _ = v ⬝ᵥ ((CFC.sqrt X)ᵀ *ᵥ (CFC.sqrt X *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
        _ = (v ᵥ* (CFC.sqrt X)ᵀ) ⬝ᵥ (CFC.sqrt X *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
        _ = (CFC.sqrt X *ᵥ v) ⬝ᵥ (CFC.sqrt X *ᵥ v) := by rw [Matrix.vecMul_transpose]
        _ = ∑ k : Fin n, (∑ i : Fin n, CFC.sqrt X k i * v i) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec, sq]
    have hcs : ∑ k : Fin n, (∑ i : Fin n, CFC.sqrt X k i * v i) ^ 2 ≤
        ∑ k : Fin n, (n : ℝ) * ∑ i : Fin n, (CFC.sqrt X k i * v i) ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin n ↦ CFC.sqrt X k i * v i)
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    have hdiag_quad : v ⬝ᵥ (((n : ℝ) • diagPart X) *ᵥ v) =
        ∑ k : Fin n, (n : ℝ) * ∑ i : Fin n, (CFC.sqrt X k i * v i) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hXii : ∀ i : Fin n, ∑ k : Fin n, (CFC.sqrt X k i * v i) ^ 2 = X i i * v i ^ 2 := by
        intro i
        have hSii : ∑ k : Fin n, CFC.sqrt X k i ^ 2 = X i i := by
          have h := congr_fun (congr_fun hS_sq i) i
          rw [Matrix.mul_apply] at h
          rw [← h]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hki := congr_fun (congr_fun hS_tr i) k
          simp only [Matrix.transpose_apply] at hki
          rw [sq, ← hki]
        calc ∑ k : Fin n, (CFC.sqrt X k i * v i) ^ 2
            = (∑ k : Fin n, CFC.sqrt X k i ^ 2) * v i ^ 2 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ mul_pow _ _ 2
          _ = X i i * v i ^ 2 := by rw [hSii]
      simp_rw [hXii]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, diagPart_def]
      congr 1
      simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hX_quad, hdiag_quad]
    exact hcs

/-! ### Auxiliary operator $\widehat{\mathcal{M}}_A^{\mathrm{RCD}}$ (`eq:rcdhat`) -/

/-- The auxiliary contraction operator
$\widehat{\mathcal{M}}_A^{\mathrm{RCD}}(X) = (I - \frac{A}{n})^\top X (I - \frac{A}{n})$
(`secb.tex:45`). -/
noncomputable def rcdHatOp (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℝ (Matrix (Fin n) (Fin n) ℝ) where
  toFun X := (1 - (n : ℝ)⁻¹ • A)ᵀ * X * (1 - (n : ℝ)⁻¹ • A)
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem rcdHatOp_apply (A X : Matrix (Fin n) (Fin n) ℝ) :
    rcdHatOp A X = (1 - (n : ℝ)⁻¹ • A)ᵀ * X * (1 - (n : ℝ)⁻¹ • A) := by rfl

theorem rcdHatOp_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) : (rcdHatOp A X).PosSemidef := by
  rw [rcdHatOp_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hX.conjTranspose_mul_mul_same (1 - (n : ℝ)⁻¹ • A)

theorem rcdHatOp_mono (A : Matrix (Fin n) (Fin n) ℝ) {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hXY : (Y - X).PosSemidef) : (rcdHatOp A Y - rcdHatOp A X).PosSemidef := by
  rw [← map_sub]
  exact rcdHatOp_posSemidef A hXY

theorem rcdHatOp_le_rcdOp [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hu : IsUnitDiag A)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    (rcdOp A X - rcdHatOp A X).PosSemidef := by
  rw [rcdOp_eq_of_isUnitDiag hu X, rcdHatOp_apply, add_sub_cancel_left]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (sq_nonneg _))
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_le_card_smul_diagPart hX).conjTranspose_mul_mul_same A

/-- Loewner domination (`eq:rcdhat`): for unit-diagonal $A$, positive-semidefinite $X$, and every
$k \in \mathbb{N}$, $(\widehat{\mathcal{M}}_A^{\mathrm{RCD}})^k(X) \preceq
(\mathcal{M}_A^{\mathrm{RCD}})^k(X)$. -/
theorem rcdHatOp_pow_le_rcdOp_pow [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hu : IsUnitDiag A)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (k : ℕ) :
    ((rcdOp A ^ k) X - (rcdHatOp A ^ k) X).PosSemidef := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, sub_self]
    exact Matrix.PosSemidef.zero
  | succ k ih =>
    have h1 : (rcdOp A ((rcdOp A ^ k) X) - rcdHatOp A ((rcdOp A ^ k) X)).PosSemidef :=
      rcdHatOp_le_rcdOp hu (rcdOp_pow_posSemidef A hX k)
    have h2 : (rcdHatOp A ((rcdOp A ^ k) X) - rcdHatOp A ((rcdHatOp A ^ k) X)).PosSemidef :=
      rcdHatOp_mono A ih
    have hsum := h1.add h2
    have hcancel : (rcdOp A ((rcdOp A ^ k) X) - rcdHatOp A ((rcdOp A ^ k) X)) +
        (rcdHatOp A ((rcdOp A ^ k) X) - rcdHatOp A ((rcdHatOp A ^ k) X)) =
        (rcdOp A ^ (k + 1)) X - (rcdHatOp A ^ (k + 1)) X := by
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      abel
    rwa [hcancel] at hsum

theorem rcdHatOp_pow_one {A : Matrix (Fin n) (Fin n) ℝ} (hsym : A.IsHermitian) (T : ℕ) :
    (rcdHatOp A ^ T) 1 = (1 - (n : ℝ)⁻¹ • A) ^ (2 * T) := by
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsym.eq
  have hBT : (1 - (n : ℝ)⁻¹ • A)ᵀ = 1 - (n : ℝ)⁻¹ • A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hAT]
  induction T with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, mul_zero]
  | succ T ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, rcdHatOp_apply, hBT]
    have hexp : 2 * (T + 1) = (2 * T + 1) + 1 := by omega
    rw [hexp, pow_succ, pow_succ']

theorem rcdExpNormSq_ge_hat_quad [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : IsUnitDiag A) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    WithLp.ofLp x₀ ⬝ᵥ (((1 - (n : ℝ)⁻¹ • A) ^ (2 * T)) *ᵥ WithLp.ofLp x₀) ≤
      rcdExpNormSq A x₀ T := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (rcdHatOp_pow_le_rcdOp_pow hu Matrix.PosSemidef.one T)).2 (WithLp.ofLp x₀)
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hpsd
  rw [← rcdExpNormSq_eq_dotProduct, rcdHatOp_pow_one hA.isHermitian T] at hpsd
  linarith

/-! ### Eigenvector projection and pointwise asymptotic lower bound (`secb.tex:81-114`) -/

private theorem toEuclideanLin_one_sub_smul_pow_eigenvectorBasis {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) (m : ℕ) :
    ((1 - (n : ℝ)⁻¹ • A) ^ m).toEuclideanLin (hA.eigenvectorBasis i) =
      (1 - hA.eigenvalues i / (n : ℝ)) ^ m • hA.eigenvectorBasis i := by
  have hstep : (1 - (n : ℝ)⁻¹ • A).toEuclideanLin (hA.eigenvectorBasis i) =
      (1 - hA.eigenvalues i / (n : ℝ)) • hA.eigenvectorBasis i := by
    have hlin : (1 - (n : ℝ)⁻¹ • A).toEuclideanLin (hA.eigenvectorBasis i) =
        hA.eigenvectorBasis i - (n : ℝ)⁻¹ • A.toEuclideanLin (hA.eigenvectorBasis i) := by
      apply WithLp.ofLp_injective 2
      change (1 - (n : ℝ)⁻¹ • A) *ᵥ (hA.eigenvectorBasis i).ofLp =
        (hA.eigenvectorBasis i).ofLp - (n : ℝ)⁻¹ • (A *ᵥ (hA.eigenvectorBasis i).ofLp)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hlin, hA.toEuclideanLin_eigenvectorBasis i, smul_smul, sub_smul, one_smul,
      RCLike.ofReal_real_eq_id, id_eq, div_eq_inv_mul]
  induction m with
  | zero =>
    simp only [pow_zero, one_smul]
    apply WithLp.ofLp_injective 2
    change (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (hA.eigenvectorBasis i).ofLp =
      (hA.eigenvectorBasis i).ofLp
    rw [Matrix.one_mulVec]
  | succ m ih =>
    have hmul : ((1 - (n : ℝ)⁻¹ • A) ^ (m + 1)).toEuclideanLin (hA.eigenvectorBasis i) =
        (1 - (n : ℝ)⁻¹ • A).toEuclideanLin
          (((1 - (n : ℝ)⁻¹ • A) ^ m).toEuclideanLin (hA.eigenvectorBasis i)) := by
      apply WithLp.ofLp_injective 2
      change ((1 - (n : ℝ)⁻¹ • A) ^ (m + 1)) *ᵥ _ =
        (1 - (n : ℝ)⁻¹ • A) *ᵥ (((1 - (n : ℝ)⁻¹ • A) ^ m) *ᵥ _)
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hmul, ih, map_smul, hstep, smul_smul, ← pow_succ]

private theorem tendsto_const_rpow_inv' {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℕ ↦ c ^ ((T : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun T : ℕ ↦ ((T : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow hinv (Or.inl hc.ne')

/-- Pointwise asymptotic RCD lower bound for any unit-diagonal positive-definite Hessian $A$ and
any initial point $x_0$ having nonzero inner product with a minimum-eigenvalue eigenvector of
$A$. -/
theorem rcd_pointwise_lower_bound_of_inner_ne_zero [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hu : IsUnitDiag A) {i₀ : Fin n}
    (hi₀ : hA.isHermitian.eigenvalues i₀ = sigmaParam A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx_inner : ⟪hA.isHermitian.eigenvectorBasis i₀, x₀⟫_ℝ ≠ 0)
    {L : ℝ}
    (hL : Filter.Tendsto (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
      Filter.atTop (nhds L)) :
    max (1 - 1 / (n : ℝ)) ((1 - sigmaParam A / (n : ℝ)) ^ 2) ≤ L := by
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hx_inner
    exact hx_inner rfl
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hbase1_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hn1
  have hlb1 : 1 - 1 / (n : ℝ) ≤ L := by
    refine ge_of_tendsto hL ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (1 - 1 / (n : ℝ)) ^ T ≤ rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2 := by
      rw [le_div_iff₀ hnorm_pos]
      exact rcdExpNormSq_ge_one_sub_inv_pow hA hu x₀ T
    have hpow := Real.rpow_le_rpow (pow_nonneg hbase1_nn T) hdiv
      (inv_nonneg.mpr (Nat.cast_nonneg T))
    have hsimp : ((1 - 1 / (n : ℝ)) ^ T) ^ ((T : ℝ)⁻¹) = 1 - 1 / (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase1_nn, mul_inv_cancel₀ hTne, Real.rpow_one]
    rwa [hsimp] at hpow
  set b := hA.isHermitian.eigenvectorBasis
  let c : Fin n → ℝ := fun i ↦ ⟪b i, x₀⟫_ℝ
  have hquad_spec : ∀ T : ℕ,
      WithLp.ofLp x₀ ⬝ᵥ (((1 - (n : ℝ)⁻¹ • A) ^ (2 * T)) *ᵥ WithLp.ofLp x₀) =
        ∑ i : Fin n, (c i) ^ 2 * (1 - hA.isHermitian.eigenvalues i / (n : ℝ)) ^ (2 * T) := by
    intro T
    have h1 : WithLp.ofLp x₀ ⬝ᵥ (((1 - (n : ℝ)⁻¹ • A) ^ (2 * T)) *ᵥ WithLp.ofLp x₀) =
        ⟪x₀, ((1 - (n : ℝ)⁻¹ • A) ^ (2 * T)).toEuclideanLin x₀⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [h1]
    have hx_decomp : x₀ = ∑ i : Fin n, c i • b i := (b.sum_repr' x₀).symm
    have hBx : ((1 - (n : ℝ)⁻¹ • A) ^ (2 * T)).toEuclideanLin x₀ =
        ∑ i : Fin n, (c i * (1 - hA.isHermitian.eigenvalues i / (n : ℝ)) ^ (2 * T)) • b i := by
      conv_lhs => rw [hx_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, toEuclideanLin_one_sub_smul_pow_eigenvectorBasis hA.isHermitian i (2 * T),
        smul_smul]
    rw [hBx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm (b i) x₀]
    change c i * (1 - hA.isHermitian.eigenvalues i / (n : ℝ)) ^ (2 * T) * c i = _
    ring
  set d₀ := (c i₀) ^ 2 / ‖x₀‖ ^ 2
  have hd₀_pos : 0 < d₀ := div_pos (sq_pos_of_ne_zero hx_inner) hnorm_pos
  have hsingle : ∀ T : ℕ,
      d₀ * ((1 - sigmaParam A / (n : ℝ)) ^ 2) ^ T ≤ rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2 := by
    intro T
    have hterm_nn : ∀ i ∈ Finset.univ,
        0 ≤ (c i) ^ 2 * (1 - hA.isHermitian.eigenvalues i / (n : ℝ)) ^ (2 * T) := fun i _ ↦ by
      rw [pow_mul]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) T)
    have hge := Finset.single_le_sum hterm_nn (Finset.mem_univ i₀)
    rw [hi₀, pow_mul] at hge
    have hle := hge.trans ((hquad_spec T).symm.le.trans (rcdExpNormSq_ge_hat_quad hA hu x₀ T))
    calc d₀ * ((1 - sigmaParam A / (n : ℝ)) ^ 2) ^ T
        = (c i₀) ^ 2 * ((1 - sigmaParam A / (n : ℝ)) ^ 2) ^ T / ‖x₀‖ ^ 2 := by
            simp only [d₀]; ring
      _ ≤ rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2 := div_le_div_of_nonneg_right hle hnorm_pos.le
  have hlb2 : (1 - sigmaParam A / (n : ℝ)) ^ 2 ≤ L := by
    have hlow_lim : Filter.Tendsto
        (fun T : ℕ ↦ d₀ ^ ((T : ℝ)⁻¹) * (1 - sigmaParam A / (n : ℝ)) ^ 2)
        Filter.atTop (nhds ((1 - sigmaParam A / (n : ℝ)) ^ 2)) := by
      simpa only [one_mul] using (tendsto_const_rpow_inv' hd₀_pos).mul_const _
    refine le_of_tendsto_of_tendsto' hlow_lim hL fun T ↦ ?_
    by_cases hT0 : T = 0
    · subst hT0
      have h1 : (rcdExpNormSq A x₀ 0 / ‖x₀‖ ^ 2) ^ ((0 : ℕ) : ℝ)⁻¹ = 1 := by simp
      have h2 : d₀ ^ ((0 : ℕ) : ℝ)⁻¹ * (1 - sigmaParam A / (n : ℝ)) ^ 2 =
          (1 - sigmaParam A / (n : ℝ)) ^ 2 := by simp
      rw [h1, h2]
      have hsig_pos : 0 < sigmaParam A := sigmaParam_pos hA
      have hsig_le : sigmaParam A ≤ 1 := sigmaParam_le_one hA
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le
      have hdiv_nn : 0 ≤ sigmaParam A / (n : ℝ) := div_nonneg hsig_pos.le (by positivity)
      have hdiv_le : sigmaParam A / (n : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    · have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0
      have hpow := Real.rpow_le_rpow
        (mul_nonneg hd₀_pos.le (pow_nonneg (sq_nonneg _) T)) (hsingle T)
        (inv_nonneg.mpr (Nat.cast_nonneg T))
      rw [Real.mul_rpow hd₀_pos.le (pow_nonneg (sq_nonneg _) T),
        ← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _), mul_inv_cancel₀ hTne,
        Real.rpow_one] at hpow
      exact hpow
  exact max_le hlb1 hlb2

/-! ### Almost-everywhere RCD lower bounds (`thm:rcdlb`) -/

private theorem ae_inner_ne_zero_of_ne_zero {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume, ⟪u, x₀⟫_ℝ ≠ 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : u ∈ H := htop.symm ▸ Submodule.mem_top
    have h0 : ⟪u, u⟫_ℝ = 0 := hmem
    exact hu (inner_self_eq_zero.mp h0)
  have hvol : MeasureTheory.volume (H : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume H hH_ne_top
  rw [MeasureTheory.ae_iff]
  convert hvol using 2
  ext x
  simp [H]

/-- Asymptotic RCD lower bound (`thm:rcdlb`) for unit-diagonal positive-definite Hessians $A$: for
Lebesgue almost every initial point $x_0 \in \mathbb{R}^n$, the asymptotic RCD convergence rate
exists and is at least $\max\{1 - \frac{1}{n}, (1 - \frac{\sigma}{n})^2\}$. -/
theorem rcd_lower_bound_unitDiag [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : IsUnitDiag A) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      x₀ ≠ 0 ∧ ∃ L : ℝ,
        Filter.Tendsto (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
          Filter.atTop (nhds L) ∧
        max (1 - 1 / (n : ℝ)) ((1 - sigmaParam A / (n : ℝ)) ^ 2) ≤ L := by
  obtain ⟨i₀, hi₀⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  have hi₀_sig : hA.isHermitian.eigenvalues i₀ = sigmaParam A := by
    rw [hi₀, sigmaParam_eq_minEigenvalue_of_isUnitDiag hA hu]
  have hv_ne : hA.isHermitian.eigenvectorBasis i₀ ≠ 0 := by
    intro h0
    have h1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 i₀
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  filter_upwards [ae_inner_ne_zero_of_ne_zero hv_ne] with x₀ hx_inner
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hx_inner
    exact hx_inner rfl
  obtain ⟨L, _, hL⟩ := rcd_asymp_rate_exists hA hx₀
  exact ⟨hx₀, L, hL,
    rcd_pointwise_lower_bound_of_inner_ne_zero hA hu hi₀_sig hx_inner hL⟩

/-- Asymptotic RCD lower bound (`thm:rcdlb`) for arbitrary positive-definite Hessians $A$: via
diagonal scaling $D^{1/2}$ to `scaledHessian A`, for Lebesgue almost every $x_0 \in \mathbb{R}^n$,
the asymptotic RCD convergence rate exists and is at least
$\max\{1 - \frac{1}{n}, (1 - \frac{\sigma}{n})^2\}$. -/
theorem rcd_lower_bound [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      x₀ ≠ 0 ∧ ∃ L : ℝ,
        Filter.Tendsto (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
          Filter.atTop (nhds L) ∧
        max (1 - 1 / (n : ℝ)) ((1 - sigmaParam A / (n : ℝ)) ^ 2) ≤ L := by
  set As := scaledHessian A
  have hAs_pd : As.PosDef := scaledHessian_posDef hA
  have hAs_u : IsUnitDiag As := scaledHessian_isUnitDiag hA
  have hsig_eq : sigmaParam As = sigmaParam A := by
    rw [sigmaParam_eq_minEigenvalue_of_isUnitDiag hAs_pd hAs_u,
      sigmaParam_eq_minEigenvalue_scaled hA]
  let d : Fin n → ℝ := fun i ↦ Real.sqrt (A i i)
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ Real.sqrt_pos.mpr hA.diag_pos
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i ↦ (hd_pos i).ne'
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
  set dMin := Finset.univ.inf' hne_univ d
  set dMax := Finset.univ.sup' hne_univ d
  have hdMin_pos : 0 < dMin := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hd_pos i
  have hdMax_pos : 0 < dMax :=
    lt_of_lt_of_le (hd_pos ⟨0, NeZero.pos n⟩) (Finset.le_sup' d (Finset.mem_univ _))
  have hD_norm_bounds : ∀ z : EuclideanSpace ℝ (Fin n),
      dMin ^ 2 * ‖z‖ ^ 2 ≤ ‖D.toEuclideanLin z‖ ^ 2 ∧
        ‖D.toEuclideanLin z‖ ^ 2 ≤ dMax ^ 2 * ‖z‖ ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    have hDz : ∀ i : Fin n, ‖D.toEuclideanLin z i‖ ^ 2 = d i ^ 2 * ‖z i‖ ^ 2 := by
      intro i
      have hi : D.toEuclideanLin z i = d i * z i := by
        change (Matrix.diagonal d *ᵥ WithLp.ofLp z) i = d i * z i
        simp [Matrix.mulVec_diagonal]
      rw [hi, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    simp_rw [hDz]
    constructor
    · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hle : dMin ≤ d i := Finset.inf'_le d (Finset.mem_univ i)
      nlinarith [hdMin_pos]
    · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hle : d i ≤ dMax := Finset.le_sup' d (Finset.mem_univ i)
      nlinarith [hd_pos i]
  obtain ⟨i₀, hi₀⟩ := hAs_pd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  have hi₀_sig : hAs_pd.isHermitian.eigenvalues i₀ = sigmaParam As := by
    rw [hi₀, sigmaParam_eq_minEigenvalue_of_isUnitDiag hAs_pd hAs_u]
  set v₁ := hAs_pd.isHermitian.eigenvectorBasis i₀
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have h1 : ‖v₁‖ = 1 := hAs_pd.isHermitian.eigenvectorBasis.orthonormal.1 i₀
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  set u := D.toEuclideanLin v₁
  have hu_ne : u ≠ 0 := by
    intro h0
    have hlow : dMin ^ 2 * ‖v₁‖ ^ 2 ≤ ‖u‖ ^ 2 := (hD_norm_bounds v₁).1
    rw [h0, norm_zero, zero_pow two_ne_zero] at hlow
    have hv_pos : 0 < dMin ^ 2 * ‖v₁‖ ^ 2 :=
      mul_pos (sq_pos_of_pos hdMin_pos) (sq_pos_of_pos (norm_pos_iff.mpr hv₁_ne))
    linarith
  have hu_inner : ∀ x₀ : EuclideanSpace ℝ (Fin n), ⟪u, x₀⟫_ℝ = ⟪v₁, D.toEuclideanLin x₀⟫_ℝ := by
    intro x₀
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change WithLp.ofLp x₀ ⬝ᵥ (D *ᵥ WithLp.ofLp v₁) = (D *ᵥ WithLp.ofLp x₀) ⬝ᵥ WithLp.ofLp v₁
    have hDT : Dᵀ = D := Matrix.diagonal_transpose d
    calc WithLp.ofLp x₀ ⬝ᵥ (D *ᵥ WithLp.ofLp v₁)
        = (WithLp.ofLp x₀ ᵥ* D) ⬝ᵥ WithLp.ofLp v₁ := Matrix.dotProduct_mulVec _ _ _
      _ = (WithLp.ofLp x₀ ᵥ* Dᵀ) ⬝ᵥ WithLp.ofLp v₁ := by rw [hDT]
      _ = (D *ᵥ WithLp.ofLp x₀) ⬝ᵥ WithLp.ofLp v₁ := by rw [Matrix.vecMul_transpose]
  filter_upwards [ae_inner_ne_zero_of_ne_zero hu_ne] with x₀ hx_inner
  rw [hu_inner x₀] at hx_inner
  set y₀ := D.toEuclideanLin x₀
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hx_inner
    exact hx_inner rfl
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    apply hy₀_ne
    simp [y₀, h0]
  obtain ⟨L, _, hL_y⟩ := rcd_asymp_rate_exists hAs_pd hy₀_ne
  have hlb_y : max (1 - 1 / (n : ℝ)) ((1 - sigmaParam A / (n : ℝ)) ^ 2) ≤ L := by
    rw [← hsig_eq]
    exact rcd_pointwise_lower_bound_of_inner_ne_zero hAs_pd hAs_u hi₀_sig hx_inner hL_y
  have hexp_bounds : ∀ T : ℕ,
      dMin ^ 2 * rcdExpNormSq A x₀ T ≤ rcdExpNormSq As y₀ T ∧
        rcdExpNormSq As y₀ T ≤ dMax ^ 2 * rcdExpNormSq A x₀ T := by
    intro T
    rw [rcdExpNormSq_def, rcdExpNormSq_def, unifExpect_def, unifExpect_def]
    have hcard_nn : 0 ≤ (Fintype.card (Fin T → Fin n) : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hconj : ∀ ω : Fin T → Fin n,
        rcdIterate As y₀ ω = D.toEuclideanLin (rcdIterate A x₀ ω) := fun ω ↦ by
      simpa only [As, scaledHessian_def, y₀, D, d] using rcdIterate_diag_conj A hd_ne x₀ ω
    constructor
    · calc dMin ^ 2 * ((Fintype.card (Fin T → Fin n) : ℝ)⁻¹ * ∑ ω, ‖rcdIterate A x₀ ω‖ ^ 2)
          = (Fintype.card (Fin T → Fin n) : ℝ)⁻¹ *
              ∑ ω, dMin ^ 2 * ‖rcdIterate A x₀ ω‖ ^ 2 := by rw [← Finset.mul_sum]; ring
        _ ≤ (Fintype.card (Fin T → Fin n) : ℝ)⁻¹ * ∑ ω, ‖rcdIterate As y₀ ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ω _ ↦ by
                rw [hconj ω]; exact (hD_norm_bounds (rcdIterate A x₀ ω)).1) hcard_nn
    · calc (Fintype.card (Fin T → Fin n) : ℝ)⁻¹ * ∑ ω, ‖rcdIterate As y₀ ω‖ ^ 2
          ≤ (Fintype.card (Fin T → Fin n) : ℝ)⁻¹ *
              ∑ ω, dMax ^ 2 * ‖rcdIterate A x₀ ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ω _ ↦ by
                rw [hconj ω]; exact (hD_norm_bounds (rcdIterate A x₀ ω)).2) hcard_nn
        _ = dMax ^ 2 * ((Fintype.card (Fin T → Fin n) : ℝ)⁻¹ * ∑ ω, ‖rcdIterate A x₀ ω‖ ^ 2) := by
            rw [← Finset.mul_sum]; ring
  have hnorm_x_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀_ne)
  have hnorm_y_pos : 0 < ‖y₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy₀_ne)
  set c₁ := ‖y₀‖ ^ 2 / (dMax ^ 2 * ‖x₀‖ ^ 2)
  set c₂ := ‖y₀‖ ^ 2 / (dMin ^ 2 * ‖x₀‖ ^ 2)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hL_x : Filter.Tendsto (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
      Filter.atTop (nhds L) := by
    refine tendsto_rpow_inv_of_const_bounds hc₁ hc₂
      (fun T ↦ div_nonneg (rcdExpNormSq_nonneg As y₀ T) hnorm_y_pos.le)
      (fun T ↦ ?_) (fun T ↦ ?_) hL_y
    · have h := (hexp_bounds T).2
      calc c₁ * (rcdExpNormSq As y₀ T / ‖y₀‖ ^ 2)
          = rcdExpNormSq As y₀ T / (dMax ^ 2 * ‖x₀‖ ^ 2) := by
              simp only [c₁]; field_simp [hnorm_y_pos.ne', hnorm_x_pos.ne', hdMax_pos.ne']
        _ ≤ (dMax ^ 2 * rcdExpNormSq A x₀ T) / (dMax ^ 2 * ‖x₀‖ ^ 2) :=
              div_le_div_of_nonneg_right h (by positivity)
        _ = rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2 := by
              field_simp [hdMax_pos.ne', hnorm_x_pos.ne']
    · have h := (hexp_bounds T).1
      calc rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2
          = (dMin ^ 2 * rcdExpNormSq A x₀ T) / (dMin ^ 2 * ‖x₀‖ ^ 2) := by
              field_simp [hdMin_pos.ne', hnorm_x_pos.ne']
        _ ≤ rcdExpNormSq As y₀ T / (dMin ^ 2 * ‖x₀‖ ^ 2) :=
              div_le_div_of_nonneg_right h (by positivity)
        _ = c₂ * (rcdExpNormSq As y₀ T / ‖y₀‖ ^ 2) := by
              simp only [c₂]; field_simp [hnorm_y_pos.ne', hnorm_x_pos.ne', hdMin_pos.ne']
  exact ⟨hx₀_ne, L, hL_x, hlb_y⟩

/-- Function-value counterpart of the asymptotic RCD lower bound (`thm:rcdlb`, `sec3.tex:126-133`):
for any positive-definite Hessian $A$ and Lebesgue almost every $x_0 \in \mathbb{R}^n$, the
asymptotic RCD convergence rate for $f(x_T) = \frac{1}{2} x_T^\top A x_T$ exists and satisfies
the same lower bound $\max\{1 - \frac{1}{n}, (1 - \frac{\sigma}{n})^2\}$. -/
theorem rcd_lower_bound_quadObj [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      x₀ ≠ 0 ∧ ∃ L : ℝ,
        Filter.Tendsto (fun T : ℕ ↦ (rcdExpQuad A A x₀ T / quadObj A x₀) ^ ((T : ℝ)⁻¹))
          Filter.atTop (nhds L) ∧
        max (1 - 1 / (n : ℝ)) ((1 - sigmaParam A / (n : ℝ)) ^ 2) ≤ L := by
  filter_upwards [rcd_lower_bound hA] with x₀ ⟨hx₀, L, hL, hlb⟩
  exact ⟨hx₀, L, (rcd_asymp_rate_quadObj_iff hA hx₀ L).mp hL, hlb⟩

end

end Papers.arxiv_2505_23152
