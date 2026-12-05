module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Counting Matrices in SL3(Z)
   with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds",
   arXiv:2507.15129, https://arxiv.org/abs/2507.15129. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2507_15129.MixedCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Unipotent Cubic Polynomial $(x - 1)^3$ and Main Rank-3 Counting Results

This module formalizes Sections 1, 3, 4, and Remark 5.2 of Igor Rivin, *Counting Matrices in
$\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial: Preliminary Upper
Bounds* (`arXiv:2507.15129`).

## Main declarations

* `Papers.arxiv_2507_15129.exists_sl3_conj_unipotentUpperTri`: proves the Section 3.1 normal-form
  reduction that every $A \in \mathrm{SL}_3(\mathbb{Z})$ with characteristic polynomial $(x - 1)^3$
  is integrally conjugate in $\mathrm{SL}_3(\mathbb{Z})$ to $U(a, b, c)$, together with the
  nilpotent index identity `(unipotentUpperTriMat a b c - 1) ^ 3 = 0` and the rank-1 nilpotent
  criterion `(unipotentUpperTriMat a b c - 1) ^ 2 = 0 ↔ a * c = 0`.
* `Papers.arxiv_2507_15129.lowerUnipotent3_conj_unipotentUpperTri_apply`,
  `Papers.arxiv_2507_15129.not_literal_lem_poly_unip`,
  `Papers.arxiv_2507_15129.lower_entries_unipotentConj_zero_abc`, and
  `Papers.arxiv_2507_15129.repaired_lem_poly_unip`: establish the exact polynomial structure of
  $L U(a, b, c) L^{-1}$, refute both halves of `lem:poly-unip`, and prove the sharp total-degree
  bound $\le 4$.
* `Papers.arxiv_2507_15129.not_literal_lem_height_unip` and
  `Papers.arxiv_2507_15129.repaired_lem_height_unip`: refute the literal height bounds of
  `lem:height-unip` (even when $|a| + |c| > 0$) and establish the valid entrywise inequalities.
* `Papers.arxiv_2507_15129.unipotent3_count_lower_bound_log`,
  `Papers.arxiv_2507_15129.not_literal_prop_unipotent_bound`, and
  `Papers.arxiv_2507_15129.not_literal_thm_main`: prove
  $N_{(x-1)^3}(H) \ge \frac{1}{48} H^3 \log H$ for $H \ge 3$, refuting `prop:unipotent-bound` and
  `thm:main`.

## Source correspondence

* `main.tex` lines 79--86 (`thm:main`).
* `main.tex` lines 229--276 (`lem:poly-unip`, `lem:height-unip`,
  `prop:unipotent-bound`, Section 4, Remark 5.2).

## Formalization Notes

See `README.md#formalization-notes` for full details on `thm:main`, `lem:poly-unip`,
`lem:height-unip`, and `prop:unipotent-bound`.
-/

public section

namespace Papers.arxiv_2507_15129

open Matrix Polynomial Filter Asymptotics

/-! ### Section 3.1: Upper unitriangular normal form and nilpotent index -/

/-- Every $A \in \mathrm{SL}_3(\mathbb{Z})$ with characteristic polynomial $(x - 1)^3$ is
conjugate in $\mathrm{SL}_3(\mathbb{Z})$ to $U(a, b, c)$ for some $a, b, c \in \mathbb{Z}$. -/
theorem exists_sl3_conj_unipotentUpperTri (A : SpecialLinearGroup (Fin 3) ℤ)
    (hchar : (A : Matrix (Fin 3) (Fin 3) ℤ).charpoly = unipotentCubicPoly) :
    ∃ a b c : ℤ, IsIntegrallyConjugate A (unipotentUpperTri a b c) := by
  let μ : Fin 3 → ℤ := ![1, 1, 1]
  have hprod : (A : Matrix (Fin 3) (Fin 3) ℤ).charpoly = ∏ i : Fin 3, (X - C (μ i)) := by
    rw [hchar, unipotentCubicPoly_def, Fin.prod_univ_three]
    dsimp [μ]
    simp only [map_one]
    ring
  obtain ⟨P, htri, hdiag⟩ := exists_sl_conj_upperTriangular_of_charpoly_prod A μ hprod
  let U : Matrix (Fin 3) (Fin 3) ℤ := ((P * A * P⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ)
  refine ⟨U 0 1, U 0 2, U 1 2, isIntegrallyConjugate_iff.mpr ⟨P, ?_⟩⟩
  apply Subtype.ext
  rw [coe_unipotentUpperTri]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [μ] using hdiag 0
  · simp [U]
  · simp [U]
  · simpa using htri (by decide : (0 : Fin 3) < 1)
  · simpa [μ] using hdiag 1
  · simp [U]
  · simpa using htri (by decide : (0 : Fin 3) < 2)
  · simpa using htri (by decide : (1 : Fin 3) < 2)
  · simpa [μ] using hdiag 2

/-- For every $a, b, c \in \mathbb{Z}$, $N = U(a, b, c) - I_3$ satisfies $N^3 = 0$
(`main.tex` line 230). -/
theorem unipotentUpperTriMat_sub_one_pow_three (a b c : ℤ) :
    (unipotentUpperTriMat a b c - 1) ^ 3 = 0 := by
  rw [pow_three]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Characterization of the codimension-1 nilpotent-index-2 locus $N^2 = 0$ inside $U(a, b, c)$
(`main.tex` Remark 5.2, line 273): $(U(a, b, c) - I_3)^2 = 0$ if and only if $a c = 0$. -/
theorem unipotentUpperTriMat_sub_one_sq_eq_zero_iff (a b c : ℤ) :
    (unipotentUpperTriMat a b c - 1) ^ 2 = 0 ↔ a * c = 0 := by
  rw [sq]
  constructor
  · intro h
    have h02 := congrArg (fun M ↦ M 0 2) h
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h02
  · intro hac
    refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hac
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Section 3.2: Polynomial structure under lower unipotent conjugation (`lem:poly-unip`) -/

/-- Explicit 9-entry matrix of $L(u, v, w) U(a, b, c) L(u, v, w)^{-1}$. -/
def unipotentLowerConjExplicit (a b c u v w : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - a * u + b * (u * w - v)
    | 0, 1 => a - b * w
    | 0, 2 => b
    | 1, 0 => -a * u ^ 2 + (b * u + c) * (u * w - v)
    | 1, 1 => 1 + a * u - w * (b * u + c)
    | 1, 2 => b * u + c
    | 2, 0 => -a * u * v + (u * w - v) * (b * v + c * w)
    | 2, 1 => a * v - w * (b * v + c * w)
    | 2, 2 => 1 + b * v + c * w

/-- Exact identity $L(u, v, w) U(a, b, c) L(u, v, w)^{-1} = \mathrm{unipotentLowerConjExplicit}$. -/
theorem lowerUnipotent3_conj_unipotentUpperTri_apply (a b c u v w : ℤ) :
    ((lowerUnipotent3 u v w * unipotentUpperTri a b c * (lowerUnipotent3 u v w)⁻¹ :
      SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      unipotentLowerConjExplicit a b c u v w := by
  rw [inv_lowerUnipotent3]
  simp only [SpecialLinearGroup.coe_mul, coe_lowerUnipotent3, coe_unipotentUpperTri]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp only [unipotentLowerConjExplicit, Matrix.of_apply, lowerUnipotent3Mat_apply,
      unipotentUpperTriMat_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring

private noncomputable def unipLmv : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) ℤ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => MvPolynomial.X 3 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => MvPolynomial.X 4 | 2, 1 => MvPolynomial.X 5 | 2, 2 => 1

private noncomputable def unipUmv : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) ℤ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => MvPolynomial.X 0 | 0, 2 => MvPolynomial.X 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => MvPolynomial.X 2
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

private noncomputable def unipLimv : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) ℤ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => -MvPolynomial.X 3 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4
    | 2, 1 => -MvPolynomial.X 5 | 2, 2 => 1

/-- Generic $3 \times 3$ matrix of multivariate polynomials in $(a, b, c, u_{21}, u_{31}, u_{32})$
representing $L(u_{21}, u_{31}, u_{32}) U(a, b, c) L(u_{21}, u_{31}, u_{32})^{-1}$ over
`MvPolynomial (Fin 6) ℤ`. -/
noncomputable def unipotentConjMvPoly : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) ℤ) :=
  unipLmv * unipUmv * unipLimv

/-- Evaluating `unipotentConjMvPoly` at $(a, b, c, u_{21}, u_{31}, u_{32})$ yields the exact
entries of $L(u_{21}, u_{31}, u_{32}) U(a, b, c) L(u_{21}, u_{31}, u_{32})^{-1}$. -/
theorem eval_unipotentConjMvPoly (a b c u21 u31 u32 : ℤ) (i j : Fin 3) :
    MvPolynomial.eval ![a, b, c, u21, u31, u32] (unipotentConjMvPoly i j) =
      (((lowerUnipotent3 u21 u31 u32 * unipotentUpperTri a b c *
        (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ)) i j := by
  rw [inv_lowerUnipotent3]
  simp only [SpecialLinearGroup.coe_mul, coe_lowerUnipotent3, coe_unipotentUpperTri]
  unfold unipotentConjMvPoly
  simp only [Matrix.mul_apply, Fin.sum_univ_three, map_add, map_mul]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 => simp [unipLmv, unipUmv, unipLimv]
  | 0, 1 => simp [unipLmv, unipUmv, unipLimv]
  | 0, 2 => simp [unipLmv, unipUmv, unipLimv]
  | 1, 0 => simp [unipLmv, unipUmv, unipLimv]
  | 1, 1 => simp [unipLmv, unipUmv, unipLimv]
  | 1, 2 => simp [unipLmv, unipUmv, unipLimv]
  | 2, 0 => simp [unipLmv, unipUmv, unipLimv]
  | 2, 1 => simp [unipLmv, unipUmv, unipLimv]
  | 2, 2 => simp [unipLmv, unipUmv, unipLimv]
  | _ + 3, _ => omega
  | _, _ + 3 => omega

/-- Notice `unipotentConjMvPoly 1 0` agrees identically with `mixedConjMvPoly 1 0`, so its total
degree is $4$. -/
theorem totalDegree_unipotentConjMvPoly_one_zero :
    (unipotentConjMvPoly 1 0).totalDegree = 4 := by
  have hEq : unipotentConjMvPoly 1 0 = mixedConjMvPoly 1 0 := by
    rw [mixedConjMvPoly_one_zero]
    unfold unipotentConjMvPoly
    simp only [Matrix.mul_apply, Fin.sum_univ_three, unipLmv, unipUmv, unipLimv, Matrix.of_apply]
    ring
  rw [hEq]
  exact totalDegree_mixedConjMvPoly_one_zero

/-- Refutation of the first claim of Lemma 3.1 (`lem:poly-unip`, `main.tex` lines 242--244): the
entries of $L U(a, b, c) L^{-1}$ do not have total degree at most $2$. -/
theorem not_literal_lem_poly_unip :
    ¬ ∀ i j : Fin 3, (unipotentConjMvPoly i j).totalDegree ≤ 2 := by
  intro h
  have h10 := h 1 0
  rw [totalDegree_unipotentConjMvPoly_one_zero] at h10
  omega

/-- Refutation of the second claim of Lemma 3.1 (`lem:poly-unip`, `main.tex` lines 243--244):
at $a = b = c = 0$, all strictly lower entries of $L U(0, 0, 0) L^{-1}$ vanish identically rather
than having linear terms in $(u_{21}, u_{31}, u_{32})$ with coefficients $\pm 1$. -/
theorem lower_entries_unipotentConj_zero_abc (u21 u31 u32 : ℤ)
    {i j : Fin 3} (hij : j < i) :
    (((lowerUnipotent3 u21 u31 u32 * unipotentUpperTri 0 0 0 *
      (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ)) i j = 0 := by
  rw [lowerUnipotent3_conj_unipotentUpperTri_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change j < i at hij
  match i, j with
  | 1, 0 => simp [unipotentLowerConjExplicit]
  | 2, 0 => simp [unipotentLowerConjExplicit]
  | 2, 1 => simp [unipotentLowerConjExplicit]
  | 0, _ => omega
  | 1, _ + 1 => omega
  | 2, _ + 2 => omega
  | _ + 3, _ => omega

private theorem unip_totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℤ) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = (-1 : ℤ) • p := by simp
  rw [h]
  exact MvPolynomial.totalDegree_smul_le (-1 : ℤ) p

private theorem unip_totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl (unip_totalDegree_neg_le q))

private theorem unip_totalDegree_matrix_mul_le {σ : Type*} {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)) {d₁ d₂ : ℕ}
    (hM : ∀ i j, (M i j).totalDegree ≤ d₁) (hN : ∀ i j, (N i j).totalDegree ≤ d₂) :
    ∀ i j, ((M * N) i j).totalDegree ≤ d₁ + d₂ := by
  intro i j
  rw [Matrix.mul_apply]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro k _
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hM i k) (hN k j))

/-- Repaired Lemma 3.1 (`lem:poly-unip`): every entry of `unipotentConjMvPoly` has total degree at
most $4$ in $(a, b, c, u_{21}, u_{31}, u_{32})$, and $4$ is sharp by
`totalDegree_unipotentConjMvPoly_one_zero`. -/
theorem repaired_lem_poly_unip :
    ∀ i j : Fin 3, (unipotentConjMvPoly i j).totalDegree ≤ 4 := by
  unfold unipotentConjMvPoly
  have hXdeg : ∀ k : Fin 6, (MvPolynomial.X k : MvPolynomial (Fin 6) ℤ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X
  have hL : ∀ i j : Fin 3, (unipLmv i j).totalDegree ≤ 1 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => simp [unipLmv]
    | 0, 1 => simp [unipLmv]
    | 0, 2 => simp [unipLmv]
    | 1, 0 => simp [unipLmv, hXdeg]
    | 1, 1 => simp [unipLmv]
    | 1, 2 => simp [unipLmv]
    | 2, 0 => simp [unipLmv, hXdeg]
    | 2, 1 => simp [unipLmv, hXdeg]
    | 2, 2 => simp [unipLmv]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hU : ∀ i j : Fin 3, (unipUmv i j).totalDegree ≤ 1 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => simp [unipUmv]
    | 0, 1 => simp [unipUmv, hXdeg]
    | 0, 2 => simp [unipUmv, hXdeg]
    | 1, 0 => simp [unipUmv]
    | 1, 1 => simp [unipUmv]
    | 1, 2 => simp [unipUmv, hXdeg]
    | 2, 0 => simp [unipUmv]
    | 2, 1 => simp [unipUmv]
    | 2, 2 => simp [unipUmv]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hLi : ∀ i j : Fin 3, (unipLimv i j).totalDegree ≤ 2 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => simp [unipLimv]
    | 0, 1 => simp [unipLimv]
    | 0, 2 => simp [unipLimv]
    | 1, 0 =>
      dsimp [unipLimv]
      exact (unip_totalDegree_neg_le _).trans (by rw [hXdeg 3]; omega)
    | 1, 1 => simp [unipLimv]
    | 1, 2 => simp [unipLimv]
    | 2, 0 =>
      dsimp [unipLimv]
      refine (unip_totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [hXdeg 3, hXdeg 5]
      · rw [hXdeg 4]
        omega
    | 2, 1 =>
      dsimp [unipLimv]
      exact (unip_totalDegree_neg_le _).trans (by rw [hXdeg 5]; omega)
    | 2, 2 => simp [unipLimv]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hLU := unip_totalDegree_matrix_mul_le _ _ hL hU
  exact unip_totalDegree_matrix_mul_le _ _ hLU hLi

/-! ### Section 3.2: Height inequalities (`lem:height-unip`) -/

/-- Refutation of Lemma 3.2 (`lem:height-unip`, `main.tex` lines 245--250): even on non-identity
representatives (`(a, b, c) = (1, 0, 0)`), $L(0, 0, w)$ commutes with $U(1, 0, 0)$, so
$\|L U(1, 0, 0) L^{-1}\|_\infty = 1$ while $|w|$ can be arbitrarily large. -/
theorem not_literal_lem_height_unip :
    ¬ ∃ C'₂ > (0 : ℝ),
        ∀ (a b c u21 u31 u32 : ℤ) (H : ℝ),
          1 ≤ H →
          infHeight (((lowerUnipotent3 u21 u31 u32 * unipotentUpperTri a b c *
            (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
              Matrix (Fin 3) (Fin 3) ℤ)) ≤ H →
          |(a : ℝ)| ≤ H ∧ |(b : ℝ)| ≤ H ∧ |(c : ℝ)| ≤ H ∧
            |(u21 : ℝ)| ≤ C'₂ * (H / (1 + |(a : ℝ)| + |(c : ℝ)|)) ∧
            |(u31 : ℝ)| ≤ C'₂ * (H / (1 + |(a : ℝ)| + |(c : ℝ)|)) ∧
            |(u32 : ℝ)| ≤ C'₂ * (H / (1 + |(a : ℝ)| + |(c : ℝ)|)) := by
  rintro ⟨C'₂, hC_pos, hbound⟩
  let w : ℤ := ⌊C'₂⌋ + 1
  have hH1 :
      infHeight (((lowerUnipotent3 0 0 w * unipotentUpperTri 1 0 0 *
        (lowerUnipotent3 0 0 w)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ)) ≤ 1 := by
    rw [lowerUnipotent3_conj_unipotentUpperTri_apply, infHeight_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => norm_num [unipotentLowerConjExplicit]
    | 0, 1 => norm_num [unipotentLowerConjExplicit]
    | 0, 2 => norm_num [unipotentLowerConjExplicit]
    | 1, 0 => norm_num [unipotentLowerConjExplicit]
    | 1, 1 => norm_num [unipotentLowerConjExplicit]
    | 1, 2 => norm_num [unipotentLowerConjExplicit]
    | 2, 0 => norm_num [unipotentLowerConjExplicit]
    | 2, 1 => norm_num [unipotentLowerConjExplicit]
    | 2, 2 => norm_num [unipotentLowerConjExplicit]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hw_le := (hbound 1 0 0 0 0 w 1 le_rfl hH1).2.2.2.2.2
  norm_num at hw_le
  have hw_gt : C'₂ < (w : ℝ) := by
    dsimp [w]
    push_cast
    exact Int.lt_floor_add_one C'₂
  have hw_pos : 0 < (w : ℝ) := hC_pos.trans hw_gt
  rw [abs_of_pos hw_pos] at hw_le
  linarith

/-- Explicit counterexample to $|a| \le H$ alone in `lem:height-unip`: at
$(a, b, c, u_{21}, u_{31}, u_{32}) = (2, 1, 0, 0, 0, 2)$ and $H = 1$,
$\|L U(2, 1, 0) L^{-1}\|_\infty = 1 \le H$ while $|a| = 2 > H$. -/
theorem not_literal_unip_abs_a_le_height :
    ¬ ∀ (a b c u21 u31 u32 : ℤ) (H : ℝ),
        1 ≤ H →
        infHeight (((lowerUnipotent3 u21 u31 u32 * unipotentUpperTri a b c *
          (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
            Matrix (Fin 3) (Fin 3) ℤ)) ≤ H →
        |(a : ℝ)| ≤ H := by
  intro h
  have hB_le :
      infHeight (((lowerUnipotent3 0 0 2 * unipotentUpperTri 2 1 0 *
        (lowerUnipotent3 0 0 2)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ)) ≤ 1 := by
    rw [lowerUnipotent3_conj_unipotentUpperTri_apply, infHeight_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => norm_num [unipotentLowerConjExplicit]
    | 0, 1 => norm_num [unipotentLowerConjExplicit]
    | 0, 2 => norm_num [unipotentLowerConjExplicit]
    | 1, 0 => norm_num [unipotentLowerConjExplicit]
    | 1, 1 => norm_num [unipotentLowerConjExplicit]
    | 1, 2 => norm_num [unipotentLowerConjExplicit]
    | 2, 0 => norm_num [unipotentLowerConjExplicit]
    | 2, 1 => norm_num [unipotentLowerConjExplicit]
    | 2, 2 => norm_num [unipotentLowerConjExplicit]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have ha := h 2 1 0 0 0 2 1 le_rfl hB_le
  norm_num at ha

/-- Repaired height inequalities for $B = L(u_{21}, u_{31}, u_{32}) U(a, b, c)
L(u_{21}, u_{31}, u_{32})^{-1}$: $\|B\|_\infty \le H$ forces $|b| \le H$,
$|a - b u_{32}| \le H$, $|b u_{21} + c| \le H$, $|a| \le H + |b| |u_{32}|$, and
$|c| \le H + |b| |u_{21}|$. -/
theorem repaired_lem_height_unip {a b c u21 u31 u32 : ℤ} {H : ℝ}
    (hB : infHeight (((lowerUnipotent3 u21 u31 u32 * unipotentUpperTri a b c *
      (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ)) ≤ H) :
    |(b : ℝ)| ≤ H ∧
      |((a - b * u32 : ℤ) : ℝ)| ≤ H ∧
      |((b * u21 + c : ℤ) : ℝ)| ≤ H ∧
      |(a : ℝ)| ≤ H + |(b : ℝ)| * |(u32 : ℝ)| ∧
      |(c : ℝ)| ≤ H + |(b : ℝ)| * |(u21 : ℝ)| := by
  have hH0 : 0 ≤ H := (infHeight_nonneg _).trans hB
  rw [lowerUnipotent3_conj_unipotentUpperTri_apply, infHeight_le_iff hH0] at hB
  have hb : |(b : ℝ)| ≤ H := by
    simpa [unipotentLowerConjExplicit] using hB 0 2
  have habw : |((a - b * u32 : ℤ) : ℝ)| ≤ H := by
    simpa [unipotentLowerConjExplicit] using hB 0 1
  have hbuc : |((b * u21 + c : ℤ) : ℝ)| ≤ H := by
    simpa [unipotentLowerConjExplicit] using hB 1 2
  have ha_bound : |(a : ℝ)| ≤ H + |(b : ℝ)| * |(u32 : ℝ)| := by
    have hsplit : (a : ℝ) = ((a - b * u32 : ℤ) : ℝ) + (b : ℝ) * (u32 : ℝ) := by
      push_cast
      ring
    have htri : |(a : ℝ)| ≤ |((a - b * u32 : ℤ) : ℝ)| + |(b : ℝ)| * |(u32 : ℝ)| := by
      calc
        |(a : ℝ)| = |((a - b * u32 : ℤ) : ℝ) + (b : ℝ) * (u32 : ℝ)| := by rw [hsplit]
        _ ≤ |((a - b * u32 : ℤ) : ℝ)| + |(b : ℝ) * (u32 : ℝ)| := abs_add_le _ _
        _ = |((a - b * u32 : ℤ) : ℝ)| + |(b : ℝ)| * |(u32 : ℝ)| := by rw [abs_mul]
    linarith
  have hc_bound : |(c : ℝ)| ≤ H + |(b : ℝ)| * |(u21 : ℝ)| := by
    have hsplit : (c : ℝ) = ((b * u21 + c : ℤ) : ℝ) - (b : ℝ) * (u21 : ℝ) := by
      push_cast
      ring
    have htri : |(c : ℝ)| ≤ |((b * u21 + c : ℤ) : ℝ)| + |(b : ℝ)| * |(u21 : ℝ)| := by
      calc
        |(c : ℝ)| = |((b * u21 + c : ℤ) : ℝ) - (b : ℝ) * (u21 : ℝ)| := by rw [hsplit]
        _ ≤ |((b * u21 + c : ℤ) : ℝ)| + |(b : ℝ) * (u21 : ℝ)| := abs_sub _ _
        _ = |((b * u21 + c : ℤ) : ℝ)| + |(b : ℝ)| * |(u21 : ℝ)| := by rw [abs_mul]
    linarith
  exact ⟨hb, habw, hbuc, ha_bound, hc_bound⟩

/-! ### Section 3.3, Section 4, and Theorem 1.1 (`prop:unipotent-bound` & `thm:main`) -/

/-- Logarithmic lower bound for the unipotent cubic polynomial $(x - 1)^3$:
$N_{(x-1)^3}(H) \ge \frac{1}{48} H^3 \log H$ for all $H \ge 3$. -/
theorem unipotent3_count_lower_bound_log {H : ℝ} (hH : 3 ≤ H) :
    (1 / 48 : ℝ) * H ^ 3 * Real.log H ≤ (countingUnipotent3 H : ℝ) := by
  have h := splitTwoEigen_count_lower_bound_log (n := 3) (a := 3) (b := 0)
    (by decide) rfl (by decide) hH
  have hchoose : (3 : ℕ).choose 2 = 3 := by decide
  rw [hchoose, splitTwoEigenPoly_zero_right, unipotentPoly_three] at h
  simpa [countingUnipotent3_def] using h

/-- Refutation of Proposition 3.3 (`prop:unipotent-bound`, `main.tex` lines 258--260):
$N_{(x-1)^3}(H)$ is not $O(H^3)$ as $H \to \infty$. -/
theorem not_literal_prop_unipotent_bound :
    ¬ ((fun H : ℝ ↦ (countingUnipotent3 H : ℝ)) =O[atTop] fun H : ℝ ↦ H ^ 3) := by
  refine not_isBigO_pow_of_log_lower_bound (c := 1 / 48) (by norm_num) ?_
  intro H hH
  exact unipotent3_count_lower_bound_log hH

/-- Refutation of the unipotent half of `thm:main` (`main.tex` lines 79--86): there is no constant
$C > 0$ such that $N_{(x-1)^3}(H) \le C H^3$ for all $H \ge 2$. -/
theorem not_literal_thm_main_unipotent :
    ¬ ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → (countingUnipotent3 H : ℝ) ≤ C * H ^ 3 := by
  have h := not_exists_const_pow_bound_splitTwoEigen (n := 3) (a := 3) (b := 0)
    (by decide) rfl (by decide) 2
  have hchoose : (3 : ℕ).choose 2 = 3 := by decide
  rw [hchoose, splitTwoEigenPoly_zero_right, unipotentPoly_three] at h
  simpa [countingUnipotent3_def] using h

/-- Refutation of Theorem 1.1 (`thm:main`, `main.tex` lines 79--86): the claimed bound
$N_p(H) \le C_p H^3$ ($H \ge 2$) fails for both $p_1(x) = (x + 1)^2 (x - 1)$ and
$p_2(x) = (x - 1)^3$. -/
theorem not_literal_thm_main :
    ¬ (∀ p ∈ ({mixedPoly, unipotentCubicPoly} : Set ℤ[X]),
        ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → (charpolyCount 3 p H : ℝ) ≤ C * H ^ 3) := by
  intro h
  have hmix := h mixedPoly (Set.mem_insert _ _)
  simp_rw [← countingMixed_def] at hmix
  exact not_literal_thm_main_mixed hmix

/-- Non-vacuity witness for the hypothesis set of `thm:main`: both polynomials in
$\{p_1, p_2\}$ admit explicit matrices in $\mathrm{SL}_3(\mathbb{Z})$ of supremum height at most
$2$. -/
theorem thm_main_polynomials_inhabited :
    ∀ p ∈ ({mixedPoly, unipotentCubicPoly} : Set ℤ[X]),
      0 < charpolyCount 3 p 2 := by
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | hp2
  · rw [charpolyCount_def]
    refine (Set.ncard_pos ((finite_sl_infHeight_le 3 2).subset fun _ h ↦ And.right h)).mpr ?_
    refine ⟨mixedUpperTri 0 0 0, by simp, ?_⟩
    rw [coe_mixedUpperTri, infHeight_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 0, 1 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 0, 2 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 1, 0 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 1, 1 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 1, 2 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 2, 0 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 2, 1 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 2, 2 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  · rw [Set.mem_singleton_iff.mp hp2, charpolyCount_def]
    refine (Set.ncard_pos ((finite_sl_infHeight_le 3 2).subset fun _ h ↦ And.right h)).mpr ?_
    refine ⟨unipotentUpperTri 0 0 0, by simp, ?_⟩
    rw [coe_unipotentUpperTri, infHeight_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | 0, 1 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | 0, 2 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | 1, 0 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | 1, 1 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | 1, 2 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | 2, 0 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | 2, 1 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | 2, 2 =>
      simp only [unipotentUpperTriMat_apply]
      norm_num
    | _ + 3, _ => omega
    | _, _ + 3 => omega

end Papers.arxiv_2507_15129
