module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "On incomplete Gamma and Beta
   integrals", arXiv:2505.00470 (v1), https://arxiv.org/abs/2505.00470. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00470.Defs

/-!
# Matrix Normal Densities and Spectral/Covariance Characterizations

Formalization of Section 3 of Haoming Wang, *"On incomplete Gamma and Beta integrals"*
(`arXiv:2505.00470`), establishing:

* the closed-form trace-exponential densities of matrix normal populations under precision classes
  $T_1$, $T_{1\frac{1}{2}}$, $T_2$, and $T_3$ (Proposition 3.1, `prop: pdf`), together with the
  exact identity connecting the $T_3$ density to `TauCeti.Probability.matrixNormalPDFReal`;
* the block-eigenvector and Kronecker-eigenvector characterizations of $T_1$, $T_{1\frac{1}{2}}$,
  $T_2$, and $T_3$ (Table 1, `tab: equivalent conditions`);
* the covariance formulas and pairwise-uncorrelatedness properties of projected columns $Z b_j$
  and bi-projected coordinates $a_i^\top Z b_j$ (Proposition 3.2, `prop: sd`).

## Main declarations

* `Papers.arxiv_2505_00470.rowVecMatrixNormalPDFReal_of_posDef` — general density formula for
  positive definite precision $\varTheta$.
* `Papers.arxiv_2505_00470.rowVecMatrixNormalPDFReal_of_isTypeT1` — density `(T₁)` in
  Proposition 3.1 (repaired with $B_{jj'}^\top$).
* `Papers.arxiv_2505_00470.rowVecMatrixNormalPDFReal_of_isTypeT1_literal_counterexample` —
  Case-1 counterexample refuting the literal untransposed $B_{jj'}$ cross-term in `main.tex`
  line 337.
* `Papers.arxiv_2505_00470.rowVecMatrixNormalPDFReal_of_isTypeT1Half` — density `(T_{1½})` in
  Proposition 3.1.
* `Papers.arxiv_2505_00470.rowVecMatrixNormalPDFReal_of_isTypeT2` — density `(T₂)` in
  Proposition 3.1.
* `Papers.arxiv_2505_00470.rowVecMatrixNormalPDFReal_of_isTypeT3` — density `(T₃)` in
  Proposition 3.1.
* `Papers.arxiv_2505_00470.IsTypeT1.blockPrecision_diag_mulVec` — diagonal-block eigenvector
  property for $T_1$ (Table 1 row 1).
* `Papers.arxiv_2505_00470.IsTypeT1Half.blockPrecision_mulVec` — common block eigenvector property
  for $T_{1\frac{1}{2}}$ (Table 1 row 2).
* `Papers.arxiv_2505_00470.IsTypeT2.mulVec_kroneckerVec` — Kronecker eigenvector property for
  $T_2$ (Table 1 row 3).
* `Papers.arxiv_2505_00470.cov_rowVecMatrixNormalMeasure_biProj_of_isTypeT3` — separable
  covariance of bi-projected coordinates for $T_3$ (Proposition 3.2 item 4).

## Source correspondence

* Section 3, Proposition 3.1: `rowVecMatrixNormalPDFReal_of_isTypeT1`,
  `rowVecMatrixNormalPDFReal_of_isTypeT1_literal_counterexample`,
  `rowVecMatrixNormalPDFReal_of_isTypeT1Half`, `rowVecMatrixNormalPDFReal_of_isTypeT2`,
  `rowVecMatrixNormalPDFReal_of_isTypeT3`.
* Section 3, Proposition 3.2 and Table 1:
  `IsTypeT1.blockPrecision_diag_mulVec`, `IsTypeT1Half.blockPrecision_mulVec`,
  `IsTypeT2.mulVec_kroneckerVec`, `cov_rowVecMatrixNormalMeasure_biProj`,
  `cov_rowVecMatrixNormalMeasure_biProj_of_isTypeT3`.

## Formalization Notes

* In Proposition 3.1 (`main.tex` line 337), the upper summation index for $T_1$ is written as
  $p$, matching `IsTypeT1` (whereas the defining text at line 313 wrote $n$ in place of $p$).
* In Proposition 3.1 (`main.tex` line 337), the cross-term writes $A_{jj'} X B_{jj'} X^\top$
  instead of $A_{jj'} X B_{jj'}^\top X^\top$ due to omitting the transpose on $B$ in
  $\mathrm{tr}(A X B^\top X^\top) = \mathrm{vec}(X^\top)^\top (A \otimes B) \mathrm{vec}(X^\top)$
  at `main.tex` line 405; `rowVecMatrixNormalPDFReal_of_isTypeT1_literal_counterexample` refutes
  the literal untransposed formula at $n = p = 2, X = I_2$, and
  `rowVecMatrixNormalPDFReal_of_isTypeT1` proves the repaired identity.
* In Proposition 3.2 (`main.tex` lines 364 and 367), $\overline{b}_i'$ and
  $\overline{\gamma}_{jj'}$ are typographical index slips for $b_j^\top$ and
  $\gamma_{i'j'}$ (as written in Table 1, line 392).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Kronecker Matrix ENNReal RealInnerProductSpace

namespace Papers.arxiv_2505_00470

section TraceQuadraticIdentities

variable {n p : ℕ}

private theorem sum_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (∑ k ∈ s, f k).toEuclideanLin x = ∑ k ∈ s, (f k).toEuclideanLin x := by
  ext i
  simp [Matrix.toLpLin_apply]

private theorem smul_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (c • M).toEuclideanLin x = c • M.toEuclideanLin x := by
  ext i
  simp [Matrix.toLpLin_apply]

/-- Quadratic form of a Kronecker product $A \otimes B$ on $\mathrm{vec}(X^\top)$ equals
$\mathrm{tr}(A X B^\top X^\top)$. -/
theorem inner_kronecker_rowVec_eq_trace (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    ⟪rowVecMeasurableEquiv n p X,
        (A ⊗ₖ B).toEuclideanLin (rowVecMeasurableEquiv n p X)⟫ =
      (A * X * Bᵀ * Xᵀ).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, rowVecMeasurableEquiv_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j_1 _ => by ring

/-- When $B$ is symmetric, the quadratic form of $A \otimes B$ on $\mathrm{vec}(X^\top)$ is
$\mathrm{tr}(A X B X^\top)$. -/
theorem inner_kronecker_rowVec_eq_trace_of_symm (A : Matrix (Fin n) (Fin n) ℝ)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (X : Matrix (Fin n) (Fin p) ℝ) :
    ⟪rowVecMeasurableEquiv n p X,
        (A ⊗ₖ B).toEuclideanLin (rowVecMeasurableEquiv n p X)⟫ =
      (A * X * B * Xᵀ).trace := by
  rw [inner_kronecker_rowVec_eq_trace, hB.eq]

/-- Trace symmetry for $T_1$ cross-terms: when $\varTheta$ is symmetric and
$A_{jj'}(k, l) = b_j^\top \varTheta_{kl} b_{j'}$, we have
$\mathrm{tr}(A_{j'j} X (b_j b_{j'}^\top) X^\top) =
\mathrm{tr}(A_{jj'} X (b_{j'} b_j^\top) X^\top)$. -/
theorem trace_t1_cross_symm {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : Θ.IsSymm)
    (b : Fin p → Fin p → ℝ) (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ j j' k l, A j j' k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j'))
    (X : Matrix (Fin n) (Fin p) ℝ) (j j' : Fin p) :
    (A j' j * X * outerMat (b j) (b j') * Xᵀ).trace =
      (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace := by
  have hA_trans : A j' j = (A j j')ᵀ := by
    ext k l
    simp only [Matrix.transpose_apply, hA, dotProduct, Matrix.mulVec, blockPrecision_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hΘkl : Θ (k, v) (l, u) = Θ (l, u) (k, v) := by
      simpa [Matrix.IsSymm] using congrFun (congrFun hΘ (l, u)) (k, v)
    rw [hΘkl]
    ring
  calc
    (A j' j * X * outerMat (b j) (b j') * Xᵀ).trace
        = ((A j' j * X * outerMat (b j) (b j') * Xᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (X * outerMat (b j') (b j) * Xᵀ * A j j').trace := by
          simp [Matrix.transpose_mul, hA_trans, Matrix.mul_assoc]
    _ = (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace := by
          rw [Matrix.trace_mul_comm]
          simp [Matrix.mul_assoc]

end TraceQuadraticIdentities

section PropositionPDF

variable {n p : ℕ}

/-- General density formula for `rowVecMatrixNormalPDFReal Θ X` when $\varTheta$ is positive
definite:
$p(X) = \frac{|\varTheta|^{1/2}}{(2\pi)^{np/2}}
\exp\left(-\frac{1}{2}
\langle \mathrm{vec}(X^\top), \varTheta\,\mathrm{vec}(X^\top)\rangle\right)$. -/
theorem rowVecMatrixNormalPDFReal_of_posDef
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : Θ.PosDef)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    rowVecMatrixNormalPDFReal Θ X =
      Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ (((n : ℝ) * (p : ℝ)) / 2) *
        Real.exp (-⟪rowVecMeasurableEquiv n p X,
          Θ.toEuclideanLin (rowVecMeasurableEquiv n p X)⟫ / 2) := by
  rw [rowVecMatrixNormalPDFReal_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, Matrix.nonsing_inv_nonsing_inv Θ (IsUnit.mk0 _ hΘ.det_pos.ne'),
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    Real.inv_rpow hΘ.det_pos.le, ← Real.rpow_neg hΘ.det_pos.le,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hneg : -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 := by ring
  have hexp_pi : -((n : ℝ) * (p : ℝ)) / 2 = -(((n : ℝ) * (p : ℝ)) / 2) := by ring
  rw [hneg, hexp_pi, Real.rpow_neg (by positivity), div_eq_mul_inv]
  ring

/-- **Proposition 3.1 (`prop: pdf`, case $T_1$, repaired)**: for a matrix normal population with
precision $\varTheta$ of type $T_1$, writing $B_{jj'} = b_j b_{j'}^\top$, there exists a $T_1$
decomposition $(b, A)$ of $\varTheta$ such that for every $X$,
$$p(X) = \frac{|\varTheta|^{1/2}}{(2\pi)^{np/2}}
\mathrm{etr}\left(-\frac{1}{2}\sum_{j=1}^p A_{jj} X B_{jj} X^\top -
\sum_{j=1}^p \sum_{j'=j+1}^p A_{jj'} X B_{jj'}^\top X^\top\right),$$
repairing the missing transpose on $B_{jj'}$ in `main.tex` line 337. -/
theorem rowVecMatrixNormalPDFReal_of_isTypeT1
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : IsTypeT1 Θ) :
    ∃ (b : Fin p → Fin p → ℝ) (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsOrthonormalFamily b ∧
      (∀ j j' k l, A j j' k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j')) ∧
      (∀ j j' k, j ≠ j' → A j j' k k = 0) ∧
      Θ = ∑ j : Fin p, ∑ j' : Fin p, A j j' ⊗ₖ outerMat (b j) (b j') ∧
      ∀ X : Matrix (Fin n) (Fin p) ℝ,
        rowVecMatrixNormalPDFReal Θ X =
          Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ (((n : ℝ) * (p : ℝ)) / 2) *
            etr ((-(1 / 2 : ℝ)) • ∑ j : Fin p, A j j * X * rankOneMat (b j) * Xᵀ -
              ∑ j : Fin p, ∑ j' ∈ Finset.Ioi j,
                A j j' * X * outerMat (b j') (b j) * Xᵀ) := by
  obtain ⟨hPos, b, A, hb, hA, hdiag, hdecomp⟩ := hΘ
  refine ⟨b, A, hb, hA, hdiag, hdecomp, fun X => ?_⟩
  rw [rowVecMatrixNormalPDFReal_of_posDef hPos X]
  congr 1
  have hquad :
      ⟪rowVecMeasurableEquiv n p X,
          Θ.toEuclideanLin (rowVecMeasurableEquiv n p X)⟫ =
        ∑ j : Fin p, ∑ j' : Fin p, (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace := by
    conv_lhs => rw [hdecomp]
    simp only [sum_toEuclideanLin, inner_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [inner_kronecker_rowVec_eq_trace, outerMat_transpose]
  have hsplit :
      (∑ j : Fin p, ∑ j' : Fin p, (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace) =
        (∑ j : Fin p, (A j j * X * rankOneMat (b j) * Xᵀ).trace) +
          2 * ∑ j : Fin p, ∑ j' ∈ Finset.Ioi j,
            (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace := by
    have h1 :
        (∑ j : Fin p, ∑ j' : Fin p, (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace) =
          (∑ j : Fin p, (A j j * X * rankOneMat (b j) * Xᵀ).trace) +
            (∑ j : Fin p, ∑ j' ∈ Finset.Ioi j,
              (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace) +
            (∑ j : Fin p, ∑ j' ∈ Finset.Iio j,
              (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have huniv : (Finset.univ : Finset (Fin p)) =
          insert j (Finset.Ioi j ∪ Finset.Iio j) := by
        ext j'
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio, true_iff]
        rcases lt_trichotomy j' j with hlt | rfl | hgt
        · right; right; exact hlt
        · left; rfl
        · right; left; exact hgt
      have hdisj1 : j ∉ Finset.Ioi j ∪ Finset.Iio j := by simp
      have hdisj2 : Disjoint (Finset.Ioi j) (Finset.Iio j) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ioi, Finset.mem_Iio] at hx1 hx2
        exact lt_asymm hx1 hx2
      rw [huniv, Finset.sum_insert hdisj1, Finset.sum_union hdisj2, outerMat_self]
      ring
    have hlower :
        (∑ j : Fin p, ∑ j' ∈ Finset.Iio j,
          (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace) =
          ∑ j : Fin p, ∑ j' ∈ Finset.Ioi j,
            (A j j' * X * outerMat (b j') (b j) * Xᵀ).trace := by
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        cases x₁; cases x₂
        injection h with h1 h2
        subst h1; subst h2; rfl
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hy
        exact ⟨⟨y.2, y.1⟩, by simp [hy], rfl⟩
      · intro x _
        exact (trace_t1_cross_symm hPos.isHermitian.isSymm b A hA X x.1 x.2).symm
    linarith
  rw [hquad, hsplit, etr_def, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_sum, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum]
  simp only [smul_eq_mul]
  congr 1
  ring

/-- **Case-1 counterexample to the literal untransposed $T_1$ cross-term in Proposition 3.1**
(`main.tex` line 337): at $n = p = 2$, $b_j = e_j$, $\varTheta_{00} = \varTheta_{11} = 2 I_2$,
$\varTheta_{01} = E_{01}$, $\varTheta_{10} = E_{10}$ (so $\varTheta$ is positive definite of type
$T_1$ with $A_{01} = E_{01}$), and $X = I_2$, the true density is
$\frac{|\varTheta|^{1/2}}{(2\pi)^2} e^{-3}$, whereas substituting untransposed
$B_{jj'} = b_j b_{j'}^\top$ into `main.tex` line 337 yields
$\frac{|\varTheta|^{1/2}}{(2\pi)^2} e^{-2} \neq p(I_2)$. -/
theorem rowVecMatrixNormalPDFReal_of_isTypeT1_literal_counterexample :
    let b : Fin 2 → Fin 2 → ℝ := fun j => Pi.single j 1
    let Θ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun a c =>
        if a = c then 2
        else if (a = (0, 0) ∧ c = (1, 1)) ∨ (a = (1, 1) ∧ c = (0, 0)) then 1
        else 0
    let A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j j' => Matrix.of fun k l => b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j')
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let literalUntransposed : ℝ :=
      Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ (((2 : ℝ) * (2 : ℝ)) / 2) *
        etr ((-(1 / 2 : ℝ)) • ∑ j : Fin 2, A j j * X * rankOneMat (b j) * Xᵀ -
          ∑ j : Fin 2, ∑ j' ∈ Finset.Ioi j,
            A j j' * X * outerMat (b j) (b j') * Xᵀ)
    Θ.PosDef ∧
      IsTypeT1 Θ ∧
      Θ = ∑ j : Fin 2, ∑ j' : Fin 2, A j j' ⊗ₖ outerMat (b j) (b j') ∧
      rowVecMatrixNormalPDFReal Θ X =
        Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ 2 * Real.exp (-3) ∧
      literalUntransposed =
        Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ 2 * Real.exp (-2) ∧
      rowVecMatrixNormalPDFReal Θ X ≠ literalUntransposed := by
  intro b Θ A X literalUntransposed
  have hb : IsOrthonormalFamily b := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [b, dotProduct, Fin.sum_univ_two]
  have hSymm : Θ.IsSymm := by
    ext ⟨k, u⟩ ⟨l, v⟩
    fin_cases k <;> fin_cases u <;> fin_cases l <;> fin_cases v <;> simp [Θ]
  have hΘ_pos : Θ.PosDef := by
    classical
    have hHerm : Θ.IsHermitian := by
      ext i j; simpa using congrFun (congrFun hSymm i) j
    refine ⟨hHerm, fun u hu => ?_⟩
    have hquad :
        (u.sum fun i xi => u.sum fun j xj => star xi * Θ i j * xj) =
          (u (0, 0) + u (1, 1)) ^ 2 + u (0, 0) ^ 2 + u (1, 1) ^ 2 +
            2 * u (0, 1) ^ 2 + 2 * u (1, 0) ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp [Finsupp.sum])]
      have hinner : ∀ i : Fin 2 × Fin 2,
          (u.sum fun j xj => star (u i) * Θ i j * xj) =
            ∑ j : Fin 2 × Fin 2, star (u i) * Θ i j * u j :=
        fun i => Finsupp.sum_fintype _ _ (fun _ => by simp)
      simp_rw [hinner]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, star_trivial, Θ, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have h1 := sq_nonneg (u (0, 0) + u (1, 1))
    have h2 := sq_nonneg (u (0, 0))
    have h3 := sq_nonneg (u (1, 1))
    have h4 := sq_nonneg (u (0, 1))
    have h5 := sq_nonneg (u (1, 0))
    have h00 : u (0, 0) = 0 := by nlinarith
    have h11 : u (1, 1) = 0 := by nlinarith
    have h01 : u (0, 1) = 0 := by nlinarith
    have h10 : u (1, 0) = 0 := by nlinarith
    apply hu; ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hdiag : ∀ j j' k : Fin 2, j ≠ j' → A j j' k k = 0 := by
    intro j j' k hne
    fin_cases j <;> fin_cases j' <;> fin_cases k <;>
      simp_all [A, b, Θ, blockPrecision_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hdecomp : Θ = ∑ j : Fin 2, ∑ j' : Fin 2, A j j' ⊗ₖ outerMat (b j) (b j') := by
    ext ⟨k, u⟩ ⟨l, v⟩
    fin_cases k <;> fin_cases u <;> fin_cases l <;> fin_cases v <;>
      simp [Θ, A, b, blockPrecision_apply, outerMat_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two]
  have hT1 : IsTypeT1 Θ := ⟨hΘ_pos, b, A, hb, fun _ _ _ _ => rfl, hdiag, hdecomp⟩
  have htrue : rowVecMatrixNormalPDFReal Θ X =
      Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ 2 * Real.exp (-3) := by
    rw [rowVecMatrixNormalPDFReal_of_posDef hΘ_pos X]
    have hinner :
        ⟪rowVecMeasurableEquiv 2 2 X,
            Θ.toEuclideanLin (rowVecMeasurableEquiv 2 2 X)⟫ = 6 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec, rowVecMeasurableEquiv_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Θ, X, Matrix.of_apply, Matrix.one_apply]
      norm_num
    rw [hinner]
    norm_num
  have hlit : literalUntransposed =
      Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ 2 * Real.exp (-2) := by
    dsimp only [literalUntransposed]
    have htr :
        ((-(1 / 2 : ℝ)) • ∑ j : Fin 2, A j j * X * rankOneMat (b j) * Xᵀ -
          ∑ j : Fin 2, ∑ j' ∈ Finset.Ioi j,
            A j j' * X * outerMat (b j) (b j') * Xᵀ).trace = -2 := by
      have hIoi0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
      have hIoi1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
      simp only [Fin.sum_univ_two, hIoi0, hIoi1, Finset.sum_singleton, Finset.sum_empty, add_zero]
      simp [Matrix.trace, Matrix.mul_apply, rankOneMat_apply, outerMat_apply, A, b, X, Θ,
        blockPrecision_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    rw [etr_def, htr]
    norm_num
  refine ⟨hΘ_pos, hT1, hdecomp, htrue, hlit, ?_⟩
  rw [htrue, hlit]
  have hdet_pos : 0 < Θ.det ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hΘ_pos.det_pos _
  have hpi_pos : (0 : ℝ) < (2 * π) ^ 2 := by positivity
  have hpref : 0 < Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ 2 := div_pos hdet_pos hpi_pos
  intro heq
  exact (Real.exp_injective.ne (by norm_num : (-3 : ℝ) ≠ -2))
    (mul_left_cancel₀ hpref.ne' heq)

/-- **Proposition 3.1 (`prop: pdf`, case $T_{1\frac{1}{2}}$)**: for a matrix normal population
with precision $\varTheta$ of type $T_{1\frac{1}{2}}$, there exists a $T_{1\frac{1}{2}}$
decomposition $(b, A)$ of $\varTheta$ such that for every $X$,
$$p(X) = \frac{|\varTheta|^{1/2}}{(2\pi)^{np/2}}
\mathrm{etr}\left(-\frac{1}{2}\sum_{j=1}^p A_{jj} X B_{jj} X^\top\right).$$ -/
theorem rowVecMatrixNormalPDFReal_of_isTypeT1Half
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : IsTypeT1Half Θ) :
    ∃ (b : Fin p → Fin p → ℝ) (A : Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsOrthonormalFamily b ∧
      (∀ j k l, A j k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j)) ∧
      Θ = ∑ j : Fin p, A j ⊗ₖ rankOneMat (b j) ∧
      ∀ X : Matrix (Fin n) (Fin p) ℝ,
        rowVecMatrixNormalPDFReal Θ X =
          Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ (((n : ℝ) * (p : ℝ)) / 2) *
            etr ((-(1 / 2 : ℝ)) • ∑ j : Fin p, A j * X * rankOneMat (b j) * Xᵀ) := by
  obtain ⟨hPos, b, A, hb, hA, hdecomp⟩ := hΘ
  refine ⟨b, A, hb, hA, hdecomp, fun X => ?_⟩
  rw [rowVecMatrixNormalPDFReal_of_posDef hPos X]
  congr 1
  have hquad :
      ⟪rowVecMeasurableEquiv n p X,
          Θ.toEuclideanLin (rowVecMeasurableEquiv n p X)⟫ =
        ∑ j : Fin p, (A j * X * rankOneMat (b j) * Xᵀ).trace := by
    conv_lhs => rw [hdecomp]
    simp only [sum_toEuclideanLin, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact inner_kronecker_rowVec_eq_trace_of_symm (A j) (rankOneMat_transpose (b j)) X
  rw [hquad, etr_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  ring

/-- **Proposition 3.1 (`prop: pdf`, case $T_2$)**: for a matrix normal population with precision
$\varTheta$ of type $T_2$, there exist orthonormal bases $\{a_i\}$, $\{b_j\}$ and scalars
$\gamma_{ij}$ decomposing $\varTheta$ such that for every $X$,
$$p(X) = \frac{|\varTheta|^{1/2}}{(2\pi)^{np/2}}
\mathrm{etr}\left(-\frac{1}{2}\sum_{i=1}^n \sum_{j=1}^p \gamma_{ij} A_i X B_j X^\top\right).$$ -/
theorem rowVecMatrixNormalPDFReal_of_isTypeT2
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : IsTypeT2 Θ) :
    ∃ (a : Fin n → Fin n → ℝ) (b : Fin p → Fin p → ℝ) (γ : Fin n → Fin p → ℝ),
      IsOrthonormalFamily a ∧ IsOrthonormalFamily b ∧
      Θ = ∑ i : Fin n, ∑ j : Fin p, γ i j • (rankOneMat (a i) ⊗ₖ rankOneMat (b j)) ∧
      ∀ X : Matrix (Fin n) (Fin p) ℝ,
        rowVecMatrixNormalPDFReal Θ X =
          Θ.det ^ ((1 : ℝ) / 2) / (2 * π) ^ (((n : ℝ) * (p : ℝ)) / 2) *
            etr ((-(1 / 2 : ℝ)) • ∑ i : Fin n, ∑ j : Fin p,
              γ i j • (rankOneMat (a i) * X * rankOneMat (b j) * Xᵀ)) := by
  obtain ⟨hPos, a, b, γ, ha, hb, hdecomp⟩ := hΘ
  refine ⟨a, b, γ, ha, hb, hdecomp, fun X => ?_⟩
  rw [rowVecMatrixNormalPDFReal_of_posDef hPos X]
  congr 1
  have hquad :
      ⟪rowVecMeasurableEquiv n p X,
          Θ.toEuclideanLin (rowVecMeasurableEquiv n p X)⟫ =
        ∑ i : Fin n, ∑ j : Fin p,
          γ i j * (rankOneMat (a i) * X * rankOneMat (b j) * Xᵀ).trace := by
    conv_lhs => rw [hdecomp]
    simp only [sum_toEuclideanLin, smul_toEuclideanLin, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inner_kronecker_rowVec_eq_trace_of_symm (rankOneMat (a i)) (rankOneMat_transpose (b j)) X]
  rw [hquad, etr_def, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  congr 1
  ring

/-- **Proposition 3.1 (`prop: pdf`, case $T_3$)**: for a separable precision matrix
$\varTheta = \varPhi^{-1} \otimes \varPsi^{-1}$ with $\varPhi, \varPsi$ positive definite,
$$p(X) = \frac{1}{(2\pi)^{np/2} |\varPhi|^{p/2} |\varPsi|^{n/2}}
\mathrm{etr}\left(-\frac{1}{2}\varPhi^{-1} X \varPsi^{-1} X^\top\right).$$ -/
theorem rowVecMatrixNormalPDFReal_of_isTypeT3
    {Φ : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin p) (Fin p) ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) (X : Matrix (Fin n) (Fin p) ℝ) :
    rowVecMatrixNormalPDFReal (Φ⁻¹ ⊗ₖ Ψ⁻¹) X =
      1 / ((2 * π) ^ (((n : ℝ) * (p : ℝ)) / 2) *
        Φ.det ^ ((p : ℝ) / 2) * Ψ.det ^ ((n : ℝ) / 2)) *
        etr ((-(1 / 2 : ℝ)) • (Φ⁻¹ * X * Ψ⁻¹ * Xᵀ)) := by
  have hΘ : (Φ⁻¹ ⊗ₖ Ψ⁻¹).PosDef := hΦ.inv.kronecker hΨ.inv
  rw [rowVecMatrixNormalPDFReal_of_posDef hΘ X,
    inner_kronecker_rowVec_eq_trace_of_symm Φ⁻¹ hΨ.isHermitian.isSymm.inv X,
    Matrix.det_kronecker, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
    Fintype.card_fin, Fintype.card_fin, Ring.inverse_eq_inv',
    Real.mul_rpow (pow_nonneg (inv_nonneg.2 hΦ.det_pos.le) _)
      (pow_nonneg (inv_nonneg.2 hΨ.det_pos.le) _),
    ← Real.rpow_natCast_mul (inv_nonneg.2 hΦ.det_pos.le),
    ← Real.rpow_natCast_mul (inv_nonneg.2 hΨ.det_pos.le),
    Real.inv_rpow hΦ.det_pos.le, Real.inv_rpow hΨ.det_pos.le,
    etr_def, Matrix.trace_smul, smul_eq_mul]
  have hp : (p : ℝ) * ((1 : ℝ) / 2) = (p : ℝ) / 2 := by ring
  have hn : (n : ℝ) * ((1 : ℝ) / 2) = (n : ℝ) / 2 := by ring
  rw [hp, hn]
  congr 1
  · field_simp [(Real.rpow_pos_of_pos hΦ.det_pos _).ne',
      (Real.rpow_pos_of_pos hΨ.det_pos _).ne',
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * π) _).ne']
  · congr 1
    ring

/-- The row-vectorized matrix normal density for $\varTheta = \varPhi^{-1} \otimes \varPsi^{-1}$
coincides identically with `TauCeti.Probability.matrixNormalPDFReal 0 Φ Ψ`. -/
theorem rowVecMatrixNormalPDFReal_kronecker_inv_eq_matrixNormalPDFReal
    {Φ : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin p) (Fin p) ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) (X : Matrix (Fin n) (Fin p) ℝ) :
    rowVecMatrixNormalPDFReal (Φ⁻¹ ⊗ₖ Ψ⁻¹) X =
      TauCeti.Probability.matrixNormalPDFReal 0 Φ Ψ X := by
  rw [rowVecMatrixNormalPDFReal_of_isTypeT3 hΦ hΨ X,
    TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 X hΦ hΨ,
    etr_def, Matrix.trace_smul, smul_eq_mul, sub_zero, Fintype.card_fin, Fintype.card_fin]
  have htrace : (Φ⁻¹ * X * Ψ⁻¹ * Xᵀ).trace = (Ψ⁻¹ * Xᵀ * Φ⁻¹ * X).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    simp [Matrix.mul_assoc]
  rw [htrace]
  have harg : (-(1 / 2 : ℝ)) * (Ψ⁻¹ * Xᵀ * Φ⁻¹ * X).trace =
      -(Ψ⁻¹ * Xᵀ * Φ⁻¹ * X).trace / 2 := by ring
  have hpi : -((n : ℝ) * (p : ℝ)) / 2 = -(((n : ℝ) * (p : ℝ)) / 2) := by ring
  have hp : -(p : ℝ) / 2 = -((p : ℝ) / 2) := by ring
  have hn : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
  rw [harg, hpi, hp, hn, Real.rpow_neg (by positivity), Real.rpow_neg hΦ.det_pos.le,
    Real.rpow_neg hΨ.det_pos.le]
  field_simp [(Real.rpow_pos_of_pos hΦ.det_pos _).ne',
    (Real.rpow_pos_of_pos hΨ.det_pos _).ne',
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * π) _).ne']

end PropositionPDF

section SpectralAndCovariance

variable {n p : ℕ}

private theorem outerMat_mulVec {m : ℕ} (u v w : Fin m → ℝ) :
    (outerMat u v).mulVec w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outerMat_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem rankOneMat_mulVec {m : ℕ} (v w : Fin m → ℝ) :
    (rankOneMat v).mulVec w = (v ⬝ᵥ w) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneMat_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Table 1 row 1**: if $\varTheta$ is of type $T_1$, then each $b_j$ is an eigenvector of every
diagonal block $\varTheta_{kk}$ with eigenvalue $A_{jj}(k, k)$. -/
theorem IsTypeT1.blockPrecision_diag_mulVec
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : IsTypeT1 Θ) :
    ∃ (b : Fin p → Fin p → ℝ) (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsOrthonormalFamily b ∧
      (∀ j j' k l, A j j' k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j')) ∧
      (∀ j j' k, j ≠ j' → A j j' k k = 0) ∧
      ∀ (k : Fin n) (j : Fin p),
        (blockPrecision Θ k k).mulVec (b j) = A j j k k • b j := by
  obtain ⟨_, b, A, hb, hA, hdiag, hdecomp⟩ := hΘ
  refine ⟨b, A, hb, hA, hdiag, fun k j => ?_⟩
  have hblk : blockPrecision Θ k k =
      ∑ r : Fin p, ∑ r' : Fin p, A r r' k k • outerMat (b r) (b r') := by
    ext u v
    have hΘentry := congrFun (congrFun hdecomp (k, u)) (k, v)
    simp only [blockPrecision_apply, Matrix.sum_apply, Matrix.kronecker_apply,
      outerMat_apply, Matrix.smul_apply, smul_eq_mul] at hΘentry ⊢
    exact hΘentry
  rw [hblk, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [Matrix.sum_mulVec, Finset.sum_eq_single j]
    · rw [Matrix.smul_mulVec, outerMat_mulVec, hb j j]
      simp
    · intro r' _ hr'j
      rw [Matrix.smul_mulVec, outerMat_mulVec, hb r' j, ite_eq_right hr'j]
      simp
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro r _ hrj
    rw [Matrix.sum_mulVec, Finset.sum_eq_single j]
    · rw [hdiag r j k hrj]
      simp
    · intro r' _ hr'j
      rw [Matrix.smul_mulVec, outerMat_mulVec, hb r' j, ite_eq_right hr'j]
      simp
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Table 1 row 2**: if $\varTheta$ is of type $T_{1\frac{1}{2}}$, then each $b_j$ is a common
eigenvector of every block $\varTheta_{kl}$ with eigenvalue $A_j(k, l)$. -/
theorem IsTypeT1Half.blockPrecision_mulVec
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : IsTypeT1Half Θ) :
    ∃ (b : Fin p → Fin p → ℝ) (A : Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsOrthonormalFamily b ∧
      (∀ j k l, A j k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j)) ∧
      ∀ (k l : Fin n) (j : Fin p),
        (blockPrecision Θ k l).mulVec (b j) = A j k l • b j := by
  obtain ⟨_, b, A, hb, hA, hdecomp⟩ := hΘ
  refine ⟨b, A, hb, hA, fun k l j => ?_⟩
  have hblk : blockPrecision Θ k l =
      ∑ r : Fin p, A r k l • rankOneMat (b r) := by
    ext u v
    have hΘentry := congrFun (congrFun hdecomp (k, u)) (l, v)
    simp only [blockPrecision_apply, Matrix.sum_apply, Matrix.kronecker_apply,
      rankOneMat_apply, Matrix.smul_apply, smul_eq_mul] at hΘentry ⊢
    exact hΘentry
  rw [hblk, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [Matrix.smul_mulVec, rankOneMat_mulVec, hb j j]
    simp
  · intro r _ hrj
    rw [Matrix.smul_mulVec, rankOneMat_mulVec, hb r j, ite_eq_right hrj]
    simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Table 1 row 3**: if $\varTheta$ is of type $T_2$, then $a_i \otimes b_j$ is an eigenvector of
$\varTheta$ with eigenvalue $\gamma_{ij}$. -/
theorem IsTypeT2.mulVec_kroneckerVec
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : IsTypeT2 Θ) :
    ∃ (a : Fin n → Fin n → ℝ) (b : Fin p → Fin p → ℝ) (γ : Fin n → Fin p → ℝ),
      IsOrthonormalFamily a ∧ IsOrthonormalFamily b ∧
      ∀ (i : Fin n) (j : Fin p),
        Θ.mulVec (kroneckerVec (a i) (b j)) = γ i j • kroneckerVec (a i) (b j) := by
  obtain ⟨_, a, b, γ, ha, hb, hdecomp⟩ := hΘ
  refine ⟨a, b, γ, ha, hb, fun i j => ?_⟩
  ext ⟨k, l⟩
  rw [hdecomp]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, rankOneMat_apply, kroneckerVec_apply, Pi.smul_apply, smul_eq_mul]
  have hrearr :
      (∑ x : Fin n × Fin p,
        (∑ q : Fin n, ∑ r : Fin p,
          γ q r * (a q k * a q x.1 * (b r l * b r x.2))) * kroneckerVec (a i) (b j) x) =
        ∑ q : Fin n, ∑ r : Fin p, ∑ x : Fin n, ∑ x_1 : Fin p,
          γ q r * (a q k * a q x * (b r l * b r x_1)) * (a i x * b j x_1) := by
    simp only [Fintype.sum_prod_type, kroneckerVec_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, x_1]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, q]; rw [Finset.sum_comm]
    conv_lhs => enter [2, q, 2, x]; rw [Finset.sum_comm]
    conv_lhs => enter [2, q]; rw [Finset.sum_comm]
  rw [hrearr, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · have hinner :
          (∑ x : Fin n, ∑ x_1 : Fin p,
            γ i j * (a i k * a i x * (b j l * b j x_1)) * (a i x * b j x_1)) =
            γ i j * (a i k * b j l) *
              ((∑ x : Fin n, a i x * a i x) * (∑ x_1 : Fin p, b j x_1 * b j x_1)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x_1 _ => by ring
      have hai : ∑ x : Fin n, a i x * a i x = 1 := by simpa [dotProduct] using ha i i
      have hbj : ∑ x_1 : Fin p, b j x_1 * b j x_1 = 1 := by simpa [dotProduct] using hb j j
      rw [hinner, hai, hbj, mul_one, mul_one]
    · intro r _ hrj
      have hinner :
          (∑ x : Fin n, ∑ x_1 : Fin p,
            γ i r * (a i k * a i x * (b r l * b r x_1)) * (a i x * b j x_1)) =
            γ i r * (a i k * b r l) *
              ((∑ x : Fin n, a i x * a i x) * (∑ x_1 : Fin p, b r x_1 * b j x_1)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x_1 _ => by ring
      have hbrj : ∑ x_1 : Fin p, b r x_1 * b j x_1 = 0 := by
        simpa [dotProduct, hrj] using hb r j
      rw [hinner, hbrj, mul_zero, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro q _ hqi
    refine Finset.sum_eq_zero fun r _ => ?_
    have hinner :
        (∑ x : Fin n, ∑ x_1 : Fin p,
          γ q r * (a q k * a q x * (b r l * b r x_1)) * (a i x * b j x_1)) =
          γ q r * (a q k * b r l) *
            ((∑ x : Fin n, a q x * a i x) * (∑ x_1 : Fin p, b r x_1 * b j x_1)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x_1 _ => by ring
    have haqi : ∑ x : Fin n, a q x * a i x = 0 := by
      simpa [dotProduct, hqi] using ha q i
    rw [hinner, haqi, zero_mul, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Proposition 3.2 (exact covariance of bi-projected coordinates)**: under
`rowVecMatrixNormalMeasure Θ` with $\varTheta$ positive definite, the covariance of
$\gamma_{ij} = a_i^\top Z b_j$ and $\gamma_{i'j'} = a_{i'}^\top Z b_{j'}$ is
$(a_i \otimes b_j)^\top \varTheta^{-1} (a_{i'} \otimes b_{j'})$. -/
theorem cov_rowVecMatrixNormalMeasure_biProj
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : Θ.PosDef)
    (a a' : Fin n → ℝ) (b b' : Fin p → ℝ) :
    cov[fun Z : Matrix (Fin n) (Fin p) ℝ => a ⬝ᵥ (Z.mulVec b),
        fun Z : Matrix (Fin n) (Fin p) ℝ => a' ⬝ᵥ (Z.mulVec b');
        rowVecMatrixNormalMeasure Θ] =
      kroneckerVec a b ⬝ᵥ Θ⁻¹.mulVec (kroneckerVec a' b') := by
  have hlaw :
      (rowVecMatrixNormalMeasure Θ).map (rowVecMeasurableEquiv n p) =
        ProbabilityTheory.multivariateGaussian 0 Θ⁻¹ := by
    rw [rowVecMatrixNormalMeasure_def, Measure.map_map (MeasurableEquiv.measurable _)
      (MeasurableEquiv.measurable _)]
    simp
  have hmeas_lin : ∀ (u : Fin n → ℝ) (v : Fin p → ℝ),
      AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin n × Fin p) => kroneckerVec u v ⬝ᵥ z.ofLp)
        ((rowVecMatrixNormalMeasure Θ).map (rowVecMeasurableEquiv n p)) := by
    intro u v
    have hcont : Continuous
        (fun z : EuclideanSpace ℝ (Fin n × Fin p) => kroneckerVec u v ⬝ᵥ z.ofLp) := by
      simp only [dotProduct]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hcov_pull :
      cov[fun Z : Matrix (Fin n) (Fin p) ℝ => a ⬝ᵥ (Z.mulVec b),
          fun Z : Matrix (Fin n) (Fin p) ℝ => a' ⬝ᵥ (Z.mulVec b');
          rowVecMatrixNormalMeasure Θ] =
        cov[fun z : EuclideanSpace ℝ (Fin n × Fin p) => kroneckerVec a b ⬝ᵥ z.ofLp,
            fun z : EuclideanSpace ℝ (Fin n × Fin p) => kroneckerVec a' b' ⬝ᵥ z.ofLp;
            ProbabilityTheory.multivariateGaussian 0 Θ⁻¹] := by
    rw [← hlaw, covariance_map (hmeas_lin a b) (hmeas_lin a' b')
      (MeasurableEquiv.measurable _).aemeasurable]
    congr 1
    · funext Z
      simp only [Function.comp_apply, dotProduct, Matrix.mulVec, kroneckerVec_apply,
        rowVecMeasurableEquiv_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · funext Z
      simp only [Function.comp_apply, dotProduct, Matrix.mulVec, kroneckerVec_apply,
        rowVecMeasurableEquiv_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hcov_pull]
  have h1 : (fun z : EuclideanSpace ℝ (Fin n × Fin p) => kroneckerVec a b ⬝ᵥ z.ofLp) =
      fun z =>
        ⟪(WithLp.equiv 2 _).symm (kroneckerVec a b), (1 : Matrix _ _ ℝ).toEuclideanLin z⟫ := by
    funext z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [star_trivial]
  have h2 : (fun z : EuclideanSpace ℝ (Fin n × Fin p) => kroneckerVec a' b' ⬝ᵥ z.ofLp) =
      fun z => ⟪(WithLp.equiv 2 _).symm (kroneckerVec a' b'),
        (1 : Matrix _ _ ℝ).toEuclideanLin z⟫ := by
    funext z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [star_trivial]
  rw [h1, h2, TauCeti.Probability.covariance_inner_matrix_multivariateGaussian 0 hΘ.inv.posSemidef]
  simp

/-- **Proposition 3.2 item 4 ($T_3$ covariance factorization)**: when
$\varTheta = \varPhi^{-1} \otimes \varPsi^{-1}$ with $\varPhi = \sum_i \sigma_i^2 a_i a_i^\top$
and $\varPsi = \sum_j \tau_j^2 b_j b_j^\top$ in orthonormal bases $\{a_i\}, \{b_j\}$, the
bi-projected coordinates $\gamma_{ij} = a_i^\top Z b_j$ have separable variance
$\mathrm{cov}[\gamma_{ij}, \gamma_{i'j'}] = \sigma_i^2 \tau_j^2 \delta_{ii'}\delta_{jj'}$. -/
theorem cov_rowVecMatrixNormalMeasure_biProj_of_isTypeT3
    {Φ : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin p) (Fin p) ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef)
    (a : Fin n → Fin n → ℝ) (b : Fin p → Fin p → ℝ)
    (σSq : Fin n → ℝ) (τSq : Fin p → ℝ)
    (ha : IsOrthonormalFamily a) (hb : IsOrthonormalFamily b)
    (hΦ_spec : Φ = ∑ i : Fin n, σSq i • rankOneMat (a i))
    (hΨ_spec : Ψ = ∑ j : Fin p, τSq j • rankOneMat (b j))
    (i i' : Fin n) (j j' : Fin p) :
    cov[fun Z : Matrix (Fin n) (Fin p) ℝ => a i ⬝ᵥ (Z.mulVec (b j)),
        fun Z : Matrix (Fin n) (Fin p) ℝ => a i' ⬝ᵥ (Z.mulVec (b j'));
        rowVecMatrixNormalMeasure (Φ⁻¹ ⊗ₖ Ψ⁻¹)] =
      if i = i' ∧ j = j' then σSq i * τSq j else 0 := by
  have hΘ : (Φ⁻¹ ⊗ₖ Ψ⁻¹).PosDef := hΦ.inv.kronecker hΨ.inv
  rw [cov_rowVecMatrixNormalMeasure_biProj hΘ, Matrix.inv_kronecker,
    Matrix.nonsing_inv_nonsing_inv Φ (IsUnit.mk0 _ hΦ.det_pos.ne'),
    Matrix.nonsing_inv_nonsing_inv Ψ (IsUnit.mk0 _ hΨ.det_pos.ne')]
  have hΦ_mul : Φ.mulVec (a i') = σSq i' • a i' := by
    rw [hΦ_spec, Matrix.sum_mulVec, Finset.sum_eq_single i']
    · rw [Matrix.smul_mulVec, rankOneMat_mulVec, ha i' i']
      simp
    · intro r _ hri'
      rw [Matrix.smul_mulVec, rankOneMat_mulVec, ha r i', ite_eq_right hri']
      simp
    · intro hi'
      exact absurd (Finset.mem_univ i') hi'
  have hΨ_mul : Ψ.mulVec (b j') = τSq j' • b j' := by
    rw [hΨ_spec, Matrix.sum_mulVec, Finset.sum_eq_single j']
    · rw [Matrix.smul_mulVec, rankOneMat_mulVec, hb j' j']
      simp
    · intro r _ hrj'
      rw [Matrix.smul_mulVec, rankOneMat_mulVec, hb r j', ite_eq_right hrj']
      simp
    · intro hj'
      exact absurd (Finset.mem_univ j') hj'
  have hkron_mul :
      (Φ ⊗ₖ Ψ).mulVec (kroneckerVec (a i') (b j')) =
        (σSq i' * τSq j') • kroneckerVec (a i') (b j') := by
    ext ⟨k, l⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, kroneckerVec_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hfactor :
        (∑ x : Fin n, ∑ x_1 : Fin p, Φ k x * Ψ l x_1 * (a i' x * b j' x_1)) =
          (∑ x : Fin n, Φ k x * a i' x) * (∑ x_1 : Fin p, Ψ l x_1 * b j' x_1) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x_1 _ => by ring
    have h1 := congrFun hΦ_mul k
    have h2 := congrFun hΨ_mul l
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [hfactor, h1, h2]
    ring
  rw [hkron_mul, dotProduct_smul, smul_eq_mul]
  have hdot :
      kroneckerVec (a i) (b j) ⬝ᵥ kroneckerVec (a i') (b j') =
        (a i ⬝ᵥ a i') * (b j ⬝ᵥ b j') := by
    simp only [dotProduct, kroneckerVec_apply, Fintype.sum_prod_type, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x_1 _ => by ring
  rw [hdot, ha i i', hb j j']
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

end SpectralAndCovariance

end Papers.arxiv_2505_00470
