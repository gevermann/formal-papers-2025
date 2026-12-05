module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17694.RecurrenceMatrices

/-!
# Christoffel–Darboux Kernels, Christoffel–Darboux Formula, and Aitken–Berg–Collar Theorem

Formalization under standard Lean axioms of the bivariate mixed-type Christoffel–Darboux kernels
$K^{[n]}(\boldsymbol{x}, \boldsymbol{y})$, their normalization invariance across $(A, B)$ and
$(A^{\mathrm{I}}, B^{\mathrm{II}})$, the semi-infinite coordinate-projection representation
$K^{[n]}(\boldsymbol{x}, \boldsymbol{y}) = A(\boldsymbol{x}) \Pi_n B(\boldsymbol{y})$, the
reproducing-kernel and left/right projection properties on matrix polynomials of bounded
graded-lexicographic degree, the active corner blocks $\mathscr{T}_k^{[>n, n]}$ and
$\mathscr{T}_k^{[n, >n]}$ with their exact boundary entries, the bivariate matrix
Christoffel–Darboux identity, the concrete $(p, q, k, n) = (2, 1, 0, 3)$ case study together with
witnesses for the Section 5 index/dimension errata, the truncation inheritance of Gauss–Borel
factorizations, and the Aitken–Berg–Collar theorem.

## Main declarations

- **Christoffel–Darboux kernels**: `cdKernel`, `cdKernel_def`, `cdKernel_apply`,
  `cdKernel_apply_range`, `cdKernelNorm`, `cdKernelNorm_def`, `cdKernelNorm_apply`,
  `cdKernel_eq_cdKernelNorm`, `cdKernel_eq_semiInfCoordProj`,
  `cdKernel_eq_semiInfCoordProj_right`, `cdKernelNorm_eq_semiInfCoordProj`,
  `cdKernelNorm_eq_semiInfCoordProj_right`.
- **Reproduction and projection properties**: `evalMatrixIntegral`, `evalMatrixIntegral_def`,
  `evalMatrixIntegral_apply`, `evalMatrixIntegral_map_evalBiv`, `cdKernel_reproduction`,
  `cdKernel_left_projection`, `cdKernel_right_projection`.
- **Active corner blocks, slices, and Christoffel–Darboux identity**: `cdActiveBlockLower`,
  `cdActiveBlockUpper`, `cdSliceANormUpper`, `cdSliceBMonicLower`, `cdSliceANormLower`,
  `cdSliceBMonicUpper`, `cdActiveBlockLower_topLeft`, `cdActiveBlockLower_bottomRight`,
  `cdActiveBlockUpper_topLeft_of_notMem`, `cdActiveBlockUpper_bottomRight`,
  `cdKernel_christoffel_darboux`.
- **Example and Section 5 errata witnesses**: `cdExample_dims`,
  `cdExample_activeBlockLower_entry_3_0`, `cdExample_activeBlockUpper_entries`,
  `cdExample_activeBlockLower_boxed_entries`, `cdExample_upperBlock_fourRows_and_zeroRows`,
  `cdExample_activeBlockLower_matrix`, `cdExample_activeBlockUpper_matrix`,
  `cdExample_christoffel_darboux`, `cdErratum_offset_swap_at_four`,
  `cdErratum_upper_topLeft_ne_one_identity`, `cdErratum_upper_topLeft_ne_one_momentMatrix`,
  `cdErratum_dim_formula_discrepancy`.
- **Truncation inheritance and Aitken–Berg–Collar theorem**:
  `momentMatrix_semiInfTrunc_gaussBorel`, `momentMatrix_semiInfTrunc_eq_lu`, `cdKernel_abc`.

## Source correspondence

- Section 5 (`arXiv:2507.17694v2`, lines 1296–1640): Definition 5.1, Lemma 5.2, Proposition 5.3
  (Reproduction Property), Proposition 5.4
  (Projection Property), Corollary 5.5, Example 5.6, Theorem 5.7, Example 5.8,
  Lemma 5.9, and Theorem 5.10 (Aitken–Berg–Collar).

## Formalization Notes

- **Example 5.6 display of $T_1^{[3, >3]}$ (`arXiv:2507.17694v2`, lines 1449–1453, 1468)**:
  Because $n = 3$, $T_1^{[3, >3]}$ has $n + 1 = 4$ rows ($0, 1, 2, 3$). Since $N_{1;1}^-(4) = 2$
  and $n_{1;1}^+(0) = 1 < 4$, $n_{1;1}^+(1) = 3 < 4$, BOTH row $0$ ($0 \in J_{1;1}$) and row $1$
  ($1 \notin J_{1;1}$) vanish identically for columns $j \ge 4$
  (`cdExample_upperBlock_fourRows_and_zeroRows`), leaving $2$ zero rows above the $2 \times 3$
  active block $\mathscr{T}_1^{[3, >3]}$. Lines 1449–1453 omit one zero row by printing only $3$
  rows for $T_1^{[3, >3]}$, and line 1468 mislabels the bottom-left block $\mathscr{T}_1^{[3, >3]}$
  as $\mathscr{T}_1^{[>3, 3]}$.
- **Swapped $p$/$q$ offsets in $\mathscr{A}^{[n; k]}$ and $\mathscr{B}^{[n; k]}$ (lines 1509–1513
  and 1528–1532)**: $\mathscr{T}_k^{[>n, n]}$ has active columns $[N_{p;k}^-(n + 1), n]$ and
  $\mathscr{T}_k^{[n, >n]}$ has active rows $[N_{q;k}^-(n + 1), n]$, so conformability in Theorem
  5.7 requires $\mathscr{B}^{[n; k]}$ to start at $N_{p;k}^-(n + 1)$ (`cdSliceBMonicLower`) and
  $\mathscr{A}^{[n; k]}$ to start at $N_{q;k}^-(n + 1)$ (`cdSliceANormLower`). The paper reverses
  these two subscripts, which goes unnoticed at $p = 2, q = 1, n = 3$ where
  $N_{2;1}^-(4) = 2 = N_{1;1}^-(4)$, but fails conformability at $n = 4$ where
  $N_{2;1}^-(5) = 2 \neq 3 = N_{1;1}^-(5)$ (`cdErratum_offset_swap_at_four`).
- **Top-left entry of $\mathscr{T}_k^{[n, >n]}$ (line 1485)**: Line 1485 writes
  $T_{(n+1)_p^-, n+1}$ "(always equal to $1$)". The $(0, 0)$ entry is
  $T_{k; N_{q;k}^-(n + 1), n + 1}$, which equals $1$ whenever $n + 1 \notin J_{q;k}$
  (`cdActiveBlockUpper_topLeft_of_notMem`), but can vanish when $n + 1 \in J_{q;k}$; at
  $q = 2, k = 0, n = 0$ ($1 \in J_{2;1}$) it equals $0 \neq 1$ for $S = I$
  (`cdErratum_upper_topLeft_ne_one_identity`) and for a genuine Gauss–Borel factorizable
  $2 \times 2$ moment matrix (`cdErratum_upper_topLeft_ne_one_momentMatrix`).
- **Active-block dimension formulas (line 1485)**: The active dimensions are
  $(n_{p;k}^+(n) - n) \times (n - N_{p;k}^-(n + 1) + 1)$ for $\mathscr{T}_k^{[>n, n]}$ and
  $(n - N_{q;k}^-(n + 1) + 1) \times (n_{q;k}^+(n) - n)$ for $\mathscr{T}_k^{[n, >n]}$, whereas
  line 1485 writes $(n_{p;k}^+ - n + 1)$ (off by $+1$) and $((N+1)_{q;k}^- - n + 1)$
  (reversed sign, giving $0$ at $n = 3$ and $-1 < 0$ at $n = 5$ for $q = 1, k = 0$;
  `cdErratum_dim_formula_discrepancy`).
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2507_17694

/-! ### 1. Christoffel–Darboux Kernels and Coordinate-Projection Form -/

/-- Bivariate mixed-type Christoffel–Darboux kernel
$K^{[n]}(\boldsymbol{x}, \boldsymbol{y}) = A^{[n]}(\boldsymbol{x}) B^{[n]}(\boldsymbol{y})$
under the $(A, B)$ normalization. -/
noncomputable def cdKernel (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  ((polyA p Sbar).map (evalBiv x)).semiInfColTrunc n *
    ((polyB q S h).map (evalBiv y)).semiInfRowTrunc n

/-- Definitional unfolding of `cdKernel`. -/
theorem cdKernel_def (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    cdKernel q p S Sbar h n x y =
      ((polyA p Sbar).map (evalBiv x)).semiInfColTrunc n *
        ((polyB q S h).map (evalBiv y)).semiInfRowTrunc n := by rfl

/-- Entrywise finite-sum formula for `cdKernel`. -/
@[simp, grind =] theorem cdKernel_apply (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) (a : Fin p) (b : Fin q) :
    cdKernel q p S Sbar h n x y a b =
      ∑ i : Fin (n + 1),
        evalBiv x (polyA p Sbar a i.1) * evalBiv y (polyB q S h i.1 b) := by
  rw [cdKernel_def, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ rfl

/-- Entrywise `Finset.range (n + 1)` sum formula
$K_{a, b}^{[n]}(\boldsymbol{x}, \boldsymbol{y}) =
\sum_{i = 0}^n A_i^{(a)}(\boldsymbol{x}) B_i^{(b)}(\boldsymbol{y})$. -/
theorem cdKernel_apply_range (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) (a : Fin p) (b : Fin q) :
    cdKernel q p S Sbar h n x y a b =
      ∑ i ∈ Finset.range (n + 1),
        evalBiv x (polyA p Sbar a i) * evalBiv y (polyB q S h i b) := by
  rw [cdKernel_apply, Fin.sum_univ_eq_sum_range
    (fun i ↦ evalBiv x (polyA p Sbar a i) * evalBiv y (polyB q S h i b))]

/-- Bivariate mixed-type Christoffel–Darboux kernel formed from the monic-left normalization
$(A^{\mathrm{I}}, B^{\mathrm{II}})$. -/
noncomputable def cdKernelNorm (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  ((polyANorm p Sbar h).map (evalBiv x)).semiInfColTrunc n *
    ((polyBMonic q S).map (evalBiv y)).semiInfRowTrunc n

/-- Definitional unfolding of `cdKernelNorm`. -/
theorem cdKernelNorm_def (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    cdKernelNorm q p S Sbar h n x y =
      ((polyANorm p Sbar h).map (evalBiv x)).semiInfColTrunc n *
        ((polyBMonic q S).map (evalBiv y)).semiInfRowTrunc n := by rfl

/-- Entrywise finite-sum formula for `cdKernelNorm`. -/
@[simp, grind =] theorem cdKernelNorm_apply (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) (a : Fin p) (b : Fin q) :
    cdKernelNorm q p S Sbar h n x y a b =
      ∑ i : Fin (n + 1),
        evalBiv x (polyANorm p Sbar h a i.1) * evalBiv y (polyBMonic q S i.1 b) := by
  rw [cdKernelNorm_def, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ rfl

/-- Entrywise `Finset.range (n + 1)` sum formula for `cdKernelNorm`. -/
theorem cdKernelNorm_apply_range (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) (a : Fin p) (b : Fin q) :
    cdKernelNorm q p S Sbar h n x y a b =
      ∑ i ∈ Finset.range (n + 1),
        evalBiv x (polyANorm p Sbar h a i) * evalBiv y (polyBMonic q S i b) := by
  rw [cdKernelNorm_apply, Fin.sum_univ_eq_sum_range
    (fun i ↦ evalBiv x (polyANorm p Sbar h a i) * evalBiv y (polyBMonic q S i b))]

/-- **Normalization invariance of the CD kernel**: the unnormalized $(A, B)$ gauge and the
$(A^{\mathrm{I}}, B^{\mathrm{II}})$ gauge yield the exact same kernel
$K^{[n]}(\boldsymbol{x}, \boldsymbol{y})$. -/
theorem cdKernel_eq_cdKernelNorm (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) :
    cdKernel q p S Sbar h n x y = cdKernelNorm q p S Sbar h n x y := by
  ext a b
  rw [cdKernel_apply, cdKernelNorm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyB_apply_eq_inv_mul_polyBMonic_apply, polyANorm_apply_eq_polyA_apply_mul_inv,
    evalBiv_mul, evalBiv_mul, evalBiv_C, evalBiv_C, mul_assoc]

/-- **Coordinate-projection expression of the CD kernel (left association)**:
$K^{[n]}(\boldsymbol{x}, \boldsymbol{y}) = (A(\boldsymbol{x}) \Pi_n) B(\boldsymbol{y})$. -/
theorem cdKernel_eq_semiInfCoordProj (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) :
    cdKernel q p S Sbar h n x y =
      (((polyA p Sbar).map (evalBiv x)).supportMul (Matrix.semiInfCoordProj ℝ n)).supportMul
        ((polyB q S h).map (evalBiv y)) := by
  rw [cdKernel_def, Matrix.supportMul_semiInfCoordProj_supportMul]

/-- **Coordinate-projection expression of the CD kernel (right association)**:
$K^{[n]}(\boldsymbol{x}, \boldsymbol{y}) = A(\boldsymbol{x}) (\Pi_n B(\boldsymbol{y}))$. -/
theorem cdKernel_eq_semiInfCoordProj_right (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) :
    cdKernel q p S Sbar h n x y =
      ((polyA p Sbar).map (evalBiv x)).supportMul
        ((Matrix.semiInfCoordProj ℝ n).supportMul ((polyB q S h).map (evalBiv y))) := by
  rw [cdKernel_def, ← Matrix.mul_one (((polyA p Sbar).map (evalBiv x)).semiInfColTrunc n),
    ← Matrix.supportMul_semiInfZeroPad_supportMul_right,
    Matrix.semiInfZeroPad_one_eq_semiInfCoordProj]

/-- Coordinate-projection expression of `cdKernelNorm` (left association). -/
theorem cdKernelNorm_eq_semiInfCoordProj (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (x y : ℝ × ℝ) :
    cdKernelNorm q p S Sbar h n x y =
      (((polyANorm p Sbar h).map (evalBiv x)).supportMul (Matrix.semiInfCoordProj ℝ n)).supportMul
        ((polyBMonic q S).map (evalBiv y)) := by
  rw [cdKernelNorm_def, Matrix.supportMul_semiInfCoordProj_supportMul]

/-- Coordinate-projection expression of `cdKernelNorm` (right association). -/
theorem cdKernelNorm_eq_semiInfCoordProj_right (q p : ℕ) (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ)
    (n : ℕ) (x y : ℝ × ℝ) :
    cdKernelNorm q p S Sbar h n x y =
      ((polyANorm p Sbar h).map (evalBiv x)).supportMul
        ((Matrix.semiInfCoordProj ℝ n).supportMul ((polyBMonic q S).map (evalBiv y))) := by
  rw [cdKernelNorm_def,
    ← Matrix.mul_one (((polyANorm p Sbar h).map (evalBiv x)).semiInfColTrunc n),
    ← Matrix.supportMul_semiInfZeroPad_supportMul_right,
    Matrix.semiInfZeroPad_one_eq_semiInfCoordProj]

/-! ### 2. Reproduction and Left/Right Projection Properties -/

/-- Rectangular matrix integral $\int_\Delta F(\boldsymbol{t}) \, \mathrm{d}\mu(\boldsymbol{t}) \,
G(\boldsymbol{t})$ of real matrix-valued functions against a $q \times p$ matrix of signed Borel
measures. -/
noncomputable def evalMatrixIntegral {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (F : ℝ × ℝ → Matrix α (Fin q) ℝ) (G : ℝ × ℝ → Matrix (Fin p) β ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦
    ∑ b : Fin q, ∑ a : Fin p, signedIntegral Δ (μ b a) (fun t ↦ F t i b * G t a j)

/-- Definitional unfolding of `evalMatrixIntegral`. -/
theorem evalMatrixIntegral_def {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (F : ℝ × ℝ → Matrix α (Fin q) ℝ) (G : ℝ × ℝ → Matrix (Fin p) β ℝ) :
    evalMatrixIntegral Δ μ F G = Matrix.of fun i j ↦
      ∑ b : Fin q, ∑ a : Fin p, signedIntegral Δ (μ b a) (fun t ↦ F t i b * G t a j) := by rfl

/-- Entrywise formula for `evalMatrixIntegral`. -/
@[simp, grind =] theorem evalMatrixIntegral_apply {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (F : ℝ × ℝ → Matrix α (Fin q) ℝ) (G : ℝ × ℝ → Matrix (Fin p) β ℝ) (i : α) (j : β) :
    evalMatrixIntegral Δ μ F G i j =
      ∑ b : Fin q, ∑ a : Fin p, signedIntegral Δ (μ b a) (fun t ↦ F t i b * G t a j) := by rfl

/-- On evaluated bivariate polynomial matrices, `evalMatrixIntegral` agrees with
`polyMatrixIntegral`. -/
theorem evalMatrixIntegral_map_evalBiv {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ)) :
    evalMatrixIntegral Δ μ (fun t ↦ L.map (evalBiv t)) (fun t ↦ R.map (evalBiv t)) =
      polyMatrixIntegral Δ μ L R := by
  ext i j; simp only [evalMatrixIntegral_apply, polyMatrixIntegral_apply, Matrix.map_apply]

private lemma hasFiniteRows_supportMul_semiInfCoordProj {α : Type*} (X : Matrix α ℕ ℝ) (n : ℕ) :
    (X.supportMul (Matrix.semiInfCoordProj ℝ n)).HasFiniteRows := fun i ↦
  (Finset.range (n + 1)).finite_toSet.subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; apply hk
    rw [Matrix.semiInfCoordProj_def, Matrix.supportMul_diagonal_apply,
      ite_eq_right_iff.mpr fun hle ↦ by omega, mul_zero]

private lemma hasFiniteCols_semiInfCoordProj_supportMul {γ : Type*} (n : ℕ) (Y : Matrix ℕ γ ℝ) :
    ((Matrix.semiInfCoordProj ℝ n).supportMul Y).HasFiniteCols := fun j ↦
  (Finset.range (n + 1)).finite_toSet.subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; apply hk
    rw [Matrix.semiInfCoordProj_def, Matrix.diagonal_supportMul_apply,
      ite_eq_right_iff.mpr fun hle ↦ by omega, zero_mul]

private lemma map_evalBiv_supportMul_semiInfCoordProj_left {q p : ℕ}
    (A : Matrix (Fin p) ℕ (MvPolynomial (Fin 2) ℝ))
    (B : Matrix ℕ (Fin q) (MvPolynomial (Fin 2) ℝ)) (n : ℕ) (t y : ℝ × ℝ) :
    (A.map (evalBiv t)).supportMul ((Matrix.semiInfCoordProj ℝ n).supportMul (B.map (evalBiv y))) =
      (A.supportMul (((Matrix.semiInfCoordProj ℝ n).supportMul (B.map (evalBiv y))).map
        MvPolynomial.C)).map (evalBiv t) := by
  let R : Matrix ℕ (Fin q) ℝ := (Matrix.semiInfCoordProj ℝ n).supportMul (B.map (evalBiv y))
  have hRc : R.HasFiniteCols := hasFiniteCols_semiInfCoordProj_supportMul n _
  have hmap := Matrix.map_supportMul_of_hasFiniteCols (MvPolynomial.eval ![t.1, t.2])
    (hRc.map (map_zero (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ))) (A := A)
  have hR : (R.map MvPolynomial.C).map (MvPolynomial.eval ![t.1, t.2]) = R := by ext i j; simp
  have hA : A.map (MvPolynomial.eval ![t.1, t.2]) = A.map (evalBiv t) := by
    ext i j; simp only [Matrix.map_apply, evalBiv_def]
  have hRHS : (A.supportMul (R.map MvPolynomial.C)).map (evalBiv t) =
      (A.supportMul (R.map MvPolynomial.C)).map (MvPolynomial.eval ![t.1, t.2]) := by
    ext i j; simp only [Matrix.map_apply, evalBiv_def]
  rw [hRHS, hmap, hR, hA]

private lemma map_evalBiv_supportMul_semiInfCoordProj_right {q p : ℕ}
    (A : Matrix (Fin p) ℕ (MvPolynomial (Fin 2) ℝ))
    (B : Matrix ℕ (Fin q) (MvPolynomial (Fin 2) ℝ)) (n : ℕ) (x t : ℝ × ℝ) :
    ((A.map (evalBiv x)).supportMul (Matrix.semiInfCoordProj ℝ n)).supportMul (B.map (evalBiv t)) =
      ((((A.map (evalBiv x)).supportMul (Matrix.semiInfCoordProj ℝ n)).map
        MvPolynomial.C).supportMul
        B).map (evalBiv t) := by
  let L : Matrix (Fin p) ℕ ℝ := (A.map (evalBiv x)).supportMul (Matrix.semiInfCoordProj ℝ n)
  have hLr : L.HasFiniteRows := hasFiniteRows_supportMul_semiInfCoordProj _ n
  have hmap := Matrix.map_supportMul_of_hasFiniteRows (MvPolynomial.eval ![t.1, t.2])
    (hLr.map (map_zero (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ))) (B := B)
  have hL : (L.map MvPolynomial.C).map (MvPolynomial.eval ![t.1, t.2]) = L := by ext i j; simp
  have hB : B.map (MvPolynomial.eval ![t.1, t.2]) = B.map (evalBiv t) := by
    ext i j; simp only [Matrix.map_apply, evalBiv_def]
  have hRHS : ((L.map MvPolynomial.C).supportMul B).map (evalBiv t) =
      ((L.map MvPolynomial.C).supportMul B).map (MvPolynomial.eval ![t.1, t.2]) := by
    ext i j; simp only [Matrix.map_apply, evalBiv_def]
  rw [hRHS, hmap, hL, hB]

/-- **Reproduction property of the CD kernel**:
$\int_\Delta K^{[n]}(\boldsymbol{x}, \boldsymbol{t}) \, \mathrm{d}\mu(\boldsymbol{t}) \,
K^{[n]}(\boldsymbol{t}, \boldsymbol{y}) = K^{[n]}(\boldsymbol{x}, \boldsymbol{y})$. -/
theorem cdKernel_reproduction {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    (n : ℕ) (x y : ℝ × ℝ) :
    evalMatrixIntegral Δ μ (fun t ↦ cdKernel q p S Sbar h n x t)
        (fun t ↦ cdKernel q p S Sbar h n t y) =
      cdKernel q p S Sbar h n x y := by
  let Ax : Matrix (Fin p) ℕ ℝ := (polyA p Sbar).map (evalBiv x)
  let By : Matrix ℕ (Fin q) ℝ := (polyB q S h).map (evalBiv y)
  let P : Matrix ℕ ℕ ℝ := Matrix.semiInfCoordProj ℝ n
  have hL : (fun t ↦ cdKernel q p S Sbar h n x t) =
      fun t ↦ (((Ax.supportMul P).map MvPolynomial.C).supportMul (polyB q S h)).map (evalBiv t) :=
    funext fun t ↦ (cdKernel_eq_semiInfCoordProj q p S Sbar h n x t).trans
      (map_evalBiv_supportMul_semiInfCoordProj_right (polyA p Sbar) (polyB q S h) n x t)
  have hR : (fun t ↦ cdKernel q p S Sbar h n t y) =
      fun t ↦ ((polyA p Sbar).supportMul ((P.supportMul By).map MvPolynomial.C)).map (evalBiv t) :=
    funext fun t ↦ (cdKernel_eq_semiInfCoordProj_right q p S Sbar h n t y).trans
      (map_evalBiv_supportMul_semiInfCoordProj_left (polyA p Sbar) (polyB q S h) n t y)
  rw [hL, hR, evalMatrixIntegral_map_evalBiv,
    supportMul_polyMatrixIntegral hΔ μ (hasFiniteRows_supportMul_semiInfCoordProj Ax n),
    polyMatrixIntegral_supportMul hΔ μ _ _ (hasFiniteCols_semiInfCoordProj_supportMul n By),
    polyMatrixIntegral_polyB_polyA hΔ hGB, Matrix.one_supportMul,
    Matrix.supportMul_assoc_of_hasFiniteCols_right (Matrix.hasFiniteCols_semiInfCoordProj ℝ n)
      (hasFiniteCols_semiInfCoordProj_supportMul n By),
    ← Matrix.supportMul_assoc_of_hasFiniteRows_left (Matrix.hasFiniteRows_semiInfCoordProj ℝ n)
      (Matrix.hasFiniteRows_semiInfCoordProj ℝ n),
    Matrix.semiInfCoordProj_supportMul_self, cdKernel_eq_semiInfCoordProj_right]

private lemma monomialMatrix_transpose_supportMul_coeffMatrix {p I : ℕ} [NeZero p]
    {P : Matrix (Fin p) (Fin p) (MvPolynomial (Fin 2) ℝ)}
    (hP : ∀ a a' : Fin p, ∀ m ∈ (P a a').support, monomialGrlexPos m ≤ I) :
    let C : Matrix ℕ (Fin p) ℝ := Matrix.of fun k a' ↦
      if k < (I + 1) * p then
        (P ⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩ a').coeff (grlexMonomialExp (k / p))
      else 0
    (monomialMatrix p)ᵀ.supportMul (C.map MvPolynomial.C) = P := by
  intro C
  have hp : 0 < p := NeZero.pos p
  ext1 a a'
  have hsub : {k : ℕ | (C.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) k a' ≠ 0} ⊆
      (Finset.range ((I + 1) * p) : Set ℕ) := fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; apply hk
    simp only [C, Matrix.map_apply, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, map_zero]
  rw [Matrix.supportMul_apply_eq_sum_of_colSupport_subset hsub]
  have hsplit : ∑ k ∈ Finset.range ((I + 1) * p),
        (monomialMatrix p)ᵀ a k * (C.map MvPolynomial.C) k a' =
      ∑ K ∈ Finset.range (I + 1), ∑ c ∈ Finset.range p,
        monomialMatrix p (K * p + c) a * MvPolynomial.C (C (K * p + c) a') := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun k _ ↦ (k / p, k % p)) (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ heq ↦ ?_) (fun kc hkc ↦ ?_) (fun k _ ↦ ?_)
    · rw [Finset.mem_range] at hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr hk, Nat.mod_lt k hp⟩
    · have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
      dsimp only at h1 h2; rw [← Nat.div_add_mod k₁ p, ← Nat.div_add_mod k₂ p, h1, h2]
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkc
      refine ⟨kc.1 * p + kc.2, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
      · have hle : (kc.1 + 1) * p ≤ (I + 1) * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.add_mul, one_mul] at hle; omega
      · dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hkc.2, Nat.add_zero]
      · dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkc.2]
    · have hdm : k / p * p + k % p = k := by rw [Nat.mul_comm, Nat.div_add_mod]
      simp only [Matrix.transpose_apply, Matrix.map_apply, hdm]
  rw [hsplit]
  conv_rhs => rw [eq_sum_range_of_forall_monomialGrlexPos_le (hP a a')]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [Finset.mem_range] at hK
  rw [Finset.sum_eq_single (a : ℕ) (fun c hc hca ↦ ?_)
    (fun ha ↦ absurd (Finset.mem_range.mpr a.isLt) ha)]
  · have hlt : K * p + (a : ℕ) < (I + 1) * p := by
      have hle : (K + 1) * p ≤ (I + 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul, one_mul] at hle; have := a.isLt; omega
    have hdiv : (K * p + (a : ℕ)) / p = K := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
    have hmod : (K * p + (a : ℕ)) % p = (a : ℕ) := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
    simp only [C, Matrix.of_apply, hlt, ↓reduceIte, hdiv, monomialMatrix_apply, hmod, ↓reduceIte,
      Fin.eta]
    exact mul_comm _ _
  · rw [Finset.mem_range] at hc
    have hmod : (K * p + c) % p = c := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    rw [monomialMatrix_apply, hmod, ite_eq_right_iff.mpr fun h ↦ absurd h hca, zero_mul]

private lemma coeffMatrix_supportMul_monomialMatrix {q I : ℕ} [NeZero q]
    {P : Matrix (Fin q) (Fin q) (MvPolynomial (Fin 2) ℝ)}
    (hP : ∀ b b' : Fin q, ∀ m ∈ (P b b').support, monomialGrlexPos m ≤ I) :
    let R : Matrix (Fin q) ℕ ℝ := Matrix.of fun b k ↦
      if k < (I + 1) * q then
        (P b ⟨k % q, Nat.mod_lt k (NeZero.pos q)⟩).coeff (grlexMonomialExp (k / q))
      else 0
    (R.map MvPolynomial.C).supportMul (monomialMatrix q) = P := by
  intro R
  have hPt : ∀ a a' : Fin q, ∀ m ∈ (Pᵀ a a').support, monomialGrlexPos m ≤ I := fun _ _ ↦ hP _ _
  have h := congr_arg Matrix.transpose (monomialMatrix_transpose_supportMul_coeffMatrix hPt)
  rw [Matrix.supportMul_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose] at h
  convert h using 1; ext b k; simp [R, Matrix.map_apply]

/-- **Left projection property of the CD kernel**: for any $p \times p$ matrix polynomial
$P(\boldsymbol{x})$ whose entries have graded-lexicographic positions $\le I$ (in particular any
monic $p \times p$ matrix polynomial of grlex-degree $I$),
$\int_\Delta K^{[n]}(\boldsymbol{x}, \boldsymbol{y}) \, \mathrm{d}\mu(\boldsymbol{y}) \,
P(\boldsymbol{y}) = P(\boldsymbol{x})$ whenever $n \ge I p + p - 1$. -/
theorem cdKernel_left_projection {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    {I n : ℕ} (hn : I * p + p - 1 ≤ n)
    (P : Matrix (Fin p) (Fin p) (MvPolynomial (Fin 2) ℝ))
    (hP : ∀ a a' : Fin p, ∀ m ∈ (P a a').support, monomialGrlexPos m ≤ I)
    (x : ℝ × ℝ) :
    evalMatrixIntegral Δ μ (fun y ↦ cdKernel q p S Sbar h n x y)
        (fun y ↦ P.map (evalBiv y)) = P.map (evalBiv x) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hp : 0 < p := NeZero.pos p
  have hIp : (I + 1) * p ≤ n + 1 := by rw [Nat.add_mul, one_mul]; omega
  let C : Matrix ℕ (Fin p) ℝ := Matrix.of fun k a' ↦
    if k < (I + 1) * p then
      (P ⟨k % p, Nat.mod_lt k hp⟩ a').coeff (grlexMonomialExp (k / p))
    else 0
  have hC_eq : (monomialMatrix p)ᵀ.supportMul (C.map MvPolynomial.C) = P :=
    monomialMatrix_transpose_supportMul_coeffMatrix hP
  have hC_zero : ∀ k a', (I + 1) * p ≤ k → C k a' = 0 := fun k a' hk ↦ by
    simp only [C, Matrix.of_apply, ite_eq_right_iff]; intro hlt; omega
  have hC_cols : C.HasFiniteCols := fun a' ↦
    (Finset.range ((I + 1) * p)).finite_toSet.subset fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hk (hC_zero k a' (by omega))
  have hSb := hGB.isUnitLowerTriangular_right
  have hSbInvT_cols : (Sbar.semiInfUnitLowerInv)ᵀ.HasFiniteCols :=
    hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
  have hSbT_cols : Sbarᵀ.HasFiniteCols := hSb.transpose.isUpperTriangular.hasFiniteCols_nat
  let W : Matrix ℕ (Fin p) ℝ := (Sbar.semiInfUnitLowerInv)ᵀ.supportMul C
  have hW_cols : W.HasFiniteCols := hSbInvT_cols.supportMul hC_cols
  have hW_zero : ∀ k a', (I + 1) * p ≤ k → W k a' = 0 := fun k a' hk ↦ by
    dsimp only [W]; rw [Matrix.supportMul_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
    rcases lt_or_ge l ((I + 1) * p) with hlt | hge
    · rw [Matrix.transpose_apply,
        hSb.semiInfUnitLowerInv.apply_of_lt (by omega : l < k), zero_mul]
    · rw [hC_zero l a' hge, mul_zero]
  have hPW : (Matrix.semiInfCoordProj ℝ n).supportMul W = W := by
    ext k a'; rw [Matrix.semiInfCoordProj_def, Matrix.diagonal_supportMul_apply]
    split_ifs with hkn
    · exact one_mul _
    · rw [zero_mul, hW_zero k a' (by omega)]
  let Ax : Matrix (Fin p) ℕ ℝ := (polyA p Sbar).map (evalBiv x)
  have hL : (fun y ↦ cdKernel q p S Sbar h n x y) =
      fun y ↦ (((Ax.supportMul (Matrix.semiInfCoordProj ℝ n)).map MvPolynomial.C).supportMul
        (polyB q S h)).map (evalBiv y) :=
    funext fun y ↦ (cdKernel_eq_semiInfCoordProj q p S Sbar h n x y).trans
      (map_evalBiv_supportMul_semiInfCoordProj_right (polyA p Sbar) (polyB q S h) n x y)
  have hP_eval : (fun y ↦ P.map (evalBiv y)) =
      fun y ↦ ((monomialMatrix p)ᵀ.supportMul (C.map MvPolynomial.C)).map (evalBiv y) := by
    rw [hC_eq]
  rw [hL, hP_eval, evalMatrixIntegral_map_evalBiv,
    supportMul_polyMatrixIntegral hΔ μ (hasFiniteRows_supportMul_semiInfCoordProj Ax n),
    polyMatrixIntegral_supportMul hΔ μ _ _ hC_cols, polyMatrixIntegral_polyB_monomial hΔ hGB]
  change (Ax.supportMul (Matrix.semiInfCoordProj ℝ n)).supportMul W = P.map (evalBiv x)
  rw [Matrix.supportMul_assoc_of_hasFiniteCols_right (Matrix.hasFiniteCols_semiInfCoordProj ℝ n)
      hW_cols, hPW]
  dsimp only [Ax]; rw [map_evalBiv_polyA p hSb.isLowerTriangular x]
  have hCanc : Sbarᵀ.supportMul (Sbar.semiInfUnitLowerInv)ᵀ = 1 := by
    rw [← Matrix.supportMul_transpose, hSb.semiInfUnitLowerInv_supportMul, Matrix.transpose_one]
  rw [Matrix.supportMul_assoc_of_hasFiniteCols_right hSbT_cols hW_cols,
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right hSbInvT_cols hC_cols, hCanc,
    Matrix.one_supportMul]
  have hmap := Matrix.map_supportMul_of_hasFiniteCols (MvPolynomial.eval ![x.1, x.2])
    (hC_cols.map (map_zero (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)))
    (A := (monomialMatrix p)ᵀ)
  have hC_eval : (C.map MvPolynomial.C).map (MvPolynomial.eval ![x.1, x.2]) = C := by
    ext i j; simp
  have hX_eval : (monomialMatrix p)ᵀ.map (MvPolynomial.eval ![x.1, x.2]) =
      (monomialMatrixEval p x)ᵀ := by ext i j; simp [monomialMatrixEval_apply]
  have hP_ev : P.map (evalBiv x) = ((monomialMatrix p)ᵀ.supportMul (C.map MvPolynomial.C)).map
      (MvPolynomial.eval ![x.1, x.2]) := by
    rw [hC_eq]; ext i j; simp only [Matrix.map_apply, evalBiv_def]
  rw [hP_ev, hmap, hC_eval, hX_eval]

/-- **Right projection property of the CD kernel**: for any $q \times q$ matrix polynomial
$P(\boldsymbol{x})$ whose entries have graded-lexicographic positions $\le I$ (in particular any
monic $q \times q$ matrix polynomial of grlex-degree $I$),
$\int_\Delta P(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \,
K^{[n]}(\boldsymbol{x}, \boldsymbol{y}) = P(\boldsymbol{y})$ whenever $n \ge I q + q - 1$. -/
theorem cdKernel_right_projection {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    {I n : ℕ} (hn : I * q + q - 1 ≤ n)
    (P : Matrix (Fin q) (Fin q) (MvPolynomial (Fin 2) ℝ))
    (hP : ∀ b b' : Fin q, ∀ m ∈ (P b b').support, monomialGrlexPos m ≤ I)
    (y : ℝ × ℝ) :
    evalMatrixIntegral Δ μ (fun x ↦ P.map (evalBiv x))
        (fun x ↦ cdKernel q p S Sbar h n x y) = P.map (evalBiv y) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hq : 0 < q := NeZero.pos q
  have hIq : (I + 1) * q ≤ n + 1 := by rw [Nat.add_mul, one_mul]; omega
  let R : Matrix (Fin q) ℕ ℝ := Matrix.of fun b k ↦
    if k < (I + 1) * q then
      (P b ⟨k % q, Nat.mod_lt k hq⟩).coeff (grlexMonomialExp (k / q))
    else 0
  have hR_eq : (R.map MvPolynomial.C).supportMul (monomialMatrix q) = P :=
    coeffMatrix_supportMul_monomialMatrix hP
  have hR_zero : ∀ b k, (I + 1) * q ≤ k → R b k = 0 := fun b k hk ↦ by
    simp only [R, Matrix.of_apply, ite_eq_right_iff]; intro hlt; omega
  have hR_rows : R.HasFiniteRows := fun b ↦
    (Finset.range ((I + 1) * q)).finite_toSet.subset fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hk (hR_zero b k (by omega))
  have hS := hGB.isUnitLowerTriangular_left
  have hS_rows : S.HasFiniteRows := hS.isLowerTriangular.hasFiniteRows_nat
  have hSInv_rows : S.semiInfUnitLowerInv.HasFiniteRows :=
    hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
  let V : Matrix (Fin q) ℕ ℝ := R.supportMul S.semiInfUnitLowerInv
  have hV_rows : V.HasFiniteRows := hR_rows.supportMul hSInv_rows
  have hV_zero : ∀ b k, (I + 1) * q ≤ k → V b k = 0 := fun b k hk ↦ by
    dsimp only [V]; rw [Matrix.supportMul_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
    rcases lt_or_ge l ((I + 1) * q) with hlt | hge
    · rw [hS.semiInfUnitLowerInv.apply_of_lt (by omega : l < k), mul_zero]
    · rw [hR_zero b l hge, zero_mul]
  have hVP : V.supportMul (Matrix.semiInfCoordProj ℝ n) = V := by
    ext b k; rw [Matrix.semiInfCoordProj_def, Matrix.supportMul_diagonal_apply]
    split_ifs with hkn
    · exact mul_one _
    · rw [mul_zero, hV_zero b k (by omega)]
  let By : Matrix ℕ (Fin q) ℝ := (polyBMonic q S).map (evalBiv y)
  have hK : (fun x ↦ cdKernel q p S Sbar h n x y) =
      fun x ↦ ((polyANorm p Sbar h).supportMul
        (((Matrix.semiInfCoordProj ℝ n).supportMul By).map MvPolynomial.C)).map (evalBiv x) :=
    funext fun x ↦ by
      rw [cdKernel_eq_cdKernelNorm, cdKernelNorm_eq_semiInfCoordProj_right]
      exact map_evalBiv_supportMul_semiInfCoordProj_left (polyANorm p Sbar h) (polyBMonic q S) n x y
  have hP_eval : (fun x ↦ P.map (evalBiv x)) =
      fun x ↦ ((R.map MvPolynomial.C).supportMul (monomialMatrix q)).map (evalBiv x) := by
    rw [hR_eq]
  rw [hP_eval, hK, evalMatrixIntegral_map_evalBiv,
    supportMul_polyMatrixIntegral hΔ μ hR_rows,
    polyMatrixIntegral_supportMul hΔ μ _ _ (hasFiniteCols_semiInfCoordProj_supportMul n By),
    polyMatrixIntegral_monomial_polyANorm hΔ hGB,
    ← Matrix.supportMul_assoc_of_hasFiniteRows_left hR_rows hSInv_rows,
    ← Matrix.supportMul_assoc_of_hasFiniteRows_left hV_rows
      (Matrix.hasFiniteRows_semiInfCoordProj ℝ n), hVP]
  dsimp only [By]; rw [map_evalBiv_polyBMonic q hS.isLowerTriangular y,
    ← Matrix.supportMul_assoc_of_hasFiniteRows_left hV_rows hS_rows,
    Matrix.supportMul_assoc_of_hasFiniteRows_left hR_rows hSInv_rows,
    hS.semiInfUnitLowerInv_supportMul, Matrix.supportMul_one]
  have hmap := Matrix.map_supportMul_of_hasFiniteRows (MvPolynomial.eval ![y.1, y.2])
    (hR_rows.map (map_zero (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)))
    (B := monomialMatrix q)
  have hR_eval : (R.map MvPolynomial.C).map (MvPolynomial.eval ![y.1, y.2]) = R := by
    ext i j; simp
  have hX_eval : (monomialMatrix q).map (MvPolynomial.eval ![y.1, y.2]) =
      monomialMatrixEval q y := by ext i j; simp [monomialMatrixEval_apply]
  have hR_ev : P.map (evalBiv y) = (((R.map MvPolynomial.C).supportMul (monomialMatrix q)).map
      (MvPolynomial.eval ![y.1, y.2])) := by
    rw [hR_eq]; ext i j; simp only [Matrix.map_apply, evalBiv_def]
  rw [hR_ev, hmap, hR_eval, hX_eval]

/-! ### 3. Active Corner Blocks, Slices, and Christoffel–Darboux Formula -/

/-- Active lower-left corner block $\mathscr{T}_k^{[>n, n]}$ of $T_k$, extracting rows
$n + 1, \dots, n_{p;k}^+(n)$ and columns $N_{p;k}^-(n + 1), \dots, n$, of size
$(n_{p;k}^+(n) - n) \times (n - N_{p;k}^-(n + 1) + 1)$. -/
noncomputable def cdActiveBlockLower (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ) :
    Matrix (Fin (nPlus p k n - n)) (Fin (n - NMinus p k (n + 1) + 1)) ℝ :=
  Matrix.of fun i j ↦ recurrenceMatrix q S k (n + 1 + i.1) (NMinus p k (n + 1) + j.1)

/-- Definitional unfolding of `cdActiveBlockLower`. -/
theorem cdActiveBlockLower_def (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ) :
    cdActiveBlockLower q p S k n =
      Matrix.of fun (i : Fin (nPlus p k n - n)) (j : Fin (n - NMinus p k (n + 1) + 1)) ↦
        recurrenceMatrix q S k (n + 1 + i.1) (NMinus p k (n + 1) + j.1) := by rfl

/-- Entrywise formula for `cdActiveBlockLower`. -/
@[simp, grind =] theorem cdActiveBlockLower_apply (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2)
    (n : ℕ) (i : Fin (nPlus p k n - n)) (j : Fin (n - NMinus p k (n + 1) + 1)) :
    cdActiveBlockLower q p S k n i j =
      recurrenceMatrix q S k (n + 1 + i.1) (NMinus p k (n + 1) + j.1) := by rfl

/-- Active upper-right corner block $\mathscr{T}_k^{[n, >n]}$ of $T_k$, extracting rows
$N_{q;k}^-(n + 1), \dots, n$ and columns $n + 1, \dots, n_{q;k}^+(n)$, of size
$(n - N_{q;k}^-(n + 1) + 1) \times (n_{q;k}^+(n) - n)$. -/
noncomputable def cdActiveBlockUpper (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ) :
    Matrix (Fin (n - NMinus q k (n + 1) + 1)) (Fin (nPlus q k n - n)) ℝ :=
  Matrix.of fun i j ↦ recurrenceMatrix q S k (NMinus q k (n + 1) + i.1) (n + 1 + j.1)

/-- Definitional unfolding of `cdActiveBlockUpper`. -/
theorem cdActiveBlockUpper_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ) :
    cdActiveBlockUpper q S k n =
      Matrix.of fun (i : Fin (n - NMinus q k (n + 1) + 1)) (j : Fin (nPlus q k n - n)) ↦
        recurrenceMatrix q S k (NMinus q k (n + 1) + i.1) (n + 1 + j.1) := by rfl

/-- Entrywise formula for `cdActiveBlockUpper`. -/
@[simp, grind =] theorem cdActiveBlockUpper_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ)
    (i : Fin (n - NMinus q k (n + 1) + 1)) (j : Fin (nPlus q k n - n)) :
    cdActiveBlockUpper q S k n i j =
      recurrenceMatrix q S k (NMinus q k (n + 1) + i.1) (n + 1 + j.1) := by rfl

/-- Upper polynomial slice $\mathscr{A}^{[>n; k]}(\boldsymbol{x})$ of $A^{\mathrm{I}}$ covering
columns $n + 1, \dots, n_{p;k}^+(n)$. -/
noncomputable def cdSliceANormUpper (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (k : Fin 2)
    (n : ℕ) (x : ℝ × ℝ) : Matrix (Fin p) (Fin (nPlus p k n - n)) ℝ :=
  Matrix.of fun a i ↦ evalBiv x (polyANorm p Sbar h a (n + 1 + i.1))

/-- Definitional unfolding of `cdSliceANormUpper`. -/
theorem cdSliceANormUpper_def (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (k : Fin 2) (n : ℕ)
    (x : ℝ × ℝ) :
    cdSliceANormUpper p Sbar h k n x =
      Matrix.of fun (a : Fin p) (i : Fin (nPlus p k n - n)) ↦
        evalBiv x (polyANorm p Sbar h a (n + 1 + i.1)) := by rfl

/-- Entrywise formula for `cdSliceANormUpper`. -/
@[simp, grind =] theorem cdSliceANormUpper_apply (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ)
    (k : Fin 2) (n : ℕ) (x : ℝ × ℝ) (a : Fin p) (i : Fin (nPlus p k n - n)) :
    cdSliceANormUpper p Sbar h k n x a i =
      evalBiv x (polyANorm p Sbar h a (n + 1 + i.1)) := by rfl

/-- Lower polynomial slice $\mathscr{B}^{[n; k]}(\boldsymbol{y})$ of $B^{\mathrm{II}}$ covering
rows $N_{p;k}^-(n + 1), \dots, n$ (with the repaired $p$-offset matching the columns of
$\mathscr{T}_k^{[>n, n]}$). -/
noncomputable def cdSliceBMonicLower (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ)
    (y : ℝ × ℝ) : Matrix (Fin (n - NMinus p k (n + 1) + 1)) (Fin q) ℝ :=
  Matrix.of fun j b ↦ evalBiv y (polyBMonic q S (NMinus p k (n + 1) + j.1) b)

/-- Definitional unfolding of `cdSliceBMonicLower`. -/
theorem cdSliceBMonicLower_def (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ) (y : ℝ × ℝ) :
    cdSliceBMonicLower q p S k n y =
      Matrix.of fun (j : Fin (n - NMinus p k (n + 1) + 1)) (b : Fin q) ↦
        evalBiv y (polyBMonic q S (NMinus p k (n + 1) + j.1) b) := by rfl

/-- Entrywise formula for `cdSliceBMonicLower`. -/
@[simp, grind =] theorem cdSliceBMonicLower_apply (q p : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2)
    (n : ℕ) (y : ℝ × ℝ) (j : Fin (n - NMinus p k (n + 1) + 1)) (b : Fin q) :
    cdSliceBMonicLower q p S k n y j b =
      evalBiv y (polyBMonic q S (NMinus p k (n + 1) + j.1) b) := by rfl

/-- Lower polynomial slice $\mathscr{A}^{[n; k]}(\boldsymbol{x})$ of $A^{\mathrm{I}}$ covering
columns $N_{q;k}^-(n + 1), \dots, n$ (with the repaired $q$-offset matching the rows of
$\mathscr{T}_k^{[n, >n]}$). -/
noncomputable def cdSliceANormLower (q p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (k : Fin 2)
    (n : ℕ) (x : ℝ × ℝ) : Matrix (Fin p) (Fin (n - NMinus q k (n + 1) + 1)) ℝ :=
  Matrix.of fun a i ↦ evalBiv x (polyANorm p Sbar h a (NMinus q k (n + 1) + i.1))

/-- Definitional unfolding of `cdSliceANormLower`. -/
theorem cdSliceANormLower_def (q p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (k : Fin 2) (n : ℕ)
    (x : ℝ × ℝ) :
    cdSliceANormLower q p Sbar h k n x =
      Matrix.of fun (a : Fin p) (i : Fin (n - NMinus q k (n + 1) + 1)) ↦
        evalBiv x (polyANorm p Sbar h a (NMinus q k (n + 1) + i.1)) := by rfl

/-- Entrywise formula for `cdSliceANormLower`. -/
@[simp, grind =] theorem cdSliceANormLower_apply (q p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ)
    (k : Fin 2) (n : ℕ) (x : ℝ × ℝ) (a : Fin p) (i : Fin (n - NMinus q k (n + 1) + 1)) :
    cdSliceANormLower q p Sbar h k n x a i =
      evalBiv x (polyANorm p Sbar h a (NMinus q k (n + 1) + i.1)) := by rfl

/-- Upper polynomial slice $\mathscr{B}^{[>n; k]}(\boldsymbol{y})$ of $B^{\mathrm{II}}$ covering
rows $n + 1, \dots, n_{q;k}^+(n)$. -/
noncomputable def cdSliceBMonicUpper (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ) (y : ℝ × ℝ) :
    Matrix (Fin (nPlus q k n - n)) (Fin q) ℝ :=
  Matrix.of fun j b ↦ evalBiv y (polyBMonic q S (n + 1 + j.1) b)

/-- Definitional unfolding of `cdSliceBMonicUpper`. -/
theorem cdSliceBMonicUpper_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ) (y : ℝ × ℝ) :
    cdSliceBMonicUpper q S k n y =
      Matrix.of fun (j : Fin (nPlus q k n - n)) (b : Fin q) ↦
        evalBiv y (polyBMonic q S (n + 1 + j.1) b) := by rfl

/-- Entrywise formula for `cdSliceBMonicUpper`. -/
@[simp, grind =] theorem cdSliceBMonicUpper_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) (n : ℕ)
    (y : ℝ × ℝ) (j : Fin (nPlus q k n - n)) (b : Fin q) :
    cdSliceBMonicUpper q S k n y j b =
      evalBiv y (polyBMonic q S (n + 1 + j.1) b) := by rfl

/-- Top-left entry $(0, 0)$ of $\mathscr{T}_k^{[>n, n]}$ equals
$T_{k; n + 1, N_{p;k}^-(n + 1)}$, and equals $H_{n + 1} / H_{N_{p;k}^-(n + 1)} \neq 0$ whenever
$n + 1 \notin J_{p;k}$. -/
theorem cdActiveBlockLower_topLeft {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    (k : Fin 2) (n : ℕ) :
    let hpos : 0 < nPlus p k n - n := by
      have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
      have := lt_nPlus_self p k n; omega
    cdActiveBlockLower q p S k n ⟨0, hpos⟩ ⟨0, Nat.succ_pos _⟩ =
        recurrenceMatrix q S k (n + 1) (NMinus p k (n + 1)) ∧
      (n + 1 ∉ erasedRowSet p k →
        cdActiveBlockLower q p S k n ⟨0, hpos⟩ ⟨0, Nat.succ_pos _⟩ =
          h (n + 1) / h (NMinus p k (n + 1)) ∧
        cdActiveBlockLower q p S k n ⟨0, hpos⟩ ⟨0, Nat.succ_pos _⟩ ≠ 0) := by
  dsimp only
  refine ⟨by simp, fun hn ↦ ?_⟩
  simpa using recurrenceMatrix_row_NMinus_of_notMem hΔ hGB k hn

/-- Bottom-right entry of $\mathscr{T}_k^{[>n, n]}$ equals
$T_{k; n_{p;k}^+(n), n} = H_{n_{p;k}^+(n)} / H_n \neq 0$. -/
theorem cdActiveBlockLower_bottomRight {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    (k : Fin 2) (n : ℕ) :
    let hrow : nPlus p k n - n - 1 < nPlus p k n - n := by
      have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
      have := lt_nPlus_self p k n; omega
    cdActiveBlockLower q p S k n ⟨nPlus p k n - n - 1, hrow⟩
        ⟨n - NMinus p k (n + 1), Nat.lt_succ_self _⟩ = h (nPlus p k n) / h n ∧
      cdActiveBlockLower q p S k n ⟨nPlus p k n - n - 1, hrow⟩
        ⟨n - NMinus p k (n + 1), Nat.lt_succ_self _⟩ ≠ 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hlt := lt_nPlus_self p k n
  have hle := NMinus_succ_le_self p k n
  dsimp only
  rw [cdActiveBlockLower_apply, show n + 1 + (nPlus p k n - n - 1) = nPlus p k n by omega,
    show NMinus p k (n + 1) + (n - NMinus p k (n + 1)) = n by omega]
  exact recurrenceMatrix_col_nPlus_eq_div hΔ hGB k n

/-- Top-left entry $(0, 0)$ of $\mathscr{T}_k^{[n, >n]}$ equals
$T_{k; N_{q;k}^-(n + 1), n + 1}$, which equals $1$ whenever $n + 1 \notin J_{q;k}$. -/
theorem cdActiveBlockUpper_topLeft_of_notMem (q : ℕ) [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) {n : ℕ} (hn : n + 1 ∉ erasedRowSet q k) :
    cdActiveBlockUpper q S k n ⟨0, Nat.succ_pos _⟩
      ⟨0, Nat.sub_pos_of_lt (lt_nPlus_self q k n)⟩ = 1 := by
  rw [cdActiveBlockUpper_apply, Nat.add_zero, Nat.add_zero]
  exact recurrenceMatrix_NMinus_eq_one_of_notMem q hS k hn

/-- Bottom-right entry of $\mathscr{T}_k^{[n, >n]}$ equals
$T_{k; n, n_{q;k}^+(n)} = 1$. -/
theorem cdActiveBlockUpper_bottomRight (q : ℕ) [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) (n : ℕ) :
    let hcol : nPlus q k n - n - 1 < nPlus q k n - n := by
      have := lt_nPlus_self q k n; omega
    cdActiveBlockUpper q S k n ⟨n - NMinus q k (n + 1), Nat.lt_succ_self _⟩
      ⟨nPlus q k n - n - 1, hcol⟩ = 1 := by
  have hlt := lt_nPlus_self q k n
  have hle := NMinus_succ_le_self q k n
  dsimp only
  rw [cdActiveBlockUpper_apply, show NMinus q k (n + 1) + (n - NMinus q k (n + 1)) = n by omega,
    show n + 1 + (nPlus q k n - n - 1) = nPlus q k n by omega]
  exact recurrenceMatrix_nPlus_eq_one q hS k n

private lemma sum_fin_eq_sum_Ico {R : Type*} [AddCommMonoid R] (a b m : ℕ)
    (hm : m = b - a) (hle : a ≤ b) (f : ℕ → R) :
    ∑ i : Fin m, f (a + i.1) = ∑ i ∈ Finset.Ico a b, f i := by
  subst hm
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (a + i))]
  refine Finset.sum_bij (fun j _ ↦ a + j) (fun j hj ↦ ?_)
    (fun j₁ _ j₂ _ heq ↦ by omega) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hj
    exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩
  · rw [Finset.mem_Ico] at hi
    exact ⟨i - a, Finset.mem_range.mpr (by omega), by omega⟩

/-- **Bivariate matrix Christoffel–Darboux identity**: for $k \in \{0, 1\}$,
$(x_k - y_k) K^{[n]}(\boldsymbol{x}, \boldsymbol{y}) =
\mathscr{A}^{[>n; k]}(\boldsymbol{x}) \mathscr{T}_k^{[>n, n]}
\mathscr{B}^{[n; k]}(\boldsymbol{y}) - \mathscr{A}^{[n; k]}(\boldsymbol{x})
\mathscr{T}_k^{[n, >n]} \mathscr{B}^{[>n; k]}(\boldsymbol{y})$. -/
theorem cdKernel_christoffel_darboux {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    (k : Fin 2) (n : ℕ) (x y : ℝ × ℝ) :
    (![x.1, x.2] k - ![y.1, y.2] k) • cdKernel q p S Sbar h n x y =
      cdSliceANormUpper p Sbar h k n x * cdActiveBlockLower q p S k n *
          cdSliceBMonicLower q p S k n y -
        cdSliceANormLower q p Sbar h k n x * cdActiveBlockUpper q S k n *
          cdSliceBMonicUpper q S k n y := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hS := hGB.isUnitLowerTriangular_left
  have hp_lt := lt_nPlus_self p k n
  have hq_lt := lt_nPlus_self q k n
  have hp_le := NMinus_succ_le_self p k n
  have hq_le := NMinus_succ_le_self q k n
  let Ax : Matrix (Fin p) ℕ ℝ := (polyANorm p Sbar h).map (evalBiv x)
  let By : Matrix ℕ (Fin q) ℝ := (polyBMonic q S).map (evalBiv y)
  let T : Matrix ℕ ℕ ℝ := recurrenceMatrix q S k
  have hAxT : Ax.supportMul T = (![x.1, x.2] k) • Ax :=
    map_evalBiv_polyANorm_supportMul_recurrenceMatrix hΔ hGB k x
  have hTBy : T.supportMul By = (![y.1, y.2] k) • By :=
    recurrenceMatrix_supportMul_map_evalBiv_polyBMonic q hS k y
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, sub_mul, cdKernel_eq_cdKernelNorm, cdKernelNorm_apply_range,
    Finset.mul_sum, Finset.mul_sum, Matrix.sub_apply]
  have hL : ∑ j ∈ Finset.range (n + 1), ![x.1, x.2] k * (Ax a j * By j b) =
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), Ax a i * T i j * By j b) +
        (∑ i ∈ Finset.Ico (n + 1) (nPlus p k n + 1),
          ∑ j ∈ Finset.Ico (NMinus p k (n + 1)) (n + 1), Ax a i * T i j * By j b) := by
    have hstep : ∀ j ∈ Finset.range (n + 1), ![x.1, x.2] k * (Ax a j * By j b) =
        (∑ i ∈ Finset.range (n + 1), Ax a i * T i j * By j b) +
          (∑ i ∈ Finset.Ico (n + 1) (nPlus p k n + 1), Ax a i * T i j * By j b) := by
      intro j hj; rw [Finset.mem_range] at hj
      have hrec : ![x.1, x.2] k * Ax a j = (Ax.supportMul T) a j := by
        simpa [Matrix.smul_apply, smul_eq_mul] using (congr_fun₂ hAxT a j).symm
      have hsub : {i : ℕ | T i j ≠ 0} ⊆ (Finset.range (nPlus p k n + 1) : Set ℕ) := fun i hi ↦ by
        rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
        have hmono : nPlus p k j ≤ nPlus p k n := (strictMono_nPlus p k).monotone (by omega)
        exact hi (recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB k (by omega))
      rw [← mul_assoc, hrec, Matrix.supportMul_apply_eq_sum_of_colSupport_subset hsub,
        Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ nPlus p k n + 1)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) Finset.sum_comm ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi; symm
    refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hnot
    have hlt : j < NMinus p k i := lt_of_lt_of_le (by omega) (monotone_NMinus p k hi.1)
    dsimp only [T]
    rw [recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB k hlt, mul_zero, zero_mul]
  have hR : ∑ i ∈ Finset.range (n + 1), ![y.1, y.2] k * (Ax a i * By i b) =
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), Ax a i * T i j * By j b) +
        (∑ i ∈ Finset.Ico (NMinus q k (n + 1)) (n + 1),
          ∑ j ∈ Finset.Ico (n + 1) (nPlus q k n + 1), Ax a i * T i j * By j b) := by
    have hstep : ∀ i ∈ Finset.range (n + 1), ![y.1, y.2] k * (Ax a i * By i b) =
        (∑ j ∈ Finset.range (n + 1), Ax a i * T i j * By j b) +
          (∑ j ∈ Finset.Ico (n + 1) (nPlus q k n + 1), Ax a i * T i j * By j b) := by
      intro i hi; rw [Finset.mem_range] at hi
      have hrec : ![y.1, y.2] k * By i b = (T.supportMul By) i b := by
        simpa [Matrix.smul_apply, smul_eq_mul] using (congr_fun₂ hTBy i b).symm
      have hsub : {j : ℕ | T i j ≠ 0} ⊆ (Finset.range (nPlus q k n + 1) : Set ℕ) := fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
        have hmono : nPlus q k i ≤ nPlus q k n := (strictMono_nPlus q k).monotone (by omega)
        exact hj (recurrenceMatrix_eq_zero_of_nPlus_lt q hS k (by omega))
      rw [show ![y.1, y.2] k * (Ax a i * By i b) = Ax a i * (![y.1, y.2] k * By i b) by ring,
        hrec, Matrix.supportMul_apply_eq_sum_of_rowSupport_subset hsub, Finset.mul_sum]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ nPlus q k n + 1)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]; congr 1; symm
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
      fun i hi hnot ↦ ?_
    rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hnot
    refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
    have hlt : i < NMinus q k j := lt_of_lt_of_le (by omega) (monotone_NMinus q k hj.1)
    dsimp only [T]; rw [recurrenceMatrix_eq_zero_of_lt_NMinus q hS k hlt, mul_zero, zero_mul]
  have hT1 : (cdSliceANormUpper p Sbar h k n x * cdActiveBlockLower q p S k n *
        cdSliceBMonicLower q p S k n y) a b =
      ∑ i ∈ Finset.Ico (n + 1) (nPlus p k n + 1),
        ∑ j ∈ Finset.Ico (NMinus p k (n + 1)) (n + 1), Ax a i * T i j * By j b := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, cdSliceANormUpper_apply,
      cdActiveBlockLower_apply, cdSliceBMonicLower_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ ↦ sum_fin_eq_sum_Ico (NMinus p k (n + 1)) (n + 1)
      (n - NMinus p k (n + 1) + 1) (by omega) (by omega)
      (fun j ↦ Ax a (n + 1 + i.1) * T (n + 1 + i.1) j * By j b)).trans
      (sum_fin_eq_sum_Ico (n + 1) (nPlus p k n + 1) (nPlus p k n - n) (by omega) (by omega)
        (fun i ↦ ∑ j ∈ Finset.Ico (NMinus p k (n + 1)) (n + 1), Ax a i * T i j * By j b))
  have hT2 : (cdSliceANormLower q p Sbar h k n x * cdActiveBlockUpper q S k n *
        cdSliceBMonicUpper q S k n y) a b =
      ∑ i ∈ Finset.Ico (NMinus q k (n + 1)) (n + 1),
        ∑ j ∈ Finset.Ico (n + 1) (nPlus q k n + 1), Ax a i * T i j * By j b := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, cdSliceANormLower_apply,
      cdActiveBlockUpper_apply, cdSliceBMonicUpper_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ ↦ sum_fin_eq_sum_Ico (n + 1) (nPlus q k n + 1)
      (nPlus q k n - n) (by omega) (by omega)
      (fun j ↦ Ax a (NMinus q k (n + 1) + i.1) *
        T (NMinus q k (n + 1) + i.1) j * By j b)).trans
      (sum_fin_eq_sum_Ico (NMinus q k (n + 1)) (n + 1) (n - NMinus q k (n + 1) + 1)
        (by omega) (by omega)
        (fun i ↦ ∑ j ∈ Finset.Ico (n + 1) (nPlus q k n + 1), Ax a i * T i j * By j b))
  change (∑ j ∈ Finset.range (n + 1), ![x.1, x.2] k * (Ax a j * By j b)) -
      (∑ i ∈ Finset.range (n + 1), ![y.1, y.2] k * (Ax a i * By i b)) = _
  rw [hL, hR, hT1, hT2]; ring

/-! ### 4. Concrete Example ($p = 2, q = 1, k = 0, n = 3$) and Section 5 Errata Witnesses -/

private lemma nPlus_two_zero_three : nPlus 2 0 3 = 7 := by
  have hF1 : specialF 1 = 1 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 1) (i := 1)).mpr (by norm_num [triNum_def])
  rw [nPlus_def, specialF_div_natCast 2 3]; simp [hF1]

private lemma nPlus_one_zero_two_three :
    nPlus 1 0 2 = 4 ∧ nPlus 1 0 3 = 6 ∧ nPlus 2 0 2 = 6 := by
  have hF1 : specialF 1 = 1 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 1) (i := 1)).mpr (by norm_num [triNum_def])
  have hF2 : specialF 2 = 1 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 2) (i := 1)).mpr (by norm_num [triNum_def])
  have hF3 : specialF 3 = 2 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 3) (i := 2)).mpr (by norm_num [triNum_def])
  exact ⟨by rw [nPlus_def, specialF_div_natCast 1 2]; simp [hF2],
    by rw [nPlus_def, specialF_div_natCast 1 3]; simp [hF3],
    by rw [nPlus_def, specialF_div_natCast 2 2]; simp [hF1]⟩

/-- **Concrete example dimensions**: for $p = 2, q = 1, k = 0, n = 3$, $\mathscr{T}_1^{[>3, 3]}$
has size $4 \times 2$ and $\mathscr{T}_1^{[3, >3]}$ has size $2 \times 3$. -/
theorem cdExample_dims :
    nPlus 2 0 3 - 3 = 4 ∧ 3 - NMinus 2 0 4 + 1 = 2 ∧
      3 - NMinus 1 0 4 + 1 = 2 ∧ nPlus 1 0 3 - 3 = 3 := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨hN2, hN1⟩
  rcases nPlus_one_zero_two_three with ⟨_, h13, _⟩
  rw [nPlus_two_zero_three, hN2, hN1, h13]; omega

/-- **Concrete example zero corner entry**: for $p = 2, q = 1, k = 0, n = 3$, entry $(3, 0)$ of
$\mathscr{T}_1^{[>3, 3]}$ (which is $T_{1; 7, 2}$) vanishes identically. -/
theorem cdExample_activeBlockLower_entry_3_0 {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix 1 2 Δ μ).IsSemiInfGaussBorel S h Sbar) :
    cdActiveBlockLower 1 2 S 0 3 ⟨3, by rw [cdExample_dims.1]; omega⟩
      ⟨0, by rw [cdExample_dims.2.1]; omega⟩ = 0 := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨hN2, _⟩
  rcases nPlus_one_zero_two_three with ⟨_, _, h22⟩
  simp only [cdActiveBlockLower_apply]; rw [hN2]
  exact recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 0 (by rw [h22]; omega)

/-- **Concrete example upper-block entries**: for $p = 2, q = 1, k = 0, n = 3$ and any unit lower
triangular $S$, the $(0, 0)$, $(0, 1)$, $(0, 2)$, and $(1, 2)$ entries of
$\mathscr{T}_1^{[3, >3]}$ equal $1, 0, 0, 1$ respectively. -/
theorem cdExample_activeBlockUpper_entries {S : Matrix ℕ ℕ ℝ} (hS : S.IsUnitLowerTriangular) :
    let hR : 1 < 3 - NMinus 1 0 4 + 1 := by rw [cdExample_dims.2.2.1]; omega
    let hC : 2 < nPlus 1 0 3 - 3 := by rw [cdExample_dims.2.2.2]; omega
    cdActiveBlockUpper 1 S 0 3 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      cdActiveBlockUpper 1 S 0 3 ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 ∧
      cdActiveBlockUpper 1 S 0 3 ⟨0, by omega⟩ ⟨2, hC⟩ = 0 ∧
      cdActiveBlockUpper 1 S 0 3 ⟨1, hR⟩ ⟨2, hC⟩ = 1 := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨_, hN1⟩
  rcases nPlus_one_zero_two_three with ⟨h12, h13, _⟩
  dsimp only; simp only [cdActiveBlockUpper_apply, hN1]
  refine ⟨by simpa [h12] using recurrenceMatrix_nPlus_eq_one 1 hS 0 2,
    recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h12]; omega),
    recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h12]; omega),
    by simpa [h13] using recurrenceMatrix_nPlus_eq_one 1 hS 0 3⟩

private lemma nPlus_one_zero_zero_one : nPlus 1 0 0 = 1 ∧ nPlus 1 0 1 = 3 := by
  have hF1 : specialF 1 = 1 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 1) (i := 1)).mpr (by norm_num [triNum_def])
  exact ⟨by rw [nPlus_def, Nat.cast_zero, zero_div, specialF_zero]; simp,
    by rw [nPlus_def, specialF_div_natCast 1 1]; simp [hF1]⟩

/-- **Example 5.6 ($\mathscr{T}_1^{[>3, 3]}$ boxed entries and zero blocks)**: for $p = 2, q = 1,
k = 0, n = 3$, the two strictly nonzero $\boxed{\cdot}$ entries of $\mathscr{T}_1^{[>3, 3]}$ are
$T_{1; 6, 2} = H_6 / H_2 \neq 0$ at $(2, 0)$ and $T_{1; 7, 3} = H_7 / H_3 \neq 0$ at $(3, 1)$,
columns $0, 1$ vanish on all rows $i \ge 4$, and rows $i > 7$ vanish on columns $0, 1, 2, 3$. -/
theorem cdExample_activeBlockLower_boxed_entries {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix 1 2 Δ μ).IsSemiInfGaussBorel S h Sbar) :
    let hR2 : 2 < nPlus 2 0 3 - 3 := by rw [cdExample_dims.1]; omega
    let hR3 : 3 < nPlus 2 0 3 - 3 := by rw [cdExample_dims.1]; omega
    let hC0 : 0 < 3 - NMinus 2 0 4 + 1 := by rw [cdExample_dims.2.1]; omega
    let hC1 : 1 < 3 - NMinus 2 0 4 + 1 := by rw [cdExample_dims.2.1]; omega
    cdActiveBlockLower 1 2 S 0 3 ⟨2, hR2⟩ ⟨0, hC0⟩ = h 6 / h 2 ∧
      cdActiveBlockLower 1 2 S 0 3 ⟨2, hR2⟩ ⟨0, hC0⟩ ≠ 0 ∧
      cdActiveBlockLower 1 2 S 0 3 ⟨3, hR3⟩ ⟨1, hC1⟩ = h 7 / h 3 ∧
      cdActiveBlockLower 1 2 S 0 3 ⟨3, hR3⟩ ⟨1, hC1⟩ ≠ 0 ∧
      (∀ i, 4 ≤ i → ∀ j, j < 2 → recurrenceMatrix 1 S 0 i j = 0) ∧
      (∀ i, 7 < i → ∀ j, j ≤ 3 → recurrenceMatrix 1 S 0 i j = 0) := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨hN2, _⟩
  rcases nPlus_one_zero_two_three with ⟨_, _, h22⟩
  have h23 := nPlus_two_zero_three
  have c2 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 0 2
  rw [h22] at c2
  have hBR := cdActiveBlockLower_bottomRight hΔ hGB 0 3
  have h31_eq : cdActiveBlockLower 1 2 S 0 3 ⟨3, by rw [cdExample_dims.1]; omega⟩
      ⟨1, by rw [cdExample_dims.2.1]; omega⟩ = h 7 / h 3 := by
    have h1 := hBR.1
    simp only [cdActiveBlockLower_apply, hN2, h23] at h1 ⊢
    exact h1
  have h31_ne : cdActiveBlockLower 1 2 S 0 3 ⟨3, by rw [cdExample_dims.1]; omega⟩
      ⟨1, by rw [cdExample_dims.2.1]; omega⟩ ≠ 0 := by
    have h2 := hBR.2
    simp only [cdActiveBlockLower_apply, hN2, h23] at h2 ⊢
    exact h2
  dsimp only
  refine ⟨?_, ?_, h31_eq, h31_ne, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · simpa [cdActiveBlockLower_apply, hN2] using c2.1
  · simpa [cdActiveBlockLower_apply, hN2] using c2.2
  · have hmon := monotone_NMinus 2 0 hi
    rw [hN2] at hmon
    exact recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 0 (lt_of_lt_of_le (by omega) hmon)
  · have hmono : nPlus 2 0 j ≤ nPlus 2 0 3 := (strictMono_nPlus 2 0).monotone hj
    exact recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 0 (by rw [h23] at hmono; omega)

/-- **Example 5.6 ($T_1^{[3, >3]}$ four-row structure and display erratum)**: for $p = 2, q = 1,
k = 0, n = 3$, $N_{1;1}^-(4) = 2$, $0 \in J_{1;1}$ while $1 \notin J_{1;1}$, and BOTH rows $0$
and $1$ of the $4$-row block $T_1^{[3, >3]}$ vanish identically for $j \ge 4$ (so lines 1449–1453
omit one of the two zero rows by printing $3$ rows instead of $4$). -/
theorem cdExample_upperBlock_fourRows_and_zeroRows {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) :
    NMinus 1 0 4 = 2 ∧ 0 ∈ erasedRowSet 1 0 ∧ 1 ∉ erasedRowSet 1 0 ∧
      (∀ j, 4 ≤ j → recurrenceMatrix 1 S 0 0 j = 0 ∧ recurrenceMatrix 1 S 0 1 j = 0) ∧
      recurrenceMatrix 1 S 0 2 4 = 1 ∧ (∀ j, 4 < j → recurrenceMatrix 1 S 0 2 j = 0) ∧
      recurrenceMatrix 1 S 0 3 6 = 1 ∧ (∀ j, 6 < j → recurrenceMatrix 1 S 0 3 j = 0) := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨_, hN1⟩
  rcases nPlus_one_zero_two_three with ⟨h12, h13, _⟩
  rcases nPlus_one_zero_zero_one with ⟨h10, h11⟩
  have h0mem : 0 ∈ erasedRowSet 1 0 := by
    rw [erasedRowSet_zero]; exact ⟨0, 0, by omega, by simp⟩
  have h1not : 1 ∉ erasedRowSet 1 0 := by
    have hnot := nPlus_notMem_erasedRowSet 1 0 0; rwa [h10] at hnot
  refine ⟨hN1, h0mem, h1not, fun j hj ↦ ⟨?_, ?_⟩, ?_, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · exact recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h10]; omega)
  · exact recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h11]; omega)
  · simpa only [h12] using recurrenceMatrix_nPlus_eq_one 1 hS 0 2
  · exact recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h12]; omega)
  · simpa only [h13] using recurrenceMatrix_nPlus_eq_one 1 hS 0 3
  · exact recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h13]; omega)

/-- **Example 5.8, explicit $4 \times 2$ lower active block $\mathscr{T}_1^{[>3, 3]}$**: for
$p = 2, q = 1, k = 0, n = 3$, reindexing `cdActiveBlockLower 1 2 S 0 3` to `Fin 4 × Fin 2`
yields the explicit matrix displayed in lines 1561–1565. -/
theorem cdExample_activeBlockLower_matrix {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix 1 2 Δ μ).IsSemiInfGaussBorel S h Sbar) :
    let T := recurrenceMatrix 1 S 0
    Matrix.reindex (finCongr cdExample_dims.1) (finCongr cdExample_dims.2.1)
        (cdActiveBlockLower 1 2 S 0 3) =
      Matrix.of ![![T 4 2, T 4 3], ![T 5 2, T 5 3], ![T 6 2, T 6 3], ![0, T 7 3]] := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨hN2, _⟩
  have h72 : recurrenceMatrix 1 S 0 7 2 = 0 := by
    have h0 := cdExample_activeBlockLower_entry_3_0 hΔ hGB
    simpa only [cdActiveBlockLower_apply, hN2, Nat.reduceAdd] using h0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Fin.cast_mk, cdActiveBlockLower_apply, hN2, Matrix.of_apply]
  all_goals first | rfl | (change recurrenceMatrix 1 S 0 7 2 = _; rw [h72]; rfl)

/-- **Example 5.8, explicit $2 \times 3$ upper active block $\mathscr{T}_1^{[3, >3]}$**: for
$p = 2, q = 1, k = 0, n = 3$ and any unit lower triangular $S$, reindexing
`cdActiveBlockUpper 1 S 0 3` to `Fin 2 × Fin 3` yields the explicit matrix displayed in lines
1566–1569. -/
theorem cdExample_activeBlockUpper_matrix {S : Matrix ℕ ℕ ℝ} (hS : S.IsUnitLowerTriangular) :
    let T := recurrenceMatrix 1 S 0
    Matrix.reindex (finCongr cdExample_dims.2.2.1) (finCongr cdExample_dims.2.2.2)
        (cdActiveBlockUpper 1 S 0 3) =
      Matrix.of ![![1, 0, 0], ![T 3 4, T 3 5, 1]] := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨_, hN1⟩
  have hup := cdExample_activeBlockUpper_entries hS
  dsimp only at hup
  simp only [cdActiveBlockUpper_apply, hN1, Nat.reduceAdd] at hup
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Fin.cast_mk, cdActiveBlockUpper_apply, hN1, Matrix.of_apply]
  · change recurrenceMatrix 1 S 0 2 4 = _; rw [hup.1]; rfl
  · change recurrenceMatrix 1 S 0 2 5 = _; rw [hup.2.1]; rfl
  · change recurrenceMatrix 1 S 0 2 6 = _; rw [hup.2.2.1]; rfl
  · rfl
  · rfl
  · change recurrenceMatrix 1 S 0 3 6 = _; rw [hup.2.2.2]; rfl

/-- **Example 5.8, expanded Christoffel–Darboux identity**: for $p = 2, q = 1, k = 0, n = 3$,
$(x_1 - y_1) K_a^{[3]}(\boldsymbol{x}, \boldsymbol{y})$ equals the explicit
$(1 \times 4)(4 \times 2)(2 \times 1) - (1 \times 2)(2 \times 3)(3 \times 1)$ matrix product and
expanded sum matching lines 1572–1593. -/
theorem cdExample_christoffel_darboux {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix 1 2 Δ μ).IsSemiInfGaussBorel S h Sbar)
    (x y : ℝ × ℝ) (a : Fin 2) :
    let A : ℕ → ℝ := fun i ↦ evalBiv x (polyANorm 2 Sbar h a i)
    let B : ℕ → ℝ := fun j ↦ evalBiv y (polyBMonic 1 S j 0)
    let T := recurrenceMatrix 1 S 0
    (x.1 - y.1) * cdKernelNorm 1 2 S Sbar h 3 x y a 0 =
      ((Matrix.of ![![A 4, A 5, A 6, A 7]] *
          Matrix.of ![![T 4 2, T 4 3], ![T 5 2, T 5 3], ![T 6 2, T 6 3], ![0, T 7 3]] *
          Matrix.of ![![B 2], ![B 3]]) -
        (Matrix.of ![![A 2, A 3]] *
          Matrix.of ![![1, 0, 0], ![T 3 4, T 3 5, 1]] *
          Matrix.of ![![B 4], ![B 5], ![B 6]])) 0 0 ∧
    (x.1 - y.1) * cdKernelNorm 1 2 S Sbar h 3 x y a 0 =
      (A 4 * T 4 2 + A 5 * T 5 2 + A 6 * T 6 2) * B 2 +
        (A 4 * T 4 3 + A 5 * T 5 3 + A 6 * T 6 3 + A 7 * T 7 3) * B 3 -
        (A 2 * B 4 + A 3 * (T 3 4 * B 4 + T 3 5 * B 5 + B 6)) := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨hN2, hN1⟩
  have h72 : recurrenceMatrix 1 S 0 7 2 = 0 := by
    have h0 := cdExample_activeBlockLower_entry_3_0 hΔ hGB
    simpa only [cdActiveBlockLower_apply, hN2, Nat.reduceAdd] using h0
  have hup := cdExample_activeBlockUpper_entries hGB.isUnitLowerTriangular_left
  dsimp only at hup
  simp only [cdActiveBlockUpper_apply, hN1, Nat.reduceAdd] at hup
  have hCD := congr_fun₂ (cdKernel_christoffel_darboux hΔ hGB 0 3 x y) a 0
  rw [Matrix.smul_apply, smul_eq_mul, cdKernel_eq_cdKernelNorm, Matrix.sub_apply] at hCD
  have hLHS : (![x.1, x.2] (0 : Fin 2) - ![y.1, y.2] (0 : Fin 2)) = x.1 - y.1 := by rfl
  rw [hLHS] at hCD
  have hTerm1 :
      (cdSliceANormUpper 2 Sbar h 0 3 x * cdActiveBlockLower 1 2 S 0 3 *
          cdSliceBMonicLower 1 2 S 0 3 y) a 0 =
        (evalBiv x (polyANorm 2 Sbar h a 4) * recurrenceMatrix 1 S 0 4 2 +
          evalBiv x (polyANorm 2 Sbar h a 5) * recurrenceMatrix 1 S 0 5 2 +
          evalBiv x (polyANorm 2 Sbar h a 6) * recurrenceMatrix 1 S 0 6 2) *
          evalBiv y (polyBMonic 1 S 2 0) +
        (evalBiv x (polyANorm 2 Sbar h a 4) * recurrenceMatrix 1 S 0 4 3 +
          evalBiv x (polyANorm 2 Sbar h a 5) * recurrenceMatrix 1 S 0 5 3 +
          evalBiv x (polyANorm 2 Sbar h a 6) * recurrenceMatrix 1 S 0 6 3 +
          evalBiv x (polyANorm 2 Sbar h a 7) * recurrenceMatrix 1 S 0 7 3) *
          evalBiv y (polyBMonic 1 S 3 0) := by
    have hinner1 : ∀ j : ℕ,
        (∑ i : Fin (nPlus 2 0 3 - 3),
          evalBiv x (polyANorm 2 Sbar h a (3 + 1 + i.1)) *
            recurrenceMatrix 1 S 0 (3 + 1 + i.1) (2 + j)) =
          ∑ i ∈ Finset.range 4,
            evalBiv x (polyANorm 2 Sbar h a (3 + 1 + i)) *
              recurrenceMatrix 1 S 0 (3 + 1 + i) (2 + j) := fun j ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦
        evalBiv x (polyANorm 2 Sbar h a (3 + 1 + i)) *
          recurrenceMatrix 1 S 0 (3 + 1 + i) (2 + j)), cdExample_dims.1]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, cdSliceANormUpper_apply, cdActiveBlockLower_apply,
      cdSliceBMonicLower_apply, hN2, hinner1]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      (∑ i ∈ Finset.range 4,
        evalBiv x (polyANorm 2 Sbar h a (3 + 1 + i)) *
          recurrenceMatrix 1 S 0 (3 + 1 + i) (2 + j)) *
        evalBiv y (polyBMonic 1 S (2 + j) 0)), cdExample_dims.2.1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, h72]
    ring
  have hTerm2 :
      (cdSliceANormLower 1 2 Sbar h 0 3 x * cdActiveBlockUpper 1 S 0 3 *
          cdSliceBMonicUpper 1 S 0 3 y) a 0 =
        evalBiv x (polyANorm 2 Sbar h a 2) * evalBiv y (polyBMonic 1 S 4 0) +
        evalBiv x (polyANorm 2 Sbar h a 3) *
          (recurrenceMatrix 1 S 0 3 4 * evalBiv y (polyBMonic 1 S 4 0) +
            recurrenceMatrix 1 S 0 3 5 * evalBiv y (polyBMonic 1 S 5 0) +
            evalBiv y (polyBMonic 1 S 6 0)) := by
    have hinner2 : ∀ j : ℕ,
        (∑ i : Fin (3 - NMinus 1 0 4 + 1),
          evalBiv x (polyANorm 2 Sbar h a (2 + i.1)) *
            recurrenceMatrix 1 S 0 (2 + i.1) (3 + 1 + j)) =
          ∑ i ∈ Finset.range 2,
            evalBiv x (polyANorm 2 Sbar h a (2 + i)) *
              recurrenceMatrix 1 S 0 (2 + i) (3 + 1 + j) := fun j ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦
        evalBiv x (polyANorm 2 Sbar h a (2 + i)) *
          recurrenceMatrix 1 S 0 (2 + i) (3 + 1 + j)), cdExample_dims.2.2.1]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, cdSliceANormLower_apply, cdActiveBlockUpper_apply,
      cdSliceBMonicUpper_apply, hN1, hinner2]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      (∑ i ∈ Finset.range 2,
        evalBiv x (polyANorm 2 Sbar h a (2 + i)) *
          recurrenceMatrix 1 S 0 (2 + i) (3 + 1 + j)) *
        evalBiv y (polyBMonic 1 S (3 + 1 + j) 0)), cdExample_dims.2.2.2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, hup.1,
      hup.2.1, hup.2.2.1, hup.2.2.2]
    ring
  have hScalar :
      (x.1 - y.1) * cdKernelNorm 1 2 S Sbar h 3 x y a 0 =
        (evalBiv x (polyANorm 2 Sbar h a 4) * recurrenceMatrix 1 S 0 4 2 +
          evalBiv x (polyANorm 2 Sbar h a 5) * recurrenceMatrix 1 S 0 5 2 +
          evalBiv x (polyANorm 2 Sbar h a 6) * recurrenceMatrix 1 S 0 6 2) *
          evalBiv y (polyBMonic 1 S 2 0) +
        (evalBiv x (polyANorm 2 Sbar h a 4) * recurrenceMatrix 1 S 0 4 3 +
          evalBiv x (polyANorm 2 Sbar h a 5) * recurrenceMatrix 1 S 0 5 3 +
          evalBiv x (polyANorm 2 Sbar h a 6) * recurrenceMatrix 1 S 0 6 3 +
          evalBiv x (polyANorm 2 Sbar h a 7) * recurrenceMatrix 1 S 0 7 3) *
          evalBiv y (polyBMonic 1 S 3 0) -
        (evalBiv x (polyANorm 2 Sbar h a 2) * evalBiv y (polyBMonic 1 S 4 0) +
          evalBiv x (polyANorm 2 Sbar h a 3) *
            (recurrenceMatrix 1 S 0 3 4 * evalBiv y (polyBMonic 1 S 4 0) +
              recurrenceMatrix 1 S 0 3 5 * evalBiv y (polyBMonic 1 S 5 0) +
              evalBiv y (polyBMonic 1 S 6 0))) := by
    rw [hCD, hTerm1, hTerm2]
  dsimp only
  refine ⟨?_, hScalar⟩
  rw [hScalar]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val, Fin.isValue]
  ring

/-- **Swapped $p$/$q$ slice offsets at $n = 4, p = 2, q = 1, k = 0$**:
$N_{2;1}^-(5) = 2 \neq 3 = N_{1;1}^-(5)$, so the column count $4 - N_{2;1}^-(5) + 1 = 3$ of
$\mathscr{T}_1^{[>4, 4]}$ disagrees with the row count $4 - N_{1;1}^-(5) + 1 = 2$ of
$\mathscr{T}_1^{[4, >4]}$. -/
theorem cdErratum_offset_swap_at_four :
    NMinus 2 0 5 = 2 ∧ NMinus 1 0 5 = 3 ∧ NMinus 2 0 5 ≠ NMinus 1 0 5 ∧
      (4 - NMinus 2 0 5 + 1) = 3 ∧ (4 - NMinus 1 0 5 + 1) = 2 ∧
      (4 - NMinus 2 0 5 + 1) ≠ (4 - NMinus 1 0 5 + 1) := by
  rcases NMinus_two_zero_five_ne_one_zero_five with ⟨h2, h1⟩; rw [h2, h1]; omega

private lemma cdErratum_q2_k0_n0_indices :
    1 ∈ erasedRowSet 2 0 ∧ nPlus 2 0 0 = 2 ∧ NMinus 2 0 1 = 0 := by
  have hmem : 1 ∈ erasedRowSet 2 0 := by
    rw [erasedRowSet_zero]; exact ⟨0, 1, by omega, by simp⟩
  have hn0 : nPlus 2 0 0 = 2 := by rw [nPlus_def, Nat.cast_zero, zero_div, specialF_zero]; simp
  have hle : NMinus 2 0 1 ≤ 0 := (NMinus_le_iff_le_nPlus 2 0 1 0).mpr (by rw [hn0]; omega)
  exact ⟨hmem, hn0, Nat.eq_zero_of_le_zero hle⟩

/-- **Algebraic top-left corner witness at $q = 2, k = 0, n = 0, S = I$**: since
$1 \in J_{2;1}$, entry $(0, 0)$ of $\mathscr{T}_1^{[0, >0]}$ equals $0 \neq 1$. -/
theorem cdErratum_upper_topLeft_ne_one_identity :
    1 ∈ erasedRowSet 2 0 ∧
      cdActiveBlockUpper 2 (1 : Matrix ℕ ℕ ℝ) 0 0 ⟨0, Nat.succ_pos _⟩
        ⟨0, Nat.sub_pos_of_lt (lt_nPlus_self 2 0 0)⟩ = 0 ∧
      cdActiveBlockUpper 2 (1 : Matrix ℕ ℕ ℝ) 0 0 ⟨0, Nat.succ_pos _⟩
        ⟨0, Nat.sub_pos_of_lt (lt_nPlus_self 2 0 0)⟩ ≠ 1 := by
  rcases cdErratum_q2_k0_n0_indices with ⟨hmem, hn0, hN0⟩
  have h1 : (1 : Matrix ℕ ℕ ℝ).IsUnitLowerTriangular :=
    (Matrix.isUnitLowerTriangular_def _).mpr
      ⟨fun _ _ hij ↦ Matrix.one_apply_ne (OrderDual.toDual_lt_toDual.mp hij).ne,
       fun i ↦ Matrix.one_apply_eq i⟩
  have h1inv : (1 : Matrix ℕ ℕ ℝ).semiInfUnitLowerInv = 1 :=
    (h1.eq_semiInfUnitLowerInv_of_supportMul_eq_one (Matrix.one_supportMul 1)).symm
  have hval : cdActiveBlockUpper 2 (1 : Matrix ℕ ℕ ℝ) 0 0 ⟨0, Nat.succ_pos _⟩
      ⟨0, Nat.sub_pos_of_lt (lt_nPlus_self 2 0 0)⟩ = 0 := by
    simp only [cdActiveBlockUpper_apply]
    rw [hN0, Nat.add_zero, Nat.add_zero,
      recurrenceMatrix_apply_of_isLowerTriangular 2 h1.isLowerTriangular,
      Finset.range_one, Finset.sum_singleton, h1inv, hn0]; simp
  exact ⟨hmem, hval, by rw [hval]; norm_num⟩

private def interleave2 (A : Matrix ℕ ℕ ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ if i % 2 = j % 2 then A (i / 2) (j / 2) else 0

private lemma interleave2_apply (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    interleave2 A i j = if i % 2 = j % 2 then A (i / 2) (j / 2) else 0 := rfl

private lemma isUnitLowerTriangular_interleave2 {L : Matrix ℕ ℕ ℝ}
    (hL : L.IsUnitLowerTriangular) : (interleave2 L).IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [interleave2_apply, hL.apply_diag]⟩
  have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
  simp only [interleave2_apply]
  split_ifs with hmod
  · exact hL.apply_of_lt (by omega : i / 2 < j / 2)
  · rfl

private lemma interleave2_supportMul {A B : Matrix ℕ ℕ ℝ}
    (hsupp : ∀ i j, {k : ℕ | A i k ≠ 0}.Finite ∨ {k : ℕ | B k j ≠ 0}.Finite) :
    (interleave2 A).supportMul (interleave2 B) = interleave2 (A.supportMul B) := by
  ext i j; rw [Matrix.supportMul_apply, interleave2_apply]
  split_ifs with hmod
  · rw [Matrix.supportMul_apply]
    have hne_pair : ∀ m : ℕ,
        interleave2 A i (2 * m + i % 2) * interleave2 B (2 * m + i % 2) j =
          A (i / 2) m * B m (j / 2) := fun m ↦ by
      have hm1 : i % 2 = (2 * m + i % 2) % 2 := by omega
      have hm2 : (2 * m + i % 2) % 2 = j % 2 := by omega
      have hd : (2 * m + i % 2) / 2 = m := by omega
      rw [interleave2_apply, interleave2_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hm2 h, hd]
    obtain ⟨F, hF1, hF2⟩ : ∃ F : Finset ℕ,
        Function.support (fun m : ℕ ↦ A (i / 2) m * B m (j / 2)) ⊆ (F : Set ℕ) ∧
        Function.support (fun k : ℕ ↦ interleave2 A i k * interleave2 B k j) ⊆
          ((F.image (fun m ↦ 2 * m + i % 2)) : Set ℕ) := by
      rcases hsupp (i / 2) (j / 2) with hA | hB
      · refine ⟨hA.toFinset, fun m hm ↦ hA.mem_toFinset.mpr
            (left_ne_zero_of_mul (Function.mem_support.mp hm)), fun k hk ↦ ?_⟩
        have hne := left_ne_zero_of_mul (Function.mem_support.mp hk)
        rw [interleave2_apply] at hne
        have hkm : i % 2 = k % 2 := by by_contra hc; exact hne (by simp [hc])
        rw [Finset.coe_image, Set.mem_image]
        exact ⟨k / 2, hA.mem_toFinset.mpr (by simpa [hkm] using hne), by omega⟩
      · refine ⟨hB.toFinset, fun m hm ↦ hB.mem_toFinset.mpr
            (right_ne_zero_of_mul (Function.mem_support.mp hm)), fun k hk ↦ ?_⟩
        have hne := right_ne_zero_of_mul (Function.mem_support.mp hk)
        rw [interleave2_apply] at hne
        have hkm : k % 2 = j % 2 := by by_contra hc; exact hne (by simp [hc])
        rw [Finset.coe_image, Set.mem_image]
        exact ⟨k / 2, hB.mem_toFinset.mpr (by simpa [hkm] using hne), by omega⟩
    rw [finsum_eq_sum_of_support_subset _ hF2, finsum_eq_sum_of_support_subset _ hF1,
      Finset.sum_image (fun m₁ _ m₂ _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun m _ ↦ hne_pair m
  · refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_; simp only [interleave2_apply]
    split_ifs with h1 h2 <;> first | exact False.elim (hmod (h1.trans h2)) | simp

/-- **Genuine moment-matrix top-left corner witness at $q = 2, p = 2, k = 0, n = 0$**:
there exists a compact $\Delta \subseteq \mathbb{R}^2$ and a $2 \times 2$ measure matrix $\mu$
whose moment matrix admits a semi-infinite Gauss–Borel factorization $(S, h, \bar{S})$ such that
entry $(0, 0)$ of $\mathscr{T}_1^{[0, >0]}$ equals $0 \neq 1$. -/
theorem cdErratum_upper_topLeft_ne_one_momentMatrix :
    ∃ (Δ : Set (ℝ × ℝ)) (μ : Matrix (Fin 2) (Fin 2) (SignedMeasure (ℝ × ℝ)))
      (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ),
      IsCompact Δ ∧
      (momentMatrix 2 2 Δ μ).IsSemiInfGaussBorel S h Sbar ∧
      cdActiveBlockUpper 2 S 0 0 ⟨0, Nat.succ_pos _⟩
        ⟨0, Nat.sub_pos_of_lt (lt_nPlus_self 2 0 0)⟩ = 0 ∧
      cdActiveBlockUpper 2 S 0 0 ⟨0, Nat.succ_pos _⟩
        ⟨0, Nat.sub_pos_of_lt (lt_nPlus_self 2 0 0)⟩ ≠ 1 := by
  obtain ⟨Δ, μ₁, S₁, Sbar₁, h₁, hΔ, hGB₁, _, _, _, _, _, _, _⟩ :=
    exists_momentMatrix_isSemiInfGaussBorel_recurrence_discrepancy
  let μ : Matrix (Fin 2) (Fin 2) (SignedMeasure (ℝ × ℝ)) :=
    Matrix.of fun b a ↦ if b = a then μ₁ 0 0 else 0
  have hM2 : momentMatrix 2 2 Δ μ = interleave2 (momentMatrix 1 1 Δ μ₁) := by
    ext i j; simp only [momentMatrix_apply, interleave2_apply, Fin.sum_univ_one]
    have hmon : ∀ (n : ℕ) (b : Fin 2),
        monomialMatrix 2 n b = if n % 2 = (b : ℕ) then monomialMatrix 1 (n / 2) 0 else 0 := by
      intro n b
      simp only [monomialMatrix_apply, Nat.mod_one, Fin.val_zero, ↓reduceIte, Nat.div_one]
    have hdiag : ∀ b : Fin 2,
        ∑ a : Fin 2, signedIntegral Δ (μ b a)
            (fun x ↦ evalBiv x (monomialMatrix 2 i b) * evalBiv x (monomialMatrix 2 j a)) =
          signedIntegral Δ (μ₁ 0 0)
            (fun x ↦ evalBiv x (monomialMatrix 2 i b) * evalBiv x (monomialMatrix 2 j b)) := by
      intro b; dsimp only [μ]; simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single b (fun a _ hab ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hab, signedIntegral_zero_measure])
        (fun hb ↦ absurd (Finset.mem_univ b) hb), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp_rw [hdiag]; split_ifs with hmod
    · let b₀ : Fin 2 := ⟨i % 2, Nat.mod_lt i (by omega)⟩
      rw [Finset.sum_eq_single b₀ (fun b _ hbb₀ ↦ ?_) (fun hb ↦ absurd (Finset.mem_univ b₀) hb)]
      · simp only [hmon, b₀, ↓reduceIte, hmod]
      · have hne : i % 2 ≠ (b : ℕ) := fun h ↦ hbb₀ (Fin.ext h.symm)
        simp only [hmon i b, ite_eq_right_iff.mpr fun h ↦ absurd h hne, evalBiv_zero, zero_mul,
          signedIntegral_zero_right]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hi : i % 2 = (b : ℕ)
      · have hj : j % 2 ≠ (b : ℕ) := fun h ↦ hmod (hi.trans h.symm)
        simp only [hmon j b, ite_eq_right_iff.mpr fun h ↦ absurd h hj, evalBiv_zero, mul_zero,
          signedIntegral_zero_right]
      · simp only [hmon i b, ite_eq_right_iff.mpr fun h ↦ absurd h hi, evalBiv_zero, zero_mul,
          signedIntegral_zero_right]
  let S : Matrix ℕ ℕ ℝ := interleave2 S₁
  let Sbar : Matrix ℕ ℕ ℝ := interleave2 Sbar₁
  let h : ℕ → ℝ := fun k ↦ h₁ (k / 2)
  have hS := isUnitLowerTriangular_interleave2 hGB₁.isUnitLowerTriangular_left
  have hSbar := isUnitLowerTriangular_interleave2 hGB₁.isUnitLowerTriangular_right
  have hSbarT : Sbarᵀ = interleave2 Sbar₁ᵀ := by
    ext i j; dsimp only [Sbar]; simp only [Matrix.transpose_apply, interleave2_apply, eq_comm]
  have hGB₂ : (momentMatrix 2 2 Δ μ).IsSemiInfGaussBorel S h Sbar := by
    rw [Matrix.isSemiInfGaussBorel_iff_biorthogonal _ hS hSbar fun k ↦ hGB₁.isUnit_diag (k / 2),
      hM2, hSbarT,
      interleave2_supportMul fun i _ ↦
        Or.inl (hGB₁.isUnitLowerTriangular_left.isLowerTriangular.hasFiniteRows_nat i),
      interleave2_supportMul fun _ j ↦
        Or.inr (hGB₁.isUnitLowerTriangular_right.transpose.isUpperTriangular.hasFiniteCols_nat j),
      hGB₁.biorthogonal_left_assoc]
    ext i j; rw [interleave2_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · split_ifs with hmod hdiv
      · exact False.elim (hij (by omega))
      all_goals rfl
  have hSinv : S.semiInfUnitLowerInv = interleave2 S₁.semiInfUnitLowerInv := by
    refine (hS.eq_semiInfUnitLowerInv_of_supportMul_eq_one ?_).symm
    rw [interleave2_supportMul fun i _ ↦
        Or.inl (hGB₁.isUnitLowerTriangular_left.isLowerTriangular.hasFiniteRows_nat i),
      hGB₁.isUnitLowerTriangular_left.supportMul_semiInfUnitLowerInv]
    ext i j; simp only [interleave2_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · split_ifs with hmod hdiv
      · exact False.elim (hij (by omega))
      all_goals rfl
  rcases cdErratum_q2_k0_n0_indices with ⟨_, hn0, hN0⟩
  have hval : cdActiveBlockUpper 2 S 0 0 ⟨0, Nat.succ_pos _⟩
      ⟨0, Nat.sub_pos_of_lt (lt_nPlus_self 2 0 0)⟩ = 0 := by
    simp only [cdActiveBlockUpper_apply]
    rw [hN0, Nat.add_zero, Nat.add_zero,
      recurrenceMatrix_apply_of_isLowerTriangular 2 hS.isLowerTriangular,
      Finset.range_one, Finset.sum_singleton, hSinv, hn0]; simp [interleave2_apply]
  exact ⟨Δ, μ, S, Sbar, h, hΔ, hGB₂, hval, by rw [hval]; norm_num⟩

/-- **Active-block dimension formulas at $p = 2, q = 1, k = 0$**:
the true row count of $\mathscr{T}_1^{[>3, 3]}$ is $n_{2;1}^+(3) - 3 = 4 \neq 5$; the true row
count of $\mathscr{T}_1^{[3, >3]}$ is $3 - N_{1;1}^-(4) + 1 = 2$ whereas
$N_{1;1}^-(4) - 3 + 1 = 0$; and at $n = 5$ ($N_{1;1}^-(6) = 3$) we have
$5 - N_{1;1}^-(6) + 1 = 3$ whereas $N_{1;1}^-(6) - 5 + 1 = -1 < 0$. -/
theorem cdErratum_dim_formula_discrepancy :
    nPlus 2 0 3 - 3 = 4 ∧ nPlus 2 0 3 - 3 + 1 = 5 ∧
      3 - NMinus 1 0 4 + 1 = 2 ∧ ((NMinus 1 0 4 : ℤ) - 3 + 1) = 0 ∧
      5 - NMinus 1 0 6 + 1 = 3 ∧ ((NMinus 1 0 6 : ℤ) - 5 + 1) = -1 := by
  rcases NMinus_two_zero_four_eq_one_zero_four with ⟨_, hN4⟩
  rcases nPlus_one_zero_two_three with ⟨_, h13, _⟩
  have hN6 : NMinus 1 0 6 = 3 := by rw [← h13, NMinus_nPlus]
  rw [nPlus_two_zero_three, hN4, hN6]; omega

/-! ### 5. Truncated Gauss–Borel Inheritance and Aitken–Berg–Collar Theorem -/

/-- **Truncation inheritance of Gauss–Borel factorization**: every order-$(n + 1)$
leading principal truncation $\mathscr{M}^{[n]}$ inherits the finite Gauss–Borel factorization
$((S^{[n]})^{-1}, H^{[n]}, ((\bar{S}^{[n]})^{-1})^\top)$. -/
theorem momentMatrix_semiInfTrunc_gaussBorel {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    ((momentMatrix q p Δ μ).semiInfTrunc n).IsGaussBorel (S.semiInfTrunc n)⁻¹
      (fun i ↦ h i.1) ((Sbar.semiInfTrunc n)⁻¹)ᵀ :=
  hGB.semiInfTrunc n

/-- Explicit truncated LU factorization
$\mathscr{M}^{[n]} = \mathscr{L}^{[n]} \mathscr{U}^{[n]}$ with
$\mathscr{L} = S^{-1}$ and $\mathscr{U} = H \bar{S}^{-\top}$. -/
theorem momentMatrix_semiInfTrunc_eq_lu {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (n : ℕ) :
    (momentMatrix q p Δ μ).semiInfTrunc n =
      (S.semiInfUnitLowerInv).semiInfTrunc n *
        ((Matrix.diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ).semiInfTrunc n := by
  rw [hGB.eq_supportMul,
    Matrix.semiInfTrunc_supportMul_of_isLowerTriangular
      hGB.isUnitLowerTriangular_left.semiInfUnitLowerInv.isLowerTriangular]

/-- **Aitken–Berg–Collar theorem**: for every $n \in \mathbb{N}_0$ and
$\boldsymbol{x}, \boldsymbol{y} \in \mathbb{R}^2$,
$K^{[n]}(\boldsymbol{x}, \boldsymbol{y}) = (X_{[p]}(\boldsymbol{x})^\top)^{[n]}
(\mathscr{M}^{[n]})^{-1} (X_{[q]}(\boldsymbol{y}))^{[n]}$. -/
theorem cdKernel_abc {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    (n : ℕ) (x y : ℝ × ℝ) :
    cdKernel q p S Sbar h n x y =
      (monomialMatrixEval p x)ᵀ.semiInfColTrunc n *
        ((momentMatrix q p Δ μ).semiInfTrunc n)⁻¹ *
        (monomialMatrixEval q y).semiInfRowTrunc n := by
  have hS := hGB.isUnitLowerTriangular_left
  have hSb := hGB.isUnitLowerTriangular_right
  let X : Matrix (Fin p) ℕ ℝ := (monomialMatrixEval p x)ᵀ
  let Y : Matrix ℕ (Fin q) ℝ := monomialMatrixEval q y
  let P : Matrix ℕ ℕ ℝ := Matrix.semiInfCoordProj ℝ n
  let B₁ : Matrix ℕ ℕ ℝ := (Matrix.diagonal fun k ↦ (h k)⁻¹).supportMul S
  have hP_rows : P.HasFiniteRows := Matrix.hasFiniteRows_semiInfCoordProj ℝ n
  have hP_cols : P.HasFiniteCols := Matrix.hasFiniteCols_semiInfCoordProj ℝ n
  have hB₁_rows : B₁.HasFiniteRows :=
    (Matrix.hasFiniteRows_diagonal _).supportMul hS.isLowerTriangular.hasFiniteRows_nat
  have hSbT_cols : Sbarᵀ.HasFiniteCols := hSb.transpose.isUpperTriangular.hasFiniteCols_nat
  have hA₁_eq : Sbarᵀ.supportMul P = Matrix.semiInfZeroPad (Sbar.semiInfTrunc n)ᵀ :=
    hGB.transpose_supportMul_semiInfCoordProj n
  have hA₁_rows : (Sbarᵀ.supportMul P).HasFiniteRows :=
    hA₁_eq ▸ Matrix.hasFiniteRows_semiInfZeroPad _
  have hA₁_cols : (Sbarᵀ.supportMul P).HasFiniteCols :=
    hA₁_eq ▸ Matrix.hasFiniteCols_semiInfZeroPad _
  have hXA₁_rows : (X.supportMul (Sbarᵀ.supportMul P)).HasFiniteRows := fun i ↦
    (Finset.range (n + 1)).finite_toSet.subset fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; apply hk
      rw [hA₁_eq, Matrix.supportMul_apply]
      refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
      rw [Matrix.semiInfZeroPad_apply]; split_ifs <;> exact mul_zero _
  have hPB₁_eq : P.supportMul B₁ = Matrix.semiInfZeroPad
      (Matrix.diagonal (fun i : Fin (n + 1) ↦ (h i.1)⁻¹) * S.semiInfTrunc n) := by
    have hinv : (Inv.inv : ℝ → ℝ) = Ring.inverse := Ring.inverse_eq_inv'.symm
    simpa only [B₁, P, hinv] using hGB.semiInfCoordProj_supportMul_diag_inv_supportMul n
  have hPB₁_rows : (P.supportMul B₁).HasFiniteRows :=
    hPB₁_eq ▸ Matrix.hasFiniteRows_semiInfZeroPad _
  have hPB₁Y_cols : ((P.supportMul B₁).supportMul Y).HasFiniteCols := by
    rw [Matrix.supportMul_assoc_of_hasFiniteRows_left hP_rows hB₁_rows]
    exact hasFiniteCols_semiInfCoordProj_supportMul n (B₁.supportMul Y)
  have hA₁P : (Sbarᵀ.supportMul P).supportMul P = Sbarᵀ.supportMul P := by
    rw [Matrix.supportMul_assoc_of_hasFiniteCols_right hP_cols hP_cols,
      Matrix.semiInfCoordProj_supportMul_self]
  have hABC : (Sbarᵀ.supportMul P).supportMul (P.supportMul B₁) =
      Matrix.semiInfZeroPad ((momentMatrix q p Δ μ).semiInfTrunc n)⁻¹ := by
    rw [← Matrix.supportMul_assoc_of_hasFiniteRows_left hA₁_rows hP_rows, hA₁P]
    exact hGB.abc_truncated_inv_field n
  rw [cdKernel_eq_semiInfCoordProj, map_evalBiv_polyA p hSb.isLowerTriangular,
    map_evalBiv_polyB q hS.isLowerTriangular]
  change ((X.supportMul Sbarᵀ).supportMul P).supportMul (B₁.supportMul Y) =
    X.semiInfColTrunc n * ((momentMatrix q p Δ μ).semiInfTrunc n)⁻¹ * Y.semiInfRowTrunc n
  rw [Matrix.supportMul_assoc_of_hasFiniteCols_right hSbT_cols hP_cols, ← hA₁P,
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right hA₁_cols hP_cols,
    Matrix.supportMul_assoc_of_hasFiniteRows_left hXA₁_rows hP_rows,
    ← Matrix.supportMul_assoc_of_hasFiniteRows_left hP_rows hB₁_rows,
    Matrix.supportMul_assoc_of_hasFiniteCols_right hA₁_cols hPB₁Y_cols,
    ← Matrix.supportMul_assoc_of_hasFiniteRows_left hA₁_rows hPB₁_rows, hABC,
    Matrix.supportMul_semiInfZeroPad_supportMul_right X _ Y]

end Papers.arxiv_2507_17694
