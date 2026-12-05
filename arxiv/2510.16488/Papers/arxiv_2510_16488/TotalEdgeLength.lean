module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16488.SphericalReduction
import Papers.arxiv_2510_16488.SchurHorn

/-!
# Total Edge Length of Inscribed Parallelepipeds in Ellipsoids

Formalization of Section 3 of `main.tex` (`arXiv:2510.16488v4`),
establishing the sharp global upper bound $L_{\max}(E) = 2^n \sqrt{\mathrm{tr}(A)}$ on the total
$1$-dimensional edge length of a parallelepiped inscribed in an $n$-dimensional ellipsoid
$E = \{x \in \mathbb{R}^n \mid \langle x, A^{-1} x \rangle = 1\}$, its equality characterization,
the vertex-constrained bound and equality criterion, general prescribed-vertex attainment via
the trace-zero Schur–Horn theorem, a reusable orthogonal
eigenbasis extension lemma fixing a prescribed unit eigenvector as the final column, and direct
constructions for dimension $2$, spheres, and principal axes (eigenvectors of $A$).

## Main declarations

* **Maximal total edge length and orthotope formula**: `maxTotalEdgeLength`,
  `maxTotalEdgeLength_def`, `totalEdgeLength_map_ofOrthotope`.
* **Global maximizers and planar ellipse benchmark**:
  `totalEdgeLength_le_maxTotalEdgeLength`,
  `totalEdgeLength_eq_maxTotalEdgeLength_iff`,
  `exists_inscribed_totalEdgeLength_eq_of_mem_orthogonalGroup`,
  `maxTotalEdgeLength_fin_two_diagonal`,
  `exists_inscribed_totalEdgeLength_eq_fin_two_diagonal`.
* **Vertex-constrained total edge length**: `totalEdgeLength_le_of_hasVertex`,
  `totalEdgeLength_eq_of_hasVertex_iff`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_iff`,
  `diag_sub_trace_mul_vecMulVec_eq_zero_iff`.
* **Orthogonal eigenbasis with prescribed eigenvector column**:
  `exists_mem_orthogonalGroup_diagonal_and_lastCol_eq`.
* **Attainment with a prescribed vertex**:
  `exists_inscribed_hasVertex_totalEdgeLength_eq`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_fin_two`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector_ge_two`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_of_scalar`.

## Source correspondence

Read against Section 3 of `main.tex` (`arXiv:2510.16488v4`):

* `\label{eq:L-formula}` (`lines 260–263`): `totalEdgeLength_map_ofOrthotope`.
* `\label{thm:L-global}` / `\label{eq:L-global-equality}` (`lines 265–294`):
  `maxTotalEdgeLength`,
  `maxTotalEdgeLength_def`,
  `totalEdgeLength_le_maxTotalEdgeLength`,
  `totalEdgeLength_eq_maxTotalEdgeLength_iff`,
  `exists_inscribed_totalEdgeLength_eq_of_mem_orthogonalGroup`.
* Section 1/3 ellipse benchmark (`lines 94–95`, `376–387`):
  `maxTotalEdgeLength_fin_two_diagonal`,
  `exists_inscribed_totalEdgeLength_eq_fin_two_diagonal`.
* `\label{prop:L-vertex-condition}` / `\label{eq:L-vertex-equality}` / `\label{eq:trace-zero-L}`
  (`lines 316–347`):
  `totalEdgeLength_le_of_hasVertex`,
  `totalEdgeLength_eq_of_hasVertex_iff`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_iff`,
  `diag_sub_trace_mul_vecMulVec_eq_zero_iff`.
* `\label{thm:L-prescribed}` (`lines 349–374`):
  `exists_inscribed_hasVertex_totalEdgeLength_eq`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector_ge_two`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector`,
  `exists_inscribed_hasVertex_totalEdgeLength_eq_of_scalar`
  (with eigenbasis helper `exists_mem_orthogonalGroup_diagonal_and_lastCol_eq`).
* `\label{cor:CZ}` (`lines 376–387`):
  `exists_inscribed_hasVertex_totalEdgeLength_eq_fin_two`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

/-! ### Maximal Total Edge Length and Orthotope Formula -/

section EdgeLengthFormula

/-- Maximal total $1$-dimensional edge length $L_{\max}(E) = 2^n \sqrt{\mathrm{tr}(A)}$ among
centred parallelepipeds inscribed in `ellipsoid A`. -/
@[expose] noncomputable def maxTotalEdgeLength {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 ^ n * √(A.trace)

theorem maxTotalEdgeLength_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    maxTotalEdgeLength A = 2 ^ n * √(A.trace) := rfl

private lemma cfcSqrt_linearEquiv_symm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv.symm x =
      (CFC.sqrt A)⁻¹.toEuclideanLin x :=
  Matrix.toEuclideanCLE_symm_apply (CFC.sqrt A) (posDef_cfcSqrt hA).det_pos.ne' x

private lemma diag_transpose_mul_eq_norm_sq_cfcSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Uᵀ * A * U) i i = ‖(CFC.sqrt A).toEuclideanLin (orthCol U i)‖ ^ 2 := by
  have htr : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose]
  rw [← real_inner_self_eq_norm_sq]
  have h1 : ⟪(CFC.sqrt A).toEuclideanLin (orthCol U i),
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
        ((CFC.sqrt A).toEuclideanLin (orthCol U i))⟫_ℝ =
      ⟪orthCol U i, ((CFC.sqrt A)ᴴ * 1 * CFC.sqrt A).toEuclideanLin (orthCol U i)⟫_ℝ :=
    Matrix.inner_toEuclideanLin_toEuclideanLin _ _ _
  have h1' : (CFC.sqrt A).toEuclideanLin (orthCol U i) =
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
        ((CFC.sqrt A).toEuclideanLin (orthCol U i)) := by simp
  conv_rhs => enter [3]; rw [h1']
  rw [h1, htr, Matrix.mul_one, cfcSqrt_mul_self hA]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, orthCol_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma diag_transpose_mul_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    0 < (Uᵀ * A * U) i i := by
  rw [diag_transpose_mul_eq_norm_sq_cfcSqrt hA U i]
  apply sq_pos_of_ne_zero; rw [norm_ne_zero_iff]
  let e := (CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne'
  rw [show (CFC.sqrt A).toEuclideanLin (orthCol U i) = e (orthCol U i) from
    (Matrix.toEuclideanCLE_apply _ _ _).symm]
  exact e.map_ne_zero_iff.mpr ((orthCol_linearIndependent_of_mem_orthogonalGroup hU).ne_zero i)

private lemma sum_diag_transpose_mul_eq_trace {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, (Uᵀ * M * U) i i = M.trace := by
  change (Uᵀ * M * U).trace = M.trace
  rw [Matrix.trace_mul_comm (Uᵀ * M) U, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU, Matrix.one_mul]

private lemma trace_pos_of_posDef {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : 0 < A.trace := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := one_mem _
  rw [← sum_diag_transpose_mul_eq_trace h1 A]
  exact Finset.sum_pos (fun i _ ↦ diag_transpose_mul_pos hA h1 i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma sum_sq_sqrt_diag_transpose_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∑ i, √((Uᵀ * A * U) i i) ^ 2 = A.trace :=
  (Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (diag_transpose_mul_pos hA hU i).le).trans
    (sum_diag_transpose_mul_eq_trace hU A)

private lemma sum_sq_weighted_diff {n : ℕ} (x y : Fin n → ℝ) :
    let X := √(∑ i, x i ^ 2)
    let Y := √(∑ i, y i ^ 2)
    ∑ i, (Y * x i - X * y i) ^ 2 = 2 * X * Y * (X * Y - ∑ i, x i * y i) := by
  intro X Y
  have hX : X ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
  have hY : Y ^ 2 = ∑ i, y i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i))
  calc
    ∑ i, (Y * x i - X * y i) ^ 2
        = ∑ i, (Y ^ 2 * x i ^ 2 - 2 * X * Y * (x i * y i) + X ^ 2 * y i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
    _ = Y ^ 2 * (∑ i, x i ^ 2) - 2 * X * Y * (∑ i, x i * y i) + X ^ 2 * (∑ i, y i ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 2 * X * Y * (X * Y - ∑ i, x i * y i) := by rw [← hX, ← hY]; ring

private lemma sum_mul_le_sqrt_mul_sqrt {n : ℕ} (x y : Fin n → ℝ)
    (hX : 0 < √(∑ i, x i ^ 2)) (hY : 0 < √(∑ i, y i ^ 2)) :
    ∑ i, x i * y i ≤ √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i, (√(∑ i, y i ^ 2) * x i - √(∑ i, x i ^ 2) * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [sum_sq_weighted_diff x y] at hnonneg
  linarith [nonneg_of_mul_nonneg_right hnonneg (by positivity :
    0 < 2 * √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2))]

private lemma sum_mul_eq_sqrt_mul_sqrt_iff {n : ℕ} (x y : Fin n → ℝ)
    (hX : 0 < √(∑ i, x i ^ 2)) (hY : 0 < √(∑ i, y i ^ 2)) :
    ∑ i, x i * y i = √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) ↔
      ∀ i, √(∑ j, y j ^ 2) * x i = √(∑ j, x j ^ 2) * y i := by
  have hident := sum_sq_weighted_diff x y
  have hprod_ne : 2 * √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) ≠ 0 := by positivity
  refine ⟨fun heq i ↦ ?_, fun hprop ↦ ?_⟩
  · have hzero : ∑ k, (√(∑ j, y j ^ 2) * x k - √(∑ j, x j ^ 2) * y k) ^ 2 = 0 := by
      rw [hident, heq, sub_self, mul_zero]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hzero i
      (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  · have hzero : ∑ i, (√(∑ j, y j ^ 2) * x i - √(∑ j, x j ^ 2) * y i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hprop i, sub_self, zero_pow two_ne_zero]
    rw [hident] at hzero
    rcases mul_eq_zero.mp hzero with hmul | hsub
    · exact absurd hmul hprod_ne
    · linarith

/-- For $n \ge 1$ and positive-definite $A$, the image under `CFC.sqrt A` of a centred orthotope
with orthogonal frame $U \in O(n)$ and positive edge lengths $\lambda_i$ has total edge length
$2^{n-1} \sum_i \lambda_i \sqrt{(U^{\top} A U)_{ii}}$. -/
theorem totalEdgeLength_map_ofOrthotope {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) :
    ((CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
      ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
      ).totalEdgeLength =
      2 ^ (n - 1) * ∑ i, lam i * √((Uᵀ * A * U) i i) := by
  have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [CentredParallelepiped.totalEdgeLength_def]
  split_ifs with h0
  · exact absurd h0 hne
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CentredParallelepiped.mapLinearEquiv_edgeVec, CentredParallelepiped.ofOrthotope_edgeVec,
      map_smul, ContinuousLinearEquiv.coe_toLinearEquiv, Matrix.toEuclideanCLE_apply, norm_smul,
      Real.norm_of_nonneg (hlam i).le, diag_transpose_mul_eq_norm_sq_cfcSqrt hA U i,
      Real.sqrt_sq (norm_nonneg _)]

end EdgeLengthFormula

/-! ### Global Maximizers of Total Edge Length -/

section GlobalBound

/-- Every centred parallelepiped inscribed in `ellipsoid A` ($n \ge 1$, $A$ positive definite) has
total edge length at most `maxTotalEdgeLength A`. -/
theorem totalEdgeLength_le_maxTotalEdgeLength {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {P : CentredParallelepiped n} (hP : P.IsInscribed (ellipsoid A)) :
    P.totalEdgeLength ≤ maxTotalEdgeLength A := by
  obtain ⟨U, hU, lam, hlam, hsum4, rfl⟩ :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mp hP
  rw [totalEdgeLength_map_ofOrthotope hn hA U hU lam hlam, maxTotalEdgeLength_def]
  let β : Fin n → ℝ := fun i ↦ √((Uᵀ * A * U) i i)
  have hX : √(∑ i, lam i ^ 2) = 2 := by
    rw [hsum4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hY : √(∑ i, β i ^ 2) = √(A.trace) := by rw [sum_sq_sqrt_diag_transpose_mul hA hU]
  have hcs := sum_mul_le_sqrt_mul_sqrt lam β (by rw [hX]; norm_num)
    (by rw [hY]; exact Real.sqrt_pos.mpr (trace_pos_of_posDef hn hA))
  rw [hX, hY] at hcs
  have hpow : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  calc
    2 ^ (n - 1) * ∑ i, lam i * β i ≤ 2 ^ (n - 1) * (2 * √(A.trace)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 2 ^ n * √(A.trace) := by rw [← mul_assoc, hpow]

/-- For $n \ge 1$, positive-definite $A$, and a centred parallelepiped $P$ inscribed in
`ellipsoid A`, equality `P.totalEdgeLength = maxTotalEdgeLength A` holds if and only if $P$ is the
image under `CFC.sqrt A` of a centred orthotope with frame $U \in O(n)$ and positive edge lengths
$\lambda_i$ satisfying $\sum_i \lambda_i^2 = 4$ and $\lambda_i = c \sqrt{(U^{\top} A U)_{ii}}$ for
some $c > 0$. -/
theorem totalEdgeLength_eq_maxTotalEdgeLength_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {P : CentredParallelepiped n} (hP : P.IsInscribed (ellipsoid A)) :
    P.totalEdgeLength = maxTotalEdgeLength A ↔
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
        (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) (c : ℝ),
        0 < c ∧ (∑ i, lam i ^ 2 = 4) ∧
          (∀ i, lam i = c * √((Uᵀ * A * U) i i)) ∧
          P = (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
            ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv := by
  have htr_pos : 0 < A.trace := trace_pos_of_posDef hn hA
  have hsqrt_tr_pos : 0 < √(A.trace) := Real.sqrt_pos.mpr htr_pos
  have hpow : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  constructor
  · intro heq
    obtain ⟨U, hU, lam, hlam, hsum4, hPeq⟩ :=
      (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mp hP
    let β : Fin n → ℝ := fun i ↦ √((Uᵀ * A * U) i i)
    have hX : √(∑ i, lam i ^ 2) = 2 := by
      rw [hsum4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hY : √(∑ i, β i ^ 2) = √(A.trace) := by rw [sum_sq_sqrt_diag_transpose_mul hA hU]
    have hsum_eq : ∑ i, lam i * β i = √(∑ i, lam i ^ 2) * √(∑ i, β i ^ 2) := by
      rw [hPeq, totalEdgeLength_map_ofOrthotope hn hA U hU lam hlam, maxTotalEdgeLength_def,
        ← hpow] at heq
      have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      rw [hX, hY]
      exact mul_left_cancel₀ h2ne (by dsimp only [β]; linear_combination heq)
    have hprop := (sum_mul_eq_sqrt_mul_sqrt_iff lam β (by rw [hX]; norm_num)
      (by rw [hY]; exact hsqrt_tr_pos)).mp hsum_eq
    refine ⟨U, hU, lam, hlam, 2 / √(A.trace), div_pos zero_lt_two hsqrt_tr_pos, hsum4,
      fun i ↦ ?_, hPeq⟩
    have hi := hprop i
    rw [hX, hY] at hi
    exact (eq_div_iff hsqrt_tr_pos.ne').mpr (by linarith) |>.trans (div_mul_eq_mul_div _ _ _).symm
  · rintro ⟨U, hU, lam, hlam, c, hc, hsum4, hlam_eq, rfl⟩
    rw [totalEdgeLength_map_ofOrthotope hn hA U hU lam hlam, maxTotalEdgeLength_def]
    have hdiag_sum : ∑ i, (Uᵀ * A * U) i i = A.trace := sum_diag_transpose_mul_eq_trace hU A
    have hc_sq : c ^ 2 * A.trace = 4 := by
      calc
        c ^ 2 * A.trace = ∑ i, (c * √((Uᵀ * A * U) i i)) ^ 2 := by
          rw [← hdiag_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (diag_transpose_mul_pos hA hU i).le]
        _ = ∑ i, lam i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [← hlam_eq i]
        _ = 4 := hsum4
    have hc_mul : c * √(A.trace) = 2 := by
      refine (sq_eq_sq₀ (by positivity) (by norm_num)).mp ?_
      rw [mul_pow, Real.sq_sqrt htr_pos.le, hc_sq]; norm_num
    have hsum_val : ∑ i, lam i * √((Uᵀ * A * U) i i) = c * A.trace := by
      calc
        ∑ i, lam i * √((Uᵀ * A * U) i i) = c * ∑ i, (Uᵀ * A * U) i i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hlam_eq i, mul_assoc, Real.mul_self_sqrt (diag_transpose_mul_pos hA hU i).le]
        _ = c * A.trace := by rw [hdiag_sum]
    calc
      2 ^ (n - 1) * ∑ i, lam i * √((Uᵀ * A * U) i i)
          = 2 ^ (n - 1) * (c * (√(A.trace) * √(A.trace))) := by
            rw [hsum_val, Real.mul_self_sqrt htr_pos.le]
      _ = 2 ^ n * √(A.trace) := by rw [← mul_assoc c, hc_mul, ← mul_assoc, hpow]

/-- For every $n \ge 1$, positive-definite $A$, and orthogonal matrix $U \in O(n)$, choosing
$\lambda_i = 2 \sqrt{(U^{\top} A U)_{ii}} / \sqrt{\mathrm{tr}(A)}$ yields a centred parallelepiped
inscribed in `ellipsoid A` that attains `maxTotalEdgeLength A`. -/
theorem exists_inscribed_totalEdgeLength_eq_of_mem_orthogonalGroup {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (P : CentredParallelepiped n)
      (hlam : ∀ i, 0 < 2 * √((Uᵀ * A * U) i i) / √(A.trace)),
      P = (CentredParallelepiped.ofOrthotope U hU
        (fun i ↦ 2 * √((Uᵀ * A * U) i i) / √(A.trace)) hlam).mapLinearEquiv
        ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv ∧
      P.IsInscribed (ellipsoid A) ∧
      P.totalEdgeLength = maxTotalEdgeLength A := by
  have htr_pos : 0 < A.trace := trace_pos_of_posDef hn hA
  have hsqrt_tr_pos : 0 < √(A.trace) := Real.sqrt_pos.mpr htr_pos
  let lam : Fin n → ℝ := fun i ↦ 2 * √((Uᵀ * A * U) i i) / √(A.trace)
  have hlam : ∀ i, 0 < lam i := fun i ↦
    div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (diag_transpose_mul_pos hA hU i))) hsqrt_tr_pos
  have hsum4 : ∑ i, lam i ^ 2 = 4 := by
    calc
      ∑ i, lam i ^ 2 = ∑ i, 4 * (Uᵀ * A * U) i i / A.trace := Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [lam]
        rw [div_pow, mul_pow, Real.sq_sqrt (diag_transpose_mul_pos hA hU i).le,
          Real.sq_sqrt htr_pos.le]; norm_num
      _ = 4 * (∑ i, (Uᵀ * A * U) i i) / A.trace := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      _ = 4 := by rw [sum_diag_transpose_mul_eq_trace hU A, mul_div_cancel_right₀ 4 htr_pos.ne']
  let P := (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
    ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  have hP : P.IsInscribed (ellipsoid A) :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
      ⟨U, hU, lam, hlam, hsum4, rfl⟩
  have hL : P.totalEdgeLength = maxTotalEdgeLength A :=
    (totalEdgeLength_eq_maxTotalEdgeLength_iff hn hA hP).mpr
      ⟨U, hU, lam, hlam, 2 / √(A.trace), div_pos zero_lt_two hsqrt_tr_pos, hsum4,
        fun i ↦ by dsimp only [lam]; ring, rfl⟩
  exact ⟨P, hlam, rfl, hP, hL⟩

/-- For a $2 \times 2$ diagonal matrix $\mathrm{diag}(a^2, b^2)$, `maxTotalEdgeLength` evaluates to
$4 \sqrt{a^2 + b^2}$. -/
@[simp]
theorem maxTotalEdgeLength_fin_two_diagonal (a b : ℝ) :
    maxTotalEdgeLength (Matrix.diagonal ![a ^ 2, b ^ 2]) = 4 * √(a ^ 2 + b ^ 2) := by
  rw [maxTotalEdgeLength_def, Matrix.trace_fin_two]; norm_num

/-- For an ellipse with semiaxes $a > 0$ and $b > 0$ represented by
$A = \mathrm{diag}(a^2, b^2)$, every inscribed centred parallelogram has perimeter at most
$4 \sqrt{a^2 + b^2}$, and this bound is attained. -/
theorem exists_inscribed_totalEdgeLength_eq_fin_two_diagonal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ P : CentredParallelepiped 2,
      P.IsInscribed (ellipsoid (Matrix.diagonal ![a ^ 2, b ^ 2])) →
        P.totalEdgeLength ≤ 4 * √(a ^ 2 + b ^ 2)) ∧
      ∃ P : CentredParallelepiped 2,
        P.IsInscribed (ellipsoid (Matrix.diagonal ![a ^ 2, b ^ 2])) ∧
        P.totalEdgeLength = 4 * √(a ^ 2 + b ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a ^ 2, b ^ 2]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i
    · exact sq_pos_of_pos ha
    · exact sq_pos_of_pos hb
  refine ⟨fun P hP ↦ ?_, ?_⟩
  · rw [← maxTotalEdgeLength_fin_two_diagonal a b]
    exact totalEdgeLength_le_maxTotalEdgeLength (by omega) hA hP
  · obtain ⟨P, _, _, hP, hL⟩ :=
      exists_inscribed_totalEdgeLength_eq_of_mem_orthogonalGroup (by omega) hA
        (one_mem (Matrix.orthogonalGroup (Fin 2) ℝ))
    exact ⟨P, hP, hL.trans (maxTotalEdgeLength_fin_two_diagonal a b)⟩

end GlobalBound

/-! ### Vertex-Constrained Total Edge Length -/

section VertexConstrained

private lemma sum_sq_transpose_mulVec_invSqrt_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∑ i, (Uᵀ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) i ^ 2 = 1 := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  have hy₀ : ‖y₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((mem_ellipsoid_iff_inv_sqrt_mem_sphere hA x₀).mp hx₀)
  calc
    ∑ i, (Uᵀ *ᵥ y₀.ofLp) i ^ 2 = ∑ i, ⟪orthCol U i, y₀⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [inner_orthCol_eq_transpose_mulVec]
    _ = ‖y₀‖ ^ 2 := sum_sq_inner_orthCol_eq_norm_sq hU y₀
    _ = 1 := by rw [hy₀, one_pow]

private lemma exists_flipCols_of_hasVertex {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} {P : CentredParallelepiped n}
    (hP : P.IsInscribed (ellipsoid A)) (hvx : P.HasVertex x₀) :
    let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
      (hlam : ∀ i, 0 < 2 * (Uᵀ *ᵥ y₀.ofLp) i),
      (∀ i, 0 < (Uᵀ *ᵥ y₀.ofLp) i) ∧
        P.totalEdgeLength = 2 ^ n * ∑ i, (Uᵀ *ᵥ y₀.ofLp) i * √((Uᵀ * A * U) i i) ∧
        P.toSet =
          ((CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam
            ).mapLinearEquiv
            ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv).toSet := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  obtain ⟨U₀, hU₀, lam, hlam₀, _, hPeq⟩ :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mp hP
  have hvx_y₀ : (CentredParallelepiped.ofOrthotope U₀ hU₀ lam hlam₀).HasVertex y₀ := by
    rw [hPeq, CentredParallelepiped.hasVertex_mapLinearEquiv_iff,
      cfcSqrt_linearEquiv_symm_apply hA x₀] at hvx
    exact hvx
  obtain ⟨ε, hε⟩ := (CentredParallelepiped.hasVertex_ofOrthotope_iff U₀ hU₀ lam hlam₀ y₀).mp hvx_y₀
  let U := flipCols U₀ ε
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := flipCols_mem_orthogonalGroup hU₀ ε
  have hlam_eq : ∀ i, lam i = 2 * (Uᵀ *ᵥ y₀.ofLp) i := fun i ↦ by
    rw [hε i, inner_orthCol_eq_transpose_mulVec]
  have hlam : ∀ i, 0 < 2 * (Uᵀ *ᵥ y₀.ofLp) i := fun i ↦ hlam_eq i ▸ hlam₀ i
  have hz : ∀ i, 0 < (Uᵀ *ᵥ y₀.ofLp) i := fun i ↦ by linarith [hlam i]
  have hdiag_flip : ∀ i, (U₀ᵀ * A * U₀) i i = (Uᵀ * A * U) i i := fun i ↦
    (congrFun (flipCols_transpose_mul_diag U₀ A ε) i).symm
  have hpow : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hL_eq : P.totalEdgeLength = 2 ^ n * ∑ i, (Uᵀ *ᵥ y₀.ofLp) i * √((Uᵀ * A * U) i i) := by
    rw [hPeq, totalEdgeLength_map_ofOrthotope hn hA U₀ hU₀ lam hlam₀, ← hpow,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlam_eq i, hdiag_flip i]
    ring
  have horth_eq : CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam =
      (CentredParallelepiped.ofOrthotope U₀ hU₀ lam hlam₀).flipSigns ε := by
    rw [← CentredParallelepiped.ofOrthotope_flipCols U₀ hU₀ lam hlam₀ ε]
    ext i
    simp [U, hlam_eq i]
  refine ⟨U, hU, hlam, hz, hL_eq, ?_⟩
  rw [hPeq, horth_eq, CentredParallelepiped.mapLinearEquiv_toSet,
    CentredParallelepiped.mapLinearEquiv_toSet, CentredParallelepiped.flipSigns_toSet]

/-- Every centred parallelepiped inscribed in `ellipsoid A` ($n \ge 1$, $A$ positive definite) and
having a prescribed boundary point $x_0 \in \mathrm{ellipsoid}(A)$ as a vertex has total edge
length at most `maxTotalEdgeLength A`. -/
theorem totalEdgeLength_le_of_hasVertex {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {P : CentredParallelepiped n} (hP : P.IsInscribed (ellipsoid A))
    (hvx : P.HasVertex x₀) :
    P.totalEdgeLength ≤ maxTotalEdgeLength A := by
  obtain ⟨U, hU, _, _, hL_eq, _⟩ := exists_flipCols_of_hasVertex hn hA hP hvx
  let z : Fin n → ℝ := fun i ↦ (Uᵀ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) i
  let β : Fin n → ℝ := fun i ↦ √((Uᵀ * A * U) i i)
  have hX : √(∑ i, z i ^ 2) = 1 := by
    rw [sum_sq_transpose_mulVec_invSqrt_eq_one hA hx₀ hU, Real.sqrt_one]
  have hY : √(∑ i, β i ^ 2) = √(A.trace) := by rw [sum_sq_sqrt_diag_transpose_mul hA hU]
  have hcs := sum_mul_le_sqrt_mul_sqrt z β (by rw [hX]; exact zero_lt_one)
    (by rw [hY]; exact Real.sqrt_pos.mpr (trace_pos_of_posDef hn hA))
  rw [hX, hY, one_mul] at hcs
  rw [hL_eq, maxTotalEdgeLength_def]
  exact mul_le_mul_of_nonneg_left hcs (by positivity)

/-- For $n \ge 1$, positive-definite $A$, $x_0 \in \mathrm{ellipsoid}(A)$, and an inscribed centred
parallelepiped $P$ having $x_0$ as a vertex, equality
`P.totalEdgeLength = maxTotalEdgeLength A` holds if and only if there exists $U \in O(n)$ such that
$z = U^{\top} (A^{1/2})^{-1} x_0$ has strictly positive coordinates,
$(U^{\top} A U)_{ii} = \mathrm{tr}(A)\, z_i^2$ for all $i$, and `P.toSet` agrees with the image of
the orthotope of edge lengths $\lambda_i = 2 z_i$ along the columns of $U$. -/
theorem totalEdgeLength_eq_of_hasVertex_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {P : CentredParallelepiped n} (hP : P.IsInscribed (ellipsoid A))
    (hvx : P.HasVertex x₀) :
    P.totalEdgeLength = maxTotalEdgeLength A ↔
      let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
        (hlam : ∀ i, 0 < 2 * (Uᵀ *ᵥ y₀.ofLp) i),
        (∀ i, 0 < (Uᵀ *ᵥ y₀.ofLp) i) ∧
          (∀ i, (Uᵀ * A * U) i i = A.trace * (Uᵀ *ᵥ y₀.ofLp) i ^ 2) ∧
          P.toSet =
            ((CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam
              ).mapLinearEquiv ((CFC.sqrt A).toEuclideanCLE
                (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv).toSet := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  have htr_pos : 0 < A.trace := trace_pos_of_posDef hn hA
  have hpow : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  constructor
  · intro heq
    obtain ⟨U, hU, hlam, hz, hL_eq, hset⟩ := exists_flipCols_of_hasVertex hn hA hP hvx
    let z : Fin n → ℝ := fun i ↦ (Uᵀ *ᵥ y₀.ofLp) i
    let β : Fin n → ℝ := fun i ↦ √((Uᵀ * A * U) i i)
    have hX : √(∑ i, z i ^ 2) = 1 := by
      rw [sum_sq_transpose_mulVec_invSqrt_eq_one hA hx₀ hU, Real.sqrt_one]
    have hY : √(∑ i, β i ^ 2) = √(A.trace) := by rw [sum_sq_sqrt_diag_transpose_mul hA hU]
    have hsum_eq : ∑ i, z i * β i = √(∑ i, z i ^ 2) * √(∑ i, β i ^ 2) := by
      rw [hL_eq, maxTotalEdgeLength_def] at heq
      rw [hX, hY, one_mul]
      exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0) heq
    have hprop := (sum_mul_eq_sqrt_mul_sqrt_iff z β (by rw [hX]; exact zero_lt_one)
      (by rw [hY]; exact Real.sqrt_pos.mpr htr_pos)).mp hsum_eq
    refine ⟨U, hU, hlam, hz, fun i ↦ ?_, hset⟩
    have hi := hprop i
    rw [hX, hY, one_mul] at hi
    calc
      (Uᵀ * A * U) i i = β i ^ 2 := (Real.sq_sqrt (diag_transpose_mul_pos hA hU i).le).symm
      _ = (√(A.trace) * z i) ^ 2 := by rw [← hi]
      _ = A.trace * (Uᵀ *ᵥ y₀.ofLp) i ^ 2 := by rw [mul_pow, Real.sq_sqrt htr_pos.le]
  · rintro ⟨U, hU, hlam, hz, hdiag_cond, hset⟩
    rw [CentredParallelepiped.totalEdgeLength_eq_of_toSet_eq hset,
      totalEdgeLength_map_ofOrthotope hn hA U hU _ hlam, maxTotalEdgeLength_def]
    have hz_sq : ∑ i, (Uᵀ *ᵥ y₀.ofLp) i ^ 2 = 1 :=
      sum_sq_transpose_mulVec_invSqrt_eq_one hA hx₀ hU
    have hterm : ∀ i, √((Uᵀ * A * U) i i) = √(A.trace) * (Uᵀ *ᵥ y₀.ofLp) i := fun i ↦ by
      rw [hdiag_cond i, Real.sqrt_mul htr_pos.le, Real.sqrt_sq (hz i).le]
    calc
      2 ^ (n - 1) * ∑ i, 2 * (Uᵀ *ᵥ y₀.ofLp) i * √((Uᵀ * A * U) i i)
          = 2 ^ (n - 1) * ∑ i, 2 * √(A.trace) * (Uᵀ *ᵥ y₀.ofLp) i ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]; ring
      _ = 2 ^ (n - 1) * 2 * √(A.trace) * ∑ i, (Uᵀ *ᵥ y₀.ofLp) i ^ 2 := by
            rw [← Finset.mul_sum]; ring
      _ = 2 ^ n * √(A.trace) := by rw [hpow, hz_sq, mul_one]

/-- For $n \ge 1$, positive-definite $A$, and $x_0 \in \mathrm{ellipsoid}(A)$, there exists an
inscribed centred parallelepiped having $x_0$ as a vertex and attaining `maxTotalEdgeLength A` if
and only if there exists $U \in O(n)$ satisfying
$(U^{\top} A U)_{ii} = \mathrm{tr}(A)\, (U^{\top} (A^{1/2})^{-1} x_0)_i^2$ for all $i$. -/
theorem exists_inscribed_hasVertex_totalEdgeLength_eq_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A) :
    (∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧ P.HasVertex x₀ ∧ P.totalEdgeLength = maxTotalEdgeLength A) ↔
      ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        ∀ i, (Uᵀ * A * U) i i =
          A.trace * (Uᵀ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) i ^ 2 := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  constructor
  · rintro ⟨P, hP, hvx, hL⟩
    obtain ⟨U, hU, _, _, hdiag, _⟩ :=
      (totalEdgeLength_eq_of_hasVertex_iff hn hA hx₀ hP hvx).mp hL
    exact ⟨U, hU, hdiag⟩
  · rintro ⟨U, hU, hdiag⟩
    have hzne : ∀ i, (Uᵀ *ᵥ y₀.ofLp) i ≠ 0 := by
      intro i hzero
      have hpos := diag_transpose_mul_pos hA hU i
      rw [hdiag i, hzero, zero_pow two_ne_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    let ε : Fin n → Bool := fun i ↦ decide (0 < (Uᵀ *ᵥ y₀.ofLp) i)
    let U' := flipCols U ε
    have hU' : U' ∈ Matrix.orthogonalGroup (Fin n) ℝ := flipCols_mem_orthogonalGroup hU ε
    have hz'_eq : ∀ i, (U'ᵀ *ᵥ y₀.ofLp) i = |(Uᵀ *ᵥ y₀.ofLp) i| := by
      intro i
      rw [← inner_orthCol_eq_transpose_mulVec, orthCol_flipCols, real_inner_smul_left,
        inner_orthCol_eq_transpose_mulVec]
      by_cases hpos : 0 < (Uᵀ *ᵥ y₀.ofLp) i
      · simp [ε, hpos, abs_of_pos hpos]
      · have hneg : (Uᵀ *ᵥ y₀.ofLp) i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hzne i)
        simp [ε, hpos, abs_of_neg hneg]
    have hz' : ∀ i, 0 < (U'ᵀ *ᵥ y₀.ofLp) i := fun i ↦ by
      rw [hz'_eq i]
      exact abs_pos.mpr (hzne i)
    let lam : Fin n → ℝ := fun i ↦ 2 * (U'ᵀ *ᵥ y₀.ofLp) i
    have hlam : ∀ i, 0 < lam i := fun i ↦ mul_pos zero_lt_two (hz' i)
    have hdiag' : ∀ i, (U'ᵀ * A * U') i i = A.trace * (U'ᵀ *ᵥ y₀.ofLp) i ^ 2 := fun i ↦ by
      have hf := congrFun (flipCols_transpose_mul_diag U A ε) i
      change (U'ᵀ * A * U') i i = (Uᵀ * A * U) i i at hf
      rw [hf, hdiag i, hz'_eq i, sq_abs]
    have hsum4 : ∑ i, lam i ^ 2 = 4 := by
      rw [show (∑ i, lam i ^ 2) = 4 * ∑ i, (U'ᵀ *ᵥ y₀.ofLp) i ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [lam]; ring]
      rw [sum_sq_transpose_mulVec_invSqrt_eq_one hA hx₀ hU', mul_one]
    let T := ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
    let P := (CentredParallelepiped.ofOrthotope U' hU' lam hlam).mapLinearEquiv T
    have hP : P.IsInscribed (ellipsoid A) :=
      (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
        ⟨U', hU', lam, hlam, hsum4, rfl⟩
    have hvx : P.HasVertex x₀ := by
      rw [CentredParallelepiped.hasVertex_mapLinearEquiv_iff, cfcSqrt_linearEquiv_symm_apply hA x₀,
        CentredParallelepiped.hasVertex_ofOrthotope_iff]
      refine ⟨fun _ ↦ true, fun i ↦ ?_⟩
      rw [show orthCol (flipCols U' (fun _ ↦ true)) i = orthCol U' i by simp,
        inner_orthCol_eq_transpose_mulVec]
    exact ⟨P, hP, hvx, (totalEdgeLength_eq_of_hasVertex_iff hn hA hx₀ hP hvx).mpr
      ⟨U', hU', hlam, hz', hdiag', rfl⟩⟩

/-- For matrices $A, U \in \mathbb{R}^{n \times n}$ and $y_0 \in \mathbb{R}^n$, vanishing of the
diagonal of $U^{\top}(A - \mathrm{tr}(A)\, y_0 y_0^{\top})U$ is equivalent to
$(U^{\top} A U)_{ii} = \mathrm{tr}(A)\, (U^{\top} y_0)_i^2$ for all $i$. -/
theorem diag_sub_trace_mul_vecMulVec_eq_zero_iff {n : ℕ}
    (A U : Matrix (Fin n) (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ i, (Uᵀ * (A - A.trace • Matrix.vecMulVec y₀.ofLp y₀.ofLp) * U) i i = 0) ↔
      ∀ i, (Uᵀ * A * U) i i = A.trace * (Uᵀ *ᵥ y₀.ofLp) i ^ 2 := by
  have hdiag : ∀ i,
      (Uᵀ * (A - A.trace • Matrix.vecMulVec y₀.ofLp y₀.ofLp) * U) i i =
        (Uᵀ * A * U) i i - A.trace * (Uᵀ *ᵥ y₀.ofLp) i ^ 2 := by
    intro i
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, sub_right_inj]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
      dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hdiag, sub_eq_zero]

end VertexConstrained

/-! ### Orthogonal Eigenbasis with Prescribed Final Eigenvector Column -/

section Eigenbasis

/-- For any $(m + 1) \times (m + 1)$ real symmetric matrix $M$ and unit eigenvector $y_0$ of $M$,
there exists an orthogonal matrix $Q \in O(m + 1)$ whose final column `orthCol Q (Fin.last m)`
equals $y_0$ and which diagonalizes $M$ as $Q^{\top} M Q = \mathrm{diag}(\mu)$. -/
theorem exists_mem_orthogonalGroup_diagonal_and_lastCol_eq {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : M.IsHermitian)
    {y₀ : EuclideanSpace ℝ (Fin (m + 1))} (hy₀ : ‖y₀‖ = 1)
    (heig : ∃ μ : ℝ, M *ᵥ y₀.ofLp = μ • y₀.ofLp) :
    ∃ (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (μ : Fin (m + 1) → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ ∧
        orthCol Q (Fin.last m) = y₀ ∧
        Qᵀ * M * Q = Matrix.diagonal μ := by
  obtain ⟨μ₀, hμ₀⟩ := heig
  let T := M.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hTy₀ : T y₀ = μ₀ • y₀ := by ext k; exact congrFun hμ₀ k
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := ℝ ∙ y₀
  have hinv : ∀ v ∈ Kᗮ, T v ∈ Kᗮ := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hT v y₀, hTy₀, real_inner_smul_right, hv, mul_zero]
  have hT_perp : (T.restrict hinv).IsSymmetric := hT.restrict_invariant hinv
  have hy₀_ne : y₀ ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hy₀; exact zero_ne_one hy₀
  have hfin_sum := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin, finrank_span_singleton hy₀_ne] at hfin_sum
  have hfin_perp : Module.finrank ℝ ↥Kᗮ = m := by omega
  let b := hT_perp.eigenvectorBasis hfin_perp
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.snoc (fun i ↦ (b i : EuclideanSpace ℝ (Fin (m + 1)))) y₀
  let μ : Fin (m + 1) → ℝ := Fin.snoc (hT_perp.eigenvalues hfin_perp) μ₀
  have hv_eig : ∀ j : Fin (m + 1), T (v j) = μ j • v j := fun j ↦
    Fin.lastCases (by simp [v, μ, hTy₀]) (fun i ↦ by
      simp only [v, μ, Fin.snoc_castSucc]
      exact congrArg Subtype.val (hT_perp.apply_eigenvectorBasis hfin_perp i)) j
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦
    Fin.lastCases
      (Fin.lastCases (by simp [v, hy₀]) (fun j' ↦ by
        simp only [v, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j').2) j)
      (fun i' ↦ Fin.lastCases (by
        simp only [v, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last i', ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i').2) (fun j' ↦ by
        simp only [v, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact orthonormal_iff_ite.mp b.orthonormal i' j') j) i
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r c ↦ v c r
  have hQ_col : ∀ c, orthCol Q c = v c := fun c ↦ by ext r; rfl
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    rw [← inner_orthCol_eq, hQ_col i, hQ_col j, orthonormal_iff_ite.mp hv_orth i j,
      Matrix.one_apply]
  have hQ_diag : Qᵀ * M * Q = Matrix.diagonal μ := by
    ext i j
    have hMQ : ∀ r, (M * Q) r j = μ j * v j r := fun r ↦ by
      simpa [T, Q, Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct] using congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ w r) (hv_eig j)
    calc
      (Qᵀ * M * Q) i j = ∑ r, v i r * (μ j * v j r) := by
        rw [Matrix.mul_assoc]; simp [Q, Matrix.mul_apply, hMQ]
      _ = μ j * ⟪v i, v j⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = Matrix.diagonal μ i j := by
        rw [orthonormal_iff_ite.mp hv_orth i j]
        by_cases hij : i = j <;> simp [hij]
  exact ⟨Q, μ, hQ_orth, hQ_col (Fin.last m) |>.trans (Fin.snoc_last _ _), hQ_diag⟩

end Eigenbasis

/-! ### Attainment of Vertex-Constrained Total Edge Length -/

section Attainment

/-- For all $n \ge 1$, positive-definite $A$, and every boundary point
$x_0 \in \mathrm{ellipsoid}(A)$, there exists an inscribed centred parallelepiped having $x_0$ as
a vertex and attaining `maxTotalEdgeLength A`. -/
theorem exists_inscribed_hasVertex_totalEdgeLength_eq {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalEdgeLength = maxTotalEdgeLength A := by
  let y₀ : EuclideanSpace ℝ (Fin n) := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  let H : Matrix (Fin n) (Fin n) ℝ := A - A.trace • Matrix.vecMulVec y₀.ofLp y₀.ofLp
  have hH_symm : H.IsHermitian := by
    ext i j
    simp only [H, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, star_trivial]
    have hAji : A j i = A i j := by
      have h := congrFun (congrFun hA.isHermitian.eq i) j
      simpa [Matrix.conjTranspose_apply, star_trivial] using h
    rw [hAji]
    ring
  have hy₀_sq : ∑ i, y₀.ofLp i ^ 2 = 1 := by
    have h1 := sum_sq_transpose_mulVec_invSqrt_eq_one hA hx₀
      (one_mem (Matrix.orthogonalGroup (Fin n) ℝ))
    simpa only [Matrix.transpose_one, Matrix.one_mulVec] using h1
  have hH_trace : H.trace = 0 := by
    dsimp only [H]
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have htr_vec : (Matrix.vecMulVec y₀.ofLp y₀.ofLp).trace = 1 := by
      change ∑ i, Matrix.vecMulVec y₀.ofLp y₀.ofLp i i = 1
      calc
        ∑ i, Matrix.vecMulVec y₀.ofLp y₀.ofLp i i = ∑ i, y₀.ofLp i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vecMulVec_apply, sq]
        _ = 1 := hy₀_sq
    rw [htr_vec, mul_one, sub_self]
  obtain ⟨U, hU, hdiag⟩ := exists_mem_orthogonalGroup_diag_eq_zero hH_symm hH_trace
  rw [exists_inscribed_hasVertex_totalEdgeLength_eq_iff hn hA hx₀]
  exact ⟨U, hU, (diag_sub_trace_mul_vecMulVec_eq_zero_iff A U y₀).mp hdiag⟩

/-- In dimension $2$, for every positive-definite $A$ and every boundary point
$x_0 \in \mathrm{ellipsoid}(A)$, there exists an inscribed centred parallelogram having $x_0$ as a
vertex and attaining `maxTotalEdgeLength A`. -/
theorem exists_inscribed_hasVertex_totalEdgeLength_eq_fin_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ ellipsoid A) :
    ∃ P : CentredParallelepiped 2,
      P.IsInscribed (ellipsoid A) ∧ P.HasVertex x₀ ∧ P.totalEdgeLength = maxTotalEdgeLength A := by
  rw [exists_inscribed_hasVertex_totalEdgeLength_eq_iff (by omega) hA hx₀]
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ)
  have hR_orth : ∀ θ : ℝ, R θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := fun θ ↦ by
    rw [Matrix.mem_orthogonalGroup_iff']
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · simp only [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_eq]
      linear_combination Real.cos_sq_add_sin_sq θ
    · simp only [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_ne zero_ne_one]
      ring
    · simp only [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_ne one_ne_zero]
      ring
    · simp only [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_eq]
      linear_combination Real.cos_sq_add_sin_sq θ
  let f : ℝ → ℝ := fun θ ↦ ((R θ)ᵀ * A * R θ) 0 0 - A.trace * ((R θ)ᵀ *ᵥ y₀.ofLp) 0 ^ 2
  have hf_eq : ∀ θ : ℝ, f θ =
      (Real.cos θ * A 0 0 + Real.sin θ * A 1 0) * Real.cos θ +
      (Real.cos θ * A 0 1 + Real.sin θ * A 1 1) * Real.sin θ -
      A.trace * (Real.cos θ * y₀ 0 + Real.sin θ * y₀ 1) ^ 2 := fun θ ↦ by
    simp only [f, R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hf_cont : Continuous f := by rw [funext hf_eq]; fun_prop
  have hy₀_sq : y₀.ofLp 0 ^ 2 + y₀.ofLp 1 ^ 2 = 1 := by
    have h1 := sum_sq_transpose_mulVec_invSqrt_eq_one hA hx₀
      (one_mem (Matrix.orthogonalGroup (Fin 2) ℝ))
    rw [Fin.sum_univ_two] at h1
    simpa only [Matrix.transpose_one, Matrix.one_mulVec] using h1
  have hf_sum : f 0 + f (Real.pi / 2) = 0 := by
    rw [hf_eq 0, hf_eq (Real.pi / 2), Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Matrix.trace_fin_two]
    linear_combination -(A 0 0 + A 1 1) * hy₀_sq
  have hpi_nonneg : 0 ≤ Real.pi / 2 := by positivity
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Set.Icc 0 (Real.pi / 2), f θ = 0 := by
    rcases le_total (f 0) 0 with hf0 | hf0
    · exact intermediate_value_Icc hpi_nonneg hf_cont.continuousOn ⟨hf0, by linarith⟩
    · exact intermediate_value_Icc' hpi_nonneg hf_cont.continuousOn ⟨by linarith, hf0⟩
  have h0 : ((R θ)ᵀ * A * R θ) 0 0 = A.trace * ((R θ)ᵀ *ᵥ y₀.ofLp) 0 ^ 2 :=
    sub_eq_zero.mp hθ
  have htr_R := sum_diag_transpose_mul_eq_trace (hR_orth θ) A
  rw [Fin.sum_univ_two] at htr_R
  have hz_R := sum_sq_transpose_mulVec_invSqrt_eq_one hA hx₀ (hR_orth θ)
  rw [Fin.sum_univ_two] at hz_R
  refine ⟨R θ, hR_orth θ, Fin.forall_fin_two.mpr ⟨h0, ?_⟩⟩
  linear_combination htr_R - h0 - A.trace * hz_R

private def rotFirstLast (k : ℕ) (c s : ℝ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
  let idxL : Fin (k + 3) := Fin.last (k + 2)
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then s else if i = idxL then c else 0)
    else if j = idxL then (if i = 0 then -c else if i = idxL then s else 0)
    else (if i = j then 1 else 0)

private lemma rotFirstLast_mid_apply {k : ℕ} (c s : ℝ) (r : Fin (k + 1)) (q : Fin (k + 3)) :
    rotFirstLast k c s r.castSucc.succ q = if r.castSucc.succ = q then 1 else 0 := by
  have hne0 : r.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
  have hneL : r.castSucc.succ ≠ Fin.last (k + 2) :=
    Fin.succ_inj.not.mpr (Fin.castSucc_ne_last r)
  by_cases hq0 : q = 0
  · subst hq0; simp [rotFirstLast, hne0, hneL]
  · by_cases hqL : q = Fin.last (k + 2)
    · subst hqL; simp [rotFirstLast, hq0, hneL]
    · simp [rotFirstLast, hq0, hqL]

private lemma rotFirstLast_mem_orthogonalGroup {k : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rotFirstLast k c s ∈ Matrix.orthogonalGroup (Fin (k + 3)) ℝ := by
  let idxL : Fin (k + 3) := Fin.last (k + 2)
  let R := rotFirstLast k c s
  have h0L : (0 : Fin (k + 3)) ≠ idxL := by simp [idxL, Fin.ext_iff]
  have hmid_ne0 : ∀ r : Fin (k + 1), r.castSucc.succ ≠ 0 := fun r ↦ Fin.succ_ne_zero _
  have hmid_neL : ∀ r : Fin (k + 1), r.castSucc.succ ≠ idxL := fun r ↦
    Fin.succ_inj.not.mpr (Fin.castSucc_ne_last r)
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]
  change R 0 i * R 0 j + ((∑ x : Fin (k + 1), R x.castSucc.succ i * R x.castSucc.succ j) +
    R idxL i * R idxL j) = (1 : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) i j
  simp_rw [show ∀ (r : Fin (k + 1)) (q : Fin (k + 3)),
    R r.castSucc.succ q = if r.castSucc.succ = q then 1 else 0 from rotFirstLast_mid_apply c s]
  by_cases hi0 : i = 0
  · subst hi0
    rw [Finset.sum_eq_zero (fun x _ ↦ by simp [hmid_ne0 x]), zero_add]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [R, rotFirstLast, idxL, Matrix.of_apply, ↓reduceIte, h0L.symm, Matrix.one_apply_eq]
      linear_combination hcs
    · by_cases hjL : j = idxL
      · subst hjL
        simp only [R, rotFirstLast, idxL, Matrix.of_apply, ↓reduceIte, h0L.symm,
          Matrix.one_apply_ne h0L]
        ring
      · simp [R, rotFirstLast, idxL, hj0, hjL, Ne.symm hj0, Ne.symm hjL,
          Matrix.one_apply_ne (Ne.symm hj0)]
  · by_cases hiL : i = idxL
    · subst hiL
      rw [Finset.sum_eq_zero (fun x _ ↦ by simp [hmid_neL x]), zero_add]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [R, rotFirstLast, idxL, Matrix.of_apply, ↓reduceIte, h0L.symm,
          Matrix.one_apply_ne h0L.symm]
        ring
      · by_cases hjL : j = idxL
        · subst hjL
          simp only [R, rotFirstLast, idxL, Matrix.of_apply, ↓reduceIte, h0L.symm,
            Matrix.one_apply_eq]
          linear_combination hcs
        · simp [R, rotFirstLast, idxL, hj0, hjL, Ne.symm hj0, Ne.symm hjL,
            Matrix.one_apply_ne (Ne.symm hjL)]
    · have hR0i : R 0 i = 0 := by simp [R, rotFirstLast, idxL, hi0, hiL, Ne.symm hi0]
      have hRLi : R idxL i = 0 := by simp [R, rotFirstLast, idxL, hi0, hiL, Ne.symm hiL]
      rw [hR0i, hRLi, zero_mul, zero_mul, zero_add, add_zero]
      obtain ⟨p, hp⟩ := Fin.eq_succ_of_ne_zero hi0
      have hp_ne : p ≠ Fin.last (k + 1) := fun h ↦ hiL (hp.trans (congrArg Fin.succ h))
      obtain ⟨r, hr⟩ := Fin.eq_castSucc_of_ne_last hp_ne
      subst hr; subst hp
      rw [Finset.sum_eq_single r]
      · by_cases hij : r.castSucc.succ = j
        · subst hij; simp
        · simp [hij, Matrix.one_apply_ne hij]
      · intro x _ hxr
        simp [Fin.succ_inj.not.mpr (Fin.castSucc_inj.not.mpr hxr)]
      · simp

/-- Inductive diagonal construction: for any $k$ and strictly positive diagonal entries
$d : \mathrm{Fin}(k + 2) \to \mathbb{R}$, there exists $V \in O(k + 2)$ satisfying
$\sum_r d_r V_{r, i}^2 = (\sum_r d_r) V_{\mathrm{last}, i}^2$ for every column $i$. -/
private lemma exists_mem_orthogonalGroup_sum_mul_sq_eq_sum_mul_last_sq :
    ∀ (k : ℕ) (d : Fin (k + 2) → ℝ), (∀ r, 0 < d r) →
      ∃ V ∈ Matrix.orthogonalGroup (Fin (k + 2)) ℝ,
        ∀ i : Fin (k + 2), ∑ r, d r * V r i ^ 2 = (∑ r, d r) * V (Fin.last (k + 1)) i ^ 2
  | 0, d, _ => by
    let invs2 : ℝ := 1 / √2
    have hsq : invs2 ^ 2 = 1 / 2 := by
      dsimp only [invs2]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then -invs2 else invs2
    have hV : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [V] <;> linear_combination 2 * hsq
    refine ⟨V, hV, fun i ↦ ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> simp [V, Fin.last] <;> ring
  | k + 1, d, hd => by
    let d' : Fin (k + 2) → ℝ := fun p ↦ d p.succ
    obtain ⟨V, hV, hV_eq⟩ :=
      exists_mem_orthogonalGroup_sum_mul_sq_eq_sum_mul_last_sq k d' (fun p ↦ hd p.succ)
    let a : ℝ := d 0
    let b : ℝ := d (Fin.last (k + 2))
    let S' : ℝ := ∑ r : Fin (k + 1), d r.castSucc.succ
    have ha : 0 < a := hd 0
    have hS' : 0 < S' := Finset.sum_pos (fun r _ ↦ hd r.castSucc.succ) ⟨0, Finset.mem_univ 0⟩
    have hden : 0 < S' + 2 * a := by positivity
    let c : ℝ := √(a / (S' + 2 * a))
    let s : ℝ := √((S' + a) / (S' + 2 * a))
    have hc_sq : c ^ 2 = a / (S' + 2 * a) := Real.sq_sqrt (by positivity)
    have hs_sq : s ^ 2 = (S' + a) / (S' + 2 * a) := Real.sq_sqrt (by positivity)
    have hcs_one : c ^ 2 + s ^ 2 = 1 := by
      rw [hc_sq, hs_sq, ← add_div, show a + (S' + a) = S' + 2 * a by ring, div_self hden.ne']
    have has_eq : a * s ^ 2 = (S' + a) * c ^ 2 := by rw [hc_sq, hs_sq]; field_simp [hden.ne']
    have hac_eq : a * c ^ 2 + S' = (S' + a) * s ^ 2 := by
      rw [hc_sq, hs_sq]; field_simp [hden.ne']; ring
    let idxL : Fin (k + 3) := Fin.last (k + 2)
    have h0L : (0 : Fin (k + 3)) ≠ idxL := by simp [idxL, Fin.ext_iff]
    have hmid_ne0 : ∀ r : Fin (k + 1), r.castSucc.succ ≠ 0 := fun r ↦ Fin.succ_ne_zero _
    have hmid_neL : ∀ r : Fin (k + 1), r.castSucc.succ ≠ idxL := fun r ↦
      Fin.succ_inj.not.mpr (Fin.castSucc_ne_last r)
    let R := rotFirstLast k c s
    have hR : R ∈ Matrix.orthogonalGroup (Fin (k + 3)) ℝ :=
      rotFirstLast_mem_orthogonalGroup hcs_one
    let W : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun p ↦ Fin.cases 0 (fun q ↦ V p q) j) i
    have hW : W ∈ Matrix.orthogonalGroup (Fin (k + 3)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [W]
      · simp [W, (Fin.succ_ne_zero j').symm]
      · simp [W]
      · simp only [W, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          zero_mul, zero_add]
        have hVV := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hV) i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply] using hVV
    let U' : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := R * W
    have hU' : U' ∈ Matrix.orthogonalGroup (Fin (k + 3)) ℝ := mul_mem hR hW
    have hd_sum : ∑ r : Fin (k + 3), d r = a + S' + b := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]; dsimp only [a, S', b]; rw [Fin.succ_last]; ring
    have hd'_sum : ∑ p : Fin (k + 2), d' p = S' + b := Fin.sum_univ_castSucc d'
    refine ⟨U', hU', fun col ↦ Fin.cases ?_ (fun j ↦ ?_) col⟩
    · have hU'_col0 : ∀ x : Fin (k + 3), U' x 0 = R x 0 := fun x ↦ by
        simp [U', W, Matrix.mul_apply, Fin.sum_univ_succ]
      have hU'0 : U' 0 0 = s := by simp [hU'_col0, R, rotFirstLast]
      have hU'L : U' idxL 0 = c := by simp [hU'_col0, R, rotFirstLast, idxL, h0L.symm]
      have hU'mid : ∀ r : Fin (k + 1), U' r.castSucc.succ 0 = 0 := fun r ↦ by
        rw [hU'_col0]; simp [R, rotFirstLast_mid_apply, hmid_ne0 r]
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hd_sum]
      simp only [hU'0, hU'mid, Fin.succ_last, show Fin.last (k + 2) = idxL from rfl, hU'L,
        zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero]
      change a * s ^ 2 + (0 + b * c ^ 2) = (a + S' + b) * c ^ 2
      linear_combination has_eq
    · have hU'_colj : ∀ x : Fin (k + 3), U' x j.succ = ∑ p : Fin (k + 2), R x p.succ * V p j := by
        intro x; simp [U', W, Matrix.mul_apply, Fin.sum_univ_succ]
      let z : ℝ := V (Fin.last (k + 1)) j
      have hU'0 : U' 0 j.succ = -c * z := by
        rw [hU'_colj, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun r _ ↦ by
          simp [R, rotFirstLast, idxL, hmid_ne0 r, hmid_neL r, (hmid_ne0 r).symm]), zero_add,
          Fin.succ_last]
        simp [R, rotFirstLast, z]
      have hU'L : U' idxL j.succ = s * z := by
        rw [hU'_colj, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun r _ ↦ by
          simp [R, rotFirstLast, idxL, hmid_ne0 r, hmid_neL r, (hmid_neL r).symm]), zero_add,
          Fin.succ_last]
        simp [R, rotFirstLast, idxL, h0L.symm, z]
      have hU'mid : ∀ r : Fin (k + 1), U' r.castSucc.succ j.succ = V r.castSucc j := fun r ↦ by
        rw [hU'_colj]
        simp_rw [show ∀ q, R r.castSucc.succ q = if r.castSucc.succ = q then 1 else 0 from
          rotFirstLast_mid_apply c s r]
        rw [Finset.sum_eq_single r.castSucc]
        · simp
        · intro p _ hp; simp [Fin.succ_inj.not.mpr hp.symm]
        · simp
      have hIH_mid : ∑ r : Fin (k + 1), d r.castSucc.succ * V r.castSucc j ^ 2 = S' * z ^ 2 := by
        have hIH := hV_eq j
        rw [Fin.sum_univ_castSucc, hd'_sum] at hIH
        change (∑ r : Fin (k + 1), d r.castSucc.succ * V r.castSucc j ^ 2) + b * z ^ 2 =
          (S' + b) * z ^ 2 at hIH
        linarith
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hd_sum]
      simp only [hU'0, hU'mid, Fin.succ_last, show Fin.last (k + 2) = idxL from rfl, hU'L]
      change a * (-c * z) ^ 2 +
        ((∑ r : Fin (k + 1), d r.castSucc.succ * V r.castSucc j ^ 2) + b * (s * z) ^ 2) =
        (a + S' + b) * (s * z) ^ 2
      rw [hIH_mid]
      linear_combination z ^ 2 * hac_eq

/-- For all $n \ge 2$, positive-definite $A$, and $x_0 \in \mathrm{ellipsoid}(A)$ such that
$y_0 = (A^{1/2})^{-1} x_0$ is an eigenvector of $A$, there exists an inscribed centred
parallelepiped having $x_0$ as a vertex and attaining `maxTotalEdgeLength A`. -/
theorem exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector_ge_two {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    (heig : ∃ μ : ℝ, A *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp =
      μ • ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧ P.HasVertex x₀ ∧ P.totalEdgeLength = maxTotalEdgeLength A := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [exists_inscribed_hasVertex_totalEdgeLength_eq_iff (by omega) hA hx₀]
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  have hy₀ : ‖y₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((mem_ellipsoid_iff_inv_sqrt_mem_sphere hA x₀).mp hx₀)
  obtain ⟨Q, d, hQ, hQ_last, hQ_diag⟩ :=
    exists_mem_orthogonalGroup_diagonal_and_lastCol_eq (m := k + 1) hA.isHermitian hy₀ heig
  have hd_pos : ∀ r : Fin (k + 2), 0 < d r := fun r ↦ by
    have hpos := diag_transpose_mul_pos hA hQ r
    rwa [hQ_diag, Matrix.diagonal_apply_eq] at hpos
  obtain ⟨V, hV, hV_eq⟩ := exists_mem_orthogonalGroup_sum_mul_sq_eq_sum_mul_last_sq k d hd_pos
  let U := Q * V
  have hU : U ∈ Matrix.orthogonalGroup (Fin (k + 2)) ℝ := mul_mem hQ hV
  have htr_eq : ∑ r, d r = A.trace := by
    calc
      ∑ r, d r = ∑ r, (Qᵀ * A * Q) r r :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hQ_diag, Matrix.diagonal_apply_eq]
      _ = A.trace := sum_diag_transpose_mul_eq_trace hQ A
  have hQy₀ : Qᵀ *ᵥ y₀.ofLp = fun r ↦ if r = Fin.last (k + 1) then 1 else 0 := funext fun r ↦ by
    rw [← inner_orthCol_eq_transpose_mulVec, ← hQ_last, inner_orthCol_eq,
      (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hQ, Matrix.one_apply]
  refine ⟨U, hU, fun i ↦ ?_⟩
  have hUz : (Uᵀ *ᵥ y₀.ofLp) i = V (Fin.last (k + 1)) i := by
    rw [show Uᵀ = Vᵀ * Qᵀ from Matrix.transpose_mul Q V, ← Matrix.mulVec_mulVec, hQy₀]
    simp [Matrix.mulVec, dotProduct]
  have hUdiag : (Uᵀ * A * U) i i = ∑ r, d r * V r i ^ 2 := by
    have hconj : Uᵀ * A * U = Vᵀ * Matrix.diagonal d * V := by
      simp only [U, Matrix.transpose_mul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Vᵀ Qᵀ A, Matrix.mul_assoc Vᵀ (Qᵀ * A) Q, hQ_diag]
    rw [hconj]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hUdiag, hV_eq i, htr_eq, hUz]

/-- For all $n \ge 3$, positive-definite $A$, and $x_0 \in \mathrm{ellipsoid}(A)$ such that
$y_0 = (A^{1/2})^{-1} x_0$ is an eigenvector of $A$, there exists an inscribed centred
parallelepiped having $x_0$ as a vertex and attaining `maxTotalEdgeLength A`. -/
theorem exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    (heig : ∃ μ : ℝ, A *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp =
      μ • ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧ P.HasVertex x₀ ∧ P.totalEdgeLength = maxTotalEdgeLength A :=
  exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector_ge_two (Nat.le_of_succ_le hn)
    hA hx₀ heig

/-- For all $n \ge 2$, $c > 0$, and $x_0 \in \mathrm{ellipsoid}(c I_n)$, there exists an inscribed
centred parallelepiped having $x_0$ as a vertex and attaining `maxTotalEdgeLength (c • 1)`. -/
theorem exists_inscribed_hasVertex_totalEdgeLength_eq_of_scalar {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ ellipsoid (c • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid (c • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
        P.HasVertex x₀ ∧
        P.totalEdgeLength = maxTotalEdgeLength (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  let A : Matrix (Fin n) (Fin n) ℝ := c • 1
  have hsymm : A.IsHermitian := by ext i j; simp [A, Matrix.one_apply, eq_comm]
  have hA : A.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsum_pos : 0 < ∑ j, x j ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hdot : star x ⬝ᵥ (A *ᵥ x) = c * ∑ j, x j ^ 2 := by
      simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hdot ▸ mul_pos hc hsum_pos
  exact exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector_ge_two hn hA hx₀
    ⟨c, by rw [Matrix.smul_mulVec, Matrix.one_mulVec]⟩

end Attainment

end Papers.arxiv_2510_16488
