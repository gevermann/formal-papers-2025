module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, Fabian Michel, Markus
   Siegle, "The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains",
   arXiv:2508.02078 (v1), https://arxiv.org/abs/2508.02078v1 (DOI: 10.1007/978-3-032-23901-3_7).
   Original paper copyright (c) 2025 Patrick Sonnentag, Fabian Michel, Markus Siegle, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2508_02078.Defs

/-!
# Preliminaries on Discrete-Time Markov Chains and State-Space Aggregations

Vector and matrix norm identities, standard basis vector bridges, discrete-time Markov chain
(DTMC) transient distribution recurrences and $\ell_1$ contraction properties, dynamic and
initial exactness, row-space dimension bounds, and telescoping transient error bounds for
Sonnentag, Michel, and Siegle, *The Arnoldi Aggregation for Approximate Transient Distributions of
Markov Chains* (`arXiv:2508.02078v1`). All declarations live in `Papers.arxiv_2508_02078`.

## Main declarations

- **Norms & standard basis vectors**: `norm_toLp_one_eq_sum_abs`,
  `norm_toLp_one_eq_dotProduct_one`, `norm_toLp_two_sq_eq_dotProduct`,
  `norm_toLp_two_eq_sqrt_dotProduct`, `linfty_opNorm_eq_sup'_sum_abs`,
  `linfty_opNorm_eq_sup'_map_abs_mulVec_one`,
  `norm_toLp_one_vecMul_le_dotProduct_map_abs_mulVec_one`, `lastBasisVec_eq_single`,
  `lastBasisVec_succ_eq_single_last`, `dotProduct_lastBasisVec`, `lastBasisVec_dotProduct`,
  `initCoordVec_eq_single`, `initCoordVec_succ_eq_single_zero`, `initCoordVec_vecMul`.
- **DTMC transient distributions & $\ell_1$ contraction**: `transientDist_zero`,
  `transientDist_one`, `transientDist_succ`, `transientDist_add`,
  `isProbWeight_iff_mem_range_stdSimplex`, `pos_of_isProbWeight`, `ne_zero_of_isProbWeight`,
  `l2Norm_pos_of_isProbWeight`, `l1Norm_eq_one_of_isProbWeight`,
  `isProbWeight_vecMul_of_mem_rowStochastic`, `isProbWeight_transientDist`,
  `norm_toLp_one_vecMul_le_of_mem_rowStochastic`,
  `norm_toLp_one_vecMul_pow_le_of_mem_rowStochastic`.
- **Aggregations, exactness, row-space bounds & telescoping error**:
  `MarkovAggregation.aggTransientVec_zero`, `MarkovAggregation.aggTransientVec_one`,
  `MarkovAggregation.aggTransientVec_succ`, `MarkovAggregation.aggTransientVec_add`,
  `MarkovAggregation.approxTransientDist_zero`, `MarkovAggregation.IsExact.isDynamicExact`,
  `MarkovAggregation.IsExact.eq_approxTransientDist_zero`,
  `MarkovAggregation.transientErrorVec_zero`, `MarkovAggregation.transientError_nonneg`,
  `MarkovAggregation.transientError_eq_dotProduct_one`,
  `MarkovAggregation.transientError_eq_sum_abs`,
  `MarkovAggregation.transientError_eq_zero_iff`,
  `MarkovAggregation.isInitiallyExact_iff_forall_approxTransientDist_eq`,
  `MarkovAggregation.row_mem_disaggRowSpan`,
  `MarkovAggregation.vecMul_disaggMatrix_mem_disaggRowSpan`,
  `MarkovAggregation.approxTransientDist_mem_disaggRowSpan`,
  `MarkovAggregation.finrank_disaggRowSpan_le`, `MarkovAggregation.IsDynamicExact.pow_mul`,
  `MarkovAggregation.IsDynamicExact.approxTransientDist_eq`,
  `MarkovAggregation.IsExact.approxTransientDist_eq_transientDist`,
  `MarkovAggregation.IsExact.transientError_eq_zero`, `MarkovAggregation.IsExact.isInitiallyExact`,
  `MarkovAggregation.IsInitiallyExact.transientDist_mem_disaggRowSpan`,
  `MarkovAggregation.IsExact.transientDist_mem_disaggRowSpan`,
  `MarkovAggregation.transientErrorVec_succ`, `MarkovAggregation.transientErrorVec_eq_add_sum`,
  `MarkovAggregation.transientError_le_add_sum`,
  `MarkovAggregation.transientError_le_sum_of_approxTransientDist_zero_eq`.

## Source correspondence & errata

- `02-preliminaries.tex` (Section 2, lines 3–21) and
  `03-build-aggregations.tex`
  (Section 3, lines 49–51, 69–86, 133–136).
- In `03-build-aggregations.tex`, Equation (3) (line 135) displays
  $\sum_{j = 0}^{k - 1} \langle |\pi_k|, |H_j Q_j - Q_j P| \cdot \mathbf{1}_n \rangle$, reusing the
  aggregation dimension symbol $j$ as the summation variable and writing $\pi_k$ inside the summand
  in place of the step-indexed aggregated vector $\pi_i$ ($0 \le i \le k - 1$) from the cited
  bound of Michel and Siegle (2025, Thm. 4(i)). `MarkovAggregation.transientError_le_add_sum` and
  `MarkovAggregation.transientError_le_sum_of_approxTransientDist_zero_eq` formalize the sound
  step-indexed sum $\sum_{i = 0}^{k - 1} \langle |\pi_i|, |\Pi A - A P| \mathbf{1}_n \rangle$.
-/

public section
noncomputable section
open scoped BigOperators Matrix
open ProbabilityTheory

namespace Papers.arxiv_2508_02078

/-! ### 1. Vector and Matrix Norms & Standard Basis Vectors -/

section Norms

variable {ι m n : Type*}

/-- On a finite index type, the $\ell_1$ norm `‖WithLp.toLp 1 v‖` equals the sum of componentwise
absolute values $\sum_i |v_i|$. -/
theorem norm_toLp_one_eq_sum_abs [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 1 v‖ = ∑ i : ι, |v i| := by
  simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using PiLp.norm_eq_of_L1 (WithLp.toLp 1 v)

/-- On a finite index type, the $\ell_1$ norm `‖WithLp.toLp 1 v‖` equals the dot product
$\langle |v|, \mathbf{1} \rangle = |v| \mathbin{\bullet_v} 1$. -/
theorem norm_toLp_one_eq_dotProduct_one [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 1 v‖ = |v| ⬝ᵥ 1 := by
  rw [norm_toLp_one_eq_sum_abs]
  simp [dotProduct]

/-- On a finite index type, the squared Euclidean norm `‖WithLp.toLp 2 v‖ ^ 2` equals the standard
dot product $v \mathbin{\bullet_v} v = \sum_i v_i^2$. -/
theorem norm_toLp_two_sq_eq_dotProduct [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)]
  simp [dotProduct, sq]

/-- On a finite index type, the Euclidean norm `‖WithLp.toLp 2 v‖` equals
$\sqrt{v \mathbin{\bullet_v} v}$. -/
theorem norm_toLp_two_eq_sqrt_dotProduct [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = √(v ⬝ᵥ v) := by
  rw [← norm_toLp_two_sq_eq_dotProduct, Real.sqrt_sq (norm_nonneg _)]

open scoped Matrix.Norms.Operator in
/-- Under `Matrix.Norms.Operator`, the $\ell_\infty$ operator norm of a matrix over a nonempty
finite row index set equals its maximum absolute row sum $\max_i \sum_j |M_{ij}|$. -/
theorem linfty_opNorm_eq_sup'_sum_abs [Fintype m] [Nonempty m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |M i j|) := by
  rw [Matrix.linfty_opNorm_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |M i j|) :=
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i₀ j)).trans
        (Finset.le_sup' (fun i ↦ ∑ j, |M i j|) (Finset.mem_univ i₀))
    rw [← NNReal.coe_mk _ hnonneg, NNReal.coe_le_coe]
    refine Finset.sup_le fun i hi ↦ ?_
    rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_mk, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using
      Finset.le_sup' (fun i ↦ ∑ j, |M i j|) hi
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ ?_
    have hle : ∑ j, ‖M i j‖₊ ≤ (Finset.univ : Finset m).sup fun i ↦ ∑ j, ‖M i j‖₊ :=
      Finset.le_sup (f := fun i ↦ ∑ j, ‖M i j‖₊) hi
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle

open scoped Matrix.Norms.Operator in
/-- Under `Matrix.Norms.Operator`, the $\ell_\infty$ operator norm of a matrix over a nonempty
finite row index set equals $\max_i ((M.\mathrm{map}\ \mathrm{abs}) \mathbin{*_v} 1)_i$. -/
theorem linfty_opNorm_eq_sup'_map_abs_mulVec_one [Fintype m] [Nonempty m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (M.map abs *ᵥ 1) i) := by
  rw [linfty_opNorm_eq_sup'_sum_abs]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-- For any row vector $u : m \to \mathbb{R}$ and matrix $B : \mathrm{Matrix}\ m\ n\ \mathbb{R}$ on
finite index types, $\|u \mathbin{{}_v*} B\|_1 \le |u| \mathbin{\bullet_v} (|B| \mathbin{*_v} 1)$,
where $|B|$ is represented entrywise by `B.map abs`. -/
theorem norm_toLp_one_vecMul_le_dotProduct_map_abs_mulVec_one [Fintype m] [Fintype n]
    (u : m → ℝ) (B : Matrix m n ℝ) :
    ‖WithLp.toLp 1 (u ᵥ* B)‖ ≤ |u| ⬝ᵥ (B.map abs *ᵥ 1) := by
  rw [norm_toLp_one_eq_sum_abs]
  calc
    ∑ j : n, |(u ᵥ* B) j|
        = ∑ j : n, |∑ i : m, u i * B i j| := by simp [Matrix.vecMul, dotProduct]
    _ ≤ ∑ j : n, ∑ i : m, |u i| * |B i j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun i : m ↦ u i * B i j) Finset.univ
    _ = ∑ i : m, ∑ j : n, |u i| * |B i j| := Finset.sum_comm
    _ = |u| ⬝ᵥ (B.map abs *ᵥ 1) := by
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

end Norms

section BasisVectors

/-- When $1 \le j$, `lastBasisVec j` coincides with `Pi.single ⟨j - 1, _⟩ 1`. -/
theorem lastBasisVec_eq_single {j : ℕ} (hj : 1 ≤ j) :
    lastBasisVec j = Pi.single ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩ 1 := by
  ext i
  rw [lastBasisVec_apply]
  rcases eq_or_ne i ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩ with rfl | hi
  · rw [Pi.single_eq_same, ite_eq_left (by dsimp; omega)]
  · rw [Pi.single_eq_of_ne hi, ite_eq_right]
    intro hval
    apply hi
    ext
    dsimp
    omega

@[simp, grind =]
theorem lastBasisVec_succ_eq_single_last (m : ℕ) :
    lastBasisVec (m + 1) = Pi.single (Fin.last m) 1 := by
  simpa [Fin.last] using lastBasisVec_eq_single (Nat.succ_le_succ (Nat.zero_le m))

/-- Taking the dot product of $v \in \mathbb{R}^j$ with `lastBasisVec j` ($1 \le j$) extracts the
final coordinate $v_{j - 1}$. -/
theorem dotProduct_lastBasisVec {j : ℕ} (hj : 1 ≤ j) (v : Fin j → ℝ) :
    v ⬝ᵥ lastBasisVec j = v ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩ := by
  rw [lastBasisVec_eq_single hj, dotProduct_single, mul_one]

/-- Taking the dot product of `lastBasisVec j` ($1 \le j$) with $v \in \mathbb{R}^j$ extracts the
final coordinate $v_{j - 1}$. -/
theorem lastBasisVec_dotProduct {j : ℕ} (hj : 1 ≤ j) (v : Fin j → ℝ) :
    lastBasisVec j ⬝ᵥ v = v ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩ := by
  rw [lastBasisVec_eq_single hj, single_dotProduct, one_mul]

/-- When $1 \le j$, `initCoordVec j c` coincides with `Pi.single ⟨0, hj⟩ c`. -/
theorem initCoordVec_eq_single {j : ℕ} (hj : 1 ≤ j) (c : ℝ) :
    initCoordVec j c = Pi.single ⟨0, hj⟩ c := by
  ext i
  rw [initCoordVec_apply]
  rcases eq_or_ne i ⟨0, hj⟩ with rfl | hi
  · rw [Pi.single_eq_same, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne hi, ite_eq_right]
    intro hval
    apply hi
    ext
    exact hval

@[simp, grind =]
theorem initCoordVec_succ_eq_single_zero (m : ℕ) (c : ℝ) :
    initCoordVec (m + 1) c = Pi.single 0 c :=
  initCoordVec_eq_single (Nat.succ_pos m) c

/-- Left-multiplying a matrix $A \in \mathbb{R}^{j \times n}$ ($1 \le j$) by `initCoordVec j c`
scales its initial row $A_0$ by $c$. -/
theorem initCoordVec_vecMul {j n : ℕ} (hj : 1 ≤ j) (c : ℝ) (A : Matrix (Fin j) (Fin n) ℝ) :
    initCoordVec j c ᵥ* A = c • A ⟨0, hj⟩ := by
  rw [initCoordVec_eq_single hj]
  ext k
  simp [Matrix.vecMul, single_dotProduct]

end BasisVectors

/-! ### 2. Finite-State DTMC Transient Distributions & $\ell_1$ Contraction -/

section TransientDist

@[simp, grind =]
theorem transientDist_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) :
    transientDist P p₀ 0 = p₀ := by
  simp [transientDist_def]

@[simp, grind =]
theorem transientDist_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) :
    transientDist P p₀ 1 = p₀ ᵥ* P := by
  simp [transientDist_def]

/-- One-step forward evolution of `transientDist`: $p_{k + 1}^\top = p_k^\top P$. -/
theorem transientDist_succ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (k : ℕ) :
    transientDist P p₀ (k + 1) = transientDist P p₀ k ᵥ* P := by
  rw [transientDist_def, transientDist_def, pow_succ, Matrix.vecMul_vecMul]

/-- Chapman–Kolmogorov semigroup identity for `transientDist`: evolving for $k + l$ steps equals
evolving for $k$ steps followed by $l$ steps. -/
theorem transientDist_add {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (k l : ℕ) :
    transientDist P p₀ (k + l) = transientDist P (transientDist P p₀ k) l := by
  rw [transientDist_def, transientDist_def, transientDist_def, pow_add, Matrix.vecMul_vecMul]

/-- Bridge between `ProbabilityTheory.IsProbWeight` and the weight-vector range of
`Convexity.StdSimplex` on a finite state space. -/
theorem isProbWeight_iff_mem_range_stdSimplex {S : Type*} [Fintype S] {p : S → ℝ} :
    IsProbWeight p ↔ p ∈ Set.range fun s : Convexity.StdSimplex ℝ S ↦ ⇑s.weights := by
  rw [isProbWeight_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- Any `Fin n` carrying a probability distribution `IsProbWeight p₀` has positive state count
$0 < n$. -/
theorem pos_of_isProbWeight {n : ℕ} {p₀ : Fin n → ℝ} (hp₀ : IsProbWeight p₀) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsum := ((isProbWeight_iff p₀).mp hp₀).2
    simp at hsum
  · exact hn

/-- Any probability distribution `IsProbWeight p₀` on `Fin n` is nonzero. -/
theorem ne_zero_of_isProbWeight {n : ℕ} {p₀ : Fin n → ℝ} (hp₀ : IsProbWeight p₀) : p₀ ≠ 0 := by
  rintro rfl
  have hsum := ((isProbWeight_iff (0 : Fin n → ℝ)).mp hp₀).2
  simp at hsum

/-- Any probability distribution `IsProbWeight p₀` on `Fin n` has strictly positive Euclidean
$\ell_2$ norm. -/
theorem l2Norm_pos_of_isProbWeight {n : ℕ} {p₀ : Fin n → ℝ} (hp₀ : IsProbWeight p₀) :
    0 < ‖WithLp.toLp 2 p₀‖ := by
  rw [norm_pos_iff, Ne, WithLp.toLp_eq_zero]
  exact ne_zero_of_isProbWeight hp₀

/-- Any probability distribution `IsProbWeight p₀` on `Fin n` has unit $\ell_1$ norm
$\|p_0\|_1 = 1$. -/
theorem l1Norm_eq_one_of_isProbWeight {n : ℕ} {p₀ : Fin n → ℝ} (hp₀ : IsProbWeight p₀) :
    ‖WithLp.toLp 1 p₀‖ = 1 := by
  obtain ⟨hnonneg, hsum⟩ := (isProbWeight_iff p₀).mp hp₀
  rw [norm_toLp_one_eq_sum_abs]
  simpa only [abs_of_nonneg (hnonneg _)] using hsum

/-- Right multiplication by a row-stochastic matrix preserves `IsProbWeight`. -/
theorem isProbWeight_vecMul_of_mem_rowStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) (hp₀ : IsProbWeight p₀) :
    IsProbWeight (p₀ ᵥ* P) := by
  obtain ⟨hnonneg, hsum⟩ := (isProbWeight_iff p₀).mp hp₀
  rw [isProbWeight_iff]
  refine ⟨Matrix.nonneg_vecMul_of_mem_rowStochastic hP hnonneg, ?_⟩
  have hdot : p₀ ⬝ᵥ 1 = 1 := by simpa [dotProduct] using hsum
  simpa [dotProduct] using Matrix.vecMul_dotProduct_one_eq_one_rowStochastic hP hdot

/-- If $P$ is row-stochastic and $p_0$ is a probability distribution on `Fin n`, then the $k$-step
transient distribution `transientDist P p₀ k` is a probability distribution for every
$k \in \mathbb{N}$. -/
theorem isProbWeight_transientDist {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) (hp₀ : IsProbWeight p₀) (k : ℕ) :
    IsProbWeight (transientDist P p₀ k) :=
  isProbWeight_vecMul_of_mem_rowStochastic (pow_mem hP k) hp₀

/-- Right multiplication by a row-stochastic matrix is an $\ell_1$ contraction on row vectors:
$\|w^\top P\|_1 \le \|w\|_1$. -/
theorem norm_toLp_one_vecMul_le_of_mem_rowStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) (w : Fin n → ℝ) :
    ‖WithLp.toLp 1 (w ᵥ* P)‖ ≤ ‖WithLp.toLp 1 w‖ := by
  have habs : P.map abs = P := by
    ext i j
    exact abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
  calc
    ‖WithLp.toLp 1 (w ᵥ* P)‖ ≤ |w| ⬝ᵥ (P.map abs *ᵥ 1) :=
      norm_toLp_one_vecMul_le_dotProduct_map_abs_mulVec_one w P
    _ = |w| ⬝ᵥ 1 := by rw [habs, Matrix.one_vecMul_of_mem_rowStochastic hP]
    _ = ‖WithLp.toLp 1 w‖ := (norm_toLp_one_eq_dotProduct_one w).symm

/-- Right multiplication by the $k$-th power of a row-stochastic matrix is an $\ell_1$ contraction:
$\|w^\top P^k\|_1 \le \|w\|_1$. -/
theorem norm_toLp_one_vecMul_pow_le_of_mem_rowStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) (w : Fin n → ℝ) (k : ℕ) :
    ‖WithLp.toLp 1 (w ᵥ* (P ^ k))‖ ≤ ‖WithLp.toLp 1 w‖ :=
  norm_toLp_one_vecMul_le_of_mem_rowStochastic (pow_mem hP k) w

end TransientDist

/-! ### 3. State-Space Aggregations, Exactness & Telescoping Error Bound -/

namespace MarkovAggregation

variable {n m : ℕ}

@[simp, grind =]
theorem aggTransientVec_zero (aggr : MarkovAggregation n m) :
    aggr.aggTransientVec 0 = aggr.initVec := by
  rw [aggr.aggTransientVec_def, pow_zero, Matrix.vecMul_one]

@[simp, grind =]
theorem aggTransientVec_one (aggr : MarkovAggregation n m) :
    aggr.aggTransientVec 1 = aggr.initVec ᵥ* aggr.stepMatrix := by
  rw [aggr.aggTransientVec_def, pow_one]

/-- One-step evolution of the transient aggregated vector: $\pi_{k + 1}^\top = \pi_k^\top \Pi$. -/
theorem aggTransientVec_succ (aggr : MarkovAggregation n m) (k : ℕ) :
    aggr.aggTransientVec (k + 1) = aggr.aggTransientVec k ᵥ* aggr.stepMatrix := by
  rw [aggr.aggTransientVec_def, aggr.aggTransientVec_def, pow_succ, Matrix.vecMul_vecMul]

/-- Addition law for the transient aggregated vector: $\pi_{k + l}^\top = \pi_k^\top \Pi^l$. -/
theorem aggTransientVec_add (aggr : MarkovAggregation n m) (k l : ℕ) :
    aggr.aggTransientVec (k + l) = aggr.aggTransientVec k ᵥ* (aggr.stepMatrix ^ l) := by
  rw [aggr.aggTransientVec_def, aggr.aggTransientVec_def, pow_add, Matrix.vecMul_vecMul]

@[simp, grind =]
theorem approxTransientDist_zero (aggr : MarkovAggregation n m) :
    aggr.approxTransientDist 0 = aggr.initVec ᵥ* aggr.disaggMatrix := by
  rw [aggr.approxTransientDist_def, aggr.aggTransientVec_zero]

/-- An exact aggregation is dynamic-exact. -/
theorem IsExact.isDynamicExact {aggr : MarkovAggregation n m} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} (h : aggr.IsExact P p₀) : aggr.IsDynamicExact P := h.1

/-- An exact aggregation recovers the initial distribution at step $0$. -/
theorem IsExact.eq_approxTransientDist_zero {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} (h : aggr.IsExact P p₀) :
    p₀ = aggr.approxTransientDist 0 := h.2

/-- At step $0$, `transientErrorVec` equals `(aggr.initVec ᵥ* aggr.disaggMatrix) - p₀`. -/
theorem transientErrorVec_zero (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) :
    aggr.transientErrorVec P p₀ 0 = aggr.approxTransientDist 0 - p₀ := by
  rw [aggr.transientErrorVec_def, transientDist_zero]

/-- The transient error $\|\mathrm{err}_k\|_1$ is always nonnegative. -/
theorem transientError_nonneg (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (k : ℕ) :
    0 ≤ aggr.transientError P p₀ k := by
  rw [aggr.transientError_def]
  exact norm_nonneg _

/-- Representation of `transientError` as the dot product
$\langle |\mathrm{err}_k|, \mathbf{1} \rangle$. -/
theorem transientError_eq_dotProduct_one (aggr : MarkovAggregation n m)
    (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (k : ℕ) :
    aggr.transientError P p₀ k = |aggr.transientErrorVec P p₀ k| ⬝ᵥ 1 :=
  norm_toLp_one_eq_dotProduct_one (aggr.transientErrorVec P p₀ k)

/-- Representation of `transientError` as the coordinatewise sum $\sum_i |\mathrm{err}_{k, i}|$. -/
theorem transientError_eq_sum_abs (aggr : MarkovAggregation n m)
    (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (k : ℕ) :
    aggr.transientError P p₀ k = ∑ i : Fin n, |aggr.transientErrorVec P p₀ k i| :=
  norm_toLp_one_eq_sum_abs (aggr.transientErrorVec P p₀ k)

@[simp, grind =]
theorem transientError_eq_zero_iff {aggr : MarkovAggregation n m} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} {k : ℕ} :
    aggr.transientError P p₀ k = 0 ↔ aggr.approxTransientDist k = transientDist P p₀ k := by
  rw [transientError_def, norm_eq_zero, WithLp.toLp_eq_zero, transientErrorVec_def, sub_eq_zero]

/-- An aggregation is $s$-initially exact if and only if $\tilde{p}_k = p_k$ for all
$0 \le k \le s$. -/
@[simp, grind =]
theorem isInitiallyExact_iff_forall_approxTransientDist_eq {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} {s : ℕ} :
    aggr.IsInitiallyExact P p₀ s ↔ ∀ k ≤ s, aggr.approxTransientDist k = transientDist P p₀ k := by
  simp only [isInitiallyExact_iff, transientError_eq_zero_iff]

/-- Each row of the disaggregation matrix lies in `disaggRowSpan`. -/
theorem row_mem_disaggRowSpan (aggr : MarkovAggregation n m) (i : Fin m) :
    aggr.disaggMatrix i ∈ aggr.disaggRowSpan := by
  rw [disaggRowSpan_def]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Any row-vector combination $u^\top A$ lies in `disaggRowSpan`. -/
theorem vecMul_disaggMatrix_mem_disaggRowSpan (aggr : MarkovAggregation n m) (u : Fin m → ℝ) :
    u ᵥ* aggr.disaggMatrix ∈ aggr.disaggRowSpan := by
  have heq : u ᵥ* aggr.disaggMatrix = ∑ i : Fin m, u i • aggr.disaggMatrix i := by
    ext j
    simp [Matrix.vecMul, dotProduct]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (u i) (aggr.row_mem_disaggRowSpan i)

/-- Every approximated transient distribution $\tilde{p}_k$ lies in the row space
$\mathrm{rowsp}(A)$. -/
theorem approxTransientDist_mem_disaggRowSpan (aggr : MarkovAggregation n m) (k : ℕ) :
    aggr.approxTransientDist k ∈ aggr.disaggRowSpan :=
  aggr.vecMul_disaggMatrix_mem_disaggRowSpan (aggr.aggTransientVec k)

/-- The dimension of the disaggregation row space $\mathrm{rowsp}(A)$ of an aggregation of size `m`
is at most `m`. -/
theorem finrank_disaggRowSpan_le (aggr : MarkovAggregation n m) :
    Module.finrank ℝ aggr.disaggRowSpan ≤ m := by
  rw [disaggRowSpan_def]
  exact (finrank_range_le_card (R := ℝ) (M := Fin n → ℝ) aggr.disaggMatrix).trans (by simp)

/-- Dynamic-exactness intertwines all matrix powers: $\Pi^k A = A P^k$ for every
$k \in \mathbb{N}$. -/
theorem IsDynamicExact.pow_mul {aggr : MarkovAggregation n m} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : aggr.IsDynamicExact P) (k : ℕ) :
    (aggr.stepMatrix ^ k) * aggr.disaggMatrix = aggr.disaggMatrix * (P ^ k) := by
  rw [isDynamicExact_iff] at h
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (aggr.stepMatrix ^ (k + 1)) * aggr.disaggMatrix
          = (aggr.stepMatrix ^ k) * (aggr.stepMatrix * aggr.disaggMatrix) := by
            rw [pow_succ, Matrix.mul_assoc]
      _ = ((aggr.stepMatrix ^ k) * aggr.disaggMatrix) * P := by
            rw [h, Matrix.mul_assoc]
      _ = aggr.disaggMatrix * (P ^ (k + 1)) := by
            rw [ih, Matrix.mul_assoc, ← pow_succ]

/-- Under dynamic-exactness, the $k$-step approximated transient distribution evolves along $P$
from $\tilde{p}_0$: $\tilde{p}_k^\top = \tilde{p}_0^\top P^k$. -/
theorem IsDynamicExact.approxTransientDist_eq {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} (h : aggr.IsDynamicExact P) (k : ℕ) :
    aggr.approxTransientDist k = transientDist P (aggr.approxTransientDist 0) k := by
  rw [approxTransientDist_def, aggTransientVec_def, Matrix.vecMul_vecMul, h.pow_mul k,
    ← Matrix.vecMul_vecMul, ← approxTransientDist_zero, ← transientDist_def]

/-- Under exactness, the approximated transient distribution coincides with the true transient
distribution at every step $k \in \mathbb{N}$: $\tilde{p}_k = p_k$. -/
theorem IsExact.approxTransientDist_eq_transientDist {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} (h : aggr.IsExact P p₀) (k : ℕ) :
    aggr.approxTransientDist k = transientDist P p₀ k := by
  rw [h.1.approxTransientDist_eq k, ← h.2]

/-- Under exactness, the transient error vanishes at every step $k \in \mathbb{N}$. -/
theorem IsExact.transientError_eq_zero {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} (h : aggr.IsExact P p₀) (k : ℕ) :
    aggr.transientError P p₀ k = 0 :=
  transientError_eq_zero_iff.mpr (h.approxTransientDist_eq_transientDist k)

/-- Every exact aggregation is $s$-initially exact for any horizon $s \in \mathbb{N}$. -/
theorem IsExact.isInitiallyExact {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} (h : aggr.IsExact P p₀) (s : ℕ) :
    aggr.IsInitiallyExact P p₀ s :=
  fun k _ ↦ h.transientError_eq_zero k

/-- If an aggregation is $s$-initially exact for $(P, p_0)$, then the true transient distributions
$p_k$ belong to $\mathrm{rowsp}(A)$ for all $0 \le k \le s$. -/
theorem IsInitiallyExact.transientDist_mem_disaggRowSpan {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} {s : ℕ}
    (h : aggr.IsInitiallyExact P p₀ s) :
    ∀ k ≤ s, transientDist P p₀ k ∈ aggr.disaggRowSpan := by
  intro k hk
  rw [← isInitiallyExact_iff_forall_approxTransientDist_eq.mp h k hk]
  exact aggr.approxTransientDist_mem_disaggRowSpan k

/-- If an aggregation is exact for $(P, p_0)$, then every transient distribution $p_k$
($k \in \mathbb{N}$) belongs to $\mathrm{rowsp}(A)$. -/
theorem IsExact.transientDist_mem_disaggRowSpan {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} (h : aggr.IsExact P p₀) :
    ∀ k, transientDist P p₀ k ∈ aggr.disaggRowSpan := by
  intro k
  rw [← h.approxTransientDist_eq_transientDist k]
  exact aggr.approxTransientDist_mem_disaggRowSpan k

/-- One-step defect recurrence for the transient error vector:
$\mathrm{err}_{k + 1}^\top = \mathrm{err}_k^\top P + \pi_k^\top (\Pi A - A P)$. -/
theorem transientErrorVec_succ (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (k : ℕ) :
    aggr.transientErrorVec P p₀ (k + 1) =
      (aggr.transientErrorVec P p₀ k ᵥ* P) +
        (aggr.aggTransientVec k ᵥ*
          (aggr.stepMatrix * aggr.disaggMatrix - aggr.disaggMatrix * P)) := by
  rw [aggr.transientErrorVec_def, aggr.transientErrorVec_def, aggr.approxTransientDist_def,
    aggr.approxTransientDist_def, aggr.aggTransientVec_succ, transientDist_succ, Matrix.sub_vecMul,
    Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  abel

/-- Exact telescoping expansion of the $k$-step transient error vector:
$\mathrm{err}_k^\top = \mathrm{err}_0^\top P^k +
\sum_{i = 0}^{k - 1} (\pi_i^\top (\Pi A - A P)) P^{k - 1 - i}$. -/
theorem transientErrorVec_eq_add_sum (aggr : MarkovAggregation n m)
    (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (k : ℕ) :
    aggr.transientErrorVec P p₀ k =
      (aggr.transientErrorVec P p₀ 0 ᵥ* (P ^ k)) +
        ∑ i ∈ Finset.range k,
          ((aggr.aggTransientVec i ᵥ*
            (aggr.stepMatrix * aggr.disaggMatrix - aggr.disaggMatrix * P)) ᵥ*
              (P ^ (k - 1 - i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [aggr.transientErrorVec_succ, ih, Matrix.add_vecMul, Matrix.vecMul_vecMul, ← pow_succ,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.vecMul_one,
      Matrix.sum_vecMul, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hexp : k - 1 - i + 1 = k - i := by omega
    rw [Matrix.vecMul_vecMul, ← pow_succ, hexp]

/-- General telescoping $\ell_1$ transient error bound for a row-stochastic chain $P$:
$\|\mathrm{err}_k\|_1 \le \|\mathrm{err}_0\|_1 +
\sum_{i = 0}^{k - 1} \langle |\pi_i|, |\Pi A - A P| \mathbf{1} \rangle$. -/
theorem transientError_le_add_sum (aggr : MarkovAggregation n m)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n))
    (p₀ : Fin n → ℝ) (k : ℕ) :
    aggr.transientError P p₀ k ≤
      aggr.transientError P p₀ 0 +
        ∑ i ∈ Finset.range k,
          (|aggr.aggTransientVec i| ⬝ᵥ
            ((aggr.stepMatrix * aggr.disaggMatrix - aggr.disaggMatrix * P).map abs *ᵥ 1)) := by
  let Δ : Matrix (Fin m) (Fin n) ℝ :=
    aggr.stepMatrix * aggr.disaggMatrix - aggr.disaggMatrix * P
  rw [transientError_def, transientErrorVec_eq_add_sum]
  calc
    ‖WithLp.toLp 1
        ((aggr.transientErrorVec P p₀ 0 ᵥ* (P ^ k)) +
          ∑ i ∈ Finset.range k, ((aggr.aggTransientVec i ᵥ* Δ) ᵥ* (P ^ (k - 1 - i))))‖
        = ‖WithLp.toLp 1 (aggr.transientErrorVec P p₀ 0 ᵥ* (P ^ k)) +
            ∑ i ∈ Finset.range k,
              WithLp.toLp 1 ((aggr.aggTransientVec i ᵥ* Δ) ᵥ* (P ^ (k - 1 - i)))‖ := by
          congr 1
          ext j
          simp
    _ ≤ ‖WithLp.toLp 1 (aggr.transientErrorVec P p₀ 0 ᵥ* (P ^ k))‖ +
          ‖∑ i ∈ Finset.range k,
            WithLp.toLp 1 ((aggr.aggTransientVec i ᵥ* Δ) ᵥ* (P ^ (k - 1 - i)))‖ :=
        norm_add_le _ _
    _ ≤ aggr.transientError P p₀ 0 +
          ∑ i ∈ Finset.range k,
            ‖WithLp.toLp 1 ((aggr.aggTransientVec i ᵥ* Δ) ᵥ* (P ^ (k - 1 - i)))‖ := by
        gcongr
        · exact norm_toLp_one_vecMul_pow_le_of_mem_rowStochastic hP _ k
        · exact norm_sum_le _ _
    _ ≤ aggr.transientError P p₀ 0 +
          ∑ i ∈ Finset.range k, (|aggr.aggTransientVec i| ⬝ᵥ (Δ.map abs *ᵥ 1)) := by
        gcongr with i
        exact (norm_toLp_one_vecMul_pow_le_of_mem_rowStochastic hP _ (k - 1 - i)).trans
          (norm_toLp_one_vecMul_le_dotProduct_map_abs_mulVec_one (aggr.aggTransientVec i) Δ)

/-- Specialization of `transientError_le_add_sum` when the initial distribution is matched exactly
($p_0 = \tilde{p}_0$):
$\|\mathrm{err}_k\|_1 \le
\sum_{i = 0}^{k - 1} \langle |\pi_i|, |\Pi A - A P| \mathbf{1} \rangle$. -/
theorem transientError_le_sum_of_approxTransientDist_zero_eq (aggr : MarkovAggregation n m)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n))
    {p₀ : Fin n → ℝ} (hp₀ : p₀ = aggr.approxTransientDist 0) (k : ℕ) :
    aggr.transientError P p₀ k ≤
      ∑ i ∈ Finset.range k,
        (|aggr.aggTransientVec i| ⬝ᵥ
          ((aggr.stepMatrix * aggr.disaggMatrix - aggr.disaggMatrix * P).map abs *ᵥ 1)) := by
  have herr₀ : aggr.transientError P p₀ 0 = 0 := by
    rw [transientError_eq_zero_iff, transientDist_zero, hp₀]
  simpa only [herr₀, zero_add] using aggr.transientError_le_add_sum hP p₀ k

end MarkovAggregation

end Papers.arxiv_2508_02078
end
end
