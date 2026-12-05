module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.ErgodicConvergence
public import Papers.arxiv_2507_02096.BlockBandgap
public import Papers.arxiv_2507_02096.CapacitanceSpectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Lyapunov Exponents, Localisation Regimes, and Nonreciprocal Decay Averages

Formalization of the Lyapunov exponent decomposition, localisation regime classification,
zero-mode boundary behaviour, non-strict-positivity witness, and strong law of large
numbers for the nonreciprocal decay average in Section 5 of Ammari,
Barandun, Thalhammer, and Uhlmann, *Competing edge and bulk localisation in non-reciprocal
disordered systems* (`arXiv:2507.02096v2`), proved under standard Lean axioms.

## Main declarations

- `matNorm2`, `matNorm2_mul_le`, `matNorm2_mulVec_le`, `le_matNorm2_of_mulVec_smul`,
  `one_le_matNorm2_of_det_eq_one`, `one_lt_matNorm2_upper_tri`, `sq_eq_trace_smul_sub_one`:
  Euclidean ($L^2$-operator) matrix norm API on real square matrices.
- `lyapunovExponent`, `symmLyapunovExponent`, `nonreciprocalDecayAvg`,
  `lyapunovExponent_eq_symm_sub_nonreciprocalDecayAvg`, `symmLyapunovExponent_nonneg`,
  `nonreciprocalDecayAvg_pos`, `two_lt_abs_trace_imp_symmLyapunovExponent_pos`: Lyapunov exponents
  and exact decomposition into symmetric localisation and nonreciprocal decay.
- `IsBulkLocalised`, `IsDelocalised`, `IsEdgeLocalised`,
  `det_totalPropMat_lt_one_of_isEdgeLocalised`, `lyapunovExponent_zero_pos`,
  `zero_mode_bulkLocalised_boundary_exception`: localisation regimes, unconditional bulk
  localisation $L(0) > 0$ at $\lambda = 0$, and the $\lambda_0 = 0$
  boundary exception (`main.tex:606,615,619,621`).
- `symmLyapunovExponent_eq_zero_of_monomer_pair`: witness for `main.tex:533` showing
  $\frac{1}{N}\ln\|\tilde{P}_{\mathrm{tot}}(\lambda)\|_2 = 0$ at an interior monomer trace-zero
  frequency $\lambda > 0$.
- `blockPhase`, `nonreciprocalDecayAvg_unrollFiniteBlocks`, `ae_tendsto_truncateBlockSeq_avg`,
  `ae_tendsto_nonreciprocalDecayAvg`, `ae_tendsto_nonreciprocalDecayAvg_standardBlocks`:
  almost sure convergence of the nonreciprocal decay average.

## Source correspondence

- `\label{eq:lyapunovcharact}` and competition decomposition (`main.tex:514-536`):
  `lyapunovExponent`, `symmLyapunovExponent`, `nonreciprocalDecayAvg`,
  `lyapunovExponent_eq_symm_sub_nonreciprocalDecayAvg`, `IsBulkLocalised`, `IsDelocalised`,
  `IsEdgeLocalised`, `det_totalPropMat_lt_one_of_isEdgeLocalised`.
- Zero-mode boundary exception (`main.tex:606,615,619,621`): `lyapunovExponent_zero_pos`,
  `zero_mode_bulkLocalised_boundary_exception`.
- Nonreciprocal decay SLLN (`\label{eq:gammaestimate}`, `main.tex:590-594,608,623`):
  `ae_tendsto_nonreciprocalDecayAvg`, `ae_tendsto_nonreciprocalDecayAvg_standardBlocks`.

## Formalization notes

- In `main.tex:533`, the symmetrised Lyapunov exponent $\frac{1}{N}\ln\|\tilde{P}_{\mathrm{tot}}
  (\lambda)\|_2$ is annotated as strictly positive ($> 0$). In general it is only nonnegative
  ($\ge 0$): `symmLyapunovExponent_eq_zero_of_monomer_pair` constructs for every $\gamma \in
  \mathbb{R}$ and $k \ge 1$ a periodic chain of $2k$ standard monomer blocks at an explicit
  frequency $\lambda > 0$ with $\mathrm{tr}\,\tilde{P}_{B_{\mathrm{monomer}}}(\lambda) = 0$,
  hence $\tilde{P}_{\mathrm{tot}}(\lambda) = (-1)^k I_2$ and
  `symmLyapunovExponent _ lam = 0`.
- In `main.tex:606,615,619,621`, the eigenvector-envelope discussion groups all modes
  $\lambda_i \le 3/2$ as edge-localised whenever $\gamma > 0$ in a periodic array or
  $\gamma > \gamma_c$ in a disordered array. For the lowest mode $\lambda_0 = 0$, the eigenvector
  $\bm{u}_0$ is spatially constant and $L(0) > 0$ unconditionally (`lyapunovExponent_zero_pos`,
  `zero_mode_bulkLocalised_boundary_exception`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_02096

/-! ### Euclidean ($L^2$-Operator) Matrix Norm API -/

section L2NormAPI

open scoped Matrix.Norms.L2Operator

/-- Spectral ($L^2$-operator) norm $\|A\|_2$ of a real $n \times n$ matrix. -/
def matNorm2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ‖A‖

/-- Characterization of `matNorm2` as the scoped $L^2$-operator norm. -/
lemma matNorm2_eq_l2_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matNorm2 A = ‖A‖ := by rfl

/-- Nonnegativity of `matNorm2`. -/
lemma matNorm2_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matNorm2 A :=
  norm_nonneg A

/-- The identity matrix on a nonempty index type has $L^2$-operator norm `1`. -/
@[simp] lemma matNorm2_one {n : ℕ} (hn : 0 < n) :
    matNorm2 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  have h1 := Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩
  simpa [matNorm2] using h1

/-- The $2 \times 2$ identity matrix has $L^2$-operator norm `1`. -/
lemma matNorm2_one_fin_two :
    matNorm2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
  matNorm2_one zero_lt_two

/-- Submultiplicativity of `matNorm2`. -/
lemma matNorm2_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matNorm2 (A * B) ≤ matNorm2 A * matNorm2 B :=
  Matrix.l2_opNorm_mul A B

/-- Power submultiplicativity of `matNorm2` for all exponents `k : ℕ`. -/
lemma matNorm2_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matNorm2 (A ^ k) ≤ matNorm2 A ^ k := by
  induction k with
  | zero => simpa [matNorm2] using Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc matNorm2 (A ^ k * A) ≤ matNorm2 (A ^ k) * matNorm2 A := matNorm2_mul_le _ _
      _ ≤ matNorm2 A ^ k * matNorm2 A :=
          mul_le_mul_of_nonneg_right ih (matNorm2_nonneg A)

/-- Scalar homogeneity of `matNorm2`. -/
lemma matNorm2_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matNorm2 (c • A) = |c| * matNorm2 A := by
  rw [matNorm2_eq_l2_opNorm, matNorm2_eq_l2_opNorm, norm_smul, Real.norm_eq_abs]

/-- Entrywise bound $|A_{ij}| \le \|A\|_2$. -/
lemma norm_apply_le_matNorm2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ matNorm2 A :=
  Matrix.norm_apply_le_l2_opNorm A i j

/-- Trace bound $|\mathrm{tr}\,A| \le n \|A\|_2$. -/
lemma norm_trace_le_card_mul_matNorm2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.trace| ≤ (n : ℝ) * matNorm2 A := by
  simpa [matNorm2] using Matrix.norm_trace_le_card_mul_l2_opNorm A

/-- Squared Euclidean action bound $\|A v\|_2^2 \le \|A\|_2^2 \|v\|_2^2$. -/
lemma matNorm2_mulVec_sum_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ i : Fin n, (A.mulVec v i) ^ 2 ≤ matNorm2 A ^ 2 * ∑ i : Fin n, v i ^ 2 := by
  let x : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  have hvec := Matrix.l2_opNorm_mulVec A x
  have hsq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hvec 2
  have hx_eq : (x : Fin n → ℝ) = v := rfl
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x]
  have hnorm_Ax : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ x)‖ ^ 2 =
      ∑ i : Fin n, (A.mulVec v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hx_eq]
  rw [hnorm_Ax, mul_pow, hnorm_x] at hsq
  exact hsq

/-- Euclidean action bound $\|A v\|_2 \le \|A\|_2 \|v\|_2$ on $\mathbb{R}^2$. -/
lemma matNorm2_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    Real.sqrt ((A.mulVec v 0) ^ 2 + (A.mulVec v 1) ^ 2) ≤
      matNorm2 A * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  have h := matNorm2_mulVec_sum_sq_le A v
  simp only [Fin.sum_univ_two] at h
  have hsqrt := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (matNorm2_nonneg A)] at hsqrt

/-- Eigenvalue lower bound $|\mu| \le \|A\|_2$ for any nonzero eigenvector $Av = \mu v$. -/
lemma le_matNorm2_of_mulVec_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ≠ 0) {mu : ℝ} (hmul : A.mulVec v = mu • v) :
    |mu| ≤ matNorm2 A := by
  let S : ℝ := ∑ i : Fin n, v i ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_pos : 0 < S := by
    refine lt_of_le_of_ne hS_nn (fun h0 ↦ hv ?_)
    ext i
    have hi_le : v i ^ 2 ≤ S :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
    have hi0 : v i ^ 2 = 0 := le_antisymm (hi_le.trans h0.symm.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hi0
  have hact := matNorm2_mulVec_sum_sq_le A v
  have hlhs : ∑ i : Fin n, (A.mulVec v i) ^ 2 = mu ^ 2 * S := by
    simp_rw [hmul, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum]
  rw [hlhs] at hact
  have hsq : mu ^ 2 ≤ matNorm2 A ^ 2 := le_of_mul_le_mul_right hact hS_pos
  have habs_sq : |mu| ^ 2 ≤ matNorm2 A ^ 2 := by simpa [sq_abs] using hsq
  exact le_of_sq_le_sq habs_sq (matNorm2_nonneg A)

/-- Unimodular $2 \times 2$ matrices satisfy $\|A\|_2 \ge 1$. -/
lemma one_le_matNorm2_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) :
    1 ≤ matNorm2 A := by
  have hc0 := matNorm2_mulVec_sum_sq_le A ![1, 0]
  have hc1 := matNorm2_mulVec_sum_sq_le A ![0, 1]
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add,
    one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hc0 hc1
  rw [Matrix.det_fin_two] at hdet
  have hlagrange :
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 + (A 0 0 * A 0 1 + A 1 0 * A 1 1) ^ 2 =
        (A 0 0 ^ 2 + A 1 0 ^ 2) * (A 0 1 ^ 2 + A 1 1 ^ 2) := by ring
  have hone_le_prod : 1 ≤ (A 0 0 ^ 2 + A 1 0 ^ 2) * (A 0 1 ^ 2 + A 1 1 ^ 2) := by
    rw [← hlagrange, hdet]; nlinarith [sq_nonneg (A 0 0 * A 0 1 + A 1 0 * A 1 1)]
  have hprod_le :
      (A 0 0 ^ 2 + A 1 0 ^ 2) * (A 0 1 ^ 2 + A 1 1 ^ 2) ≤ matNorm2 A ^ 4 := by
    calc (A 0 0 ^ 2 + A 1 0 ^ 2) * (A 0 1 ^ 2 + A 1 1 ^ 2)
        ≤ matNorm2 A ^ 2 * matNorm2 A ^ 2 :=
          mul_le_mul hc0 hc1 (by positivity) (sq_nonneg _)
      _ = matNorm2 A ^ 4 := by ring
  have hpow : (1 : ℝ) ^ 4 ≤ matNorm2 A ^ 4 := by simpa using hone_le_prod.trans hprod_le
  exact le_of_pow_le_pow_left₀ (by norm_num) (matNorm2_nonneg A) hpow

/-- Strict lower bound $\|A\|_2 > 1$ for upper-triangular $2 \times 2$ matrices with `A 0 0 = 1`,
`A 1 0 = 0`, and `A 0 1 ≠ 0`. -/
lemma one_lt_matNorm2_of_upper_tri_entries {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = 1) (h10 : A 1 0 = 0) (h01 : A 0 1 ≠ 0) :
    1 < matNorm2 A := by
  let b := A 0 1
  let d := A 1 1
  let t : ℝ := b / (b ^ 2 + d ^ 2 + 1)
  have hden : 0 < b ^ 2 + d ^ 2 + 1 := by positivity
  let v : Fin 2 → ℝ := ![1, t]
  have hv_sq : ∑ i : Fin 2, v i ^ 2 = 1 + t ^ 2 := by
    simp [v, Fin.sum_univ_two]
  have hAv_sq : ∑ i : Fin 2, (A.mulVec v i) ^ 2 = (1 + b * t) ^ 2 + (d * t) ^ 2 := by
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h00, h10, one_mul, zero_mul, zero_add]
    rfl
  have hgap : (1 + b * t) ^ 2 + (d * t) ^ 2 - (1 + t ^ 2) =
      b ^ 2 * (3 * b ^ 2 + 3 * d ^ 2 + 1) / (b ^ 2 + d ^ 2 + 1) ^ 2 := by
    dsimp [t]
    field_simp [hden.ne']
    ring
  have hb_sq : 0 < b ^ 2 := sq_pos_of_ne_zero h01
  have hgap_pos : 0 < (1 + b * t) ^ 2 + (d * t) ^ 2 - (1 + t ^ 2) := by
    rw [hgap]; positivity
  have hact := matNorm2_mulVec_sum_sq_le A v
  rw [hAv_sq, hv_sq] at hact
  have hv_pos : 0 < 1 + t ^ 2 := by positivity
  have hlt_mul : 1 * (1 + t ^ 2) < matNorm2 A ^ 2 * (1 + t ^ 2) := by linarith
  have hsq : 1 < matNorm2 A ^ 2 := lt_of_mul_lt_mul_right hlt_mul hv_pos.le
  nlinarith [matNorm2_nonneg A]

/-- Strict lower bound $\|A\|_2 > 1$ for an explicit upper-triangular matrix
$\begin{pmatrix} 1 & b \\ 0 & d \end{pmatrix}$ with $b \ne 0$. -/
lemma one_lt_matNorm2_upper_tri {b d : ℝ} (hb : b ≠ 0) :
    1 < matNorm2 (Matrix.of ![![1, b], ![0, d]]) :=
  one_lt_matNorm2_of_upper_tri_entries rfl rfl hb

end L2NormAPI

/-- Cayley--Hamilton identity $A^2 = (\mathrm{tr}\,A) A - I_2$ for any unimodular
$2 \times 2$ matrix. -/
lemma sq_eq_trace_smul_sub_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) :
    A ^ 2 = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hdet
  rw [sq, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [← hdet]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [← hdet]; ring

/-! ### Periodic Block Product Identities -/

/-- Total resonator count of an $M$-fold periodic repetition of a single block $B$ is
$M \cdot \mathrm{len}(B)$. -/
@[simp] lemma totalResonators_periodic (B : ResonatorBlock) (M : ℕ) :
    totalResonators (fun _ : Fin 1 ↦ B) (fun _ : Fin M ↦ 0) = M * B.len := by
  simp [totalResonators_def]

/-- Total symmetrised propagation matrix of an $M$-fold periodic repetition of a single block $B$
equals $\tilde{P}_B(\lambda)^M$. -/
theorem totalSymmPropMat_periodic (B : ResonatorBlock) (M : ℕ) (lam : ℝ) :
    (unrollFiniteBlocks (fun _ : Fin 1 ↦ B) (fun _ : Fin M ↦ 0)).totalSymmPropMat lam =
      blockSymmPropMat B lam ^ M := by
  rw [totalSymmPropMat_unrollFiniteBlocks, totalBlockSymmPropMat_def]
  have hprefix : ∀ m : ℕ, m ≤ M →
      blockSymmPropPrefix (fun _ : Fin 1 ↦ B) (fun _ : Fin M ↦ 0) lam m =
        blockSymmPropMat B lam ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmM : m < M := Nat.lt_of_succ_le hm
      rw [blockSymmPropPrefix_succ]
      simp only [hmM, ↓reduceDIte]
      rw [ih hmM.le, pow_succ']
  exact hprefix M le_rfl

/-! ### Lyapunov Exponents and Competition Decomposition -/

/-- Total Lyapunov exponent $L(\lambda) = \frac{1}{N} \ln \|P_{\mathrm{tot}}(\lambda)\|_2$. -/
def lyapunovExponent {N : ℕ} (c : ResonatorChain N) (lam : ℝ) : ℝ :=
  (1 / (N : ℝ)) * Real.log (matNorm2 (c.totalPropMat lam))

lemma lyapunovExponent_def {N : ℕ} (c : ResonatorChain N) (lam : ℝ) :
    lyapunovExponent c lam = (1 / (N : ℝ)) * Real.log (matNorm2 (c.totalPropMat lam)) := by rfl

/-- Symmetrised Lyapunov exponent $\tilde{L}(\lambda) =
\frac{1}{N} \ln \|\tilde{P}_{\mathrm{tot}}(\lambda)\|_2$. -/
def symmLyapunovExponent {N : ℕ} (c : ResonatorChain N) (lam : ℝ) : ℝ :=
  (1 / (N : ℝ)) * Real.log (matNorm2 (c.totalSymmPropMat lam))

lemma symmLyapunovExponent_def {N : ℕ} (c : ResonatorChain N) (lam : ℝ) :
    symmLyapunovExponent c lam =
      (1 / (N : ℝ)) * Real.log (matNorm2 (c.totalSymmPropMat lam)) := by rfl

/-- Average nonreciprocal decay rate $\frac{1}{2N} \sum_{i=1}^N \gamma_i \ell_i$. -/
def nonreciprocalDecayAvg {N : ℕ} (c : ResonatorChain N) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ i : Fin N, c.gamma i * c.ell i

lemma nonreciprocalDecayAvg_def {N : ℕ} (c : ResonatorChain N) :
    nonreciprocalDecayAvg c = (1 / (2 * (N : ℝ))) * ∑ i : Fin N, c.gamma i * c.ell i := by rfl

/-- Exact decomposition $L(\lambda) = \frac{1}{N}\ln\|\tilde{P}_{\mathrm{tot}}(\lambda)\|_2 -
\frac{1}{2N}\sum_{i=1}^N \gamma_i \ell_i$. -/
theorem lyapunovExponent_eq_symm_sub_nonreciprocalDecayAvg {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (lam : ℝ) :
    lyapunovExponent c lam = symmLyapunovExponent c lam - nonreciprocalDecayAvg c := by
  let S : ℝ := ∑ i : Fin N, c.gamma i * c.ell i
  have hnorm_pos : 0 < matNorm2 (c.totalSymmPropMat lam) :=
    lt_of_lt_of_le zero_lt_one (one_le_matNorm2_of_det_eq_one (c.det_totalSymmPropMat lam))
  have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ) * S) := Real.exp_pos _
  have hmat_norm : matNorm2 (c.totalPropMat lam) =
      Real.exp (-(1 / 2 : ℝ) * S) * matNorm2 (c.totalSymmPropMat lam) := by
    rw [c.totalPropMat_eq_exp_smul_totalSymmPropMat lam, matNorm2_smul, abs_of_pos hexp_pos]
  rw [lyapunovExponent_def, symmLyapunovExponent_def, nonreciprocalDecayAvg_def, hmat_norm,
    Real.log_mul hexp_pos.ne' hnorm_pos.ne', Real.log_exp]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  change (1 / (N : ℝ)) * (-(1 / 2 : ℝ) * S + Real.log (matNorm2 (c.totalSymmPropMat lam))) =
    (1 / (N : ℝ)) * Real.log (matNorm2 (c.totalSymmPropMat lam)) - (1 / (2 * (N : ℝ))) * S
  field_simp [hNr]
  ring

/-- Nonnegativity of the symmetrised Lyapunov exponent for every resonator chain and frequency. -/
theorem symmLyapunovExponent_nonneg {N : ℕ} (c : ResonatorChain N) (lam : ℝ) :
    0 ≤ symmLyapunovExponent c lam := by
  rw [symmLyapunovExponent_def]
  have hlog : 0 ≤ Real.log (matNorm2 (c.totalSymmPropMat lam)) :=
    Real.log_nonneg (one_le_matNorm2_of_det_eq_one (c.det_totalSymmPropMat lam))
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg N)) hlog

/-- Strict positivity of the nonreciprocal decay average when all imaginary gauge potentials are
positive. -/
theorem nonreciprocalDecayAvg_pos {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (hgamma : ∀ i : Fin N, 0 < c.gamma i) :
    0 < nonreciprocalDecayAvg c := by
  rw [nonreciprocalDecayAvg_def]
  refine mul_pos (div_pos zero_lt_one (by positivity)) ?_
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hgamma i) (c.ell_pos i))
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Nonnegativity of the nonreciprocal decay average when all imaginary gauge potentials are
nonnegative. -/
theorem nonreciprocalDecayAvg_nonneg {N : ℕ} (c : ResonatorChain N)
    (hgamma : ∀ i : Fin N, 0 ≤ c.gamma i) :
    0 ≤ nonreciprocalDecayAvg c := by
  rw [nonreciprocalDecayAvg_def]
  exact mul_nonneg (div_nonneg zero_le_one (by positivity))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hgamma i) (c.ell_pos i).le)

/-- Hyperbolic trace threshold $|\mathrm{tr}\,\tilde{P}_{\mathrm{tot}}(\lambda)| > 2$ implies
strict positivity of `symmLyapunovExponent`. -/
theorem two_lt_abs_trace_imp_symmLyapunovExponent_pos {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (lam : ℝ) (htr : 2 < |(c.totalSymmPropMat lam).trace|) :
    0 < symmLyapunovExponent c lam := by
  have hbd := norm_trace_le_card_mul_matNorm2 (c.totalSymmPropMat lam)
  rw [Nat.cast_ofNat] at hbd
  have hgt : 1 < matNorm2 (c.totalSymmPropMat lam) := by linarith
  rw [symmLyapunovExponent_def]
  exact mul_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hN)) (Real.log_pos hgt)

/-! ### Localisation Regimes and Zero-Mode Boundary Behaviour -/

/-- Bulk localisation regime $L(\lambda) > 0$. -/
@[expose] def IsBulkLocalised {N : ℕ} (c : ResonatorChain N) (lam : ℝ) : Prop :=
  0 < lyapunovExponent c lam

@[simp] lemma isBulkLocalised_iff {N : ℕ} (c : ResonatorChain N) (lam : ℝ) :
    IsBulkLocalised c lam ↔ 0 < lyapunovExponent c lam := by rfl

/-- Delocalised regime $L(\lambda) = 0$. -/
@[expose] def IsDelocalised {N : ℕ} (c : ResonatorChain N) (lam : ℝ) : Prop :=
  lyapunovExponent c lam = 0

@[simp] lemma isDelocalised_iff {N : ℕ} (c : ResonatorChain N) (lam : ℝ) :
    IsDelocalised c lam ↔ lyapunovExponent c lam = 0 := by rfl

/-- Edge localisation regime $L(\lambda) < 0$. -/
@[expose] def IsEdgeLocalised {N : ℕ} (c : ResonatorChain N) (lam : ℝ) : Prop :=
  lyapunovExponent c lam < 0

@[simp] lemma isEdgeLocalised_iff {N : ℕ} (c : ResonatorChain N) (lam : ℝ) :
    IsEdgeLocalised c lam ↔ lyapunovExponent c lam < 0 := by rfl

/-- Edge localisation $L(\lambda) < 0$ is only possible in the strictly nonreciprocal regime
$\det P_{\mathrm{tot}}(\lambda) < 1$. -/
theorem det_totalPropMat_lt_one_of_isEdgeLocalised {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (lam : ℝ) (hedge : IsEdgeLocalised c lam) :
    (c.totalPropMat lam).det < 1 := by
  rw [isEdgeLocalised_iff, lyapunovExponent_eq_symm_sub_nonreciprocalDecayAvg hN] at hedge
  have hdec_pos : 0 < nonreciprocalDecayAvg c := by
    linarith [symmLyapunovExponent_nonneg c lam]
  rw [nonreciprocalDecayAvg_def] at hdec_pos
  have hcoeff_pos : 0 < 1 / (2 * (N : ℝ)) := div_pos zero_lt_one (by positivity)
  have hsum_pos : 0 < ∑ i : Fin N, c.gamma i * c.ell i :=
    pos_of_mul_pos_right hdec_pos hcoeff_pos.le
  rw [c.det_totalPropMat lam, Real.exp_lt_one_iff]
  linarith

private lemma propPrefix_zero_shape {N : ℕ} (c : ResonatorChain N) :
    ∀ m : ℕ, m ≤ N →
      (c.propPrefix 0 m) 0 0 = 1 ∧ (c.propPrefix 0 m) 1 0 = 0 ∧
        0 < (c.propPrefix 0 m) 1 1 ∧ (1 ≤ m → 0 < (c.propPrefix 0 m) 0 1) := by
  intro m hm
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_le hm
    obtain ⟨h00, h10, h11, h01⟩ := ih hmN.le
    let im : Fin N := ⟨m, hmN⟩
    have hm00 : (c.propMatAt im 0) 0 0 = 1 := by
      simp [ResonatorChain.propMatAt_def, propMat_def]
    have hm10 : (c.propMatAt im 0) 1 0 = 0 := by
      simp [ResonatorChain.propMatAt_def, propMat_def]
    have hm01 : (c.propMatAt im 0) 0 1 = Real.exp (-c.gamma im * c.ell im) * c.spacing im := by
      simp [ResonatorChain.propMatAt_def, propMat_def]
    have hm11 : (c.propMatAt im 0) 1 1 = Real.exp (-c.gamma im * c.ell im) := by
      simp [ResonatorChain.propMatAt_def, propMat_def]
    have hm01_pos : 0 < (c.propMatAt im 0) 0 1 := by
      rw [hm01]; exact mul_pos (Real.exp_pos _) (c.spacing_pos im)
    have hm11_pos : 0 < (c.propMatAt im 0) 1 1 := by
      rw [hm11]; exact Real.exp_pos _
    rw [c.propPrefix_succ]
    simp only [hmN, ↓reduceDIte]
    change (c.propMatAt im 0 * c.propPrefix 0 m) 0 0 = 1 ∧
      (c.propMatAt im 0 * c.propPrefix 0 m) 1 0 = 0 ∧
      0 < (c.propMatAt im 0 * c.propPrefix 0 m) 1 1 ∧
      (1 ≤ m + 1 → 0 < (c.propMatAt im 0 * c.propPrefix 0 m) 0 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hm00, hm10, h00, h10, one_mul, mul_one,
      mul_zero, zero_mul, zero_add, add_zero]
    refine ⟨trivial, trivial, mul_pos hm11_pos h11, fun _ ↦ ?_⟩
    by_cases hm0 : m = 0
    · subst hm0
      have h01_0 : (c.propPrefix 0 0) 0 1 = 0 := by simp
      have h11_0 : (c.propPrefix 0 0) 1 1 = 1 := by simp
      rw [h01_0, h11_0, mul_one, zero_add]
      exact hm01_pos
    · have h01_pos : 0 < (c.propPrefix 0 m) 0 1 := h01 (Nat.pos_of_ne_zero hm0)
      exact add_pos h01_pos (mul_pos hm01_pos h11)

/-- Strict positivity $L(0) > 0$ at $\lambda = 0$ for every nonempty resonator chain, showing
that the zero mode $\lambda_0 = 0$ always belongs to the bulk-localised Lyapunov regime. -/
theorem lyapunovExponent_zero_pos {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) :
    0 < lyapunovExponent c 0 := by
  obtain ⟨h00, h10, _, h01⟩ := propPrefix_zero_shape c N le_rfl
  rw [← ResonatorChain.totalPropMat_def] at h00 h10 h01
  have hnorm : 1 < matNorm2 (c.totalPropMat 0) :=
    one_lt_matNorm2_of_upper_tri_entries h00 h10 (h01 hN).ne'
  rw [lyapunovExponent_def]
  exact mul_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hN)) (Real.log_pos hnorm)

/-- Boundary exception at the lowest mode $\lambda_0 = 0$: for every nonempty resonator chain,
$\lambda_0 = 0 \le 3/2$ has a spatially constant nonzero eigenvector $\bm{u}_0$, yet strictly
positive Lyapunov exponent $L(0) > 0$. -/
theorem zero_mode_bulkLocalised_boundary_exception {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) :
    capacitanceEigenvalue c ⟨0, hN⟩ = 0 ∧
      capacitanceEigenvalue c ⟨0, hN⟩ ≤ 3 / 2 ∧
      IsBulkLocalised c 0 ∧
      (∀ j : Fin N, capacitanceEigenvector c ⟨0, hN⟩ j =
        capacitanceEigenvector c ⟨0, hN⟩ ⟨0, hN⟩) ∧
      capacitanceEigenvector c ⟨0, hN⟩ ⟨0, hN⟩ ≠ 0 :=
  ⟨capacitanceEigenvalue_zero hN c,
   by rw [capacitanceEigenvalue_zero hN c]; norm_num,
   lyapunovExponent_zero_pos hN c,
   fun j ↦ capacitanceEigenvector_zero_apply hN c j,
   capacitanceEigenvector_apply_zero_ne_zero hN c ⟨0, hN⟩⟩

/-! ### Non-Strict-Positivity Erratum Witness for the Symmetrised Lyapunov Exponent -/

private lemma monomer_blockSymmPropMat (gamma lam : ℝ) :
    blockSymmPropMat (standardMonomerBlock gamma) lam =
      Matrix.of ![![Real.exp gamma * (1 - 4 * lam / zeta (2 * gamma)), 2 * Real.exp (-gamma)],
                  ![-2 * Real.exp gamma * lam / zeta (2 * gamma), Real.exp (-gamma)]] := by
  rw [blockSymmPropMat_def, ResonatorChain.totalSymmPropMat_def]
  change (standardMonomerBlock gamma).chain.symmPropPrefix lam 1 = _
  rw [ResonatorChain.symmPropPrefix_succ]
  simp only [standardMonomerBlock_len, zero_lt_one, ↓reduceDIte,
    ResonatorChain.symmPropPrefix_zero, Matrix.mul_one, ResonatorChain.symmPropMatAt_def,
    symmPropMat_def, propMat_def, standardMonomerBlock_speed, standardMonomerBlock_ell,
    standardMonomerBlock_spacing, standardMonomerBlock_gamma]
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  have h1 : (1 / 2 : ℝ) * gamma * 2 = gamma := by ring
  have h2 : gamma * 2 = 2 * gamma := by ring
  have h3 : Real.exp gamma * Real.exp (-gamma * 2) = Real.exp (-gamma) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  have hz : zeta (2 * gamma) ≠ 0 := zeta_ne_zero _
  refine ⟨⟨by field_simp [hz]; ring, by linear_combination 2 * h3⟩, ?_, h3⟩
  field_simp [hz]

/-- Counterexample showing that the symmetrised Lyapunov exponent is not strictly positive in
general: for any $\gamma \in \mathbb{R}$ and $k \ge 1$, a $2k$-block periodic chain of standard
monomer blocks at $\lambda = \frac{1 + e^{-2\gamma}}{4}\zeta(2\gamma) > 0$ satisfies
$\mathrm{tr}\,\tilde{P}_{B_{\mathrm{monomer}}}(\lambda) = 0$ and
$\tilde{L}(\lambda) = 0$. -/
theorem symmLyapunovExponent_eq_zero_of_monomer_pair (gamma : ℝ) {k : ℕ} (_hk : 1 ≤ k) :
    let B := standardMonomerBlock gamma
    let lam : ℝ := ((1 + Real.exp (-2 * gamma)) / 4) * zeta (2 * gamma)
    let c := unrollFiniteBlocks (fun _ : Fin 1 ↦ B) (fun _ : Fin (2 * k) ↦ 0)
    0 < lam ∧ (blockSymmPropMat B lam).trace = 0 ∧ symmLyapunovExponent c lam = 0 := by
  dsimp only
  set B := standardMonomerBlock gamma
  set lam : ℝ := ((1 + Real.exp (-2 * gamma)) / 4) * zeta (2 * gamma)
  set c := unrollFiniteBlocks (fun _ : Fin 1 ↦ B) (fun _ : Fin (2 * k) ↦ 0)
  have hz_pos : 0 < zeta (2 * gamma) := zeta_pos (2 * gamma)
  have hlam_pos : 0 < lam := by
    dsimp [lam]; exact mul_pos (div_pos (by positivity) (by norm_num)) hz_pos
  have htr0 : (blockSymmPropMat B lam).trace = 0 := by
    rw [monomer_blockSymmPropMat, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hdiv : 4 * lam / zeta (2 * gamma) = 1 + Real.exp (-2 * gamma) := by
      dsimp [lam]; field_simp [hz_pos.ne']
    rw [hdiv]
    have hexp : Real.exp gamma * Real.exp (-2 * gamma) = Real.exp (-gamma) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -hexp
  have hsq : blockSymmPropMat B lam ^ 2 = -1 := by
    rw [sq_eq_trace_smul_sub_one (det_blockSymmPropMat B lam), htr0, zero_smul, zero_sub]
  have hpow : blockSymmPropMat B lam ^ (2 * k) =
      ((-1 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [pow_mul, hsq]
    clear htr0 hsq _hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_assoc, mul_neg_one, smul_neg, ← neg_smul, pow_succ',
        neg_one_mul]
  have hnorm : matNorm2 (c.totalSymmPropMat lam) = 1 := by
    dsimp [c]
    rw [totalSymmPropMat_periodic, hpow, matNorm2_smul, matNorm2_one_fin_two, mul_one]
    simp
  refine ⟨hlam_pos, htr0, ?_⟩
  rw [symmLyapunovExponent_def, hnorm, Real.log_one, mul_zero]

/-! ### Strong Law of Large Numbers for Nonreciprocal Block Phases -/

/-- Total nonreciprocal phase $\sum_{k=1}^{\mathrm{len}(B)} \gamma_k(B)\ell_k(B)$ of a block. -/
def blockPhase (B : ResonatorBlock) : ℝ :=
  ∑ k : Fin B.len, B.chain.gamma k * B.chain.ell k

lemma blockPhase_def (B : ResonatorBlock) :
    blockPhase B = ∑ k : Fin B.len, B.chain.gamma k * B.chain.ell k := by rfl

private def blockResonatorEquiv {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) :
    Fin (totalResonators blocks chi) ≃ Σ j : Fin M, Fin (blocks (chi j)).len where
  toFun := locateBlockResonator blocks chi
  invFun p := ⟨blockOffset blocks chi p.1 + p.2.1,
    lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _)
      (blockOffset_add_len_le_totalResonators blocks chi p.1)⟩
  left_inv i := by
    ext
    exact (locateBlockResonator_spec blocks chi i).symm
  right_inv p := by
    rcases p with ⟨j, k⟩
    exact locateBlockResonator_offset_add blocks chi j k

/-- Exact block-sum formula for `nonreciprocalDecayAvg` along an unrolled finite block
sequence. -/
theorem nonreciprocalDecayAvg_unrollFiniteBlocks {D M : ℕ}
    (blocks : Fin D → ResonatorBlock) (chi : FiniteBlockSeq D M) :
    nonreciprocalDecayAvg (unrollFiniteBlocks blocks chi) =
      (∑ j : Fin M, blockPhase (blocks (chi j))) / (2 * (totalResonators blocks chi : ℝ)) := by
  rw [nonreciprocalDecayAvg_def, one_div_mul_eq_div]
  congr 1
  have hsum : ∑ i : Fin (totalResonators blocks chi),
      (unrollFiniteBlocks blocks chi).gamma i * (unrollFiniteBlocks blocks chi).ell i =
      ∑ p : Σ j : Fin M, Fin (blocks (chi j)).len,
        (blocks (chi p.1)).chain.gamma p.2 * (blocks (chi p.1)).chain.ell p.2 :=
    Fintype.sum_equiv (blockResonatorEquiv blocks chi) _ _ fun i ↦ by
      simp [blockResonatorEquiv]
  rw [hsum, Fintype.sum_sigma]
  rfl

/-- Periodic nonreciprocal decay average equals $\mathrm{blockPhase}(B) / (2\,\mathrm{len}(B))$
for every nonempty repetition count $M > 0$. -/
theorem nonreciprocalDecayAvg_periodic (B : ResonatorBlock) {M : ℕ} (hM : 0 < M) :
    nonreciprocalDecayAvg (unrollFiniteBlocks (fun _ : Fin 1 ↦ B) (fun _ : Fin M ↦ 0)) =
      blockPhase B / (2 * (B.len : ℝ)) := by
  rw [nonreciprocalDecayAvg_unrollFiniteBlocks, totalResonators_periodic]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hlen_ne : (B.len : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr B.len_pos.ne'
  field_simp [hM_ne, hlen_ne]

private lemma sum_truncIdx_split {D : ℕ} (chi : BiInfiniteBlockSeq D) (f : Fin D → ℝ) (M : ℕ) :
    ∑ j : Fin (2 * M + 1), f (truncateBlockSeq M chi j) =
      f (chi 0) +
        (∑ t ∈ Finset.range M, f (chi ((t : ℤ) + 1))) +
        (∑ t ∈ Finset.range M, f (chi (-((t : ℤ) + 1)))) := by
  have htrunc : ∀ r : Fin (2 * M + 1), truncIdx M r = (r : ℤ) - (M : ℤ) := fun _ ↦ rfl
  simp_rw [truncateBlockSeq_apply, htrunc]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ f (chi ((r : ℤ) - (M : ℤ)))) (2 * M + 1)]
  rw [show 2 * M + 1 = M + (M + 1) by omega, Finset.sum_range_add]
  have hneg : ∑ r ∈ Finset.range M, f (chi ((r : ℤ) - (M : ℤ))) =
      ∑ t ∈ Finset.range M, f (chi (-((t : ℤ) + 1))) := by
    rw [← Finset.sum_range_reflect (fun r ↦ f (chi ((r : ℤ) - (M : ℤ)))) M]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htM : t < M := Finset.mem_range.mp ht
    congr 2
    omega
  have hpos : ∑ s ∈ Finset.range (M + 1), f (chi (((M + s : ℕ) : ℤ) - (M : ℤ))) =
      f (chi 0) + ∑ t ∈ Finset.range M, f (chi ((t : ℤ) + 1)) := by
    have hshift : ∀ s : ℕ, (((M + s : ℕ) : ℤ) - (M : ℤ)) = (s : ℤ) := fun s ↦ by omega
    simp_rw [hshift]
    rw [Finset.sum_range_succ']
    simp only [CharP.cast_eq_zero, add_comm]
    refine congrArg (f (chi 0) + ·) (Finset.sum_congr rfl fun t _ ↦ by push_cast; rfl)
  rw [hneg, hpos]
  ring

/-- Almost sure strong law of large numbers for additive block statistics along truncated i.i.d.
bi-infinite sequences. -/
theorem ae_tendsto_truncateBlockSeq_avg {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {D : ℕ} {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d)
    {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d))
    (f : Fin D → ℝ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun M : ℕ ↦ (∑ j : Fin (2 * M + 1), f (truncateBlockSeq M (chi ω) j)) /
        ((2 * M + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (∑ d : Fin D, p d * f d)) := by
  let phi : FiniteBlockSeq D 1 → ℝ := fun tau ↦ f (tau 0)
  have hdisj_pos : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≠ t₂ → ∀ r₁ r₂ : Fin 1,
      ((t₁ : ℤ) + 1) + (r₁ : ℕ) ≠ ((t₂ : ℤ) + 1) + (r₂ : ℕ) := by
    intro t₁ t₂ hne r₁ r₂ h
    fin_cases r₁; fin_cases r₂
    exact hne (by omega)
  have hdisj_neg : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≠ t₂ → ∀ r₁ r₂ : Fin 1,
      (-((t₁ : ℤ) + 1)) + (r₁ : ℕ) ≠ (-((t₂ : ℤ) + 1)) + (r₂ : ℕ) := by
    intro t₁ t₂ hne r₁ r₂ h
    fin_cases r₁; fin_cases r₂
    exact hne (by omega)
  have hmean : ∑ tau : FiniteBlockSeq D 1, macroWeight p tau * phi tau =
      ∑ d : Fin D, p d * f d := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ fun tau ↦ ?_
    simp [macroWeight_def, phi]
  have hpos := ae_tendsto_macro_avg μ hp_nonneg hmeas hindep hlaw
    (fun t : ℕ ↦ (t : ℤ) + 1) hdisj_pos phi
  have hneg := ae_tendsto_macro_avg μ hp_nonneg hmeas hindep hlaw
    (fun t : ℕ ↦ -((t : ℤ) + 1)) hdisj_neg phi
  rw [hmean] at hpos hneg
  have hhalf : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) / ((2 * M + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hinv_nat : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv : Filter.Tendsto (fun M : ℕ ↦ ((2 : ℝ) + ((M : ℝ))⁻¹)⁻¹)
        Filter.atTop (nhds ((2 + 0)⁻¹ : ℝ)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).add hinv_nat).inv₀ (by norm_num)
    have hinv' : Filter.Tendsto (fun M : ℕ ↦ ((2 : ℝ) + ((M : ℝ))⁻¹)⁻¹)
        Filter.atTop (nhds (1 / 2 : ℝ)) := by simpa using hinv
    refine hinv'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hMpos.ne']
  have hzero_den : Filter.Tendsto (fun M : ℕ ↦ ((2 * M + 1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun M hM ↦ le_trans hN.le ?_⟩
    exact_mod_cast (by omega : N ≤ 2 * M + 1)
  filter_upwards [hpos, hneg] with ω hω_pos hω_neg
  have hc0 : Filter.Tendsto (fun M : ℕ ↦ f (chi ω 0) / ((2 * M + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hzero_den
  have hcomb : Filter.Tendsto (fun M : ℕ ↦
      f (chi ω 0) / ((2 * M + 1 : ℕ) : ℝ) +
        ((M : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) *
          ((∑ t ∈ Finset.range M, f (chi ω ((t : ℤ) + 1))) / (M : ℝ)) +
        ((M : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) *
          ((∑ t ∈ Finset.range M, f (chi ω (-((t : ℤ) + 1)))) / (M : ℝ)))
      Filter.atTop (nhds (0 + (1 / 2 : ℝ) * (∑ d : Fin D, p d * f d) +
        (1 / 2 : ℝ) * (∑ d : Fin D, p d * f d))) :=
    (hc0.add (hhalf.mul hω_pos)).add (hhalf.mul hω_neg)
  have hlim_eq : 0 + (1 / 2 : ℝ) * (∑ d : Fin D, p d * f d) +
      (1 / 2 : ℝ) * (∑ d : Fin D, p d * f d) = ∑ d : Fin D, p d * f d := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_truncIdx_split (chi ω) f M]
  have hrpos : ∀ t ∈ Finset.range M,
      phi (fun _ : Fin 1 ↦ chi ω (((t : ℤ) + 1) + ((0 : Fin 1) : ℕ))) =
        f (chi ω ((t : ℤ) + 1)) := fun _ _ ↦ by simp [phi]
  have hrneg : ∀ t ∈ Finset.range M,
      phi (fun _ : Fin 1 ↦ chi ω (-((t : ℤ) + 1) + ((0 : Fin 1) : ℕ))) =
        f (chi ω (-((t : ℤ) + 1))) := fun _ _ ↦ by simp [phi]
  simp_rw [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, add_zero] at hrpos hrneg ⊢
  field_simp [hM_ne, hden_ne]

/-- Almost sure convergence of the nonreciprocal decay average along truncated i.i.d. block
sequences. -/
theorem ae_tendsto_nonreciprocalDecayAvg {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {D : ℕ} (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun M : ℕ ↦
        nonreciprocalDecayAvg (unrollFiniteBlocks blocks (truncateBlockSeq M (chi ω))))
      Filter.atTop
      (nhds ((∑ d : Fin D, p d * blockPhase (blocks d)) /
        (2 * ∑ d : Fin D, p d * ((blocks d).len : ℝ)))) := by
  have hnum := ae_tendsto_truncateBlockSeq_avg μ hp_nonneg hmeas hindep hlaw
    (fun d ↦ blockPhase (blocks d))
  have hden := ae_tendsto_truncateBlockSeq_avg μ hp_nonneg hmeas hindep hlaw
    (fun d ↦ ((blocks d).len : ℝ))
  have hden_ge : 1 ≤ ∑ d : Fin D, p d * ((blocks d).len : ℝ) := by
    calc (1 : ℝ) = ∑ d : Fin D, p d * 1 := by simp [hp_sum]
      _ ≤ ∑ d : Fin D, p d * ((blocks d).len : ℝ) :=
          Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
            (Nat.one_le_cast.mpr (blocks d).len_pos) (hp_nonneg d)
  have hden_ne : 2 * ∑ d : Fin D, p d * ((blocks d).len : ℝ) ≠ 0 := by linarith
  filter_upwards [hnum, hden] with ω hω_num hω_den
  have hquot := hω_num.div (tendsto_const_nhds.mul hω_den) hden_ne
  refine hquot.congr' (Filter.Eventually.of_forall fun M ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [nonreciprocalDecayAvg_unrollFiniteBlocks]
  have h2M_ne : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [totalResonators_def, Nat.cast_sum]
  field_simp [h2M_ne]

/-- Specialization of the nonreciprocal decay strong law to the standard monomer--dimer family
`standardBlocks gamma`, yielding limit $\gamma / (2 - p_0)$ (and $\frac{2}{3}\gamma$ when
$p_0 = \frac{1}{2}$). -/
theorem ae_tendsto_nonreciprocalDecayAvg_standardBlocks {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (gamma : ℝ) {p : Fin 2 → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {chi : Ω → BiInfiniteBlockSeq 2}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin 2), μ {ω | chi ω m = d} = ENNReal.ofReal (p d)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun M : ℕ ↦
        nonreciprocalDecayAvg
          (unrollFiniteBlocks (standardBlocks gamma) (truncateBlockSeq M (chi ω))))
      Filter.atTop (nhds (gamma / (2 - p 0))) := by
  have hbase := ae_tendsto_nonreciprocalDecayAvg μ (standardBlocks gamma) hp_nonneg hp_sum
    hmeas hindep hlaw
  have hp0_le : p 0 ≤ 1 := by
    rw [Fin.sum_univ_two] at hp_sum
    linarith [hp_nonneg 1]
  have hden_ne : 2 - p 0 ≠ 0 := by linarith
  have hnum_eq : ∑ d : Fin 2, p d * blockPhase (standardBlocks gamma d) = 2 * gamma := by
    have hphase : ∀ d : Fin 2, blockPhase (standardBlocks gamma d) = 2 * gamma := fun d ↦ by
      rw [blockPhase_def, standardBlocks_phase_eq]
    simp_rw [hphase, ← Finset.sum_mul, hp_sum, one_mul]
  have hden_eq : ∑ d : Fin 2, p d * ((standardBlocks gamma d).len : ℝ) = 2 - p 0 := by
    rw [Fin.sum_univ_two] at hp_sum ⊢
    simp only [standardBlocks_zero, standardMonomerBlock_len, Nat.cast_one, mul_one,
      standardBlocks_one, standardDimerBlock_len, Nat.cast_ofNat]
    linarith
  have hlim_eq : (∑ d : Fin 2, p d * blockPhase (standardBlocks gamma d)) /
      (2 * ∑ d : Fin 2, p d * ((standardBlocks gamma d).len : ℝ)) = gamma / (2 - p 0) := by
    rw [hnum_eq, hden_eq]
    field_simp [hden_ne]
  rwa [hlim_eq] at hbase

end Papers.arxiv_2507_02096
