module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tserendorj Batbold, "On the $\ell_p$ and
   $\ell_{p,q}$ norms of Cauchy-Toeplitz matrices", arXiv:2501.17566 (v1),
   https://arxiv.org/abs/2501.17566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cauchy–Toeplitz Matrices, Mixed $\ell_{p,q}$ Norms, Power Means, and $\ell_p$ Monotonicity

This module establishes the foundational definitions and inequalities for the formalization of
Tserendorj Batbold's bounds on the $\ell_p$ and $\ell_{p,q}$ norms of Cauchy–Toeplitz matrices in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_17566.generalCauchyToeplitz` and
  `Papers.arxiv_2501_17566.cauchyToeplitz`: the general Cauchy–Toeplitz matrix
  $[1 / (g + (i - j) h)]_{i,j=1}^n$ and its canonical specialization
  $T_n = [2 / (1 + 2(i - j))]_{i,j=1}^n$, together with denominator nonvanishing
  `Papers.arxiv_2501_17566.one_add_two_mul_sub_ne_zero` and principal-submatrix shift lemmas.
* `Papers.arxiv_2501_17566.matrixLpNorm`, `Papers.arxiv_2501_17566.matrixColLpNorm`,
  `Papers.arxiv_2501_17566.matrixMixedNorm`, and `Papers.arxiv_2501_17566.scaledMixedNorm`:
  entrywise $\ell_p$, column $\ell_p$, mixed $\ell_{p,q}$, and normalized $n^{-1/q} \|A\|_{p,q}$
  quantities over `ℝ≥0∞` built on Mathlib's `WithLp` / `PiLp`.
* `Papers.arxiv_2501_17566.bozkurtLowerRhs`, `Papers.arxiv_2501_17566.bozkurtUpperRhs`,
  `Papers.arxiv_2501_17566.bozkurtUpperRhsExt`,
  `Papers.arxiv_2501_17566.bozkurtConjectureUpper`,
  `Papers.arxiv_2501_17566.bozkurtConjectureLower`, and
  `Papers.arxiv_2501_17566.bozkurtConjecture`: Bozkurt's conjectured upper and lower bounds on
  $n^{-1/q} \|T_n\|_{p,q}$.
* `Papers.arxiv_2501_17566.powerMean`,
  `Papers.arxiv_2501_17566.powerMean_le_powerMean_of_lt`,
  `Papers.arxiv_2501_17566.powerMean_lt_powerMean_of_lt`,
  `Papers.arxiv_2501_17566.continuous_powerMean`,
  `Papers.arxiv_2501_17566.tendsto_powerMean_add_zero`, and
  `Papers.arxiv_2501_17566.tendsto_powerMean_atTop`: order-$r$ power means for $r \in \mathbb{R}$
  (with geometric mean at $r = 0$), non-strict and strict monotonicity, continuity across $r = 0$,
  and convergence to the maximum as $r \to +\infty$.
* `Papers.arxiv_2501_17566.sum_abs_cauchyToeplitz_rpow`,
  `Papers.arxiv_2501_17566.matrixLpNorm_cauchyToeplitz_eq`,
  `Papers.arxiv_2501_17566.scaledLpNorm_cauchyToeplitz_lt_succ`,
  `Papers.arxiv_2501_17566.scaledLpNorm_cauchyToeplitz_lt_of_lt`, and
  `Papers.arxiv_2501_17566.two_le_scaledLpNorm_cauchyToeplitz_and_le`: the diagonal summation
  formula for $\|T_n\|_p$ and strict monotonicity of $n^{-1/p} \|T_n\|_p$ in $n$.

## Source correspondence

From `main.tex` (`arXiv:2501.17566v1`):
* Display `\label{matrix}` — `generalCauchyToeplitz`, `cauchyToeplitz`, and
  `generalCauchyToeplitz_one_half_one`.
* Conjecture 1 — `bozkurtConjectureUpper`,
  `bozkurtConjectureLower`, and `bozkurtConjecture`.
* Lemma 1 — `powerMean_le_powerMean_of_lt` and `tendsto_powerMean_add_zero`
  (strengthened with `powerMean_lt_powerMean_of_lt`, `continuous_powerMean`, and
  `tendsto_powerMean_atTop`).
* Display `\label{norm}` — `sum_abs_cauchyToeplitz_rpow` and `matrixLpNorm_cauchyToeplitz_eq`.
* Theorem 1 — `scaledLpNorm_cauchyToeplitz_lt_succ`,
  `scaledLpNorm_cauchyToeplitz_lt_of_lt`, and `two_le_scaledLpNorm_cauchyToeplitz_and_le`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_17566

/-! ### 1. Cauchy–Toeplitz matrices -/

/-- The general $n \times n$ Cauchy–Toeplitz matrix with $(i, j)$-entry $1 / (g + (i - j) h)$. -/
noncomputable def generalCauchyToeplitz (n : ℕ) (g h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 1 / (g + ((i : ℝ) - (j : ℝ)) * h)

theorem generalCauchyToeplitz_def (n : ℕ) (g h : ℝ) :
    generalCauchyToeplitz n g h =
      Matrix.of fun (i j : Fin n) ↦ 1 / (g + ((i : ℝ) - (j : ℝ)) * h) := by
  rfl

@[simp]
theorem generalCauchyToeplitz_apply (n : ℕ) (g h : ℝ) (i j : Fin n) :
    generalCauchyToeplitz n g h i j = 1 / (g + ((i : ℝ) - (j : ℝ)) * h) := by
  rfl

/-- The canonical $n \times n$ Cauchy–Toeplitz matrix $T_n = [2 / (1 + 2(i - j))]_{i,j=1}^n$. -/
noncomputable def cauchyToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 2 / (1 + 2 * ((i : ℝ) - (j : ℝ)))

theorem cauchyToeplitz_def (n : ℕ) :
    cauchyToeplitz n = Matrix.of fun (i j : Fin n) ↦ 2 / (1 + 2 * ((i : ℝ) - (j : ℝ))) := by
  rfl

@[simp]
theorem cauchyToeplitz_apply (n : ℕ) (i j : Fin n) :
    cauchyToeplitz n i j = 2 / (1 + 2 * ((i : ℝ) - (j : ℝ))) := by
  rfl

/-- For any integers $a, b \in \mathbb{Z}$, the odd integer $1 + 2(a - b)$ is nonzero in
$\mathbb{R}$. -/
theorem one_add_two_mul_sub_ne_zero (a b : ℤ) : (1 : ℝ) + 2 * ((a : ℝ) - (b : ℝ)) ≠ 0 := by
  have h : (1 : ℤ) + 2 * (a - b) ≠ 0 := by omega
  exact_mod_cast h

/-- Substituting $g = 1 / 2$ and $h = 1$ in the general Cauchy–Toeplitz matrix yields $T_n$. -/
theorem generalCauchyToeplitz_one_half_one (n : ℕ) :
    generalCauchyToeplitz n (1 / 2) 1 = cauchyToeplitz n := by
  ext i j
  simp only [generalCauchyToeplitz_apply, cauchyToeplitz_apply, mul_one]
  have hne : (1 : ℝ) + 2 * ((i : ℝ) - (j : ℝ)) ≠ 0 := by
    simpa using one_add_two_mul_sub_ne_zero (i : ℤ) (j : ℤ)
  have hne' : (1 : ℝ) / 2 + ((i : ℝ) - (j : ℝ)) ≠ 0 := by
    intro h0
    apply hne
    linarith
  field_simp [hne, hne']

/-- Every diagonal entry of $T_n$ equals $2$. -/
theorem cauchyToeplitz_diag (n : ℕ) (i : Fin n) : cauchyToeplitz n i i = 2 := by
  simp

/-- Every entry of $T_n$ has absolute value at most $2$. -/
theorem abs_cauchyToeplitz_le_two (n : ℕ) (i j : Fin n) : |cauchyToeplitz n i j| ≤ 2 := by
  rw [cauchyToeplitz_apply, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hz : (1 : ℤ) ≤ |1 + 2 * ((i : ℤ) - (j : ℤ))| := by
    have hne : (1 : ℤ) + 2 * ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
    exact Int.one_le_abs hne
  have hreal : (1 : ℝ) ≤ |(1 : ℝ) + 2 * ((i : ℝ) - (j : ℝ))| := by
    have hcast : ((|1 + 2 * ((i : ℤ) - (j : ℤ))| : ℤ) : ℝ) =
        |(1 : ℝ) + 2 * ((i : ℝ) - (j : ℝ))| := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hz
  exact div_le_self zero_le_two hreal

/-- Shifting both indices by `Fin.succ` in $T_{n+1}$ recovers $T_n$. -/
theorem cauchyToeplitz_succ_succ (n : ℕ) (i j : Fin n) :
    cauchyToeplitz (n + 1) i.succ j.succ = cauchyToeplitz n i j := by
  simp only [cauchyToeplitz_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Embedding both indices by `Fin.castSucc` in $T_{n+1}$ recovers $T_n$. -/
theorem cauchyToeplitz_castSucc_castSucc (n : ℕ) (i j : Fin n) :
    cauchyToeplitz (n + 1) i.castSucc j.castSucc = cauchyToeplitz n i j := by
  simp [Fin.val_castSucc]

/-! ### 2. Matrix $\ell_p$ and $\ell_{p,q}$ norms -/

private lemma piLp_norm_nonneg (p : ℝ≥0∞) {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    0 ≤ ‖WithLp.toLp p f‖ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup]
      exact Real.iSup_nonneg fun i ↦ norm_nonneg _
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hpt)]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The entrywise $\ell_p$ norm (for $1 \le p \le \infty$, and totalized via `PiLp` for all
$p \in [0, \infty]$) of a finite real matrix $A$. -/
noncomputable def matrixLpNorm (p : ℝ≥0∞) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖WithLp.toLp p (fun ij : m × n ↦ A ij.1 ij.2)‖

theorem matrixLpNorm_def (p : ℝ≥0∞) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matrixLpNorm p A = ‖WithLp.toLp p (fun ij : m × n ↦ A ij.1 ij.2)‖ := by
  rfl

/-- The entrywise $\ell_p$ norm of any finite real matrix is nonnegative. -/
theorem matrixLpNorm_nonneg (p : ℝ≥0∞) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : 0 ≤ matrixLpNorm p A :=
  piLp_norm_nonneg p _

/-- For finite $p > 0$, the entrywise $\ell_p$ norm equals
$(\sum_i \sum_j |A_{ij}|^p)^{1/p}$. -/
theorem matrixLpNorm_ofReal_eq_sum {p : ℝ} (hp : 0 < p) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matrixLpNorm (ENNReal.ofReal p) A = (∑ i : m, ∑ j : n, |A i j| ^ p) ^ (1 / p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [matrixLpNorm_def, PiLp.norm_eq_sum hp', ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  rw [Fintype.sum_prod_type]

/-- For nonempty index types, the entrywise $\ell_\infty$ norm equals $\max_{i,j} |A_{ij}|$. -/
theorem matrixLpNorm_top_eq_sup' {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (A : Matrix m n ℝ) :
    matrixLpNorm ⊤ A = Finset.univ.sup' Finset.univ_nonempty (fun ij : m × n ↦ |A ij.1 ij.2|) := by
  rw [matrixLpNorm_def, PiLp.norm_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]
  rfl

/-- The $\ell_p$ norm of the $j$-th column of a matrix $A$. -/
noncomputable def matrixColLpNorm (p : ℝ≥0∞) {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (j : n) : ℝ :=
  ‖WithLp.toLp p (fun i : m ↦ A i j)‖

theorem matrixColLpNorm_def (p : ℝ≥0∞) {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (j : n) :
    matrixColLpNorm p A j = ‖WithLp.toLp p (fun i : m ↦ A i j)‖ := by
  rfl

/-- Every column $\ell_p$ norm of a matrix is nonnegative. -/
theorem matrixColLpNorm_nonneg (p : ℝ≥0∞) {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (j : n) : 0 ≤ matrixColLpNorm p A j :=
  piLp_norm_nonneg p _

/-- For finite $p > 0$, the $j$-th column $\ell_p$ norm equals $(\sum_i |A_{ij}|^p)^{1/p}$. -/
theorem matrixColLpNorm_ofReal_eq_sum {p : ℝ} (hp : 0 < p) {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (j : n) :
    matrixColLpNorm (ENNReal.ofReal p) A j = (∑ i : m, |A i j| ^ p) ^ (1 / p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [matrixColLpNorm_def, PiLp.norm_eq_sum hp', ENNReal.toReal_ofReal hp.le]
  rfl

/-- For a nonempty row index type, the $j$-th column $\ell_\infty$ norm equals $\max_i |A_{ij}|$. -/
theorem matrixColLpNorm_top_eq_sup' {m n : Type*} [Fintype m] [Nonempty m]
    (A : Matrix m n ℝ) (j : n) :
    matrixColLpNorm ⊤ A j = Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ |A i j|) := by
  rw [matrixColLpNorm_def, PiLp.norm_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]
  rfl

/-- For $1 \le p \le \infty$, every column of $T_n$ has $\ell_p$ norm at least $2$. -/
theorem two_le_matrixColLpNorm_cauchyToeplitz {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (j : Fin n) :
    2 ≤ matrixColLpNorm p (cauchyToeplitz n) j := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h := PiLp.norm_apply_le (WithLp.toLp p fun i : Fin n ↦ cauchyToeplitz n i j) j
  simpa [matrixColLpNorm_def, PiLp.toLp_apply, cauchyToeplitz_diag] using h

/-- For $1 \le p \le \infty$, every column of $T_n$ has strictly positive $\ell_p$ norm. -/
theorem matrixColLpNorm_cauchyToeplitz_pos {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (j : Fin n) :
    0 < matrixColLpNorm p (cauchyToeplitz n) j :=
  lt_of_lt_of_le two_pos (two_le_matrixColLpNorm_cauchyToeplitz hp j)

@[simp]
theorem matrixColLpNorm_top_cauchyToeplitz {n : ℕ} (j : Fin n) :
    matrixColLpNorm ⊤ (cauchyToeplitz n) j = 2 := by
  have : Nonempty (Fin n) := ⟨j⟩
  refine le_antisymm ?_ (two_le_matrixColLpNorm_cauchyToeplitz le_top j)
  rw [matrixColLpNorm_top_eq_sup']
  exact Finset.sup'_le _ _ fun i _ ↦ abs_cauchyToeplitz_le_two n i j

/-- The mixed $\ell_{p,q}$ norm $\|A\|_{p,q}$ of a finite real matrix $A$, defined as the $\ell_q$
norm of the vector of column $\ell_p$ norms. -/
noncomputable def matrixMixedNorm (p q : ℝ≥0∞) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖WithLp.toLp q (fun j : n ↦ WithLp.toLp p (fun i : m ↦ A i j))‖

theorem matrixMixedNorm_def (p q : ℝ≥0∞) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matrixMixedNorm p q A = ‖WithLp.toLp q (fun j : n ↦ WithLp.toLp p (fun i : m ↦ A i j))‖ := by
  rfl

/-- The mixed $\ell_{p,q}$ norm equals the `PiLp` $q$-norm of the real vector of column $\ell_p$
norms. -/
theorem matrixMixedNorm_eq_toLp_col (p q : ℝ≥0∞) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matrixMixedNorm p q A = ‖WithLp.toLp q (matrixColLpNorm p A)‖ := by
  have hcol : ∀ j : n, ‖WithLp.toLp p (fun i : m ↦ A i j)‖ = ‖matrixColLpNorm p A j‖ := fun j ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (matrixColLpNorm_nonneg p A j), matrixColLpNorm_def]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [matrixMixedNorm_def, PiLp.norm_eq_card, hcol]
  · rcases eq_or_ne q ⊤ with rfl | hqt
    · simp only [matrixMixedNorm_def, PiLp.norm_eq_ciSup, hcol]
    · have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
      simp only [matrixMixedNorm_def, PiLp.norm_eq_sum hq', hcol]

/-- For finite $p, q > 0$, the mixed $\ell_{p,q}$ norm equals
$(\sum_j (\sum_i |A_{ij}|^p)^{q/p})^{1/q}$. -/
theorem matrixMixedNorm_ofReal_eq_sum {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) A =
      (∑ j : n, (∑ i : m, |A i j| ^ p) ^ (q / p)) ^ (1 / q) := by
  have hq' : 0 < (ENNReal.ofReal q).toReal := by simpa [ENNReal.toReal_ofReal hq.le] using hq
  rw [matrixMixedNorm_eq_toLp_col, PiLp.norm_eq_sum hq', ENNReal.toReal_ofReal hq.le]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_of_nonneg (matrixColLpNorm_nonneg _ A j),
    matrixColLpNorm_ofReal_eq_sum hp,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_eq_div]

/-- For $q = 1$, the mixed $\ell_{p,1}$ norm is the sum of the column $\ell_p$ norms. -/
theorem matrixMixedNorm_one_right_eq_sum (p : ℝ≥0∞) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matrixMixedNorm p 1 A = ∑ j : n, matrixColLpNorm p A j := by
  rw [matrixMixedNorm_eq_toLp_col, PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_of_nonneg (matrixColLpNorm_nonneg p A j)]

/-- For $q = \infty$ and a nonempty column index type, the mixed $\ell_{p,\infty}$ norm is the
maximum column $\ell_p$ norm. -/
theorem matrixMixedNorm_top_right_eq_sup' (p : ℝ≥0∞) {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] (A : Matrix m n ℝ) :
    matrixMixedNorm p ⊤ A = Finset.univ.sup' Finset.univ_nonempty (matrixColLpNorm p A) := by
  rw [matrixMixedNorm_eq_toLp_col, PiLp.norm_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_of_nonneg (matrixColLpNorm_nonneg p A j)]

@[simp]
theorem matrixMixedNorm_self_eq_matrixLpNorm {p : ℝ≥0∞} (hp : p ≠ 0)
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixMixedNorm p p A = matrixLpNorm p A := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · cases isEmpty_or_nonempty m
    · simp [matrixMixedNorm_def, matrixLpNorm_def, PiLp.norm_eq_ciSup]
    · cases isEmpty_or_nonempty n
      · simp [matrixMixedNorm_def, matrixLpNorm_def, PiLp.norm_eq_ciSup]
      · rw [matrixMixedNorm_top_right_eq_sup', matrixLpNorm_top_eq_sup']
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun j _ ↦ ?_
          rw [matrixColLpNorm_top_eq_sup']
          exact Finset.sup'_le _ _ fun i _ ↦
            Finset.le_sup' (fun ij : m × n ↦ |A ij.1 ij.2|) (Finset.mem_univ (i, j))
        · refine Finset.sup'_le _ _ fun ij _ ↦ ?_
          refine le_trans ?_ (Finset.le_sup' (matrixColLpNorm ⊤ A) (Finset.mem_univ ij.2))
          rw [matrixColLpNorm_top_eq_sup']
          exact Finset.le_sup' (fun i : m ↦ |A i ij.2|) (Finset.mem_univ ij.1)
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp hpt
    rw [matrixMixedNorm_eq_toLp_col, matrixLpNorm_def, PiLp.norm_eq_sum hr, PiLp.norm_eq_sum hr]
    simp only [Real.norm_eq_abs]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_of_nonneg (matrixColLpNorm_nonneg p A j), matrixColLpNorm_def, PiLp.norm_eq_sum hr]
    simp only [Real.norm_eq_abs]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hr.ne', Real.rpow_one]

/-- The size-normalized mixed norm $n^{-1/q} \|A\|_{p,q}$ of an $n \times n$ matrix $A$. -/
noncomputable def scaledMixedNorm (p q : ℝ≥0∞) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) ^ (-(q⁻¹).toReal) * matrixMixedNorm p q A

theorem scaledMixedNorm_def (p q : ℝ≥0∞) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledMixedNorm p q A = (n : ℝ) ^ (-(q⁻¹).toReal) * matrixMixedNorm p q A := by
  rfl

/-- For finite $q > 0$, the normalized mixed norm equals $n^{-1/q} \|A\|_{p,q}$. -/
theorem scaledMixedNorm_ofReal_right (p : ℝ≥0∞) {q : ℝ} (hq : 0 < q) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledMixedNorm p (ENNReal.ofReal q) A =
      (n : ℝ) ^ (-(1 / q)) * matrixMixedNorm p (ENNReal.ofReal q) A := by
  rw [scaledMixedNorm_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le, one_div]

@[simp]
theorem scaledMixedNorm_top_right (p : ℝ≥0∞) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledMixedNorm p ⊤ A = matrixMixedNorm p ⊤ A := by
  simp [scaledMixedNorm_def]

/-- For $q = 1$, the normalized mixed norm equals $n^{-1} \|A\|_{p,1}$. -/
theorem scaledMixedNorm_one_right (p : ℝ≥0∞) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledMixedNorm p 1 A = (n : ℝ)⁻¹ * matrixMixedNorm p 1 A := by
  simp [scaledMixedNorm_def, Real.rpow_neg_one]

/-- For $n \ge 1$ and $1 \le q \le \infty$, the normalized mixed norm $n^{-1/q} \|T_n\|_{\infty,q}$
equals $2$. -/
theorem scaledMixedNorm_top_left_cauchyToeplitz {n : ℕ} (hn : 1 ≤ n) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    scaledMixedNorm ⊤ q (cauchyToeplitz n) = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcol : matrixColLpNorm ⊤ (cauchyToeplitz n) = Function.const (Fin n) (2 : ℝ) := by
    ext j
    simp
  rw [scaledMixedNorm_def, matrixMixedNorm_eq_toLp_col, hcol, PiLp.norm_toLp_const']
  simp only [Fintype.card_fin, NNReal.coe_natCast, one_div, Real.norm_ofNat]
  rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]

/-! ### 3. Bozkurt bounds and conjecture -/

/-- Bozkurt's proposed lower-bound expression $4 (1 / (2^p - 1))^{1/p}$. -/
noncomputable def bozkurtLowerRhs (p : ℝ) : ℝ :=
  4 * (1 / ((2 : ℝ) ^ p - 1)) ^ (1 / p)

theorem bozkurtLowerRhs_def (p : ℝ) :
    bozkurtLowerRhs p = 4 * (1 / ((2 : ℝ) ^ p - 1)) ^ (1 / p) := by
  rfl

/-- Bozkurt's proposed upper-bound expression $4 (1 / 2 + 1 / (2^p - 1))^{1/p}$. -/
noncomputable def bozkurtUpperRhs (p : ℝ) : ℝ :=
  4 * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) ^ (1 / p)

theorem bozkurtUpperRhs_def (p : ℝ) :
    bozkurtUpperRhs p = 4 * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) ^ (1 / p) := by
  rfl

@[simp]
theorem bozkurtUpperRhs_one : bozkurtUpperRhs 1 = 6 := by
  norm_num [bozkurtUpperRhs_def]

@[simp]
theorem bozkurtLowerRhs_one : bozkurtLowerRhs 1 = 4 := by
  norm_num [bozkurtLowerRhs_def]

/-- Extension of Bozkurt's upper-bound expression to $p \in [0, \infty]$, taking its limiting value
$4$ at $p = \infty$. -/
noncomputable def bozkurtUpperRhsExt (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 4 else bozkurtUpperRhs p.toReal

theorem bozkurtUpperRhsExt_def (p : ℝ≥0∞) :
    bozkurtUpperRhsExt p = if p = ⊤ then 4 else bozkurtUpperRhs p.toReal := by
  rfl

/-- On finite nonnegative exponents $p \ge 0$, `bozkurtUpperRhsExt` agrees with
`bozkurtUpperRhs`. -/
theorem bozkurtUpperRhsExt_ofReal {p : ℝ} (hp : 0 ≤ p) :
    bozkurtUpperRhsExt (ENNReal.ofReal p) = bozkurtUpperRhs p := by
  simp [bozkurtUpperRhsExt_def, ENNReal.toReal_ofReal hp]

@[simp]
theorem bozkurtUpperRhsExt_top : bozkurtUpperRhsExt ⊤ = 4 := by
  simp [bozkurtUpperRhsExt_def]

/-- Bozkurt's upper-bound expression $4 (1/2 + 1/(2^p - 1))^{1/p}$ tends to $4$ as
$p \to +\infty$. -/
theorem tendsto_bozkurtUpperRhs_atTop :
    Filter.Tendsto bozkurtUpperRhs Filter.atTop (nhds 4) := by
  have hpow : Filter.Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ p - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1)
      (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two)
  have hinv : Filter.Tendsto (fun p : ℝ ↦ 1 / ((2 : ℝ) ^ p - 1)) Filter.atTop (nhds 0) :=
    (Filter.Tendsto.inv_tendsto_atTop hpow).congr fun p ↦ (one_div _).symm
  have hbase : Filter.Tendsto (fun p : ℝ ↦ (1 : ℝ) / 2 + 1 / ((2 : ℝ) ^ p - 1))
      Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hexp : Filter.Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hrpow : Filter.Tendsto
      (fun p : ℝ ↦ 4 * ((1 : ℝ) / 2 + 1 / ((2 : ℝ) ^ p - 1)) ^ ((1 : ℝ) / p))
      Filter.atTop (nhds 4) := by
    simpa only [Real.rpow_zero, mul_one] using (hbase.rpow hexp (Or.inl (by norm_num))).const_mul 4
  exact hrpow.congr fun p ↦ (bozkurtUpperRhs_def p).symm

/-- Upper-bound half of Bozkurt's conjecture: for all $n \ge 1$ and $1 \le q \le p \le \infty$,
$n^{-1/q} \|T_n\|_{p,q}$ is strictly bounded above by `bozkurtUpperRhsExt p`. -/
def bozkurtConjectureUpper : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (p q : ℝ≥0∞), 1 ≤ q → q ≤ p →
    scaledMixedNorm p q (cauchyToeplitz n) < bozkurtUpperRhsExt p

theorem bozkurtConjectureUpper_def :
    bozkurtConjectureUpper =
      (∀ (n : ℕ), 1 ≤ n → ∀ (p q : ℝ≥0∞), 1 ≤ q → q ≤ p →
        scaledMixedNorm p q (cauchyToeplitz n) < bozkurtUpperRhsExt p) := by
  rfl

theorem bozkurtConjectureUpper_iff :
    bozkurtConjectureUpper ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ (p q : ℝ≥0∞), 1 ≤ q → q ≤ p →
        scaledMixedNorm p q (cauchyToeplitz n) < bozkurtUpperRhsExt p := by
  rfl

/-- Lower-bound half of Bozkurt's conjecture: for all $n \ge 1$ and $1 \le p < q \le \infty$,
$n^{-1/q} \|T_n\|_{p,q}$ is bounded below by $4 (1 / (2^p - 1))^{1/p}$. -/
def bozkurtConjectureLower : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (p q : ℝ≥0∞), 1 ≤ p → p < q →
    bozkurtLowerRhs p.toReal ≤ scaledMixedNorm p q (cauchyToeplitz n)

theorem bozkurtConjectureLower_def :
    bozkurtConjectureLower =
      (∀ (n : ℕ), 1 ≤ n → ∀ (p q : ℝ≥0∞), 1 ≤ p → p < q →
        bozkurtLowerRhs p.toReal ≤ scaledMixedNorm p q (cauchyToeplitz n)) := by
  rfl

theorem bozkurtConjectureLower_iff :
    bozkurtConjectureLower ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ (p q : ℝ≥0∞), 1 ≤ p → p < q →
        bozkurtLowerRhs p.toReal ≤ scaledMixedNorm p q (cauchyToeplitz n) := by
  rfl

/-- Bozkurt's combined conjecture on the mixed $\ell_{p,q}$ norms of $T_n$. -/
def bozkurtConjecture : Prop :=
  bozkurtConjectureUpper ∧ bozkurtConjectureLower

theorem bozkurtConjecture_def :
    bozkurtConjecture = (bozkurtConjectureUpper ∧ bozkurtConjectureLower) := by
  rfl

theorem bozkurtConjecture_iff :
    bozkurtConjecture ↔ bozkurtConjectureUpper ∧ bozkurtConjectureLower := by
  rfl

/-! ### 4. Power means and their monotonicity, continuity, and limits -/

/-- The unweighted power mean $M_r(x)$ of order $r \in \mathbb{R}$ on a finite index type $\iota$,
defined as the geometric mean $(\prod_k x_k)^{1/|\iota|}$ at $r = 0$ and
$((1/|\iota|) \sum_k x_k^r)^{1/r}$ for $r \ne 0$. -/
noncomputable def powerMean (r : ℝ) {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  if r = 0 then (∏ k, x k) ^ (1 / (Fintype.card ι : ℝ))
  else ((1 / (Fintype.card ι : ℝ)) * ∑ k, x k ^ r) ^ (1 / r)

theorem powerMean_def (r : ℝ) {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    powerMean r x =
      if r = 0 then (∏ k, x k) ^ (1 / (Fintype.card ι : ℝ))
      else ((1 / (Fintype.card ι : ℝ)) * ∑ k, x k ^ r) ^ (1 / r) := by
  rfl

/-- Formula for the power mean $M_r(x)$ when $r \ne 0$. -/
theorem powerMean_of_ne_zero {r : ℝ} (hr : r ≠ 0) {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    powerMean r x = ((1 / (Fintype.card ι : ℝ)) * ∑ k, x k ^ r) ^ (1 / r) := by
  exact ite_eq_right hr

@[simp]
theorem powerMean_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    powerMean 0 x = (∏ k, x k) ^ (1 / (Fintype.card ι : ℝ)) := by
  exact ite_eq_left rfl

/-- For $n \ge 1$ and finite $q > 0$, the normalized mixed norm $n^{-1/q} \|A\|_{p,q}$ equals the
order-$q$ power mean of the column $\ell_p$ norms of $A$. -/
theorem scaledMixedNorm_eq_powerMean {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) {q : ℝ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledMixedNorm p (ENNReal.ofReal q) A = powerMean q (matrixColLpNorm p A) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : 0 < (ENNReal.ofReal q).toReal := by simpa [ENNReal.toReal_ofReal hq.le] using hq
  rw [scaledMixedNorm_ofReal_right p hq, matrixMixedNorm_eq_toLp_col, PiLp.norm_eq_sum hq',
    ENNReal.toReal_ofReal hq.le, powerMean_of_ne_zero hq.ne', Fintype.card_fin]
  have hscale : (n : ℝ) ^ (-(1 / q)) = (1 / (n : ℝ)) ^ (1 / q) := by
    rw [one_div (n : ℝ), Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
  rw [hscale, ← Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_of_nonneg (matrixColLpNorm_nonneg p A j)]

section PowerMeanProperties

variable {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}

private lemma powerMean_pos (hx : ∀ k, 0 < x k) (r : ℝ) : 0 < powerMean r x := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_ne r 0 with rfl | hr
  · rw [powerMean_zero]
    exact Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hx k) _
  · rw [powerMean_of_ne_zero hr]
    have hsum : 0 < ∑ k, x k ^ r :=
      Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hx k) r) Finset.univ_nonempty
    exact Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr hcard) hsum) _

private lemma powerMean_const {c : ℝ} (hc : 0 < c) (r : ℝ) :
    powerMean r (fun _ : ι ↦ c) = c := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_ne r 0 with rfl | hr
  · rw [powerMean_zero, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le, mul_one_div_cancel hcard.ne', Real.rpow_one]
  · rw [powerMean_of_ne_zero hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hcard.ne', one_mul, ← Real.rpow_mul hc.le, mul_one_div_cancel hr,
      Real.rpow_one]

private lemma powerMean_neg_inv (hx : ∀ k, 0 < x k) (t : ℝ) :
    powerMean (-t) (fun k ↦ (x k)⁻¹) = (powerMean t x)⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [neg_zero, powerMean_zero, Finset.prod_inv_distrib]
    exact Real.inv_rpow (Finset.prod_nonneg fun k _ ↦ (hx k).le) _
  · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
    rw [powerMean_of_ne_zero hnt, powerMean_of_ne_zero ht]
    have hterm : ∀ k : ι, (x k)⁻¹ ^ (-t) = x k ^ t := fun k ↦ by
      rw [Real.inv_rpow (hx k).le, Real.rpow_neg (hx k).le, inv_inv]
    simp_rw [hterm]
    have hnonneg : 0 ≤ (1 / (Fintype.card ι : ℝ)) * ∑ k, x k ^ t :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hx k).le t)
    rw [div_neg, Real.rpow_neg hnonneg]

private lemma powerMean_zero_le_pos (hx : ∀ k, 0 < x k) {s : ℝ} (hs : 0 < s) :
    powerMean 0 x ≤ powerMean s x := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let w : ι → ℝ := fun _ ↦ 1 / (Fintype.card ι : ℝ)
  have hw0 : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ w k := fun _ _ ↦ by positivity
  have hw1 : ∑ k ∈ (Finset.univ : Finset ι), w k = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hcard.ne']
  have hz0 : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ x k ^ s :=
    fun k _ ↦ Real.rpow_nonneg (hx k).le s
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun k ↦ x k ^ s) hw0 hw1 hz0
  have hprod : ∏ k : ι, (x k ^ s) ^ w k = (powerMean 0 x) ^ s := by
    calc
      ∏ k : ι, (x k ^ s) ^ w k = ∏ k : ι, (x k ^ w k) ^ s := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← Real.rpow_mul (hx k).le, mul_comm, Real.rpow_mul (hx k).le]
      _ = (∏ k : ι, x k ^ w k) ^ s :=
        (Real.finsetProd_rpow Finset.univ (fun k ↦ x k ^ w k)
          (fun k _ ↦ Real.rpow_nonneg (hx k).le _) s)
      _ = (powerMean 0 x) ^ s := by
        rw [powerMean_zero, ← Real.finsetProd_rpow Finset.univ x (fun k _ ↦ (hx k).le)]
  have hsum : ∑ k : ι, w k * x k ^ s = (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, x k ^ s := by
    simp [w, Finset.mul_sum]
  rw [hprod, hsum] at hamgm
  have hpos0 : 0 ≤ powerMean 0 x := (powerMean_pos hx 0).le
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos0 s) hamgm (one_div_pos.mpr hs).le
  rwa [← Real.rpow_mul hpos0, mul_one_div_cancel hs.ne', Real.rpow_one,
    ← powerMean_of_ne_zero hs.ne'] at hrpow

private lemma powerMean_lt_of_pos (hx : ∀ k, 0 < x k) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hne : ∃ i j, x i ≠ x j) : powerMean r x < powerMean s x := by
  have hs : 0 < s := hr.trans hrs
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let w : ι → ℝ := fun _ ↦ 1 / (Fintype.card ι : ℝ)
  have hw_pos : ∀ k ∈ (Finset.univ : Finset ι), 0 < w k := fun _ _ ↦ one_div_pos.mpr hcard
  have hw_sum : ∑ k ∈ (Finset.univ : Finset ι), w k = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hcard.ne']
  have hmem : ∀ k ∈ (Finset.univ : Finset ι), x k ^ r ∈ Set.Ici (0 : ℝ) :=
    fun k _ ↦ Real.rpow_nonneg (hx k).le r
  obtain ⟨i, j, hij⟩ := hne
  have hne_rpow : ∃ i ∈ (Finset.univ : Finset ι), ∃ j ∈ (Finset.univ : Finset ι),
      x i ^ r ≠ x j ^ r := by
    refine ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, fun heq ↦ hij ?_⟩
    have h1 := congrArg (fun t : ℝ ↦ t ^ (1 / r)) heq
    rwa [← Real.rpow_mul (hx i).le, ← Real.rpow_mul (hx j).le, mul_one_div_cancel hr.ne',
      Real.rpow_one, Real.rpow_one] at h1
  have hjensen := (strictConvexOn_rpow ((one_lt_div hr).mpr hrs)).map_sum_lt
    hw_pos hw_sum hmem hne_rpow
  simp only [smul_eq_mul] at hjensen
  have hbase_pos : 0 < ∑ k : ι, w k * x k ^ r :=
    Finset.sum_pos (fun k hk ↦ mul_pos (hw_pos k hk) (Real.rpow_pos_of_pos (hx k) r))
      Finset.univ_nonempty
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) hjensen (one_div_pos.mpr hs)
  have hexp : s / r * (1 / s) = 1 / r := by field_simp [hs.ne']
  rw [← Real.rpow_mul hbase_pos.le, hexp] at hrpow
  convert hrpow using 1
  · rw [powerMean_of_ne_zero hr.ne']
    simp [w, Finset.mul_sum]
  · rw [powerMean_of_ne_zero hs.ne']
    congr 1
    simp only [w, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_mul (hx k).le, mul_div_cancel₀ _ hr.ne']

/-- Strict power-mean inequality: for a non-constant family of positive reals $x$ and $r < s$,
$M_r(x) < M_s(x)$. -/
theorem powerMean_lt_powerMean_of_lt (hx : ∀ k, 0 < x k) {r s : ℝ}
    (hne : ∃ i j, x i ≠ x j) (hrs : r < s) :
    powerMean r x < powerMean s x := by
  have hzero_lt_pos : ∀ {y : ι → ℝ}, (∀ k, 0 < y k) → (∃ i j, y i ≠ y j) →
      ∀ {t : ℝ}, 0 < t → powerMean 0 y < powerMean t y := by
    intro y hy hyne t ht
    exact (powerMean_zero_le_pos hy (half_pos ht)).trans_lt
      (powerMean_lt_of_pos hy (half_pos ht) (half_lt_self ht) hyne)
  have hneg_lt_zero : ∀ {t : ℝ}, t < 0 → powerMean t x < powerMean 0 x := by
    intro t ht
    have hx' : ∀ k, 0 < (x k)⁻¹ := fun k ↦ inv_pos.mpr (hx k)
    obtain ⟨i, j, hij⟩ := hne
    have hne' : ∃ i j, (x i)⁻¹ ≠ (x j)⁻¹ := ⟨i, j, inv_injective.ne hij⟩
    have hlt := hzero_lt_pos hx' hne' (neg_pos.mpr ht)
    have h0 := powerMean_neg_inv hx 0
    simp only [neg_zero] at h0
    rw [h0, powerMean_neg_inv hx t] at hlt
    exact (inv_lt_inv₀ (powerMean_pos hx 0) (powerMean_pos hx t)).mp hlt
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hx' : ∀ k, 0 < (x k)⁻¹ := fun k ↦ inv_pos.mpr (hx k)
      obtain ⟨i, j, hij⟩ := hne
      have hne' : ∃ i j, (x i)⁻¹ ≠ (x j)⁻¹ := ⟨i, j, inv_injective.ne hij⟩
      have hlt := powerMean_lt_of_pos hx' (neg_pos.mpr hs) (neg_lt_neg hrs) hne'
      rw [powerMean_neg_inv hx s, powerMean_neg_inv hx r] at hlt
      exact (inv_lt_inv₀ (powerMean_pos hx s) (powerMean_pos hx r)).mp hlt
    · exact hneg_lt_zero hr
    · exact (hneg_lt_zero hr).trans (hzero_lt_pos hx hne hs)
  · exact hzero_lt_pos hx hne hrs
  · exact powerMean_lt_of_pos hx hr hrs hne

/-- Power-mean monotonicity: for positive reals $x$ and $r < s$, $M_r(x) \le M_s(x)$. -/
theorem powerMean_le_powerMean_of_lt (hx : ∀ k, 0 < x k) {r s : ℝ} (hrs : r < s) :
    powerMean r x ≤ powerMean s x := by
  by_cases hne : ∃ i j, x i ≠ x j
  · exact (powerMean_lt_powerMean_of_lt hx hne hrs).le
  · push Not at hne
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hconst : x = fun _ ↦ x i₀ := funext fun k ↦ hne k i₀
    rw [hconst, powerMean_const (hx i₀) r, powerMean_const (hx i₀) s]

/-- Every power mean $M_r(x)$ of positive reals is bounded above by $\max_k x_k$. -/
theorem powerMean_le_sup' (hx : ∀ k, 0 < x k) (r : ℝ) :
    powerMean r x ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM_pos : 0 < Finset.univ.sup' Finset.univ_nonempty x :=
    lt_of_lt_of_le (hx i₀) (Finset.le_sup' x (Finset.mem_univ i₀))
  let s : ℝ := max r 0 + 1
  have hrs : r < s := lt_of_le_of_lt (le_max_left r 0) (lt_add_one _)
  have hs : 0 < s := lt_of_le_of_lt (le_max_right r 0) (lt_add_one _)
  refine (powerMean_le_powerMean_of_lt hx hrs).trans ?_
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [powerMean_of_ne_zero hs.ne', ← powerMean_const (ι := ι) hM_pos s,
    powerMean_of_ne_zero hs.ne']
  refine Real.rpow_le_rpow
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hx k).le s))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (one_div_pos.mpr hcard).le)
    (one_div_pos.mpr hs).le
  exact Real.rpow_le_rpow (hx k).le (Finset.le_sup' x (Finset.mem_univ k)) hs.le

/-- For a non-constant family of positive reals $x$, every power mean $M_r(x)$ is strictly less
than $\max_k x_k$. -/
theorem powerMean_lt_sup' (hx : ∀ k, 0 < x k) (hne : ∃ i j, x i ≠ x j) (r : ℝ) :
    powerMean r x < Finset.univ.sup' Finset.univ_nonempty x :=
  (powerMean_lt_powerMean_of_lt hx hne (lt_add_one r)).trans_le (powerMean_le_sup' hx (r + 1))

/-- For positive reals $x$, the power mean $r \mapsto M_r(x)$ is continuous on all of
$\mathbb{R}$. -/
theorem continuous_powerMean (hx : ∀ k, 0 < x k) :
    Continuous (fun r : ℝ ↦ powerMean r x) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let F : ℝ → ℝ := fun r ↦ (1 / (Fintype.card ι : ℝ)) * ∑ k, x k ^ r
  have hF_pos : ∀ r, 0 < F r := fun r ↦
    mul_pos (one_div_pos.mpr hcard)
      (Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hx k) r) Finset.univ_nonempty)
  have hsum_cont : ∀ s : Finset ι, Continuous (fun r : ℝ ↦ ∑ k ∈ s, x k ^ r) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun k s hk ih ↦ ?_
    simp_rw [Finset.sum_insert hk]
    exact Continuous.add (Real.continuous_const_rpow (hx k).ne') ih
  have hF_cont : Continuous F := continuous_const.mul (hsum_cont Finset.univ)
  rw [continuous_iff_continuousAt]
  intro r₀
  rcases ne_or_eq r₀ 0 with hr₀ | rfl
  · have hcont : ContinuousAt (fun r : ℝ ↦ F r ^ (1 / r)) r₀ :=
      (hF_cont.continuousAt).rpow (continuousAt_const.div continuousAt_id hr₀)
        (Or.inl (hF_pos r₀).ne')
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hr₀] with r hr
    exact (powerMean_of_ne_zero hr x).symm
  · rw [continuousAt_iff_punctured_nhds]
    have hF0 : F 0 = 1 := by
      simp [F, Finset.sum_const, nsmul_eq_mul, hcard.ne']
    have hderivF : HasDerivAt F ((1 / (Fintype.card ι : ℝ)) * ∑ k, Real.log (x k)) 0 := by
      have hsum : HasDerivAt (fun r : ℝ ↦ ∑ k ∈ (Finset.univ : Finset ι), x k ^ r)
          (∑ k ∈ (Finset.univ : Finset ι), Real.log (x k)) 0 :=
        HasDerivAt.fun_sum fun k _ ↦ by
          simpa using (Real.hasStrictDerivAt_const_rpow (hx k) 0).hasDerivAt
      exact hsum.const_mul (1 / (Fintype.card ι : ℝ))
    have hderivLog : HasDerivAt (fun r : ℝ ↦ Real.log (F r))
        ((1 / (Fintype.card ι : ℝ)) * ∑ k, Real.log (x k)) 0 := by
      simpa [hF0] using hderivF.log (by rw [hF0]; exact one_ne_zero)
    have hslope := hderivLog.tendsto_slope_zero
    have hexp := (Real.continuous_exp.tendsto _).comp hslope
    have hlim_eq : Real.exp ((1 / (Fintype.card ι : ℝ)) * ∑ k, Real.log (x k)) =
        powerMean 0 x := by
      rw [powerMean_zero, Real.rpow_def_of_pos (Finset.prod_pos fun k _ ↦ hx k),
        Real.log_prod (fun k _ ↦ (hx k).ne'), mul_comm]
    rw [hlim_eq] at hexp
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [Function.comp_apply, zero_add, hF0, Real.log_one, sub_zero, smul_eq_mul]
    rw [powerMean_of_ne_zero ht, Real.rpow_def_of_pos (hF_pos t), one_div, mul_comm]

/-- Continuity of the power mean expressed as $\lim_{\varepsilon \to 0} M_{r+\varepsilon}(x) =
M_r(x)$. -/
theorem tendsto_powerMean_add_zero (hx : ∀ k, 0 < x k) (r : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ powerMean (r + ε) x) (nhds 0) (nhds (powerMean r x)) := by
  have hadd : Filter.Tendsto (fun ε : ℝ ↦ r + ε) (nhds 0) (nhds (r + 0)) :=
    tendsto_const_nhds.add Filter.tendsto_id
  rw [add_zero] at hadd
  exact ((continuous_powerMean hx).tendsto r).comp hadd

/-- As $r \to +\infty$, the power mean $M_r(x)$ of positive reals converges to $\max_k x_k$. -/
theorem tendsto_powerMean_atTop (hx : ∀ k, 0 < x k) :
    Filter.Tendsto (fun r : ℝ ↦ powerMean r x) Filter.atTop
      (nhds (Finset.univ.sup' Finset.univ_nonempty x)) := by
  obtain ⟨k₀, hk₀, hMk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hM_pos : 0 < Finset.univ.sup' Finset.univ_nonempty x := by
    rw [hMk₀]
    exact hx k₀
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlow_lim : Filter.Tendsto
      (fun r : ℝ ↦ (1 / (Fintype.card ι : ℝ)) ^ (1 / r) *
        Finset.univ.sup' Finset.univ_nonempty x)
      Filter.atTop (nhds (Finset.univ.sup' Finset.univ_nonempty x)) := by
    have hexp : Filter.Tendsto (fun r : ℝ ↦ (1 : ℝ) / r) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hrpow := (tendsto_const_nhds (x := 1 / (Fintype.card ι : ℝ))).rpow hexp
      (Or.inl (one_div_pos.mpr hcard).ne')
    simpa only [Real.rpow_zero, one_mul] using
      hrpow.mul_const (Finset.univ.sup' Finset.univ_nonempty x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [powerMean_of_ne_zero hr.ne']
    have hle : (Finset.univ.sup' Finset.univ_nonempty x) ^ r ≤ ∑ k : ι, x k ^ r := by
      rw [hMk₀]
      exact Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (hx k).le r) hk₀
    have hmul : (1 / (Fintype.card ι : ℝ)) * (Finset.univ.sup' Finset.univ_nonempty x) ^ r ≤
        (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, x k ^ r :=
      mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hcard).le
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg (one_div_pos.mpr hcard).le (Real.rpow_nonneg hM_pos.le r)) hmul
      (one_div_pos.mpr hr).le
    rwa [Real.mul_rpow (one_div_pos.mpr hcard).le (Real.rpow_nonneg hM_pos.le r),
      ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hr.ne', Real.rpow_one] at hrpow
  · exact Filter.Eventually.of_forall fun r ↦ powerMean_le_sup' hx r

end PowerMeanProperties

/-! ### 5. Diagonal $\ell_p$ formula and monotonicity in $n$ -/

private lemma sum_fin_odd_rpow (m : ℕ) (p : ℝ) :
    ∑ t : Fin m, (2 / (2 * ((m : ℝ) - (t : ℝ)) - 1)) ^ p =
      (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 m, 1 / (2 * (k : ℝ) - 1) ^ p := by
  rw [← Equiv.sum_comp Fin.revPerm]
  have hrev : ∀ t : Fin m,
      (2 / (2 * ((m : ℝ) - ((Fin.revPerm t : Fin m) : ℝ)) - 1)) ^ p =
        (2 : ℝ) ^ p * (1 / (2 * (((t : ℕ) + 1 : ℕ) : ℝ) - 1) ^ p) := fun t ↦ by
    have hval : (m : ℝ) - ((t.rev : ℕ) : ℝ) = ((t : ℕ) + 1 : ℕ) := by
      have hnat : (t.rev : ℕ) + ((t : ℕ) + 1) = m := by
        rw [Fin.val_rev]
        omega
      have hcast : ((t.rev : ℕ) : ℝ) + (((t : ℕ) + 1 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hden : 0 ≤ 2 * (((t : ℕ) + 1 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (((t : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (t : ℕ)
      linarith
    change (2 / (2 * ((m : ℝ) - ((t.rev : ℕ) : ℝ)) - 1)) ^ p = _
    rw [hval, Real.div_rpow zero_le_two hden, div_eq_mul_one_div]
  simp_rw [hrev, ← Finset.mul_sum]
  congr 1
  have hIcc : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ 1 / (2 * (((t + 1 : ℕ) : ℝ)) - 1) ^ p) m,
    hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]

private lemma sum_abs_cauchyToeplitz_rpow_aux (n : ℕ) (p : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p =
      (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 n,
        (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit : (∑ i : Fin n, ∑ j : Fin (n + 1), |cauchyToeplitz (n + 1) i.castSucc j| ^ p) =
        (∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p) +
          ∑ i : Fin n, |cauchyToeplitz (n + 1) i.castSucc (Fin.last n)| ^ p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp_rw [cauchyToeplitz_castSucc_castSucc]
    rw [hsplit, ih]
    have hcol : (∑ i : Fin n, |cauchyToeplitz (n + 1) i.castSucc (Fin.last n)| ^ p) =
        (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 n, 1 / (2 * (k : ℝ) - 1) ^ p := by
      rw [← sum_fin_odd_rpow n p]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      have habs : |(1 : ℝ) + 2 * ((i : ℝ) - (n : ℝ))| = 2 * ((n : ℝ) - (i : ℝ)) - 1 := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [cauchyToeplitz_apply, Fin.val_castSucc, Fin.val_last, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2), habs]
    have hrow : (∑ j : Fin (n + 1), |cauchyToeplitz (n + 1) (Fin.last n) j| ^ p) =
        (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 (n + 1), 1 / (2 * (k : ℝ) - 1) ^ p := by
      rw [← sum_fin_odd_rpow (n + 1) p]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ((j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      have habs : |(1 : ℝ) + 2 * ((n : ℝ) - (j : ℝ))| =
          2 * (((n + 1 : ℕ) : ℝ) - (j : ℝ)) - 1 := by
        rw [abs_of_pos (by linarith)]
        push_cast
        ring
      rw [cauchyToeplitz_apply, Fin.val_last, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2), habs]
    rw [hcol, hrow, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · ring

/-- Closed-form diagonal summation formula for the entrywise $\ell_p$ norm of $T_n$ ($p > 0$). -/
theorem matrixLpNorm_cauchyToeplitz_eq (n : ℕ) {p : ℝ} (hp : 0 < p) :
    matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) =
      ((2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 n,
        (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) ^ (1 / p) := by
  rw [matrixLpNorm_ofReal_eq_sum hp, sum_abs_cauchyToeplitz_rpow_aux]

/-- Diagonal summation formula for $\sum_{i,j} |T_n(i,j)|^p$ when $p > 0$. -/
theorem sum_abs_cauchyToeplitz_rpow (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p =
      (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 n,
        (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p := by
  have h := congrArg (fun x : ℝ ↦ x ^ p) (matrixLpNorm_cauchyToeplitz_eq n hp)
  have hlhs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrhs : 0 ≤ (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 n,
      (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p := by
    rw [← sum_abs_cauchyToeplitz_rpow_aux]
    exact hlhs
  rwa [matrixLpNorm_ofReal_eq_sum hp, ← Real.rpow_mul hlhs, one_div_mul_cancel hp.ne',
    Real.rpow_one, ← Real.rpow_mul hrhs, one_div_mul_cancel hp.ne', Real.rpow_one] at h

/-- For every $p > 0$, the $1 \times 1$ Cauchy–Toeplitz matrix $T_1$ has $\ell_p$ norm $2$. -/
theorem matrixLpNorm_cauchyToeplitz_one {p : ℝ} (hp : 0 < p) :
    matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz 1) = 2 := by
  rw [matrixLpNorm_cauchyToeplitz_eq 1 hp]
  have h1 : (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc (1 : ℕ) 1,
      (2 * ((1 : ℕ) : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p = (2 : ℝ) ^ p := by
    norm_num [Finset.Icc_self]
  rw [h1, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Strict one-step monotonicity: for $n \ge 1$ and $p \ge 1$,
$n^{-1/p} \|T_n\|_p < (n + 1)^{-1/p} \|T_{n+1}\|_p$. -/
theorem scaledLpNorm_cauchyToeplitz_lt_succ {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) <
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) *
        matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hrewrite : ∀ {m : ℕ}, (0 : ℝ) < m →
      (m : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz m) =
        ((2 : ℝ) ^ p * ((1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 m,
          (2 * (m : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p)) ^ (1 / p) := by
    intro m hm
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 m,
        (2 * (m : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p := by
      refine Finset.sum_nonneg fun k hk ↦ div_nonneg ?_ ?_
      · have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        linarith
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        exact Real.rpow_nonneg (by linarith) p
    have hscale : (m : ℝ) ^ (-(1 / p)) = (1 / (m : ℝ)) ^ (1 / p) := by
      rw [one_div (m : ℝ), Real.inv_rpow hm.le, Real.rpow_neg hm.le]
    rw [matrixLpNorm_cauchyToeplitz_eq m hp0, hscale,
      ← Real.mul_rpow (by positivity) (mul_nonneg (by positivity) hsum_nn)]
    congr 1
    ring
  rw [hrewrite hn0, hrewrite hn1]
  have hbase_nn : 0 ≤ (2 : ℝ) ^ p * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
      (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) := by
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact div_nonneg (by linarith) (Real.rpow_nonneg (by linarith) p)
  refine Real.rpow_lt_rpow hbase_nn (mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos two_pos p))
    (one_div_pos.mpr hp0)
  rw [← sub_pos, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, add_sub_right_comm,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have htail : 0 < (1 / ((n + 1 : ℕ) : ℝ)) *
      ((2 * ((n + 1 : ℕ) : ℝ) - 2 * ((n + 1 : ℕ) : ℝ) + 1) /
        (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ p) := by
    have hden : 0 < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith
    rw [sub_self, zero_add]
    exact mul_pos (one_div_pos.mpr hn1) (div_pos zero_lt_one (Real.rpow_pos_of_pos hden p))
  have hdiff_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
      ((1 / ((n + 1 : ℕ) : ℝ)) *
        ((2 * ((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) -
        (1 / (n : ℝ)) * ((2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p)) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 0 < (2 * (k : ℝ) - 1) ^ p := Real.rpow_pos_of_pos (by linarith) p
    have heq : (1 / ((n + 1 : ℕ) : ℝ)) *
          ((2 * ((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) -
          (1 / (n : ℝ)) * ((2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) =
        (2 * (k : ℝ) - 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * (2 * (k : ℝ) - 1) ^ p) := by
      push_cast
      field_simp [hn0.ne', hn1.ne', hden.ne']
      ring
    rw [heq]
    exact div_nonneg (by linarith) (by positivity)
  linarith

/-- Strict monotonicity of $n^{-1/p} \|T_n\|_p$ for $1 \le n < m$ and $p \ge 1$. -/
theorem scaledLpNorm_cauchyToeplitz_lt_of_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    {p : ℝ} (hp : 1 ≤ p) :
    (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) <
      (m : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz m) := by
  induction m, hnm using Nat.le_induction with
  | base => exact scaledLpNorm_cauchyToeplitz_lt_succ hn hp
  | succ k hnk ih => exact ih.trans (scaledLpNorm_cauchyToeplitz_lt_succ (by omega) hp)

/-- For $1 \le n \le m$ and $p \ge 1$, the normalized $\ell_p$ norms of $T_n$ and $T_m$ satisfy
$2 \le n^{-1/p} \|T_n\|_p \le m^{-1/p} \|T_m\|_p$. -/
theorem two_le_scaledLpNorm_cauchyToeplitz_and_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {p : ℝ} (hp : 1 ≤ p) :
    2 ≤ (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) ∧
      (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) ≤
        (m : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz m) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hone : ((1 : ℕ) : ℝ) ^ (-(1 / p)) *
      matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz 1) = 2 := by
    rw [Nat.cast_one, Real.one_rpow, one_mul, matrixLpNorm_cauchyToeplitz_one hp0]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hn with rfl | hlt
    · exact hone.ge
    · rw [← hone]
      exact (scaledLpNorm_cauchyToeplitz_lt_of_lt le_rfl hlt hp).le
  · rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact le_rfl
    · exact (scaledLpNorm_cauchyToeplitz_lt_of_lt hn hlt hp).le

end Papers.arxiv_2501_17566
