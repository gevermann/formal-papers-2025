module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kisun Lee, "A priori bounds for certified
   Krawczyk homotopy tracking", arXiv:2512.01355, https://arxiv.org/abs/2512.01355. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.ComplexBox

/-!
# Complex Box Norms, Induced Matrix Norms, and Interval Vectors/Matrices

Paper-level recall and instantiation of the foundational normed-space and complex interval
arithmetic API from `PaperLib.NumericalAnalysis.IntervalArithmetic.ComplexBox` for certified
Krawczyk homotopy tracking on $\mathbb{C}^n \cong \mathbb{R}^{2n}$ (`arXiv:2512.01355`,
Section 2.1):

- **Box ($\ell_\infty$) norms**: `complexBoxNorm` on $\mathbb{C}$, `boxNorm` on `Fin n → ℂ`
  ($\|v\| = \max_{1 \le i \le n} \max\{|\Re(v_i)|, |\Im(v_i)|\}$), the auxiliary normed vector
  space `BoxSpace n` over $\mathbb{R}$, and the induced operator norm `matrixBoxNorm` on
  `Matrix (Fin n) (Fin n) ℂ`.
- **Complex rectangular interval vectors and matrices**: `IntervalVec n`, `IntervalMat n`,
  membership predicates `memIntervalVec` and `memIntervalMat`, interval vector/matrix arithmetic
  with inclusion soundness, boxes `unitBox`, `scaleBox`, `centerBox`, `closedBox`, and the
  interval vector norm `intervalVecNorm`.

## Source correspondence

From `main.tex` (`arXiv:2512.01355`, Section 2.1):
- Complex interval arithmetic, interval vectors $I = (I_1, \dots, I_n)$, and interval vector norm
  $\|I\| = \max_{1 \le i \le n} \max\{|\Re(I_i)|, |\Im(I_i)|\}$.
-/

@[expose] public section

namespace Papers.arxiv_2512_01355

open NumericalAnalysis

noncomputable section

/-! ### 1. Complex and Vector Box Norms -/

/-- The rectangular ($\ell_\infty$ on $\mathbb{R}^2$) norm $\max\{|\Re z|, |\Im z|\}$ on
$\mathbb{C}$. -/
abbrev complexBoxNorm : ℂ → ℝ := NumericalAnalysis.complexBoxNorm

theorem complexBoxNorm_def (z : ℂ) : complexBoxNorm z = max |z.re| |z.im| :=
  NumericalAnalysis.complexBoxNorm_def z

theorem complexBoxNorm_nonneg (z : ℂ) : 0 ≤ complexBoxNorm z :=
  NumericalAnalysis.complexBoxNorm_nonneg z

theorem complexBoxNorm_zero : complexBoxNorm 0 = 0 :=
  NumericalAnalysis.complexBoxNorm_zero

theorem complexBoxNorm_neg (z : ℂ) : complexBoxNorm (-z) = complexBoxNorm z :=
  NumericalAnalysis.complexBoxNorm_neg z

theorem complexBoxNorm_eq_zero_iff (z : ℂ) : complexBoxNorm z = 0 ↔ z = 0 :=
  NumericalAnalysis.complexBoxNorm_eq_zero_iff z

theorem complexBoxNorm_add_le (z w : ℂ) :
    complexBoxNorm (z + w) ≤ complexBoxNorm z + complexBoxNorm w :=
  NumericalAnalysis.complexBoxNorm_add_le z w

theorem complexBoxNorm_real_smul (c : ℝ) (z : ℂ) :
    complexBoxNorm (c • z) = |c| * complexBoxNorm z :=
  NumericalAnalysis.complexBoxNorm_real_smul c z

theorem complexBoxNorm_le_norm (z : ℂ) : complexBoxNorm z ≤ ‖z‖ :=
  NumericalAnalysis.complexBoxNorm_le_norm z

theorem norm_le_two_mul_complexBoxNorm (z : ℂ) : ‖z‖ ≤ 2 * complexBoxNorm z :=
  NumericalAnalysis.norm_le_two_mul_complexBoxNorm z

/-- The box ($\ell_\infty$ on $\mathbb{R}^{2n}$) norm
$\|v\| = \max_{1 \le i \le n} \max\{|\Re(v_i)|, |\Im(v_i)|\}$ on `Fin n → ℂ`. -/
abbrev boxNorm {n : ℕ} (v : Fin n → ℂ) : ℝ := NumericalAnalysis.complexVecBoxNorm v

theorem boxNorm_def {n : ℕ} (v : Fin n → ℂ) :
    boxNorm v = ⨆ i : Fin n, complexBoxNorm (v i) :=
  NumericalAnalysis.complexVecBoxNorm_def v

theorem complexBoxNorm_apply_le_boxNorm {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    complexBoxNorm (v i) ≤ boxNorm v :=
  NumericalAnalysis.complexBoxNorm_apply_le_complexVecBoxNorm v i

theorem boxNorm_le_iff {n : ℕ} {v : Fin n → ℂ} {c : ℝ} (hc : 0 ≤ c) :
    boxNorm v ≤ c ↔ ∀ i, complexBoxNorm (v i) ≤ c :=
  NumericalAnalysis.complexVecBoxNorm_le_iff hc

theorem boxNorm_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ boxNorm v :=
  NumericalAnalysis.complexVecBoxNorm_nonneg v

theorem boxNorm_zero (n : ℕ) : boxNorm (0 : Fin n → ℂ) = 0 :=
  NumericalAnalysis.complexVecBoxNorm_zero n

theorem boxNorm_neg {n : ℕ} (v : Fin n → ℂ) : boxNorm (-v) = boxNorm v :=
  NumericalAnalysis.complexVecBoxNorm_neg v

theorem boxNorm_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) : boxNorm v = 0 ↔ v = 0 :=
  NumericalAnalysis.complexVecBoxNorm_eq_zero_iff v

theorem boxNorm_add_le {n : ℕ} (u v : Fin n → ℂ) :
    boxNorm (u + v) ≤ boxNorm u + boxNorm v :=
  NumericalAnalysis.complexVecBoxNorm_add_le u v

theorem boxNorm_sub_le {n : ℕ} (u v : Fin n → ℂ) :
    boxNorm (u - v) ≤ boxNorm u + boxNorm v :=
  NumericalAnalysis.complexVecBoxNorm_sub_le u v

theorem boxNorm_sub_comm {n : ℕ} (u v : Fin n → ℂ) :
    boxNorm (u - v) = boxNorm (v - u) :=
  NumericalAnalysis.complexVecBoxNorm_sub_comm u v

theorem boxNorm_real_smul {n : ℕ} (c : ℝ) (v : Fin n → ℂ) :
    boxNorm (c • v) = |c| * boxNorm v :=
  NumericalAnalysis.complexVecBoxNorm_real_smul c v

theorem boxNorm_le_norm {n : ℕ} (v : Fin n → ℂ) : boxNorm v ≤ ‖v‖ :=
  NumericalAnalysis.complexVecBoxNorm_le_norm v

theorem norm_le_two_mul_boxNorm {n : ℕ} (v : Fin n → ℂ) : ‖v‖ ≤ 2 * boxNorm v :=
  NumericalAnalysis.norm_le_two_mul_complexVecBoxNorm v

/-! ### 2. `BoxSpace n` and Induced Matrix Operator Norm (`matrixBoxNorm`) -/

/-- Auxiliary type wrapper around `Fin n → ℂ` equipped with the real Banach-space norm
$\|x\| = \max_{1 \le i \le n} \max\{|\Re(x_i)|, |\Im(x_i)|\}$. -/
abbrev BoxSpace (n : ℕ) := NumericalAnalysis.ComplexBoxSpace n

namespace BoxSpace

/-- Embed a coordinate vector `v : Fin n → ℂ` into `BoxSpace n`. -/
abbrev ofPi {n : ℕ} (v : Fin n → ℂ) : BoxSpace n := NumericalAnalysis.ComplexBoxSpace.ofPi v

/-- Extract the underlying coordinate vector in `Fin n → ℂ` from `x : BoxSpace n`. -/
abbrev toPi {n : ℕ} (x : BoxSpace n) : Fin n → ℂ := NumericalAnalysis.ComplexBoxSpace.toPi x

@[simp]
lemma toPi_ofPi {n : ℕ} (v : Fin n → ℂ) : (ofPi v).toPi = v :=
  NumericalAnalysis.ComplexBoxSpace.toPi_ofPi v

@[simp]
lemma ofPi_toPi {n : ℕ} (x : BoxSpace n) : ofPi x.toPi = x :=
  NumericalAnalysis.ComplexBoxSpace.ofPi_toPi x

@[simp]
lemma zero_toPi (n : ℕ) : (0 : BoxSpace n).toPi = 0 :=
  NumericalAnalysis.ComplexBoxSpace.zero_toPi n

@[simp]
lemma add_toPi {n : ℕ} (x y : BoxSpace n) : (x + y).toPi = x.toPi + y.toPi :=
  NumericalAnalysis.ComplexBoxSpace.add_toPi x y

@[simp]
lemma neg_toPi {n : ℕ} (x : BoxSpace n) : (-x).toPi = -x.toPi :=
  NumericalAnalysis.ComplexBoxSpace.neg_toPi x

@[simp]
lemma sub_toPi {n : ℕ} (x y : BoxSpace n) : (x - y).toPi = x.toPi - y.toPi :=
  NumericalAnalysis.ComplexBoxSpace.sub_toPi x y

@[simp]
lemma smul_real_toPi {n : ℕ} (c : ℝ) (x : BoxSpace n) : (c • x).toPi = c • x.toPi :=
  NumericalAnalysis.ComplexBoxSpace.smul_real_toPi c x

theorem norm_def {n : ℕ} (x : BoxSpace n) : ‖x‖ = boxNorm x.toPi :=
  NumericalAnalysis.ComplexBoxSpace.norm_def x

theorem dist_def {n : ℕ} (x y : BoxSpace n) : dist x y = boxNorm (x.toPi - y.toPi) :=
  NumericalAnalysis.ComplexBoxSpace.dist_def x y

/-- Real linear equivalence `BoxSpace n ≃ₗ[ℝ] (Fin n → ℂ)`. -/
abbrev linearEquivPi (n : ℕ) : BoxSpace n ≃ₗ[ℝ] (Fin n → ℂ) :=
  NumericalAnalysis.ComplexBoxSpace.linearEquivPi n

/-- Continuous real linear equivalence `BoxSpace n ≃L[ℝ] (Fin n → ℂ)`. -/
abbrev continuousLinearEquivPi (n : ℕ) : BoxSpace n ≃L[ℝ] (Fin n → ℂ) :=
  NumericalAnalysis.ComplexBoxSpace.continuousLinearEquivPi n

end BoxSpace

/-- Continuous $\mathbb{R}$-linear operator on `BoxSpace n` induced by a complex $n \times n$
matrix $M$. -/
abbrev toBoxCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : BoxSpace n →L[ℝ] BoxSpace n :=
  NumericalAnalysis.toComplexBoxCLM M

@[simp]
theorem toBoxCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : BoxSpace n) :
    toBoxCLM M x = ComplexBoxSpace.ofPi (M.mulVec x.toPi) :=
  NumericalAnalysis.toComplexBoxCLM_apply M x

theorem toBoxCLM_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    toBoxCLM (M + N) = toBoxCLM M + toBoxCLM N :=
  NumericalAnalysis.toComplexBoxCLM_add M N

theorem toBoxCLM_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    toBoxCLM (M - N) = toBoxCLM M - toBoxCLM N :=
  NumericalAnalysis.toComplexBoxCLM_sub M N

theorem toBoxCLM_real_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    toBoxCLM (c • M) = c • toBoxCLM M :=
  NumericalAnalysis.toComplexBoxCLM_real_smul c M

theorem toBoxCLM_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    toBoxCLM (M * N) = (toBoxCLM M).comp (toBoxCLM N) :=
  NumericalAnalysis.toComplexBoxCLM_mul M N

theorem toBoxCLM_one (n : ℕ) :
    toBoxCLM (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℝ (BoxSpace n) :=
  NumericalAnalysis.toComplexBoxCLM_one n

/-- Induced operator norm $\|M\| = \sup_{\|v\| \le 1} \|M v\|$ of a complex $n \times n$ matrix
with respect to `boxNorm`. -/
abbrev matrixBoxNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  NumericalAnalysis.complexMatrixBoxNorm M

theorem matrixBoxNorm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixBoxNorm M = ‖toBoxCLM M‖ :=
  NumericalAnalysis.complexMatrixBoxNorm_def M

theorem matrixBoxNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ matrixBoxNorm M :=
  NumericalAnalysis.complexMatrixBoxNorm_nonneg M

theorem boxNorm_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    boxNorm (M.mulVec v) ≤ matrixBoxNorm M * boxNorm v :=
  NumericalAnalysis.complexVecBoxNorm_mulVec_le M v

theorem matrixBoxNorm_le_of_mulVec_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v : Fin n → ℂ, boxNorm (M.mulVec v) ≤ C * boxNorm v) :
    matrixBoxNorm M ≤ C :=
  NumericalAnalysis.complexMatrixBoxNorm_le_of_mulVec_le hC h

theorem matrixBoxNorm_add_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    matrixBoxNorm (M + N) ≤ matrixBoxNorm M + matrixBoxNorm N :=
  NumericalAnalysis.complexMatrixBoxNorm_add_le M N

theorem matrixBoxNorm_sub_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    matrixBoxNorm (M - N) ≤ matrixBoxNorm M + matrixBoxNorm N :=
  NumericalAnalysis.complexMatrixBoxNorm_sub_le M N

theorem matrixBoxNorm_real_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixBoxNorm (c • M) = |c| * matrixBoxNorm M :=
  NumericalAnalysis.complexMatrixBoxNorm_real_smul c M

theorem matrixBoxNorm_mul_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    matrixBoxNorm (M * N) ≤ matrixBoxNorm M * matrixBoxNorm N :=
  NumericalAnalysis.complexMatrixBoxNorm_mul_le M N

theorem matrixBoxNorm_one_le (n : ℕ) :
    matrixBoxNorm (1 : Matrix (Fin n) (Fin n) ℂ) ≤ 1 :=
  NumericalAnalysis.complexMatrixBoxNorm_one_le n

theorem le_matrixBoxNorm_of_unit_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin n → ℂ} (hv : boxNorm v = 1) :
    boxNorm (M.mulVec v) ≤ matrixBoxNorm M :=
  NumericalAnalysis.le_complexMatrixBoxNorm_of_unit_mulVec hv

/-! ### 3. Complex Rectangular Interval Vectors, Matrices, and Boxes -/

/-- An $n$-dimensional complex rectangular interval vector $(I_1, \dots, I_n)$. -/
abbrev IntervalVec (n : ℕ) := NumericalAnalysis.ComplexIntervalVec n

/-- An $n \times n$ complex rectangular interval matrix. -/
abbrev IntervalMat (n : ℕ) := NumericalAnalysis.ComplexIntervalMat n

/-- Pointwise membership $v \in I$ of a complex vector `v` in an interval vector `I`. -/
abbrev memIntervalVec {n : ℕ} (I : IntervalVec n) (v : Fin n → ℂ) : Prop :=
  NumericalAnalysis.memComplexIntervalVec I v

/-- Entrywise membership $M \in A$ of a complex matrix `M` in an interval matrix `A`. -/
abbrev memIntervalMat {n : ℕ} (A : IntervalMat n) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  NumericalAnalysis.memComplexIntervalMat A M

/-- Magnitude $\max\{|\Re(Z)|, |\Im(Z)|\}$ of a complex rectangular interval `Z`. -/
abbrev complexRectNorm (Z : ComplexRectInterval) : ℝ :=
  NumericalAnalysis.complexRectNorm Z

theorem complexRectNorm_def (Z : ComplexRectInterval) :
    complexRectNorm Z = max Z.re.abs.hi Z.im.abs.hi :=
  NumericalAnalysis.complexRectNorm_def Z

theorem complexRectNorm_nonneg (Z : ComplexRectInterval) : 0 ≤ complexRectNorm Z :=
  NumericalAnalysis.complexRectNorm_nonneg Z

theorem complexBoxNorm_le_complexRectNorm {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) :
    complexBoxNorm z ≤ complexRectNorm Z :=
  NumericalAnalysis.complexBoxNorm_le_complexRectNorm hz

/-- Interval vector norm $\|I\| = \max_{1 \le i \le n} \max\{|\Re(I_i)|, |\Im(I_i)|\}$. -/
abbrev intervalVecNorm {n : ℕ} (I : IntervalVec n) : ℝ :=
  NumericalAnalysis.complexIntervalVecNorm I

theorem intervalVecNorm_def {n : ℕ} (I : IntervalVec n) :
    intervalVecNorm I = ⨆ i : Fin n, complexRectNorm (I i) :=
  NumericalAnalysis.complexIntervalVecNorm_def I

theorem intervalVecNorm_nonneg {n : ℕ} (I : IntervalVec n) : 0 ≤ intervalVecNorm I :=
  NumericalAnalysis.complexIntervalVecNorm_nonneg I

theorem boxNorm_le_intervalVecNorm {n : ℕ} {I : IntervalVec n} {v : Fin n → ℂ}
    (hv : memIntervalVec I v) : boxNorm v ≤ intervalVecNorm I :=
  NumericalAnalysis.complexVecBoxNorm_le_complexIntervalVecNorm hv

/-- The closed box $x + rB = \{z \in \mathbb{C}^n : \|z - x\| \le r\}$ in `Fin n → ℂ`. -/
abbrev closedBox {n : ℕ} (x : Fin n → ℂ) (r : ℝ) : Set (Fin n → ℂ) :=
  NumericalAnalysis.closedComplexBox x r

theorem mem_closedBox_iff {n : ℕ} (x z : Fin n → ℂ) (r : ℝ) :
    z ∈ closedBox x r ↔ boxNorm (z - x) ≤ r :=
  NumericalAnalysis.mem_closedComplexBox_iff x z r

theorem self_mem_closedBox {n : ℕ} (x : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedBox x r :=
  NumericalAnalysis.self_mem_closedComplexBox x hr

theorem closedBox_nonempty {n : ℕ} (x : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (closedBox x r).Nonempty :=
  NumericalAnalysis.closedComplexBox_nonempty x hr

theorem closedBox_convex {n : ℕ} (x : Fin n → ℂ) (r : ℝ) : Convex ℝ (closedBox x r) :=
  NumericalAnalysis.closedComplexBox_convex x r

theorem closedBox_isCompact {n : ℕ} (x : Fin n → ℂ) (r : ℝ) : IsCompact (closedBox x r) :=
  NumericalAnalysis.closedComplexBox_isCompact x r

/-- The unit complex box $B = ([-1, 1] + i[-1, 1])^n$. -/
abbrev unitBox (n : ℕ) : IntervalVec n :=
  NumericalAnalysis.unitComplexBox n

/-- The scaled complex box $r B = ([-r, r] + i[-r, r])^n$ for `0 ≤ r`. -/
abbrev scaleBox (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : IntervalVec n :=
  NumericalAnalysis.scaleComplexBox r hr n

theorem scaleBox_apply (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (i : Fin n) :
    scaleBox r hr n i = ⟨RealInterval.ofMidRad 0 r hr, RealInterval.ofMidRad 0 r hr⟩ :=
  NumericalAnalysis.scaleComplexBox_apply r hr n i

theorem scaleBox_one (n : ℕ) : scaleBox 1 zero_le_one n = unitBox n :=
  NumericalAnalysis.scaleComplexBox_one n

theorem memIntervalVec_scaleBox_iff {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (v : Fin n → ℂ) :
    memIntervalVec (scaleBox r hr n) v ↔ boxNorm v ≤ r :=
  NumericalAnalysis.memComplexIntervalVec_scaleComplexBox_iff hr v

theorem memIntervalVec_scaleBox_neg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {v : Fin n → ℂ}
    (hv : memIntervalVec (scaleBox r hr n) v) :
    memIntervalVec (scaleBox r hr n) (-v) :=
  NumericalAnalysis.memComplexIntervalVec_scaleComplexBox_neg hr hv

/-- The centered complex interval box $x + r B$. -/
abbrev centerBox {n : ℕ} (x : Fin n → ℂ) (r : ℝ) (hr : 0 ≤ r) : IntervalVec n :=
  NumericalAnalysis.centerComplexBox x r hr

theorem memIntervalVec_centerBox_iff {n : ℕ} (x : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (z : Fin n → ℂ) :
    memIntervalVec (centerBox x r hr) z ↔ z ∈ closedBox x r :=
  NumericalAnalysis.memComplexIntervalVec_centerComplexBox_iff x hr z

/-! ### 4. Interval Vector and Interval Matrix Arithmetic -/

/-- Componentwise addition of complex rectangular interval vectors. -/
abbrev intervalVecAdd {n : ℕ} (I J : IntervalVec n) : IntervalVec n :=
  NumericalAnalysis.complexIntervalVecAdd I J

theorem intervalVecAdd_apply {n : ℕ} (I J : IntervalVec n) (i : Fin n) :
    intervalVecAdd I J i = (I i).add (J i) :=
  NumericalAnalysis.complexIntervalVecAdd_apply I J i

theorem mem_intervalVecAdd {n : ℕ} {I J : IntervalVec n} {u v : Fin n → ℂ}
    (hu : memIntervalVec I u) (hv : memIntervalVec J v) :
    memIntervalVec (intervalVecAdd I J) (u + v) :=
  NumericalAnalysis.mem_complexIntervalVecAdd hu hv

/-- Entrywise subtraction of complex rectangular interval matrices. -/
abbrev intervalMatSub {n : ℕ} (A B : IntervalMat n) : IntervalMat n :=
  NumericalAnalysis.complexIntervalMatSub A B

theorem intervalMatSub_apply {n : ℕ} (A B : IntervalMat n) (i j : Fin n) :
    intervalMatSub A B i j = (A i j).sub (B i j) :=
  NumericalAnalysis.complexIntervalMatSub_apply A B i j

theorem mem_intervalMatSub {n : ℕ} {A B : IntervalMat n} {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : memIntervalMat A M) (hN : memIntervalMat B N) :
    memIntervalMat (intervalMatSub A B) (M - N) :=
  NumericalAnalysis.mem_complexIntervalMatSub hM hN

/-- Singleton identity interval matrix $I_n$. -/
abbrev intervalMatId (n : ℕ) : IntervalMat n :=
  NumericalAnalysis.complexIntervalMatId n

theorem intervalMatId_apply (n : ℕ) (i j : Fin n) :
    intervalMatId n i j = ComplexRectInterval.singleton ((1 : Matrix (Fin n) (Fin n) ℂ) i j) :=
  NumericalAnalysis.complexIntervalMatId_apply n i j

theorem mem_intervalMatId (n : ℕ) :
    memIntervalMat (intervalMatId n) (1 : Matrix (Fin n) (Fin n) ℂ) :=
  NumericalAnalysis.mem_complexIntervalMatId n

/-- Finite sum of `ComplexRectInterval` entries indexed by `Fin n`. -/
abbrev finRectSum {n : ℕ} (f : Fin n → ComplexRectInterval) : ComplexRectInterval :=
  NumericalAnalysis.finComplexRectSum f

theorem finRectSum_def {n : ℕ} (f : Fin n → ComplexRectInterval) :
    finRectSum f = Fin.foldl n (fun acc k ↦ acc.add (f k)) (ComplexRectInterval.singleton 0) :=
  NumericalAnalysis.finComplexRectSum_def f

theorem mem_finRectSum {n : ℕ} {f : Fin n → ComplexRectInterval} {g : Fin n → ℂ}
    (hg : ∀ k, (f k).mem (g k)) :
    (finRectSum f).mem (∑ k : Fin n, g k) :=
  NumericalAnalysis.mem_finComplexRectSum hg

/-- Left multiplication of an interval matrix `A` by a point matrix `Y`. -/
abbrev matIntervalMatMul {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (A : IntervalMat n) :
    IntervalMat n :=
  NumericalAnalysis.matComplexIntervalMatMul Y A

theorem matIntervalMatMul_apply {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (A : IntervalMat n)
    (i j : Fin n) :
    matIntervalMatMul Y A i j =
      finRectSum (fun k ↦ (ComplexRectInterval.singleton (Y i k)).mul (A k j)) :=
  NumericalAnalysis.matComplexIntervalMatMul_apply Y A i j

theorem mem_matIntervalMatMul {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    {A : IntervalMat n} {M : Matrix (Fin n) (Fin n) ℂ} (hM : memIntervalMat A M) :
    memIntervalMat (matIntervalMatMul Y A) (Y * M) :=
  NumericalAnalysis.mem_matComplexIntervalMatMul Y hM

/-- Multiplication of an interval matrix `A` by an interval vector `I`. -/
abbrev intervalMatMulVec {n : ℕ} (A : IntervalMat n) (I : IntervalVec n) : IntervalVec n :=
  NumericalAnalysis.complexIntervalMatMulVec A I

theorem intervalMatMulVec_apply {n : ℕ} (A : IntervalMat n) (I : IntervalVec n) (i : Fin n) :
    intervalMatMulVec A I i = finRectSum (fun j ↦ (A i j).mul (I j)) :=
  NumericalAnalysis.complexIntervalMatMulVec_apply A I i

theorem mem_intervalMatMulVec {n : ℕ} {A : IntervalMat n} {M : Matrix (Fin n) (Fin n) ℂ}
    {I : IntervalVec n} {v : Fin n → ℂ}
    (hM : memIntervalMat A M) (hv : memIntervalVec I v) :
    memIntervalVec (intervalMatMulVec A I) (M.mulVec v) :=
  NumericalAnalysis.mem_complexIntervalMatMulVec hM hv

end

end Papers.arxiv_2512_01355
