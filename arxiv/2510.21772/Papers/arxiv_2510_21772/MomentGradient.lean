module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Chebyshev Moment
   Regularization (CMR): Condition-Number Control with Moment Shaping", arXiv:2510.21772 (v1),
   https://arxiv.org/abs/2510.21772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Papers.arxiv_2510_21772.ConditionProxyFlow
public import Papers.arxiv_2510_21772.Method
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Chebyshev Moment Gradients, Polynomial Trace Calculus, and Scale-Friendly Bounds

Formalizes Section 3 Lemma 3, Remark 1, and
Appendix B.3 of Jinwoo Baek, *Chebyshev Moment Regularization (CMR): Condition-Number Control with
Moment Shaping* (`arXiv:2510.21772v1`): matrix polynomial trace gradients, Rivlin [1990, Thm. 1.2]
Chebyshev bounds (`abs_eval_chebyshev_T_le_one`, `eval_one_chebyshev_U`,
`eval_one_derivative_chebyshev_T`), fixed-normalization and full chain-rule moment
gradients, exact gradients of `gramCenter` and `gramHalfSpread`, and the $O(K / \|W\|_2)$ spread
and $O(K \|W\|_2 / (\sqrt{n} \epsilon))$ general bounds.
-/
public section
noncomputable section
namespace Papers.arxiv_2510_21772

open Matrix Polynomial InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private Helpers for Matrix Frobenius Gradients -/

section GradientHelpers
private theorem hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt
private theorem hasGradientAt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt
private theorem hasGradientAt_const_mul_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; refine (hf.const_mul c).congr_fderiv ?_; ext v; simp
private theorem hasGradientAt_mul_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; refine (hf.mul hg).congr_fderiv ?_; ext v; simp
private theorem hasGradientAt_inv_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) (hne : f x ≠ 0) :
    HasGradientAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ • f') x := by
  simpa only [Function.comp_def, neg_div, div_eq_inv_mul, one_mul] using
    (hasDerivAt_inv hne).comp_hasGradientAt hf
private theorem hasGradientAt_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v x : E) : HasGradientAt (fun y : E ↦ ⟪v, y⟫_ℝ) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact (toDual ℝ E v).hasFDerivAt
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
private theorem frobenius_smul_eq (c : ℝ) (A : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ) (@instHSMul ℝ (Matrix m n ℝ)
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toModule.toSMul)
      c A = c • A := by
  refine ext_inner_right ℝ fun B ↦ ?_
  refine (@real_inner_smul_left (Matrix m n ℝ) _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)) A B c).trans ?_
  change c * ⟪A, B⟫_ℝ = ⟪c • A, B⟫_ℝ
  simpa only [conj_trivial] using (Matrix.frobenius_inner_smul_left c A B).symm
private theorem hasGradientAt_const_mul (c : ℝ) {f : Matrix m n ℝ → ℝ} {f' x : Matrix m n ℝ}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ c * f y) (c • f') x :=
  frobenius_smul_eq c f' ▸ hasGradientAt_const_mul_aux c hf
private theorem hasGradientAt_mul {f g : Matrix m n ℝ → ℝ} {f' g' x : Matrix m n ℝ}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x :=
  congrArg₂ (· + ·) (frobenius_smul_eq (f x) g') (frobenius_smul_eq (g x) f') ▸
    hasGradientAt_mul_aux hf hg
private theorem hasGradientAt_sq {f : Matrix m n ℝ → ℝ} {f' x : Matrix m n ℝ}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ f y ^ 2) ((2 * f x) • f') x := by
  have hmul := (hasGradientAt_mul hf hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ sq (f y))
  rwa [← add_smul, ← two_mul] at hmul
private theorem hasGradientAt_inv {f : Matrix m n ℝ → ℝ} {f' x : Matrix m n ℝ}
    (hf : HasGradientAt f f' x) (hne : f x ≠ 0) :
    HasGradientAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ • f') x :=
  frobenius_smul_eq (-(f x ^ 2)⁻¹) f' ▸ hasGradientAt_inv_aux hf hne
private theorem hasGradientAt_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix m n ℝ → ℝ}
    {f' : ι → Matrix m n ℝ} {x : Matrix m n ℝ} (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using hasGradientAt_add
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem hasGradientAt_sum_momentWeight_sq {f : ℕ → Matrix m n ℝ → ℝ}
    {g : ℕ → Matrix m n ℝ} {W : Matrix m n ℝ} (β : ℝ) (K : ℕ)
    (hf : ∀ k, HasGradientAt (f k) (g k) W) :
    HasGradientAt (fun W' ↦ ∑ k ∈ Finset.Icc 3 K, momentWeight β k * f k W' ^ 2)
      (∑ k ∈ Finset.Icc 3 K, (2 * momentWeight β k * f k W) • g k) W := by
  refine hasGradientAt_sum (Finset.Icc 3 K) fun k _ ↦ ?_
  have h := hasGradientAt_const_mul (momentWeight β k) (hasGradientAt_sq (hf k))
  rwa [smul_smul, show momentWeight β k * (2 * f k W) = 2 * momentWeight β k * f k W by ring] at h
private abbrev HasMatrixGradAt (Φ : Matrix m p ℝ → Matrix n n ℝ) (G : n → n → Matrix m p ℝ)
    (x : Matrix m p ℝ) : Prop := ∀ i j : n, HasGradientAt (fun y ↦ Φ y i j) (G i j) x
private def matrixPullback (G : n → n → Matrix m p ℝ) (M : Matrix n n ℝ) : Matrix m p ℝ :=
  ∑ i : n, ∑ j : n, M j i • G i j
omit [Fintype m] [Fintype p] in private theorem matrixPullback_add (G : n → n → Matrix m p ℝ)
    (M N : Matrix n n ℝ) : matrixPullback G (M + N) = matrixPullback G M + matrixPullback G N := by
  simp only [matrixPullback, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
omit [Fintype m] [Fintype p] in private theorem matrixPullback_smul (G : n → n → Matrix m p ℝ)
    (a : ℝ) (M : Matrix n n ℝ) : matrixPullback G (a • M) = a • matrixPullback G M := by
  simp only [matrixPullback, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
omit [Fintype m] [Fintype p] in private theorem matrixPullback_const_smul (c : ℝ)
    (G : n → n → Matrix m p ℝ) (M : Matrix n n ℝ) :
    matrixPullback (fun i j ↦ c • G i j) M = c • matrixPullback G M := by
  ext r s; simp only [matrixPullback, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
omit [Fintype m] [Fintype p] in private theorem matrixPullback_sub (G H : n → n → Matrix m p ℝ)
    (M : Matrix n n ℝ) :
    matrixPullback (fun i j ↦ G i j - H i j) M = matrixPullback G M - matrixPullback H M := by
  simp only [matrixPullback, smul_sub, Finset.sum_sub_distrib]
omit [Fintype m] [Fintype p] in private theorem matrixPullback_smul_const (A : Matrix n n ℝ)
    (g : Matrix m p ℝ) (M : Matrix n n ℝ) :
    matrixPullback (fun i j ↦ A i j • g) M = (M * A).trace • g := by
  ext r s; simp only [matrixPullback, Matrix.sum_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
omit [Fintype m] [Fintype p] in private theorem matrixPullback_one [DecidableEq n]
    (G : n → n → Matrix m p ℝ) : matrixPullback G (1 : Matrix n n ℝ) = ∑ i : n, G i i := by
  unfold matrixPullback; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [Matrix.one_apply_ne hji, zero_smul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
private theorem hasMatrixGradAt_mul {Φ Ψ : Matrix m p ℝ → Matrix n n ℝ}
    {G H : n → n → Matrix m p ℝ} {x : Matrix m p ℝ} (hΦ : HasMatrixGradAt Φ G x)
    (hΨ : HasMatrixGradAt Ψ H x) : HasMatrixGradAt (fun y ↦ Φ y * Ψ y)
      (fun i j ↦ ∑ l : n, (Φ x i l • H l j + Ψ x l j • G i l)) x := fun i j ↦ by
  simp only [Matrix.mul_apply]
  exact hasGradientAt_sum Finset.univ fun l _ ↦ hasGradientAt_mul (hΦ i l) (hΨ l j)
omit [Fintype m] [Fintype p] in private theorem matrixPullback_mul (A B : Matrix n n ℝ)
    (G H : n → n → Matrix m p ℝ) (M : Matrix n n ℝ) :
    matrixPullback (fun i j ↦ ∑ l : n, (A i l • H l j + B l j • G i l)) M =
      matrixPullback H (M * A) + matrixPullback G (B * M) := by
  unfold matrixPullback
  simp only [Finset.smul_sum, smul_add, smul_smul, Finset.sum_add_distrib, Matrix.mul_apply]
  congr 1
  · rw [Finset.sum_comm, show (∑ j : n, ∑ i : n, ∑ l : n, (M j i * A i l) • H l j) =
        ∑ j : n, ∑ l : n, ∑ i : n, (M j i * A i l) • H l j from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_smul]
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
omit [Fintype m] [Fintype n] in private def basisMatrix (i : m) (j : n) : Matrix m n ℝ :=
  fun r s ↦ by classical exact if r = i ∧ s = j then 1 else 0
private theorem hasGradientAt_matrix_apply (i : m) (j : n) (A : Matrix m n ℝ) :
    HasGradientAt (fun X : Matrix m n ℝ ↦ X i j) (basisMatrix i j) A := by
  refine (hasGradientAt_inner_left (basisMatrix i j) A).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun X ↦ ?_); classical simp [basisMatrix, ite_and]
omit [Fintype m] [Fintype p] in private theorem matrixPullback_basisMatrix (M : Matrix n n ℝ) :
    matrixPullback (basisMatrix (m := n) (n := n)) M = Mᵀ := by
  classical ext r s; simp [matrixPullback, basisMatrix, Matrix.sum_apply, ite_and]
omit [Fintype n] in private def gramEntryGrad (W : Matrix m n ℝ) (i j : n) : Matrix m n ℝ :=
  ∑ r : m, (W r i • basisMatrix r j + W r j • basisMatrix r i)
private theorem hasMatrixGradAt_gramMatrix (W : Matrix m n ℝ) :
    HasMatrixGradAt gramMatrix (gramEntryGrad W) W := fun i j ↦ by
  simp only [gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, gramEntryGrad]
  exact hasGradientAt_sum Finset.univ fun r _ ↦
    hasGradientAt_mul (hasGradientAt_matrix_apply r i W) (hasGradientAt_matrix_apply r j W)
private theorem matrixPullback_gramEntryGrad (W : Matrix m n ℝ) (M : Matrix n n ℝ) :
    matrixPullback (gramEntryGrad W) M = W * (M + Mᵀ) := by
  classical
  ext r s; simp only [matrixPullback, gramEntryGrad, basisMatrix, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    ite_and, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem matrixPullback_gramEntryGrad_of_isHermitian (W : Matrix m n ℝ)
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    matrixPullback (gramEntryGrad W) M = (2 : ℝ) • (W * M) := by
  have hMT : Mᵀ = M := by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM
  rw [matrixPullback_gramEntryGrad, hMT, ← two_smul ℝ M, Matrix.mul_smul]
end GradientHelpers

/-! ### Step 1 of Lemma 3 & Appendix B.3: Matrix Polynomial Trace Gradient -/

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
private theorem exists_hasMatrixGradAt_pow {Φ : Matrix m p ℝ → Matrix n n ℝ}
    {G : n → n → Matrix m p ℝ} {x : Matrix m p ℝ} (hΦ : HasMatrixGradAt Φ G x) (k : ℕ) :
    ∃ G_k : n → n → Matrix m p ℝ, HasMatrixGradAt (fun y ↦ Φ y ^ k) G_k x ∧
      ∀ r : ℕ, matrixPullback G_k (Φ x ^ r) =
        (k : ℝ) • matrixPullback G (Φ x ^ (k - 1) * Φ x ^ r) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ ↦ 0, fun i j ↦ ?_, fun _ ↦ by simp [matrixPullback]⟩
    simpa only [pow_zero] using hasGradientAt_const x ((1 : Matrix n n ℝ) i j)
  | succ k ih =>
    obtain ⟨G_k, hGk, hpb⟩ := ih
    refine ⟨fun i j ↦ ∑ l : n, ((Φ x ^ k) i l • G l j + (Φ x) l j • G_k i l), ?_, fun r ↦ ?_⟩
    · intro i j; simpa only [pow_succ] using hasMatrixGradAt_mul hGk hΦ i j
    · rw [matrixPullback_mul (Φ x ^ k) (Φ x) G_k G (Φ x ^ r),
        show Φ x ^ r * Φ x ^ k = Φ x ^ k * Φ x ^ r by rw [← pow_add, add_comm, pow_add],
        show Φ x * Φ x ^ r = Φ x ^ (r + 1) by rw [← pow_succ'], hpb (r + 1)]
      rcases k with _ | k
      · simp
      · have hpow : Φ x ^ k * Φ x ^ (r + 1) = Φ x ^ (k + 1) * Φ x ^ r := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hpow]; ext a b
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
private theorem hasGradientAt_trace_aeval_comp {Φ : Matrix m p ℝ → Matrix n n ℝ}
    {G : n → n → Matrix m p ℝ} {x : Matrix m p ℝ} (hΦ : HasMatrixGradAt Φ G x) (p : ℝ[X]) :
    HasGradientAt (fun y ↦ (Polynomial.aeval (Φ y) p).trace)
      (matrixPullback G (Polynomial.aeval (Φ x) p.derivative)) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, map_add, matrixPullback_add]
    exact (hasGradientAt_add hp hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [map_add, Matrix.trace_add])
  | monomial k a =>
    obtain ⟨G_k, hGk, hpb⟩ := exists_hasMatrixGradAt_pow hΦ k
    have h0 := hasGradientAt_sum Finset.univ fun i _ ↦ hGk i i
    rw [← matrixPullback_one G_k, ← pow_zero (Φ x), hpb 0, pow_zero, Matrix.mul_one] at h0
    have hmon := hasGradientAt_const_mul a h0
    rw [show a • (k : ℝ) • matrixPullback G (Φ x ^ (k - 1)) =
      matrixPullback G (Polynomial.aeval (Φ x) (monomial k a).derivative) by
      rw [derivative_monomial, aeval_monomial, ← Algebra.smul_def, matrixPullback_smul,
        mul_smul]] at hmon
    exact hmon.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp; rw [aeval_monomial, ← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul]; rfl)
/-- **Step 1 of Lemma 3 & Appendix B.3**: $\nabla_A \mathrm{Tr}(p(A)) = p'(A)^{\mathsf{T}}$. -/
theorem hasGradientAt_trace_aeval (p : ℝ[X]) (A : Matrix n n ℝ) :
    HasGradientAt (fun X : Matrix n n ℝ ↦ (Polynomial.aeval X p).trace)
      (Polynomial.aeval A p.derivative)ᵀ A := by
  have h := hasGradientAt_trace_aeval_comp (fun i j ↦ hasGradientAt_matrix_apply i j A) p
  rwa [matrixPullback_basisMatrix] at h
/-- Polynomial evaluation preserves matrix symmetry (`IsHermitian` over $\mathbb{R}$). -/
theorem isHermitian_aeval {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).IsHermitian := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k a => rw [aeval_monomial, ← Algebra.smul_def]; exact (hA.pow k).smul (star_trivial a)
/-- For symmetric $A$, $X \mapsto \mathrm{Tr}(p(X))$ has Frobenius gradient $p'(A)$ at $A$. -/
theorem hasGradientAt_trace_aeval_of_isHermitian (p : ℝ[X]) {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : HasGradientAt (fun X : Matrix n n ℝ ↦ (Polynomial.aeval X p).trace)
      (Polynomial.aeval A p.derivative) A := by
  have hsymm : (Polynomial.aeval A p.derivative)ᵀ = Polynomial.aeval A p.derivative := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      isHermitian_aeval hA p.derivative
  have h := hasGradientAt_trace_aeval p A; rwa [hsymm] at h
/-- For a symmetric matrix $A$, $\nabla_A \mathrm{Tr}(p(A)) = p'(A)$. -/
theorem gradient_trace_aeval_of_isHermitian (p : ℝ[X]) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∇ (fun X : Matrix n n ℝ ↦ (Polynomial.aeval X p).trace) A =
      Polynomial.aeval A p.derivative := (hasGradientAt_trace_aeval_of_isHermitian p hA).gradient
/-- **Step 1 of Lemma 3**: $\mathrm{Tr}(T_k(\cdot))$ has gradient $T_k'(\widehat{G})$. -/
theorem hasGradientAt_trace_chebyshev_T (k : ℕ) {Ghat : Matrix n n ℝ} (hGhat : Ghat.IsHermitian) :
    HasGradientAt (fun X : Matrix n n ℝ ↦ (Polynomial.aeval X (Polynomial.Chebyshev.T ℝ k)).trace)
      (Polynomial.aeval Ghat (Polynomial.Chebyshev.T ℝ k).derivative) Ghat :=
  hasGradientAt_trace_aeval_of_isHermitian (Polynomial.Chebyshev.T ℝ k) hGhat
/-- **Step 1**: $\nabla_{\widehat{G}} \mathrm{Tr}(T_k(\widehat{G})) = T_k'(\widehat{G})$. -/
theorem gradient_trace_chebyshev_T (k : ℕ) {Ghat : Matrix n n ℝ} (hGhat : Ghat.IsHermitian) :
    ∇ (fun X : Matrix n n ℝ ↦ (Polynomial.aeval X (Polynomial.Chebyshev.T ℝ k)).trace) Ghat =
      Polynomial.aeval Ghat (Polynomial.Chebyshev.T ℝ k).derivative :=
  (hasGradientAt_trace_chebyshev_T k hGhat).gradient

/-! ### Step 2 of Lemma 3 & Appendix B.3: Rivlin [1990, Thm. 1.2] Chebyshev Bounds on $[-1, 1]$ -/

/-- For every $x \in [-1, 1]$ and $k \in \mathbb{N}$, $|T_k(x)| \le 1$. -/
theorem abs_eval_chebyshev_T_le_one (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ k).eval x| ≤ 1 :=
  Polynomial.Chebyshev.abs_eval_T_real_le_one k (abs_le.mpr hx)
/-- **Step 2 of Lemma 3**: For every $k \ge 1$, $T_k'(X) = k \, U_{k-1}(X)$. -/
theorem derivative_chebyshev_T_nat {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).derivative =
      (k : ℝ) • Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ) := by
  rw [Polynomial.Chebyshev.T_derivative_eq_U, Nat.cast_sub hk, Nat.cast_one,
    Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_eq_natCast, Int.cast_natCast]
/-- Attainment of the Chebyshev second-kind bound at $x = 1$: $U_m(1) = m + 1$. -/
theorem eval_one_chebyshev_U (m : ℕ) :
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval 1 = (m : ℝ) + 1 := by simp
/-- **Step 2 of Lemma 3**: For $x \in [-1, 1]$ and $m \in \mathbb{N}$, $|U_m(x)| \le m + 1$. -/
theorem abs_eval_chebyshev_U_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x| ≤ (m : ℝ) + 1 := by
  have h1 := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le
    ((m : ℤ) + 1) 1 (abs_le.mpr hx)
  simp only [Function.iterate_one, Polynomial.Chebyshev.T_derivative_eq_U, add_sub_cancel_right,
    Int.cast_add, Int.cast_natCast, Int.cast_one, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_natCast, Polynomial.eval_one, abs_mul, Polynomial.Chebyshev.U_eval_one] at h1
  have hm : 0 < (m : ℝ) + 1 := by positivity
  rw [abs_of_pos hm] at h1; exact le_of_mul_le_mul_left h1 hm
/-- Attainment of the Chebyshev derivative bound at $x = 1$: $T_k'(1) = k^2$. -/
theorem eval_one_derivative_chebyshev_T (k : ℕ) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).derivative.eval 1 = (k : ℝ) ^ 2 := by
  simpa using Polynomial.Chebyshev.derivative_T_eval_one (R := ℝ) (k : ℤ)
/-- **Rivlin [1990, Thm. 1.2] Chebyshev derivative bound**: On $[-1, 1]$, $|T_k'(x)| \le k^2$. -/
theorem abs_eval_derivative_chebyshev_T_le_sq (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (k : ℤ)).derivative.eval x| ≤ (k : ℝ) ^ 2 := by
  simpa only [Function.iterate_one, eval_one_derivative_chebyshev_T] using
    Polynomial.Chebyshev.abs_iterate_derivative_T_real_le (k : ℤ) 1 (abs_le.mpr hx)
private theorem abs_trace_aeval_normalizedGram_le [Nonempty n] {ε : ℝ} (hε : 0 < ε)
    (W : Matrix m n ℝ) (p : ℝ[X]) {M : ℝ} (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) :
    |(Polynomial.aeval (normalizedGram ε W) p).trace| ≤ (Fintype.card n : ℝ) * M := by
  rw [trace_aeval_eq_sum_eval_eigenvalues (isHermitian_normalizedGram ε W)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hp _ (eigenvalues_normalizedGram_mem_Icc hε W i)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- Every Chebyshev moment satisfies $|s_k(W)| \le 1$ when $\epsilon > 0$. -/
theorem abs_chebyshevMoment_le_one [Nonempty n] {ε : ℝ} (hε : 0 < ε) (k : ℕ) (W : Matrix m n ℝ) :
    |chebyshevMoment ε k W| ≤ 1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [chebyshevMoment_def, abs_mul, abs_inv, abs_of_pos hcard_pos, inv_mul_le_iff₀ hcard_pos]
  exact abs_trace_aeval_normalizedGram_le hε W _ fun _ hx ↦ abs_eval_chebyshev_T_le_one k hx
private theorem aeval_diagonal (d : n → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (diagonal d) p = diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial k a =>
    simp only [aeval_monomial, ← Algebra.smul_def, diagonal_pow, ← diagonal_smul,
      Polynomial.eval_monomial, Pi.smul_def, Pi.pow_apply, smul_eq_mul]
private theorem spectralNorm_diagonal_le {d : n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i : n, |d i| ≤ M) : (diagonal d).spectralNorm ≤ M := by
  rw [Matrix.spectralNorm_le_iff hM]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
    change (diagonal d *ᵥ x.ofLp) i = d i * x.ofLp i; rw [mulVec_diagonal]
  rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hd i))
    (sq_nonneg _)
/-- Functional calculus spectral-norm bound for a real symmetric matrix $A$. -/
theorem spectralNorm_aeval_le_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M) (heig : ∀ i : n, |p.eval (hA.eigenvalues i)| ≤ M) :
    (Polynomial.aeval A p).spectralNorm ≤ M := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hU_orth : U.IsOrthonormalCols := isOrthonormalCols_iff.mpr (by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2)
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.spectral_theorem
  have hconj := aeval_orthogonal_conj (R := Uᵀ)
    (by simpa only [transpose_transpose] using isOrthonormalCols_iff.mp hU_orth)
    (diagonal hA.eigenvalues) p
  rw [transpose_transpose, ← hspec, aeval_diagonal] at hconj
  rw [hconj, hU_orth.spectralNorm_mul_transpose_right, hU_orth.spectralNorm_mul_left]
  exact spectralNorm_diagonal_le hM heig
/-- **Appendix B.3 Spectral Norm Bound**: $\|T_k'(\widehat{G})\|_2 \le k^2$. -/
theorem spectralNorm_aeval_derivative_chebyshev_T_normalizedGram_le [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (W : Matrix m n ℝ) :
    (Polynomial.aeval (normalizedGram ε W)
      (Polynomial.Chebyshev.T ℝ k).derivative).spectralNorm ≤ (k : ℝ) ^ 2 :=
  spectralNorm_aeval_le_of_isHermitian (isHermitian_normalizedGram ε W)
    (Polynomial.Chebyshev.T ℝ k).derivative (sq_nonneg (k : ℝ)) fun i ↦
    abs_eval_derivative_chebyshev_T_le_sq k (eigenvalues_normalizedGram_mem_Icc hε W i)
private theorem frobenius_norm_le_sqrt_card_mul_spectralNorm
    (M : Matrix m n ℝ) : ‖M‖ ≤ Real.sqrt (Fintype.card n : ℝ) * M.spectralNorm := by
  have hsq : ‖M‖ ^ 2 ≤ (Real.sqrt (Fintype.card n : ℝ) * M.spectralNorm) ^ 2 := by
    have hnorm : ‖M‖ ^ 2 = ∑ j : n, ∑ i : m, M i j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq (M i j)).symm
    have hcol : ∀ j : n, ∑ i : m, M i j ^ 2 ≤ M.spectralNorm ^ 2 := fun j ↦ by
      let e : EuclideanSpace ℝ n := EuclideanSpace.single j (1 : ℝ)
      have he : ‖e‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j
          (fun k _ hk ↦ by dsimp only [e]; simp [hk])
          (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
        dsimp only [e]; simp
      have hvec : ‖M.toEuclideanLin e‖ ^ 2 = ∑ i : m, M i j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (M.toEuclideanLin e).ofLp i = M i j := by
          change ∑ k : n, M i k * e.ofLp k = M i j
          rw [Finset.sum_eq_single j
            (fun k _ hk ↦ by dsimp only [e]; simp [hk])
            (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
          dsimp only [e]; simp
        rw [hi, Real.norm_eq_abs, sq_abs]
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm M e
      rw [he, mul_one] at hle
      rw [← hvec]
      exact (sq_le_sq₀ (norm_nonneg _) (Matrix.spectralNorm_nonneg M)).mpr hle
    rw [hnorm, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Matrix.spectralNorm_nonneg M))).mp hsq
/-- **Appendix B.3 Frobenius Norm Bound**:
$\|T_k'(\widehat{G})\|_F \le \sqrt{n} \|T_k'(\widehat{G})\|_2 \le \sqrt{n} k^2$. -/
theorem frobenius_norm_aeval_derivative_chebyshev_T_normalizedGram_le [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (W : Matrix m n ℝ) :
    ‖Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative‖ ≤
        Real.sqrt (Fintype.card n : ℝ) *
          (Polynomial.aeval (normalizedGram ε W)
            (Polynomial.Chebyshev.T ℝ k).derivative).spectralNorm ∧
      ‖Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative‖ ≤
        Real.sqrt (Fintype.card n : ℝ) * (k : ℝ) ^ 2 := by
  set M := Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative
  have h1 := frobenius_norm_le_sqrt_card_mul_spectralNorm M
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left
    (spectralNorm_aeval_derivative_chebyshev_T_normalizedGram_le hε k W) (Real.sqrt_nonneg _))⟩

/-! ### Step 3 of Lemma 3, Remark 1, and Appendix B.3: Moment Gradients -/

/-- **Matrix product mixed norm inequality**: $\|A B\|_F \le \|A\|_2 \|B\|_F$. -/
theorem frobenius_norm_mul_le_spectralNorm_mul_frobenius_norm
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) : ‖A * B‖ ≤ A.spectralNorm * ‖B‖ :=
  Matrix.frobenius_norm_mul_le_spectralNorm_mul A B
/-- Fixed-normalization Chebyshev moment functional $s_k^{(c, d)}(W)$. -/
def chebyshevMomentFixedNorm (c d : ℝ) (k : ℕ) (W : Matrix m n ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * (Polynomial.aeval (d⁻¹ • (gramMatrix W - c • (1 : Matrix n n ℝ)))
    (Polynomial.Chebyshev.T ℝ k)).trace
theorem chebyshevMomentFixedNorm_def (c d : ℝ) (k : ℕ) (W : Matrix m n ℝ) :
    chebyshevMomentFixedNorm c d k W =
      (Fintype.card n : ℝ)⁻¹ * (Polynomial.aeval (d⁻¹ • (gramMatrix W - c • (1 : Matrix n n ℝ)))
        (Polynomial.Chebyshev.T ℝ k)).trace := by rfl
/-- Fixed-normalization moment penalty $\rho_{\mathrm{moment}}^{(c, d)}(W)$. -/
def momentProxyFixedNorm (c d β : ℝ) (K : ℕ) (W : Matrix m n ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 3 K, momentWeight β k * chebyshevMomentFixedNorm c d k W ^ 2
theorem momentProxyFixedNorm_def (c d β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    momentProxyFixedNorm c d β K W =
      ∑ k ∈ Finset.Icc 3 K, momentWeight β k * chebyshevMomentFixedNorm c d k W ^ 2 := by rfl
@[simp] theorem chebyshevMomentFixedNorm_self [Nonempty n] (ε : ℝ) (k : ℕ) (W : Matrix m n ℝ) :
    chebyshevMomentFixedNorm (gramCenter W) (gramHalfSpread ε W) k W =
      chebyshevMoment ε k W := by
  unfold chebyshevMomentFixedNorm
  rw [chebyshevMoment_def, normalizedGram_def]
@[simp] theorem momentProxyFixedNorm_self [Nonempty n] (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    momentProxyFixedNorm (gramCenter W) (gramHalfSpread ε W) β K W =
      momentProxy ε β K W := by
  unfold momentProxyFixedNorm
  rw [momentProxy_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [chebyshevMomentFixedNorm_self]
/-- Dominant single-moment gradient $\nabla_W^{\mathrm{dom}} s_k(W)$. -/
def dominantChebyshevMomentGrad [Nonempty n] (ε : ℝ) (k : ℕ) (W : Matrix m n ℝ) : Matrix m n ℝ :=
  (2 / ((Fintype.card n : ℝ) * gramHalfSpread ε W)) •
    (W * Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative)
theorem dominantChebyshevMomentGrad_def [Nonempty n] (ε : ℝ) (k : ℕ) (W : Matrix m n ℝ) :
    dominantChebyshevMomentGrad ε k W =
      (2 / ((Fintype.card n : ℝ) * gramHalfSpread ε W)) •
        (W * Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative) := by
  rfl
/-- Dominant moment-penalty gradient $\nabla_W^{\mathrm{dom}} \rho_{\mathrm{moment}}(W)$. -/
def dominantMomentProxyGrad [Nonempty n] (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) : Matrix m n ℝ :=
  ∑ k ∈ Finset.Icc 3 K,
    (2 * momentWeight β k * chebyshevMoment ε k W) • dominantChebyshevMomentGrad ε k W
theorem dominantMomentProxyGrad_def [Nonempty n] (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    dominantMomentProxyGrad ε β K W =
      ∑ k ∈ Finset.Icc 3 K,
        (2 * momentWeight β k * chebyshevMoment ε k W) • dominantChebyshevMomentGrad ε k W := by
  rfl
/-- Full chain-rule single-moment gradient incorporating $g_c$ and $g_d$. -/
def fullChebyshevMomentGrad [Nonempty n] (ε : ℝ) (k : ℕ)
    (W g_c g_d : Matrix m n ℝ) : Matrix m n ℝ :=
  dominantChebyshevMomentGrad ε k W -
    ((Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative).trace /
      ((Fintype.card n : ℝ) * gramHalfSpread ε W)) • g_c -
    (((Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative) *
        normalizedGram ε W).trace / ((Fintype.card n : ℝ) * gramHalfSpread ε W)) • g_d
theorem fullChebyshevMomentGrad_def [Nonempty n] (ε : ℝ) (k : ℕ) (W g_c g_d : Matrix m n ℝ) :
    fullChebyshevMomentGrad ε k W g_c g_d =
      dominantChebyshevMomentGrad ε k W -
        ((Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative).trace /
          ((Fintype.card n : ℝ) * gramHalfSpread ε W)) • g_c -
        (((Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative) *
            normalizedGram ε W).trace / ((Fintype.card n : ℝ) * gramHalfSpread ε W)) • g_d := by
  rfl
/-- Full chain-rule moment-penalty gradient incorporating $g_c$ and $g_d$. -/
def fullMomentProxyGrad [Nonempty n] (ε β : ℝ) (K : ℕ)
    (W g_c g_d : Matrix m n ℝ) : Matrix m n ℝ :=
  ∑ k ∈ Finset.Icc 3 K,
    (2 * momentWeight β k * chebyshevMoment ε k W) • fullChebyshevMomentGrad ε k W g_c g_d
theorem fullMomentProxyGrad_def [Nonempty n] (ε β : ℝ) (K : ℕ) (W g_c g_d : Matrix m n ℝ) :
    fullMomentProxyGrad ε β K W g_c g_d =
      ∑ k ∈ Finset.Icc 3 K,
        (2 * momentWeight β k * chebyshevMoment ε k W) • fullChebyshevMomentGrad ε k W g_c g_d := by
  rfl
@[simp] theorem fullChebyshevMomentGrad_zero_center_spread [Nonempty n] (ε : ℝ) (k : ℕ)
    (W : Matrix m n ℝ) :
    fullChebyshevMomentGrad ε k W 0 0 = dominantChebyshevMomentGrad ε k W := by
  simp [fullChebyshevMomentGrad]
@[simp] theorem fullMomentProxyGrad_zero_center_spread [Nonempty n] (ε β : ℝ) (K : ℕ)
    (W : Matrix m n ℝ) : fullMomentProxyGrad ε β K W 0 0 = dominantMomentProxyGrad ε β K W := by
  simp [fullMomentProxyGrad, dominantMomentProxyGrad]
/-- For fixed $(c, d)$, `chebyshevMomentFixedNorm c d k` has exact Frobenius gradient
$\frac{2}{n d} W T_k'((W^{\mathsf{T}} W - c I) / d)$ at $W$. -/
theorem hasGradientAt_chebyshevMomentFixedNorm (c d : ℝ) (k : ℕ) (W : Matrix m n ℝ) :
    HasGradientAt (chebyshevMomentFixedNorm c d k)
      ((2 / ((Fintype.card n : ℝ) * d)) •
        (W * Polynomial.aeval (d⁻¹ • (gramMatrix W - c • (1 : Matrix n n ℝ)))
          (Polynomial.Chebyshev.T ℝ k).derivative)) W := by
  have hΦ : HasMatrixGradAt
      (fun W' : Matrix m n ℝ ↦ d⁻¹ • (gramMatrix W' - c • (1 : Matrix n n ℝ)))
      (fun i j ↦ d⁻¹ • gramEntryGrad W i j) W := fun i j ↦ by
    have hsub := hasGradientAt_sub (hasMatrixGradAt_gramMatrix W i j)
      (hasGradientAt_const W (c * (1 : Matrix n n ℝ) i j))
    rw [sub_zero] at hsub
    exact (hasGradientAt_const_mul d⁻¹ hsub).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun W' ↦ by
        simp [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul])
  have htr := hasGradientAt_const_mul (Fintype.card n : ℝ)⁻¹
    (hasGradientAt_trace_aeval_comp hΦ (Polynomial.Chebyshev.T ℝ k))
  set M := Polynomial.aeval (d⁻¹ • (gramMatrix W - c • (1 : Matrix n n ℝ)))
    (Polynomial.Chebyshev.T ℝ k).derivative
  have hM : M.IsHermitian := isHermitian_aeval (((isHermitian_gramMatrix W).sub
    (isHermitian_one.smul (star_trivial c))).smul (star_trivial d⁻¹)) _
  have hpb : (Fintype.card n : ℝ)⁻¹ • matrixPullback (fun i j ↦ d⁻¹ • gramEntryGrad W i j) M =
      (2 / ((Fintype.card n : ℝ) * d)) • (W * M) := by
    rw [matrixPullback_const_smul, matrixPullback_gramEntryGrad_of_isHermitian W hM,
      smul_smul, smul_smul]; congr 1; ring
  rwa [hpb] at htr
/-- Holding $(c, d) = (\mathrm{gramCenter}\, W, \mathrm{gramHalfSpread}\, \varepsilon\, W)$ fixed,
`dominantChebyshevMomentGrad ε k W` is the exact gradient of `chebyshevMomentFixedNorm c d k`. -/
theorem hasGradientAt_chebyshevMomentFixedNorm_self [Nonempty n] (ε : ℝ) (k : ℕ)
    (W : Matrix m n ℝ) :
    HasGradientAt (chebyshevMomentFixedNorm (gramCenter W) (gramHalfSpread ε W) k)
      (dominantChebyshevMomentGrad ε k W) W := by
  have h := hasGradientAt_chebyshevMomentFixedNorm (gramCenter W) (gramHalfSpread ε W) k W
  rwa [← normalizedGram_def ε W] at h
/-- Holding $(c, d) = (\mathrm{gramCenter}\, W, \mathrm{gramHalfSpread}\, \varepsilon\, W)$ fixed,
$\nabla_W s_k^{(c, d)}(W) = \nabla_W^{\mathrm{dom}} s_k(W)$. -/
theorem gradient_chebyshevMomentFixedNorm_self [Nonempty n] (ε : ℝ) (k : ℕ) (W : Matrix m n ℝ) :
    ∇ (chebyshevMomentFixedNorm (gramCenter W) (gramHalfSpread ε W) k) W =
      dominantChebyshevMomentGrad ε k W :=
  (hasGradientAt_chebyshevMomentFixedNorm_self ε k W).gradient
/-- Holding $(c, d) = (\mathrm{gramCenter}\, W, \mathrm{gramHalfSpread}\, \varepsilon\, W)$ fixed,
`dominantMomentProxyGrad ε β K W` is the exact gradient of `momentProxyFixedNorm c d β K`. -/
theorem hasGradientAt_momentProxyFixedNorm_self [Nonempty n] (ε β : ℝ) (K : ℕ)
    (W : Matrix m n ℝ) :
    HasGradientAt (momentProxyFixedNorm (gramCenter W) (gramHalfSpread ε W) β K)
      (dominantMomentProxyGrad ε β K W) W := by
  have h := hasGradientAt_sum_momentWeight_sq β K
    fun k ↦ hasGradientAt_chebyshevMomentFixedNorm_self ε k W
  have hgrad : (∑ k ∈ Finset.Icc 3 K,
      (2 * momentWeight β k * chebyshevMomentFixedNorm (gramCenter W) (gramHalfSpread ε W) k W) •
        dominantChebyshevMomentGrad ε k W) = dominantMomentProxyGrad ε β K W := by
    simp [dominantMomentProxyGrad, chebyshevMomentFixedNorm_self]
  rwa [hgrad] at h
/-- Holding $(c, d) = (\mathrm{gramCenter}\, W, \mathrm{gramHalfSpread}\, \varepsilon\, W)$ fixed,
$\nabla_W \rho_{\mathrm{moment}}^{(c, d)}(W) = \nabla_W^{\mathrm{dom}} \rho_{\mathrm{moment}}(W)$.
-/
theorem gradient_momentProxyFixedNorm_self [Nonempty n] (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    ∇ (momentProxyFixedNorm (gramCenter W) (gramHalfSpread ε W) β K) W =
      dominantMomentProxyGrad ε β K W :=
  (hasGradientAt_momentProxyFixedNorm_self ε β K W).gradient
private def normalizedGramEntryGrad [Nonempty n] (ε : ℝ) (W g_c g_d : Matrix m n ℝ)
    (i j : n) : Matrix m n ℝ :=
  (gramHalfSpread ε W)⁻¹ •
    (gramEntryGrad W i j - (1 : Matrix n n ℝ) i j • g_c - normalizedGram ε W i j • g_d)
private theorem hasMatrixGradAt_normalizedGram_of_center_spread [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) {W g_c g_d : Matrix m n ℝ}
    (hc : HasGradientAt gramCenter g_c W) (hd : HasGradientAt (gramHalfSpread ε) g_d W) :
    HasMatrixGradAt (normalizedGram ε) (normalizedGramEntryGrad ε W g_c g_d) W := fun i j ↦ by
  set d := gramHalfSpread ε W; have hd_ne : d ≠ 0 := gramHalfSpread_ne_zero hε W
  have hc_ij := (hasGradientAt_const_mul ((1 : Matrix n n ℝ) i j) hc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hprod := hasGradientAt_mul (hasGradientAt_inv hd hd_ne)
    (hasGradientAt_sub (hasMatrixGradAt_gramMatrix W i j) hc_ij)
  have hgoal_eq : (d⁻¹ • (gramEntryGrad W i j - (1 : Matrix n n ℝ) i j • g_c) +
      (gramMatrix W i j - gramCenter W * (1 : Matrix n n ℝ) i j) • (-(d ^ 2)⁻¹ • g_d)) =
      normalizedGramEntryGrad ε W g_c g_d i j := by
    have hGhat_ij : gramMatrix W i j - gramCenter W * (1 : Matrix n n ℝ) i j =
        d * normalizedGram ε W i j := by
      simp only [normalizedGram_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
    ext r s; simp only [normalizedGramEntryGrad, hGhat_ij, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    change d⁻¹ * (gramEntryGrad W i j r s - (1 : Matrix n n ℝ) i j * g_c r s) +
        d * normalizedGram ε W i j * (-(d ^ 2)⁻¹ * g_d r s) =
      d⁻¹ * (gramEntryGrad W i j r s - (1 : Matrix n n ℝ) i j * g_c r s -
        normalizedGram ε W i j * g_d r s)
    field_simp [hd_ne]; ring
  rw [hgoal_eq] at hprod
  exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun W' ↦ by
    simp [normalizedGram_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul])
/-- **Full Chain-Rule Gradient of $s_k(W)$**: Whenever `gramCenter` has gradient `g_c` and
`gramHalfSpread ε` has gradient `g_d` at `W` ($\epsilon > 0$), `chebyshevMoment ε k` has exact
Frobenius gradient `fullChebyshevMomentGrad ε k W g_c g_d` at `W`. -/
theorem hasGradientAt_chebyshevMoment_of_center_spread [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {W g_c g_d : Matrix m n ℝ}
    (hc : HasGradientAt gramCenter g_c W) (hd : HasGradientAt (gramHalfSpread ε) g_d W) :
    HasGradientAt (chebyshevMoment ε k) (fullChebyshevMomentGrad ε k W g_c g_d) W := by
  have htr := hasGradientAt_const_mul (Fintype.card n : ℝ)⁻¹ (hasGradientAt_trace_aeval_comp
    (hasMatrixGradAt_normalizedGram_of_center_spread hε hc hd) (Polynomial.Chebyshev.T ℝ k))
  set M := Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative
  have hM : M.IsHermitian := isHermitian_aeval (isHermitian_normalizedGram ε W) _
  have hpb : (Fintype.card n : ℝ)⁻¹ •
      matrixPullback (normalizedGramEntryGrad ε W g_c g_d) M =
      fullChebyshevMomentGrad ε k W g_c g_d := by
    unfold normalizedGramEntryGrad
    rw [matrixPullback_const_smul, matrixPullback_sub, matrixPullback_sub,
      matrixPullback_smul_const, matrixPullback_smul_const, Matrix.mul_one,
      matrixPullback_gramEntryGrad_of_isHermitian W hM,
      fullChebyshevMomentGrad, dominantChebyshevMomentGrad]
    ext r s; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  rw [hpb] at htr
  exact htr.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ chebyshevMoment_def ε k y)
/-- When `gramCenter` and `gramHalfSpread ε` have gradients `g_c` and `g_d` at `W` ($\epsilon > 0$),
$\nabla_W s_k(W) = \mathrm{fullChebyshevMomentGrad}\, \varepsilon\, k\, W\, g_c\, g_d$. -/
theorem gradient_chebyshevMoment_of_center_spread [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {W g_c g_d : Matrix m n ℝ}
    (hc : HasGradientAt gramCenter g_c W) (hd : HasGradientAt (gramHalfSpread ε) g_d W) :
    ∇ (chebyshevMoment ε k) W = fullChebyshevMomentGrad ε k W g_c g_d :=
  (hasGradientAt_chebyshevMoment_of_center_spread hε k hc hd).gradient
/-- **Full Chain-Rule Gradient of $\rho_{\mathrm{moment}}(W)$**: Whenever `gramCenter` has gradient
`g_c` and `gramHalfSpread ε` has gradient `g_d` at `W` ($\epsilon > 0$), `momentProxy ε β K` has
exact Frobenius gradient `fullMomentProxyGrad ε β K W g_c g_d` at `W`. -/
theorem hasGradientAt_momentProxy_of_center_spread [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) (K : ℕ) {W g_c g_d : Matrix m n ℝ}
    (hc : HasGradientAt gramCenter g_c W) (hd : HasGradientAt (gramHalfSpread ε) g_d W) :
    HasGradientAt (momentProxy ε β K) (fullMomentProxyGrad ε β K W g_c g_d) W := by
  have hfun : momentProxy ε β K = fun W' : Matrix m n ℝ ↦
      ∑ k ∈ Finset.Icc 3 K, momentWeight β k * chebyshevMoment ε k W' ^ 2 :=
    funext (momentProxy_def ε β K)
  rw [hfun]
  exact hasGradientAt_sum_momentWeight_sq β K fun k ↦
    hasGradientAt_chebyshevMoment_of_center_spread hε k hc hd
/-- Whenever `gramCenter` has gradient `g_c` and `gramHalfSpread ε` has gradient `g_d` at `W`
($\epsilon > 0$), $\nabla_W \rho_{\mathrm{moment}}(W) =
\mathrm{fullMomentProxyGrad}\, \varepsilon\, \beta\, K\, W\, g_c\, g_d$. -/
theorem gradient_momentProxy_of_center_spread [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) (K : ℕ) {W g_c g_d : Matrix m n ℝ}
    (hc : HasGradientAt gramCenter g_c W) (hd : HasGradientAt (gramHalfSpread ε) g_d W) :
    ∇ (momentProxy ε β K) W = fullMomentProxyGrad ε β K W g_c g_d :=
  (hasGradientAt_momentProxy_of_center_spread hε β K hc hd).gradient
/-! ### Single-Moment and Full-Penalty Gradient Norm Bounds (Lemma 3, Remark 1, Appendix B.3) -/
omit [DecidableEq n] in
private theorem sqrt_card_pos [Nonempty n] : 0 < Real.sqrt (Fintype.card n : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
/-- **Appendix B.3 Single-Moment Gradient Bound**:
$\|\nabla_W^{\mathrm{dom}} s_k(W)\|_F \le \frac{2 k^2}{\sqrt{n} d} \|W\|_2$. -/
theorem frobenius_norm_dominantChebyshevMomentGrad_le [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (W : Matrix m n ℝ) :
    ‖dominantChebyshevMomentGrad ε k W‖ ≤
      2 * (k : ℝ) ^ 2 / (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) *
        W.spectralNorm := by
  set d := gramHalfSpread ε W; have hd : 0 < d := gramHalfSpread_pos hε W
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos := sqrt_card_pos (n := n)
  have hscale_nonneg : 0 ≤ 2 / ((Fintype.card n : ℝ) * d) := by positivity
  set M := Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative
  rw [dominantChebyshevMomentGrad, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale_nonneg]
  have hWM : ‖W * M‖ ≤ W.spectralNorm * (Real.sqrt (Fintype.card n : ℝ) * (k : ℝ) ^ 2) :=
    (frobenius_norm_mul_le_spectralNorm_mul_frobenius_norm W M).trans (mul_le_mul_of_nonneg_left
      (frobenius_norm_aeval_derivative_chebyshev_T_normalizedGram_le hε k W).2
      (Matrix.spectralNorm_nonneg W))
  refine (mul_le_mul_of_nonneg_left hWM hscale_nonneg).trans_eq (mul_right_cancel₀ hsqrt_pos.ne' ?_)
  rw [show 2 / ((Fintype.card n : ℝ) * d) *
      (W.spectralNorm * (Real.sqrt (Fintype.card n : ℝ) * (k : ℝ) ^ 2)) *
      Real.sqrt (Fintype.card n : ℝ) = 2 / ((Fintype.card n : ℝ) * d) *
      ((Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (Fintype.card n : ℝ)) *
        (k : ℝ) ^ 2 * W.spectralNorm) by ring, Real.mul_self_sqrt hn_pos.le]
  field_simp [hn_pos.ne', hsqrt_pos.ne', hd.ne']
private theorem abs_trace_aeval_derivative_chebyshev_T_mul_normalizedGram_le [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (W : Matrix m n ℝ) :
    |((Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative) *
        normalizedGram ε W).trace| ≤ (Fintype.card n : ℝ) * (k : ℝ) ^ 2 := by
  have hmul : Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative *
      normalizedGram ε W = Polynomial.aeval (normalizedGram ε W)
        ((Polynomial.Chebyshev.T ℝ k).derivative * Polynomial.X) := by rw [map_mul, aeval_X]
  rw [hmul]; refine abs_trace_aeval_normalizedGram_le hε W _ fun x hx ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_X, abs_mul]
  exact (mul_le_mul (abs_eval_derivative_chebyshev_T_le_sq k hx) (abs_le.mpr hx)
    (abs_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
/-- Single-moment full gradient norm bound incorporating $\nabla_W c$ and $\nabla_W d$. -/
theorem frobenius_norm_fullChebyshevMomentGrad_le [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {W g_c g_d : Matrix m n ℝ}
    (hgc : ‖g_c‖ ≤ Real.sqrt 2 * W.spectralNorm) (hgd : ‖g_d‖ ≤ Real.sqrt 2 * W.spectralNorm) :
    ‖fullChebyshevMomentGrad ε k W g_c g_d‖ ≤
      2 * (1 + Real.sqrt (2 * (Fintype.card n : ℝ))) * (k : ℝ) ^ 2 /
        (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) * W.spectralNorm := by
  set d := gramHalfSpread ε W; have hd : 0 < d := gramHalfSpread_pos hε W
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos := sqrt_card_pos (n := n)
  set M := Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k).derivative
  have htri : ‖fullChebyshevMomentGrad ε k W g_c g_d‖ ≤
      ‖dominantChebyshevMomentGrad ε k W‖ + ‖(M.trace / ((Fintype.card n : ℝ) * d)) • g_c‖ +
        ‖((M * normalizedGram ε W).trace / ((Fintype.card n : ℝ) * d)) • g_d‖ := by
    dsimp [fullChebyshevMomentGrad]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hterm {tr : ℝ} (htr : |tr| ≤ (Fintype.card n : ℝ) * (k : ℝ) ^ 2)
      {g : Matrix m n ℝ} (hg : ‖g‖ ≤ Real.sqrt 2 * W.spectralNorm) :
      ‖(tr / ((Fintype.card n : ℝ) * d)) • g‖ ≤
        (k : ℝ) ^ 2 / d * (Real.sqrt 2 * W.spectralNorm) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hn_pos hd)]
    refine mul_le_mul ((div_le_iff₀ (mul_pos hn_pos hd)).mpr ?_) hg (norm_nonneg _) (by positivity)
    exact htr.trans_eq (by field_simp [hd.ne'])
  have htc := hterm (abs_trace_aeval_normalizedGram_le hε W _ fun _ hx ↦
    abs_eval_derivative_chebyshev_T_le_sq k hx) hgc
  have htd := hterm (abs_trace_aeval_derivative_chebyshev_T_mul_normalizedGram_le hε k W) hgd
  have hdom := frobenius_norm_dominantChebyshevMomentGrad_le hε k W
  have hsqrt_mul := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (Fintype.card n : ℝ)
  refine (by linarith : ‖fullChebyshevMomentGrad ε k W g_c g_d‖ ≤
    2 * (k : ℝ) ^ 2 / (Real.sqrt (Fintype.card n : ℝ) * d) * W.spectralNorm +
      (k : ℝ) ^ 2 / d * (Real.sqrt 2 * W.spectralNorm) +
      (k : ℝ) ^ 2 / d * (Real.sqrt 2 * W.spectralNorm)).trans_eq ?_
  rw [hsqrt_mul]; field_simp [hsqrt_pos.ne', hd.ne']; ring
/-- **Step 3**: Under $\lambda_{\max}(G) - \lambda_{\min}(G) \ge \theta \lambda_{\max}(G)$,
$\mathrm{gramHalfSpread}\, \varepsilon\, W \ge \frac{\theta}{2} \|W\|_2^2$. -/
theorem gramHalfSpread_ge_of_spread [Nonempty n] (ε : ℝ) {θ : ℝ} {W : Matrix m n ℝ}
    (hspread : θ * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W) :
    θ / 2 * W.spectralNorm ^ 2 ≤ gramHalfSpread ε W := by
  rw [spectralNorm_sq_eq_gramMaxEigenvalue]
  exact (by linarith : θ / 2 * gramMaxEigenvalue W ≤
    (gramMaxEigenvalue W - gramMinEigenvalue W) / 2).trans (le_gramHalfSpread_left ε W)
/-- **Remark 1**: When $\frac{\lambda_{\max}(G) - \lambda_{\min}(G)}{2} \le \epsilon$,
$\mathrm{gramHalfSpread}\, \varepsilon\, W = \epsilon$. -/
theorem gramHalfSpread_eq_of_spread_le [Nonempty n] {ε : ℝ} {W : Matrix m n ℝ}
    (hdeg : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≤ ε) :
    gramHalfSpread ε W = ε := by
  rw [gramHalfSpread_def]
  exact max_eq_right hdeg
/-- Base constant $C' = 4 e^{|\beta| K} K^2$ for Lemma 3 (`\label{lem:moment_grad}`, Eq. (123)). -/
def momentGradConst' (β : ℝ) (K : ℕ) : ℝ := 4 * Real.exp (|β| * (K : ℝ)) * (K : ℝ) ^ 2
theorem momentGradConst'_def (β : ℝ) (K : ℕ) :
    momentGradConst' β K = 4 * Real.exp (|β| * (K : ℝ)) * (K : ℝ) ^ 2 := by rfl
variable (n) in omit [DecidableEq n] in
/-- Spread-regime constant $C = \frac{2 C'}{\theta \sqrt{n}}$ for Lemma 3 (Eq. (119)). -/
def momentGradSpreadConst (θ β : ℝ) (K : ℕ) : ℝ :=
  2 * momentGradConst' β K / (θ * Real.sqrt (Fintype.card n : ℝ))
variable (n) in omit [DecidableEq n] in
theorem momentGradSpreadConst_def (θ β : ℝ) (K : ℕ) :
    momentGradSpreadConst n θ β K =
      2 * momentGradConst' β K / (θ * Real.sqrt (Fintype.card n : ℝ)) := by rfl
variable (n) in omit [DecidableEq n] in
/-- Full-gradient base constant $C'_{\mathrm{full}} = (1 + \sqrt{2 n}) C'$ for Lemma 3. -/
def fullMomentGradConst' (β : ℝ) (K : ℕ) : ℝ :=
  (1 + Real.sqrt (2 * (Fintype.card n : ℝ))) * momentGradConst' β K
variable (n) in omit [DecidableEq n] in
theorem fullMomentGradConst'_def (β : ℝ) (K : ℕ) :
    fullMomentGradConst' n β K =
      (1 + Real.sqrt (2 * (Fintype.card n : ℝ))) * momentGradConst' β K := by rfl
variable (n) in omit [DecidableEq n] in
/-- Full-gradient spread constant $C_{\mathrm{full}} = 2 C'_{\mathrm{full}} / (\theta \sqrt{n})$. -/
def fullMomentGradSpreadConst (θ β : ℝ) (K : ℕ) : ℝ :=
  2 * fullMomentGradConst' n β K / (θ * Real.sqrt (Fintype.card n : ℝ))
variable (n) in omit [DecidableEq n] in
theorem fullMomentGradSpreadConst_def (θ β : ℝ) (K : ℕ) :
    fullMomentGradSpreadConst n θ β K =
      2 * fullMomentGradConst' n β K / (θ * Real.sqrt (Fintype.card n : ℝ)) := by rfl
omit [DecidableEq n] in
/-- For `[Nonempty n]` and `0 < θ`, the spread-regime full-gradient constant
`fullMomentGradSpreadConst n θ β K` is bounded independently of `n` by
`2 * (1 + Real.sqrt 2) * momentGradConst' β K / θ`. -/
theorem fullMomentGradSpreadConst_le [Nonempty n] {θ : ℝ} (hθ : 0 < θ) (β : ℝ) (K : ℕ) :
    fullMomentGradSpreadConst n θ β K ≤
      2 * (1 + Real.sqrt 2) * momentGradConst' β K / θ := by
  have hsqrt_pos := sqrt_card_pos (n := n)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (Fintype.card n : ℝ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hdiv_le : 1 / Real.sqrt (Fintype.card n : ℝ) ≤ 1 :=
    div_le_one_of_le₀ h1_le_sqrt hsqrt_pos.le
  have hC : 0 ≤ momentGradConst' β K := by unfold momentGradConst'; positivity
  rw [fullMomentGradSpreadConst_def, fullMomentGradConst'_def,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h_eq : 2 * ((1 + Real.sqrt 2 * Real.sqrt (Fintype.card n : ℝ)) * momentGradConst' β K) /
      (θ * Real.sqrt (Fintype.card n : ℝ)) =
      2 * (1 / Real.sqrt (Fintype.card n : ℝ) + Real.sqrt 2) * momentGradConst' β K / θ := by
    field_simp [hsqrt_pos.ne', hθ.ne']
  rw [h_eq]
  gcongr
omit [DecidableEq n] in
/-- For `[Nonempty n]`, `fullMomentGradConst' n β K / Real.sqrt (Fintype.card n : ℝ)` is
bounded independently of `n` by `(1 + Real.sqrt 2) * momentGradConst' β K`. -/
theorem fullMomentGradConst'_div_sqrt_le [Nonempty n] (β : ℝ) (K : ℕ) :
    fullMomentGradConst' n β K / Real.sqrt (Fintype.card n : ℝ) ≤
      (1 + Real.sqrt 2) * momentGradConst' β K := by
  have hsqrt_pos := sqrt_card_pos (n := n)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (Fintype.card n : ℝ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hdiv_le : 1 / Real.sqrt (Fintype.card n : ℝ) ≤ 1 :=
    div_le_one_of_le₀ h1_le_sqrt hsqrt_pos.le
  have hC : 0 ≤ momentGradConst' β K := by unfold momentGradConst'; positivity
  rw [fullMomentGradConst'_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h_eq : ((1 + Real.sqrt 2 * Real.sqrt (Fintype.card n : ℝ)) * momentGradConst' β K) /
      Real.sqrt (Fintype.card n : ℝ) =
      (1 / Real.sqrt (Fintype.card n : ℝ) + Real.sqrt 2) * momentGradConst' β K := by
    field_simp [hsqrt_pos.ne']
  rw [h_eq]
  gcongr
theorem momentGradConst'_nonneg (β : ℝ) (K : ℕ) : 0 ≤ momentGradConst' β K := by
  unfold momentGradConst'; positivity
omit [DecidableEq n] in theorem fullMomentGradConst'_nonneg (β : ℝ) (K : ℕ) :
    0 ≤ fullMomentGradConst' n β K := by
  unfold fullMomentGradConst'; exact mul_nonneg (by positivity) (momentGradConst'_nonneg β K)
private theorem four_mul_momentWeight_mul_sq_le (β : ℝ) {K k : ℕ} (hk : k ∈ Finset.Icc 3 K) :
    4 * momentWeight β k * (k : ℝ) ^ 2 ≤ momentGradConst' β K := by
  have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
  have hexp : momentWeight β k ≤ Real.exp (|β| * (K : ℝ)) := by
    rw [momentWeight_def]; apply Real.exp_le_exp.mpr
    calc β * ((k : ℝ) - 3) ≤ |β * ((k : ℝ) - 3)| := le_abs_self _
      _ = |β| * ((k : ℝ) - 3) := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hk_ge)]
      _ ≤ |β| * (K : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg β)
  have hsq : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk_le 2
  unfold momentGradConst'
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
private theorem frobenius_norm_sum_momentGrad_le [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) (K : ℕ) (W : Matrix m n ℝ) {α : ℝ} (hα : 0 ≤ α)
    (g : ℕ → Matrix m n ℝ) (hg : ∀ k ∈ Finset.Icc 3 K, ‖g k‖ ≤
      2 * α * (k : ℝ) ^ 2 / (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) *
        W.spectralNorm) :
    ‖∑ k ∈ Finset.Icc 3 K, (2 * momentWeight β k * chebyshevMoment ε k W) • g k‖ ≤
      (α * momentGradConst' β K) / (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) *
        (K : ℝ) * W.spectralNorm := by
  have hd := gramHalfSpread_pos hε W; have hW_nn := Matrix.spectralNorm_nonneg W
  have hC_nn := momentGradConst'_nonneg β K
  have hsum : ∑ k ∈ Finset.Icc 3 K, ‖(2 * momentWeight β k * chebyshevMoment ε k W) • g k‖ ≤
      ∑ _k ∈ Finset.Icc 3 K, ((α * momentGradConst' β K) /
        (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) * W.spectralNorm) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_; have hw := momentWeight_pos β k
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hw]
    have hsk : 2 * momentWeight β k * |chebyshevMoment ε k W| ≤ 2 * momentWeight β k :=
      (mul_le_mul_of_nonneg_left (abs_chebyshevMoment_le_one hε k W) (by positivity)).trans_eq
        (mul_one _)
    have hmode := mul_le_mul_of_nonneg_left (four_mul_momentWeight_mul_sq_le β hk) hα
    exact (mul_le_mul hsk (hg k hk) (norm_nonneg _) (by positivity)).trans
      ((by ring : _ = (α * (4 * momentWeight β k * (k : ℝ) ^ 2)) / (Real.sqrt (Fintype.card n : ℝ) *
        gramHalfSpread ε W) * W.spectralNorm).trans_le (by gcongr))
  refine (norm_sum_le _ _).trans (hsum.trans ?_); rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc 3 K).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Nat.card_Icc 3 K).trans_le (Nat.sub_le K 2)
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
/-- Master dominant moment-penalty gradient bound in terms of `gramHalfSpread`. -/
theorem frobenius_norm_dominantMomentProxyGrad_le_of_halfSpread [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    ‖dominantMomentProxyGrad ε β K W‖ ≤ momentGradConst' β K /
      (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) * (K : ℝ) * W.spectralNorm := by
  simpa only [dominantMomentProxyGrad, one_mul] using
    frobenius_norm_sum_momentGrad_le hε β K W zero_le_one
      (fun k ↦ dominantChebyshevMomentGrad ε k W) fun k _ ↦ by
      simpa only [mul_one] using frobenius_norm_dominantChebyshevMomentGrad_le hε k W
/-- Master full moment-penalty gradient bound in terms of `gramHalfSpread`. -/
theorem frobenius_norm_fullMomentProxyGrad_le_of_halfSpread [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) (K : ℕ) {W g_c g_d : Matrix m n ℝ}
    (hgc : ‖g_c‖ ≤ Real.sqrt 2 * W.spectralNorm) (hgd : ‖g_d‖ ≤ Real.sqrt 2 * W.spectralNorm) :
    ‖fullMomentProxyGrad ε β K W g_c g_d‖ ≤ fullMomentGradConst' n β K /
      (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) * (K : ℝ) * W.spectralNorm :=
  frobenius_norm_sum_momentGrad_le hε β K W (by positivity)
    (fun k ↦ fullChebyshevMomentGrad ε k W g_c g_d) fun k _ ↦
    frobenius_norm_fullChebyshevMomentGrad_le hε k hgc hgd
private theorem spread_bound_step [Nonempty n] {ε θ C_num : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C_num)
    (K : ℕ) {W : Matrix m n ℝ} (hW : 0 < W.spectralNorm)
    (hspread : θ * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W) :
    C_num / (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) * (K : ℝ) * W.spectralNorm ≤
      (2 * C_num / (θ * Real.sqrt (Fintype.card n : ℝ))) * (K : ℝ) / W.spectralNorm := by
  have hd_ge := gramHalfSpread_ge_of_spread ε hspread
  have hd_pos : 0 < θ / 2 * W.spectralNorm ^ 2 := by positivity
  have hsqrt_pos := sqrt_card_pos (n := n)
  refine (by gcongr : _ ≤ C_num / (Real.sqrt (Fintype.card n : ℝ) * (θ / 2 * W.spectralNorm ^ 2)) *
    (K : ℝ) * W.spectralNorm).trans_eq ?_; field_simp [hsqrt_pos.ne', hθ.ne', hW.ne']
private theorem general_bound_step [Nonempty n] {ε C_num : ℝ} (hε : 0 < ε) (hC : 0 ≤ C_num)
    (K : ℕ) (W : Matrix m n ℝ) :
    C_num / (Real.sqrt (Fintype.card n : ℝ) * gramHalfSpread ε W) * (K : ℝ) * W.spectralNorm ≤
      C_num / (Real.sqrt (Fintype.card n : ℝ) * ε) * (K : ℝ) * W.spectralNorm := by
  have := le_gramHalfSpread_right ε W; have := sqrt_card_pos (n := n)
  have := Matrix.spectralNorm_nonneg W; gcongr
section CenterAndSpreadGradients

omit [Fintype m] [DecidableEq n] in
private theorem mul_vecMulVec_self (W : Matrix m n ℝ) (v : n → ℝ) :
    W * vecMulVec v v = vecMulVec (W *ᵥ v) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

omit [DecidableEq n] in
private theorem frobenius_inner_mul_vecMulVec (W : Matrix m n ℝ) (v₁ v₂ : n → ℝ) :
    ⟪W * vecMulVec v₁ v₁, W * vecMulVec v₂ v₂⟫_ℝ =
      ((W *ᵥ v₁) ⬝ᵥ (W *ᵥ v₂)) * (v₁ ⬝ᵥ v₂) := by
  rw [mul_vecMulVec_self, mul_vecMulVec_self, frobenius_inner_vecMulVec]

omit [DecidableEq n] in
private theorem dotProduct_mulVec_gramMatrix_self (W : Matrix m n ℝ) (v : n → ℝ) :
    (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ (gramMatrix W *ᵥ v) := by
  nth_rw 1 [← vecMul_transpose]
  rw [(dotProduct_mulVec v Wᵀ (W *ᵥ v)).symm, mulVec_mulVec, ← gramMatrix_def]

omit [DecidableEq n] in
private theorem eigenvector_orthogonal_of_ne (W : Matrix m n ℝ) {μ₁ μ₂ : ℝ} {v₁ v₂ : n → ℝ}
    (hv₁ : gramMatrix W *ᵥ v₁ = μ₁ • v₁) (hv₂ : gramMatrix W *ᵥ v₂ = μ₂ • v₂)
    (hne : μ₁ ≠ μ₂) : v₁ ⬝ᵥ v₂ = 0 := by
  have hsym : (gramMatrix W)ᵀ = gramMatrix W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_gramMatrix W).eq
  have h1 : (gramMatrix W *ᵥ v₁) ⬝ᵥ v₂ = μ₁ * (v₁ ⬝ᵥ v₂) := by
    rw [hv₁, smul_dotProduct, smul_eq_mul]
  have h2 : (gramMatrix W *ᵥ v₁) ⬝ᵥ v₂ = μ₂ * (v₁ ⬝ᵥ v₂) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsym, hv₂, smul_dotProduct,
      smul_eq_mul, dotProduct_comm v₂ v₁]
  exact (mul_eq_zero.mp (by linarith : (μ₁ - μ₂) * (v₁ ⬝ᵥ v₂) = 0)).resolve_left
    (sub_ne_zero.mpr hne)

private theorem frobenius_norm_add_sub_W_vecMulVec_le [Nonempty n] {W : Matrix m n ℝ}
    {v₁ v_r : n → ℝ} (hv₁_unit : v₁ ⬝ᵥ v₁ = 1) (hvr_unit : v_r ⬝ᵥ v_r = 1)
    (hv₁_eig : gramMatrix W *ᵥ v₁ = gramMaxEigenvalue W • v₁)
    (hvr_eig : gramMatrix W *ᵥ v_r = gramMinEigenvalue W • v_r) (horth : v₁ ⬝ᵥ v_r = 0) :
    ‖W * vecMulVec v₁ v₁ + W * vecMulVec v_r v_r‖ ≤ Real.sqrt 2 * W.spectralNorm ∧
      ‖W * vecMulVec v₁ v₁ - W * vecMulVec v_r v_r‖ ≤ Real.sqrt 2 * W.spectralNorm := by
  set A₁ := W * vecMulVec v₁ v₁
  set A₂ := W * vecMulVec v_r v_r
  have h12 : ⟪A₁, A₂⟫_ℝ = 0 := by
    rw [frobenius_inner_mul_vecMulVec, horth, mul_zero]
  have h21 : ⟪A₂, A₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  have h11 : ⟪A₁, A₁⟫_ℝ = gramMaxEigenvalue W := by
    rw [frobenius_inner_mul_vecMulVec, hv₁_unit, mul_one, dotProduct_mulVec_gramMatrix_self,
      hv₁_eig, dotProduct_smul, hv₁_unit, smul_eq_mul, mul_one]
  have h22 : ⟪A₂, A₂⟫_ℝ = gramMinEigenvalue W := by
    rw [frobenius_inner_mul_vecMulVec, hvr_unit, mul_one, dotProduct_mulVec_gramMatrix_self,
      hvr_eig, dotProduct_smul, hvr_unit, smul_eq_mul, mul_one]
  have hbound : gramMaxEigenvalue W + gramMinEigenvalue W ≤
      (Real.sqrt 2 * W.spectralNorm) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), spectralNorm_sq_eq_gramMaxEigenvalue]
    linarith [gramMinEigenvalue_le_gramMaxEigenvalue W]
  have hrhs_nn : 0 ≤ Real.sqrt 2 * W.spectralNorm :=
    mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg W)
  have hadd_sq : ‖A₁ + A₂‖ ^ 2 = gramMaxEigenvalue W + gramMinEigenvalue W := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      h11, h12, h21, h22]
    ring
  have hsub_sq : ‖A₁ - A₂‖ ^ 2 = gramMaxEigenvalue W + gramMinEigenvalue W := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      h11, h12, h21, h22]
    ring
  exact ⟨(sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp (hadd_sq ▸ hbound),
    (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp (hsub_sq ▸ hbound)⟩

/-- Under simplicity of the extremal Gram eigenvalues and unit eigenvectors `v₁, v_r` for
`λ_max` and `λ_min`, the spectral center `gramCenter` has Frobenius gradient
`W * (v₁ v₁ᵀ + v_r v_rᵀ)` at `W` (Appendix B.3). -/
theorem hasGradientAt_gramCenter_of_simple [Nonempty n] {W : Matrix m n ℝ}
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {v₁ v_r : n → ℝ} (hv₁_unit : v₁ ⬝ᵥ v₁ = 1)
    (hv₁_eig : gramMatrix W *ᵥ v₁ = gramMaxEigenvalue W • v₁) (hvr_unit : v_r ⬝ᵥ v_r = 1)
    (hvr_eig : gramMatrix W *ᵥ v_r = gramMinEigenvalue W • v_r) :
    HasGradientAt gramCenter (W * vecMulVec v₁ v₁ + W * vecMulVec v_r v_r) W := by
  have hmax := hasGradientAt_gramMaxEigenvalue_of_simple hsimple_max hv₁_unit hv₁_eig
  have hmin := hasGradientAt_gramMinEigenvalue_of_simple hsimple_min hvr_unit hvr_eig
  have hsum := hasGradientAt_const_mul (1 / 2 : ℝ) (hasGradientAt_matrix_add hmax hmin)
  have hg_eq : (1 / 2 : ℝ) • ((2 : ℝ) • (W * vecMulVec v₁ v₁) +
      (2 : ℝ) • (W * vecMulVec v_r v_r)) = W * vecMulVec v₁ v₁ + W * vecMulVec v_r v_r := by
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  rw [hg_eq] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun W' ↦ by
    rw [gramCenter_def, div_eq_inv_mul, one_div])

/-- In the floor-dominated regime `(λ_max - λ_min) / 2 < ε`, `gramHalfSpread ε` is locally
constant equal to `ε` and therefore has Frobenius gradient `0` at `W`. -/
theorem hasGradientAt_gramHalfSpread_of_lt [Nonempty n] {ε : ℝ} {W : Matrix m n ℝ}
    (hlt : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 < ε) :
    HasGradientAt (gramHalfSpread ε) 0 W := by
  have hf_cont : Continuous (fun W' : Matrix m n ℝ ↦
      (gramMaxEigenvalue W' - gramMinEigenvalue W') / 2) :=
    (continuous_gramMaxEigenvalue.sub continuous_gramMinEigenvalue).div_const 2
  have hev : ∀ᶠ W' in nhds W, gramHalfSpread ε W' = ε := by
    filter_upwards [(isOpen_lt hf_cont continuous_const).mem_nhds hlt] with W' hW'
    rw [gramHalfSpread_def]
    exact max_eq_right (le_of_lt hW')
  exact (hasGradientAt_const W ε).congr_of_eventuallyEq hev

/-- In the spread-dominated regime `ε < (λ_max - λ_min) / 2` with simple extremal Gram
eigenvalues and unit eigenvectors `v₁, v_r`, `gramHalfSpread ε` has Frobenius gradient
`W * (v₁ v₁ᵀ - v_r v_rᵀ)` at `W`. -/
theorem hasGradientAt_gramHalfSpread_of_simple_of_gt [Nonempty n] {ε : ℝ} {W : Matrix m n ℝ}
    (hgt : ε < (gramMaxEigenvalue W - gramMinEigenvalue W) / 2)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {v₁ v_r : n → ℝ} (hv₁_unit : v₁ ⬝ᵥ v₁ = 1)
    (hv₁_eig : gramMatrix W *ᵥ v₁ = gramMaxEigenvalue W • v₁) (hvr_unit : v_r ⬝ᵥ v_r = 1)
    (hvr_eig : gramMatrix W *ᵥ v_r = gramMinEigenvalue W • v_r) :
    HasGradientAt (gramHalfSpread ε) (W * vecMulVec v₁ v₁ - W * vecMulVec v_r v_r) W := by
  have hf_cont : Continuous (fun W' : Matrix m n ℝ ↦
      (gramMaxEigenvalue W' - gramMinEigenvalue W') / 2) :=
    (continuous_gramMaxEigenvalue.sub continuous_gramMinEigenvalue).div_const 2
  have hmax := hasGradientAt_gramMaxEigenvalue_of_simple hsimple_max hv₁_unit hv₁_eig
  have hmin := hasGradientAt_gramMinEigenvalue_of_simple hsimple_min hvr_unit hvr_eig
  have hdiff := hasGradientAt_const_mul (1 / 2 : ℝ) (hasGradientAt_matrix_sub hmax hmin)
  have hg_eq : (1 / 2 : ℝ) • ((2 : ℝ) • (W * vecMulVec v₁ v₁) -
      (2 : ℝ) • (W * vecMulVec v_r v_r)) = W * vecMulVec v₁ v₁ - W * vecMulVec v_r v_r := by
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  rw [hg_eq] at hdiff
  have hev : ∀ᶠ W' in nhds W,
      gramHalfSpread ε W' = (1 / 2 : ℝ) * (gramMaxEigenvalue W' - gramMinEigenvalue W') := by
    filter_upwards [(isOpen_lt continuous_const hf_cont).mem_nhds hgt] with W' hW'
    rw [gramHalfSpread_def, max_eq_left (le_of_lt hW')]; ring
  exact hdiff.congr_of_eventuallyEq hev

/-- When `2 ≤ Fintype.card n`, the extremal Gram eigenvalues are simple, and
`(λ_max - λ_min) / 2 ≠ ε`, `gramCenter` and `gramHalfSpread ε` both admit exact Frobenius
gradients bounded in Frobenius norm by `√2 ‖W‖₂` (Appendix B.3). -/
theorem exists_hasGradientAt_gramCenter_gramHalfSpread_of_simple [Nonempty n]
    (hn : 2 ≤ Fintype.card n) {ε : ℝ} {W : Matrix m n ℝ}
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hne : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≠ ε) :
    ∃ g_c g_d : Matrix m n ℝ, HasGradientAt gramCenter g_c W ∧
      HasGradientAt (gramHalfSpread ε) g_d W ∧
      ‖g_c‖ ≤ Real.sqrt 2 * W.spectralNorm ∧ ‖g_d‖ ≤ Real.sqrt 2 * W.spectralNorm := by
  obtain ⟨v₁, hv₁_unit, hv₁_eig⟩ :=
    exists_unit_eigenvector_gramMatrix W ⟨0, Fintype.card_pos⟩
  rw [← (isHermitian_gramMatrix W).maxEigenvalue_def, ← gramMaxEigenvalue_def] at hv₁_eig
  obtain ⟨v_r, hvr_unit, hvr_eig⟩ := exists_unit_eigenvector_gramMatrix W
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [← (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last, ← gramMinEigenvalue_def]
    at hvr_eig
  have hlt := (gramMinEigenvalue_lt_gramMaxEigenvalue_of_simple hn hsimple_max).1
  have horth : v₁ ⬝ᵥ v_r = 0 := eigenvector_orthogonal_of_ne W hv₁_eig hvr_eig hlt.ne'
  obtain ⟨hnorm_add, hnorm_sub⟩ :=
    frobenius_norm_add_sub_W_vecMulVec_le hv₁_unit hvr_unit hv₁_eig hvr_eig horth
  have hgc := hasGradientAt_gramCenter_of_simple hsimple_max hsimple_min hv₁_unit hv₁_eig
    hvr_unit hvr_eig
  rcases lt_or_gt_of_ne hne with hspread_lt | hspread_gt
  · refine ⟨_, 0, hgc, hasGradientAt_gramHalfSpread_of_lt hspread_lt, hnorm_add, ?_⟩
    rw [norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg W)
  · exact ⟨_, _, hgc, hasGradientAt_gramHalfSpread_of_simple_of_gt hspread_gt hsimple_max
      hsimple_min hv₁_unit hv₁_eig hvr_unit hvr_eig, hnorm_add, hnorm_sub⟩

private theorem normalizedGram_eq_zero_of_card_eq_one [Nonempty n] (hn : Fintype.card n = 1)
    (ε : ℝ) (W : Matrix m n ℝ) : normalizedGram ε W = 0 := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn.le
  have hmax_min : gramMaxEigenvalue W = gramMinEigenvalue W := by
    rw [gramMaxEigenvalue_def, gramMinEigenvalue_def,
      (isHermitian_gramMatrix W).maxEigenvalue_def,
      (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last]
    congr 1; apply Fin.ext; dsimp; omega
  have hc : gramCenter W = gramMaxEigenvalue W := by rw [gramCenter_def, ← hmax_min]; ring
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀
      (fun k _ hk ↦ absurd (hsub.elim k i₀) hk)
      (fun hi ↦ (hi (Finset.mem_univ i₀)).elim)]
    simp [e]
  have he_quad : ⟪e, (gramMatrix W).toEuclideanLin e⟫_ℝ = gramMatrix W i₀ i₀ := by
    have hlin : ((gramMatrix W).toEuclideanLin e).ofLp i₀ = gramMatrix W i₀ i₀ := by
      change ∑ j : n, gramMatrix W i₀ j * e.ofLp j = gramMatrix W i₀ i₀
      rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ absurd (hsub.elim k i₀) hk)
        (fun hi ↦ (hi (Finset.mem_univ i₀)).elim)]
      simp [e]
    rw [PiLp.inner_apply, Finset.sum_eq_single i₀
      (fun k _ hk ↦ absurd (hsub.elim k i₀) hk)
      (fun hi ↦ (hi (Finset.mem_univ i₀)).elim)]
    simp only [RCLike.inner_apply, conj_trivial, hlin]
    simp [e]
  have hlow := (isHermitian_gramMatrix W).minEigenvalue_mul_norm_sq_le_re_inner e
  have hhigh := (isHermitian_gramMatrix W).re_inner_le_maxEigenvalue_mul_norm_sq e
  rw [RCLike.re_to_real, he_quad, he_norm, one_pow, mul_one, ← gramMinEigenvalue_def] at hlow
  rw [RCLike.re_to_real, he_quad, he_norm, one_pow, mul_one, ← gramMaxEigenvalue_def] at hhigh
  have hdiag : gramMatrix W i₀ i₀ = gramCenter W := by linarith
  have hdiff : gramMatrix W - gramCenter W • (1 : Matrix n n ℝ) = 0 := by
    ext r s
    rw [hsub.elim r i₀, hsub.elim s i₀]
    change gramMatrix W i₀ i₀ - gramCenter W * (1 : Matrix n n ℝ) i₀ i₀ = 0
    rw [Matrix.one_apply_eq, mul_one, hdiag, sub_self]
  rw [normalizedGram_def, hdiff, smul_zero]

private theorem gradient_momentProxy_eq_zero_of_card_eq_one [Nonempty n] (hn : Fintype.card n = 1)
    (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) : ∇ (momentProxy ε β K) W = 0 := by
  have hconst : ∀ W' : Matrix m n ℝ, momentProxy ε β K W' = momentProxy ε β K 0 := fun W' ↦ by
    simp only [momentProxy_def, chebyshevMoment_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [normalizedGram_eq_zero_of_card_eq_one hn ε W',
      normalizedGram_eq_zero_of_card_eq_one hn ε (0 : Matrix m n ℝ)]
  exact ((hasGradientAt_const W (momentProxy ε β K 0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hconst)).gradient

end CenterAndSpreadGradients

/-- **Lemma 3 Spread Bound for the Dominant Gradient (`\label{lem:moment_grad}`, Eq. (119))**:
$\|\nabla_W^{\mathrm{dom}} \rho_{\mathrm{moment}}(W)\|_F \le \frac{C \cdot K}{\|W\|_2}$. -/
theorem frobenius_norm_dominantMomentProxyGrad_le_of_spread [Nonempty n]
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (β : ℝ) (K : ℕ) {W : Matrix m n ℝ}
    (hW : 0 < W.spectralNorm)
    (hspread : θ * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W) :
    ‖dominantMomentProxyGrad ε β K W‖ ≤
      momentGradSpreadConst n θ β K * (K : ℝ) / W.spectralNorm :=
  (frobenius_norm_dominantMomentProxyGrad_le_of_halfSpread hε β K W).trans
    (spread_bound_step hθ (momentGradConst'_nonneg β K) K hW hspread)

/-- **Lemma 3 Spread Bound for the Full Gradient (`\label{lem:moment_grad}`, Eq. (119))**:
under simplicity of the extremal Gram eigenvalues and away from the `max` kink
`(λ_max - λ_min) / 2 ≠ ε`,
$\|\nabla_W \rho_{\mathrm{moment}}(W)\|_F \le \frac{C_{\mathrm{full}} \cdot K}{\|W\|_2}$. -/
theorem frobenius_norm_gradient_momentProxy_le_of_spread [Nonempty n]
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (β : ℝ) (K : ℕ) {W : Matrix m n ℝ}
    (hW : 0 < W.spectralNorm)
    (hspread : θ * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hne : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≠ ε) :
    ‖∇ (momentProxy ε β K) W‖ ≤
      fullMomentGradSpreadConst n θ β K * (K : ℝ) / W.spectralNorm := by
  by_cases hn : Fintype.card n = 1
  · rw [gradient_momentProxy_eq_zero_of_card_eq_one hn ε β K W, norm_zero]
    have hC := fullMomentGradConst'_nonneg (n := n) β K
    have hsqrt := sqrt_card_pos (n := n)
    unfold fullMomentGradSpreadConst
    positivity
  · have hn2 : 2 ≤ Fintype.card n := by have := Fintype.card_pos (α := n); omega
    obtain ⟨g_c, g_d, hc, hd, hgc, hgd⟩ :=
      exists_hasGradientAt_gramCenter_gramHalfSpread_of_simple hn2 hsimple_max hsimple_min hne
    rw [gradient_momentProxy_of_center_spread hε β K hc hd]
    exact (frobenius_norm_fullMomentProxyGrad_le_of_halfSpread hε β K hgc hgd).trans
      (spread_bound_step hθ (fullMomentGradConst'_nonneg β K) K hW hspread)

/-- **Lemma 3 Spread Bound for the Full Gradient with $n$-Independent Constant
(`\label{lem:moment_grad}`, Eq. (119))**:
$\|\nabla_W \rho_{\mathrm{moment}}(W)\|_F \le \frac{C_{\mathrm{indep}} \cdot K}{\|W\|_2}$ where
$C_{\mathrm{indep}} = \frac{2 (1 + \sqrt{2}) \cdot 4 e^{|\beta| K} K^2}{\theta}$. -/
theorem frobenius_norm_gradient_momentProxy_le_of_spread_indep [Nonempty n]
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (β : ℝ) (K : ℕ) {W : Matrix m n ℝ}
    (hW : 0 < W.spectralNorm)
    (hspread : θ * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hne : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≠ ε) :
    ‖∇ (momentProxy ε β K) W‖ ≤
      (2 * (1 + Real.sqrt 2) * momentGradConst' β K / θ) * (K : ℝ) / W.spectralNorm := by
  have h1 := frobenius_norm_gradient_momentProxy_le_of_spread hε hθ β K hW hspread
    hsimple_max hsimple_min hne
  have h2 := fullMomentGradSpreadConst_le (n := n) hθ β K
  exact h1.trans (by gcongr)

/-- **Lemma 3 Edge-Dominated Spread Bound (`\label{lem:moment_grad}`, Eq. (119))**:
when `2 ε < θ ‖W‖₂^2` under the spread assumption, `(λ_max - λ_min) / 2 > ε` holds automatically
and `‖∇_W ρ_moment(W)‖_F ≤ C_full K / ‖W‖₂` with no separate `≠ ε` non-kink hypothesis. -/
theorem frobenius_norm_gradient_momentProxy_le_of_spread_of_eps_lt [Nonempty n]
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (β : ℝ) (K : ℕ) {W : Matrix m n ℝ}
    (hW : 0 < W.spectralNorm)
    (hspread : θ * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W)
    (hε_lt : 2 * ε < θ * W.spectralNorm ^ 2)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    ‖∇ (momentProxy ε β K) W‖ ≤
      fullMomentGradSpreadConst n θ β K * (K : ℝ) / W.spectralNorm := by
  have hne : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≠ ε := by
    rw [spectralNorm_sq_eq_gramMaxEigenvalue] at hε_lt
    linarith
  exact frobenius_norm_gradient_momentProxy_le_of_spread hε hθ β K hW hspread hsimple_max
    hsimple_min hne

/-- **Lemma 3 General Bound without Spread for the Dominant Gradient (Eq. (123) & Remark 1)**:
$\|\nabla_W^{\mathrm{dom}} \rho_{\mathrm{moment}}(W)\|_F \le \frac{C'}{\sqrt{n}\epsilon} K\|W\|_2$.
-/
theorem frobenius_norm_dominantMomentProxyGrad_le_general [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    ‖dominantMomentProxyGrad ε β K W‖ ≤ momentGradConst' β K /
      (Real.sqrt (Fintype.card n : ℝ) * ε) * (K : ℝ) * W.spectralNorm :=
  (frobenius_norm_dominantMomentProxyGrad_le_of_halfSpread hε β K W).trans
    (general_bound_step hε (momentGradConst'_nonneg β K) K W)

/-- **Lemma 3 General Bound without Spread for the Full Gradient (Eq. (123) & Remark 1)**:
under simplicity of the extremal Gram eigenvalues and `(λ_max - λ_min) / 2 ≠ ε`,
$\|\nabla_W \rho_{\mathrm{moment}}(W)\|_F \le \frac{C'_{\mathrm{full}}}{\sqrt{n}\epsilon} K\|W\|_2$.
-/
theorem frobenius_norm_gradient_momentProxy_le_general [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) (K : ℕ) {W : Matrix m n ℝ}
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hne : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≠ ε) :
    ‖∇ (momentProxy ε β K) W‖ ≤ fullMomentGradConst' n β K /
      (Real.sqrt (Fintype.card n : ℝ) * ε) * (K : ℝ) * W.spectralNorm := by
  by_cases hn : Fintype.card n = 1
  · rw [gradient_momentProxy_eq_zero_of_card_eq_one hn ε β K W, norm_zero]
    have hC := fullMomentGradConst'_nonneg (n := n) β K
    have hsqrt := sqrt_card_pos (n := n)
    have hW := Matrix.spectralNorm_nonneg W
    positivity
  · have hn2 : 2 ≤ Fintype.card n := by have := Fintype.card_pos (α := n); omega
    obtain ⟨g_c, g_d, hc, hd, hgc, hgd⟩ :=
      exists_hasGradientAt_gramCenter_gramHalfSpread_of_simple hn2 hsimple_max hsimple_min hne
    rw [gradient_momentProxy_of_center_spread hε β K hc hd]
    exact (frobenius_norm_fullMomentProxyGrad_le_of_halfSpread hε β K hgc hgd).trans
      (general_bound_step hε (fullMomentGradConst'_nonneg β K) K W)

/-- **Lemma 3 General Bound without Spread for the Full Gradient with $n$-Independent Constant
(Eq. (123) & Remark 1)**:
$\|\nabla_W \rho_{\mathrm{moment}}(W)\|_F \le \frac{(1 + \sqrt{2}) C'}{\epsilon} K \|W\|_2$. -/
theorem frobenius_norm_gradient_momentProxy_le_general_indep [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) (β : ℝ) (K : ℕ) {W : Matrix m n ℝ}
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hne : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≠ ε) :
    ‖∇ (momentProxy ε β K) W‖ ≤
      ((1 + Real.sqrt 2) * momentGradConst' β K / ε) * (K : ℝ) * W.spectralNorm := by
  have h1 := frobenius_norm_gradient_momentProxy_le_general hε β K hsimple_max hsimple_min hne
  have h2 := fullMomentGradConst'_div_sqrt_le (n := n) β K
  have hW_nn := Matrix.spectralNorm_nonneg W
  rw [show fullMomentGradConst' n β K / (Real.sqrt (Fintype.card n : ℝ) * ε) * (K : ℝ) *
      W.spectralNorm =
      (fullMomentGradConst' n β K / Real.sqrt (Fintype.card n : ℝ) / ε) * (K : ℝ) *
      W.spectralNorm by ring] at h1
  exact h1.trans (by gcongr)

end Papers.arxiv_2510_21772
end
